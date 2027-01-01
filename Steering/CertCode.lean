module

public import Steering.Grid

/-!
# A search finds certificates
-/

@[expose] public section

noncomputable section

namespace Steering

/-- A coded problem with the code of a function: `(((m, n), t), (Z, M), v, c)`. -/
abbrev CJ := ((ℕ × ℕ) × ℕ) × (List ℕ × List ℕ) × List (List (List ℚ)) × List (List ℚ)

/-- The vector of action `a` in region `j`. -/
def row (v : List (List (List ℚ))) (a j : ℕ) : List ℚ := (v.getD a []).getD j []

/-- The cost of action `a` in region `j`. -/
def ent (c : List (List ℚ)) (a j : ℕ) : ℚ := (c.getD a []).getD j 0

/-- The vectors of a coded problem. -/
def vecs (m n : ℕ) (v : List (List (List ℚ))) : Fin m → Fin (n + 1) → Fin (n + 1) → ℚ :=
  fun a j ↦ pt n (row v a j)

/-- The costs of a coded problem. -/
def csts (m n : ℕ) (c : List (List ℚ)) : Fin m → Fin (n + 1) → ℚ := fun a j ↦ ent c a j

theorem getD_ofFn {β : Type*} {m : ℕ} (f : Fin m → β) (d : β) (k : Fin m) :
    (List.ofFn f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact k.2), List.getElem_ofFn]

theorem exists_list {β : Type*} {m : ℕ} (f : Fin m → β) (d : β) :
    ∃ l : List β, ∀ k : Fin m, l.getD k d = f k := ⟨List.ofFn f, getD_ofFn f d⟩

theorem exists_vecs {m n : ℕ} (v : Fin m → Fin (n + 1) → Fin (n + 1) → ℚ) :
    ∃ l, vecs m n l = v := by
  choose r hr using fun a j ↦ exists_pt (v a j)
  choose s hs using fun a ↦ exists_list (r a) []
  obtain ⟨l, hl⟩ := exists_list s []
  refine ⟨l, ?_⟩
  ext a j k
  rw [vecs, row, hl, hs, hr]

theorem exists_csts {m n : ℕ} (c : Fin m → Fin (n + 1) → ℚ) : ∃ l, csts m n l = c := by
  choose s hs using fun a ↦ exists_list (c a) 0
  obtain ⟨l, hl⟩ := exists_list s []
  refine ⟨l, ?_⟩
  ext a j
  rw [csts, ent, hl, hs]

/-- The base case. -/
def CBase (p : CJ) : Prop :=
  len p.1.2 = 0 ∧ ∃ j < p.1.1.2 + 1, (∀ k < p.1.1.2 + 1, p.2.1.2.getD k 0 = 1 ↔ k = j) ∧
    (∀ k < p.1.1.2 + 1, ¬ k = j → p.2.1.1.getD k 0 = 1) ∧ ∀ a < p.1.1.1, 0 ≤ ent p.2.2.2 a j

/-- The chart fits the problem. -/
def FitQ (n : ℕ) (e : ChartCode) (z s : List ℕ) : Prop :=
  e.1.2 * e.1.2 = 1 ∧ e.2.1.getD (e.1.1 % (n + 1)) 0 = e.1.2 ∧ ¬ z.getD (e.1.1 % (n + 1)) 0 = 1 ∧
    (∀ k < n + 1, z.getD k 0 = 1 → e.2.1.getD k 0 = 0) ∧
    (∀ k < n + 1, s.getD k 0 = 1 → e.2.1.getD k 0 = 0 ∨ e.2.2.2.1 ≤ e.2.1.getD k 0) ∧
    0 < e.2.2.2.1 ∧ 0 ≤ e.2.2.2.2.1 ∧ 0 ≤ e.2.2.2.2.2

/-- The problem `y` is the reduced problem of `p` for the chart `e` with the function `u`. -/
def Reduced (p : CJ) (e : ChartCode) (u : ℕ) (y : CJ) : Prop :=
  y.1.1.1 = p.1.1.1 ∧ y.1.1.2 = p.1.1.2 ∧ y.1.2 = u ∧
    (∀ k < p.1.1.2 + 1, y.2.1.1.getD k 0 = 1 ↔ k = e.1.1 % (p.1.1.2 + 1) ∨ p.2.1.1.getD k 0 = 1) ∧
    (∀ k < p.1.1.2 + 1, y.2.1.2.getD k 0 = 1 ↔ p.2.1.2.getD k 0 = 1 ∧ e.2.1.getD k 0 = 0) ∧
    (∀ a < p.1.1.1, ∀ j < p.1.1.2 + 1, ∀ k < p.1.1.2 + 1,
      (row y.2.2.1 a j).getD k 0 = projQ p.1.1.2 e (row p.2.2.1 a j) k) ∧
    ∀ a < p.1.1.1, ∀ j < p.1.1.2 + 1, p.2.1.2.getD j 0 = 1 → e.2.1.getD j 0 = 0 →
      ent y.2.2.2 a j + lamQ p.1.1.2 e (row p.2.2.1 a j) * e.2.2.1 +
        e.2.2.2.2.1 * maxAbs (p.1.1.2 + 1) (projQ p.1.1.2 e (row p.2.2.1 a j)) ≤ ent p.2.2.2 a j

/-- The entry `l` of a list. -/
def cj (w : List CJ) (l : ℕ) : CJ := w.getD l (((0, 0), 0), ([], []), [], [])

/-- The conditions of a step that do not need a grid. -/
def CStep₀ (p : CJ) (w : List CJ) : Prop :=
  0 < len p.1.2 ∧ w.length = len p.1.2 ∧
    (∀ j < p.1.1.2 + 1, p.2.1.2.getD j 0 = 1 →
      ∃ k < p.1.1.2 + 1, ¬ k = j ∧ ¬ p.2.1.1.getD k 0 = 1) ∧
    ∀ l < len p.1.2, FitQ p.1.1.2 (kid p.1.2 l).1 p.2.1.1 p.2.1.2 ∧
      Reduced p (kid p.1.2 l).1 (kid p.1.2 l).2 (cj w l)

/-- The conditions of a step. -/
def CStep (p : CJ) (w : List CJ) : Prop :=
  CStep₀ p w ∧ MinOK p.1.1.2 p.1.2 p.2.1.1 p.2.1.2

/-- The code describes a certificate. -/
inductive CodeC : CJ → Prop
  | base (p : CJ) (h : CBase p) : CodeC p
  | step (p : CJ) (w : List CJ) (h : CStep p w) (h' : ∀ y ∈ w, CodeC y) : CodeC p

section

variable {α : Type*} [Primcodable α]

attribute [local irreducible] Computable

@[fun_prop]
theorem computable_row {v : α → List (List (List ℚ))} {a j : α → ℕ} (hv : Computable v)
    (ha : Computable a) (hj : Computable j) : Computable fun q ↦ row (v q) (a q) (j q) :=
  Cp.getD (Cp.getD hv ha) hj

@[fun_prop]
theorem computable_ent {c : α → List (List ℚ)} {a j : α → ℕ} (hc : Computable c)
    (ha : Computable a) (hj : Computable j) : Computable fun q ↦ ent (c q) (a q) (j q) :=
  Cp.getD (Cp.getD hc ha) hj

@[fun_prop]
theorem computable_cj {w : α → List CJ} {l : α → ℕ} (hw : Computable w) (hl : Computable l) :
    Computable fun a ↦ cj (w a) (l a) := Cp.getD hw hl

theorem dcd_cBase : Dcd CBase := by
  unfold CBase
  dcd

theorem dcd_fitQ {n : α → ℕ} {e : α → ChartCode} {z s : α → List ℕ} (hn : Computable n)
    (he : Computable e) (hz : Computable z) (hs : Computable s) :
    Dcd fun a ↦ FitQ (n a) (e a) (z a) (s a) := by
  unfold FitQ
  dcd

theorem dcd_reduced {p y : α → CJ} {e : α → ChartCode} {u : α → ℕ} (hp : Computable p)
    (he : Computable e) (hu : Computable u) (hy : Computable y) :
    Dcd fun a ↦ Reduced (p a) (e a) (u a) (y a) := by
  unfold Reduced
  dcd

theorem dcd_cStep₀ : Dcd fun q : CJ × List CJ ↦ CStep₀ q.1 q.2 := by
  unfold CStep₀
  refine Dcd.and (by dcd) (Dcd.and (by dcd) (Dcd.and (by dcd) (Dcd.all (by fun_prop)
    (Dcd.and ?_ ?_))))
  · exact dcd_fitQ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact dcd_reduced (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

theorem search_cStep : Search fun q : CJ × List CJ ↦ CStep q.1 q.2 :=
  dcd_cStep₀.search.and (search_minOK.comp
    (f := fun q : CJ × List CJ ↦ (((q.1.1.1.2, q.1.1.2), q.1.2.1.1), q.1.2.1.2)) (by fun_prop))

end

/-- A search finds certificates. -/
theorem search_codeC : Search CodeC := by
  classical
  refine Search.rec (J := CJ) (P := CodeC) (fun p ↦ p.1.2) dcd_cBase.search search_cStep ?_
    fun p ↦ ⟨?_, ?_⟩
  · rintro p w ⟨⟨-, hw, -, h⟩, -⟩ y hy
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 hy
    have := (h l (hw ▸ hl)).2.2.2.1
    rw [cj, List.getD_eq_getElem _ _ hl] at this
    rw [this]
    exact kid_lt (hw ▸ hl)
  · rintro (⟨_, h⟩ | ⟨_, w, h, h'⟩)
    · exact .inl h
    · exact .inr ⟨w, h, h'⟩
  · rintro (h | ⟨w, h, h'⟩)
    · exact .base _ h
    · exact .step _ w h h'

theorem PQ_pt (n : ℕ) (e : ChartCode) (x : List ℚ) (k : Fin (n + 1)) :
    (chartOf n e).PQ (pt n x) k = projQ n e x k := by
  simp [chartOf, Chart.PQ, pt, projQ, lamQ]

theorem fitQ_iff {n : ℕ} {e : ChartCode} {z s : List ℕ} :
    FitQ n e z s ↔ (chartOf n e).Fits (sel n z) (sel n s) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, fun h ↦ h3 (mem_sel.1 h), fun k hk ↦ h4 k k.2 (mem_sel.1 hk),
      fun k hk ↦ h5 k k.2 (mem_sel.1 hk), h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, fun h ↦ h3 (mem_sel.2 h), fun k hk hz ↦ h4 ⟨k, hk⟩ (mem_sel.2 hz),
      fun k hk hz ↦ h5 ⟨k, hk⟩ (mem_sel.2 hz), h6, h7, h8⟩

theorem mem_faces {n : ℕ} {e : ChartCode} {s : List ℕ} {k : Fin (n + 1)} :
    k ∈ (chartOf n e).faces (sel n s) ↔ s.getD k 0 = 1 ∧ e.2.1.getD k 0 = 0 := by
  simp only [Chart.faces, Finset.mem_filter, mem_sel]
  rfl

theorem CodeC.sound {p : CJ} (h : CodeC p) :
    Cert (sel p.1.1.2 p.2.1.1) (sel p.1.1.2 p.2.1.2) (vecs p.1.1.1 p.1.1.2 p.2.2.1)
      (csts p.1.1.1 p.1.1.2 p.2.2.2) (fn p.1.1.2 p.1.2) := by
  induction h with
  | base p h =>
    obtain ⟨h0, j, hj, h1, h2, h3⟩ := h
    rw [fn_zero h0]
    refine .base ⟨j, hj⟩ ?_ (fun k hk ↦ mem_sel.2 (h2 k k.2 fun h ↦ hk (Fin.ext h)))
      fun a ↦ h3 a a.2
    ext k
    rw [mem_sel, h1 k k.2, Finset.mem_singleton, Fin.ext_iff]
  | step p w h h' ih =>
    obtain ⟨⟨⟨m, n⟩, t⟩, ⟨z, s⟩, v, c⟩ := p
    obtain ⟨⟨h0, hw, hM, h⟩, hmin⟩ := h
    dsimp only at *
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hl : ∀ l : Fin (k + 1), (l : ℕ) < len t := fun l ↦ hk ▸ l.2
    rw [fn_succ hk]
    have key : ∀ l : Fin (k + 1), ∃ d : Fin m → Fin (n + 1) → ℚ,
        (∀ a, ∀ j ∈ (chartOf n (kid t l).1).faces (sel n s), (d a j : ℝ) +
          (chartOf n (kid t l).1).lam (cst (vecs m n v a j)) * (chartOf n (kid t l).1).b +
          (chartOf n (kid t l).1).τ * ‖(chartOf n (kid t l).1).P (cst (vecs m n v a j))‖ ≤
            csts m n c a j) ∧
        Cert (insert (chartOf n (kid t l).1).i (sel n z)) ((chartOf n (kid t l).1).faces (sel n s))
          (fun a j ↦ (chartOf n (kid t l).1).PQ (vecs m n v a j)) d (fn n (kid t l).2) := by
      intro l
      obtain ⟨-, hr⟩ := h l (hl l)
      have hC := ih _ (show cj w l ∈ w by
        rw [cj, List.getD_eq_getElem _ _ (hw ▸ hl l)]
        exact List.getElem_mem _)
      generalize cj w l = y at hr hC
      obtain ⟨⟨⟨m', n'⟩, t'⟩, ⟨z', s'⟩, v', c'⟩ := y
      obtain ⟨e1, e2, e3, a1, a2, a3, a4⟩ := hr
      dsimp only at e1 e2 e3 a1 a2 a3 a4 hC
      subst e1 e2 e3
      refine ⟨csts m' n' c', fun a j hj ↦ ?_, ?_⟩
      · rw [mem_faces] at hj
        have := a4 a a.2 j j.2 hj.1 hj.2
        rw [vecs, lam_pt, norm_P_pt]
        change (ent c' a j : ℝ) + _ * ((kid t l).1.2.2.1 : ℝ) + ((kid t l).1.2.2.2.2.1 : ℝ) * _ ≤
          (ent c a j : ℝ)
        exact_mod_cast this
      · convert hC using 1
        · ext k
          rw [mem_sel, a1 k k.2, Finset.mem_insert, mem_sel, Fin.ext_iff]
          rfl
        · ext k
          rw [mem_sel, a2 k k.2, mem_faces]
        · ext a j k
          rw [vecs, PQ_pt, ← a3 a a.2 j j.2 k k.2]
          rfl
    choose d hd hC using key
    refine .step (fun j hj ↦ ?_) k (fun l ↦ chartOf n (kid t l).1)
      (fun l ↦ fitQ_iff.1 (h l (hl l)).1) d hd _ hC fun x hx hx0 l ↦ ?_
    · obtain ⟨k, hk, h1, h2⟩ := hM j j.2 (mem_sel.1 hj)
      exact ⟨⟨k, hk⟩, fun h ↦ h1 (congrArg Fin.val h), fun h ↦ h2 (mem_sel.1 h)⟩
    · have := hmin.sound x hx hx0 l (hl l)
      simp only [add_zero] at this
      refine this.imp id ?_
      rintro ⟨l', hl', h⟩
      exact ⟨⟨l', by rwa [hk] at hl'⟩, h⟩

theorem Cert.exists_code {m n : ℕ} {Z M : Finset (Fin (n + 1))}
    {v : Fin m → Fin (n + 1) → Fin (n + 1) → ℚ} {c : Fin m → Fin (n + 1) → ℚ}
    {g : (Fin (n + 1) → ℝ) → ℝ} (h : Cert Z M v c g) :
    ∃ t, fn n t = g ∧ ∀ z s V C, sel n z = Z → sel n s = M → vecs m n V = v → csts m n C = c →
      CodeC (((m, n), t), (z, s), V, C) := by
  induction h with
  | @base Z M v c j hM hZ hc =>
    obtain ⟨t, ht⟩ := exists_kids []
    have h0 : len t = 0 := by rw [len, ht]; rfl
    refine ⟨t, fn_zero h0, ?_⟩
    rintro z s V C rfl rfl rfl rfl
    refine .base _ ⟨h0, j, j.2, fun k hk ↦ ?_, fun k hk hkj ↦ ?_, fun a ha ↦ hc ⟨a, ha⟩⟩
    · have : (⟨k, hk⟩ : Fin (n + 1)) ∈ sel n s ↔ (⟨k, hk⟩ : Fin (n + 1)) = j := by
        rw [hM, Finset.mem_singleton]
      rw [mem_sel, Fin.ext_iff] at this
      exact this
    · exact mem_sel.1 (hZ ⟨k, hk⟩ fun h ↦ hkj (congrArg Fin.val h))
  | @step Z M v c hM k χ hχ c' hc ψ h hmin ih =>
    choose u hu H using ih
    choose e he using fun l ↦ exists_chartOf (χ l)
    obtain ⟨t, ht⟩ := exists_kids (List.ofFn fun l ↦ (e l, u l))
    have hlen : len t = k + 1 := by rw [len, ht, List.length_ofFn]
    have hkid : ∀ l : Fin (k + 1), kid t l = (e l, u l) := fun l ↦ by
      rw [kid, ht, getD_ofFn]
    have hB : ∀ l : Fin (k + 1), fnB n t l = (χ l).B (ψ l) := fun l ↦ by
      rw [fnB, hkid, he, hu]
    refine ⟨t, by rw [fn_succ hlen]; simp only [hB], ?_⟩
    rintro z s V C rfl rfl rfl rfl
    choose z' hz' using fun l ↦ exists_sel (insert (χ l).i (sel n z))
    choose s' hs' using fun l ↦ exists_sel ((χ l).faces (sel n s))
    choose V' hV' using fun l ↦ exists_vecs fun a j ↦ (χ l).PQ (vecs m n V a j)
    choose C' hC' using fun l ↦ exists_csts (c' l)
    let w : List CJ := List.ofFn fun l ↦ (((m, n), u l), (z' l, s' l), V' l, C' l)
    have hw : ∀ l : Fin (k + 1), cj w l = (((m, n), u l), (z' l, s' l), V' l, C' l) := fun l ↦ by
      rw [cj, getD_ofFn]
    refine .step _ w ⟨⟨by dsimp only; lia, by dsimp only; rw [hlen]; exact List.length_ofFn, ?_,
      ?_⟩, ?_⟩ ?_
    · intro j hj hjs
      obtain ⟨i, h1, h2⟩ := hM ⟨j, hj⟩ (mem_sel.2 hjs)
      exact ⟨i, i.2, fun h ↦ h1 (Fin.ext h), fun h ↦ h2 (mem_sel.2 h)⟩
    · intro l hl
      dsimp only at hl ⊢
      obtain ⟨l, rfl⟩ : ∃ l' : Fin (k + 1), (l' : ℕ) = l := ⟨⟨l, hlen ▸ hl⟩, rfl⟩
      rw [hkid, hw]
      have hf := hχ l
      have hz := hz' l
      have hs := hs' l
      have hV := hV' l
      have hc1 := hc l
      rw [← he] at hf hz hs hV hc1
      refine ⟨fitQ_iff.2 hf, rfl, rfl, rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, fun a ha j hj i hi ↦ ?_,
        fun a ha j hj h1 h2 ↦ ?_⟩
      · have := Finset.ext_iff.1 hz ⟨i, hi⟩
        rw [mem_sel, Finset.mem_insert, mem_sel, Fin.ext_iff] at this
        exact this
      · have := Finset.ext_iff.1 hs ⟨i, hi⟩
        rw [mem_sel, mem_faces] at this
        exact this
      · have := congrFun (congrFun (congrFun hV ⟨a, ha⟩) ⟨j, hj⟩) ⟨i, hi⟩
        rw [vecs, vecs, PQ_pt] at this
        exact this
      · have := hc1 ⟨a, ha⟩ ⟨j, hj⟩ (mem_faces.2 ⟨h1, h2⟩)
        rw [vecs, lam_pt, norm_P_pt, ← hC' l] at this
        change (ent (C' l) a j : ℝ) + _ * ((e l).2.2.1 : ℝ) + ((e l).2.2.2.2.1 : ℝ) * _ ≤
          (ent C a j : ℝ) at this
        exact_mod_cast this
    · refine MinOK.complete fun x hx hx0 l hl ↦ ?_
      dsimp only at hl
      obtain ⟨l, rfl⟩ : ∃ l' : Fin (k + 1), (l' : ℕ) = l := ⟨⟨l, hlen ▸ hl⟩, rfl⟩
      simp only [add_zero, hkid, he]
      refine (hmin x hx hx0 l).imp id ?_
      rintro ⟨l', h⟩
      refine ⟨l', by rw [hlen]; exact l'.2, ?_⟩
      rw [hB, hB]
      exact h
    · intro y hy
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hy
      exact H l _ _ _ _ (hz' l) (hs' l) (hV' l) (hC' l)

end Steering
