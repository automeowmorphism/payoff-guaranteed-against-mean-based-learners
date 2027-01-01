module

public import Steering.Decide
public import Steering.Cert

/-!
# Codes of certificates

A certificate function is described by a list of charts, each with the code of a function of the
same kind. The values at rational points are rational, and a search finds them.
-/

@[expose] public section

noncomputable section

namespace Steering

/-- The numbers of a chart: `((i, σ), r, b, R, τ, A)`. -/
abbrev ChartCode := (ℕ × ℚ) × List ℚ × ℚ × ℚ × ℚ × ℚ

/-- A point with rational coordinates. -/
def pt (n : ℕ) (x : List ℚ) : Fin (n + 1) → ℚ := fun k ↦ x.getD k 0

theorem exists_pt {n : ℕ} (x : Fin (n + 1) → ℚ) : ∃ l, pt n l = x :=
  ⟨List.ofFn x, by ext k; simp [pt, -List.ofFn_succ, Nat.lt_succ_iff.1 k.2]⟩

/-- The chart with the given numbers. -/
def chartOf (n : ℕ) (e : ChartCode) : Chart (n + 1) :=
  ⟨Fin.ofNat (n + 1) e.1.1, e.1.2, pt n e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2⟩

theorem exists_chartOf {n : ℕ} (χ : Chart (n + 1)) : ∃ e, chartOf n e = χ := by
  obtain ⟨r, hr⟩ := exists_pt χ.r
  exact ⟨((χ.i, χ.σ), r, χ.b, χ.R, χ.τ, χ.A), by simp [chartOf, hr]⟩

/-- The entry that is used when there is none. -/
def kid0 : ChartCode × ℕ := (((0, 0), [], 0, 0, 0, 0), 0)

/-- The list with code `t`. -/
def raw (t : ℕ) : List (ChartCode × ℕ) :=
  (Primcodable.toEncodable.decode t).getD []

/-- The charts of a code, with the codes of the functions in the other directions. -/
def kids (t : ℕ) : List (ChartCode × ℕ) :=
  bif decide (∀ l < (raw t).length, decide (((raw t).getD l kid0).2 < t) = true) then raw t else []

/-- The entry `l` of the list of charts. -/
def kid (t l : ℕ) : ChartCode × ℕ := (kids t).getD l kid0

/-- The number of charts. -/
def len (t : ℕ) : ℕ := (kids t).length

theorem computable_raw : Computable raw :=
  Computable.option_getD Computable.decode (.const [])

@[fun_prop]
theorem computable_kids {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun a ↦ kids (f a) := by
  have h2 : Computable fun p : ℕ × ℕ ↦ raw p.1 := computable_raw.comp .fst
  refine Computable.comp (f := kids) (Computable.cond (Cp.all (Cp.length computable_raw) ?_)
    computable_raw (.const [])) hf
  have h3 : Computable fun p : ℕ × ℕ ↦ (raw p.1).getD p.2 kid0 := Cp.getD h2 .snd
  exact Primrec.nat_lt.decide.to_comp.comp (Computable.snd.comp h3) .fst

@[fun_prop]
theorem computable_kid {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ kid (f a) (g a) :=
  Cp.getD (computable_kids hf) hg

@[fun_prop]
theorem computable_len {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Computable f) :
    Computable fun a ↦ len (f a) :=
  Cp.length (computable_kids hf)

theorem kid_lt {t l : ℕ} (h : l < len t) : (kid t l).2 < t := by
  have key : kids t = [] ∨ kids t = raw t ∧ ∀ l < (raw t).length, ((raw t).getD l kid0).2 < t := by
    by_cases hb : ∀ l < (raw t).length, ((raw t).getD l kid0).2 < t
    · exact .inr ⟨by simp only [kids, decide_eq_true_eq, decide_eq_true hb, Bool.cond_true], hb⟩
    · exact .inl (by simp only [kids, decide_eq_true_eq, decide_eq_false hb, Bool.cond_false])
  unfold len kid at *
  rcases key with e | ⟨e, H⟩
  · simp [e] at h
  · rw [e] at h ⊢
    exact H l h

theorem lt_encode {α : Type*} [Primcodable α] (L : List (α × ℕ)) :
    ∀ e ∈ L, e.2 < Encodable.encode L := by
  induction L with
  | nil => simp
  | cons a L ih =>
    intro e he
    rw [Encodable.encode_list_cons]
    rcases List.mem_cons.1 he with rfl | he
    · refine Nat.lt_succ_of_le (le_trans ?_ (Nat.left_le_pair _ _))
      rw [Encodable.encode_prod_val]
      exact Nat.right_le_pair _ _
    · exact (ih e he).trans (Nat.lt_succ_of_le (Nat.right_le_pair _ _))

theorem exists_kids (L : List (ChartCode × ℕ)) : ∃ t, kids t = L := by
  refine ⟨Primcodable.toEncodable.encode L, ?_⟩
  have e : raw (Primcodable.toEncodable.encode L) = L := by
    rw [raw, @Encodable.encodek _ Primcodable.toEncodable L, Option.getD_some]
  rw [kids, e, decide_eq_true, Bool.cond_true]
  intro l hl
  rw [List.getD_eq_getElem _ _ hl]
  exact decide_eq_true (lt_encode L _ (List.getElem_mem hl))

/-- The function with code `t`. -/
def fn (n t : ℕ) : (Fin (n + 1) → ℝ) → ℝ :=
  if h : 0 < len t then fun x ↦ Finset.univ.inf' Finset.univ_nonempty
    fun l : Fin (len t - 1 + 1) ↦ (chartOf n (kid t l).1).B (fn n (kid t l).2) x
  else 0
termination_by t
decreasing_by exact kid_lt (by have := l.2; lia)

/-- The function of chart `l`. -/
def fnB (n t l : ℕ) : (Fin (n + 1) → ℝ) → ℝ := (chartOf n (kid t l).1).B (fn n (kid t l).2)

theorem fn_zero {n t : ℕ} (h : len t = 0) : fn n t = 0 := by
  rw [fn, dite_eq_right (by lia)]

theorem fn_succ {n t k : ℕ} (h : len t = k + 1) :
    fn n t = fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun l : Fin (k + 1) ↦ fnB n t l x := by
  obtain rfl : k = len t - 1 := by lia
  rw [fn, dite_eq_left (by lia)]
  rfl

theorem inf'_eq_iff {k : ℕ} (F : ℕ → ℝ) (q : ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun l : Fin (k + 1) ↦ F l) = q ↔
      (∀ l < k + 1, q ≤ F l) ∧ ∃ l < k + 1, q = F l := by
  constructor
  · rintro rfl
    refine ⟨fun l hl ↦ Finset.inf'_le (fun l : Fin (k + 1) ↦ F l) (Finset.mem_univ ⟨l, hl⟩), ?_⟩
    obtain ⟨l, -, e⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (k + 1)))
      fun l ↦ F l
    exact ⟨l, l.2, e⟩
  · rintro ⟨h1, l, hl, e⟩
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun l _ ↦ h1 l l.2)
    rw [e]
    exact Finset.inf'_le (fun l : Fin (k + 1) ↦ F l) (Finset.mem_univ ⟨l, hl⟩)

theorem fn_eq_iff {n t : ℕ} (h : 0 < len t) {x : Fin (n + 1) → ℝ} {q : ℝ} :
    fn n t x = q ↔ (∀ l < len t, q ≤ fnB n t l x) ∧ ∃ l < len t, q = fnB n t l x := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [fn_succ hk, hk]
  exact inf'_eq_iff (fun l ↦ fnB n t l x) q

/-! ## Values at rational points -/

/-- The coordinate along the ray, computed. -/
def lamQ (n : ℕ) (e : ChartCode) (x : List ℚ) : ℚ := e.1.2 * x.getD (e.1.1 % (n + 1)) 0

/-- The projection along the ray, computed. -/
def projQ (n : ℕ) (e : ChartCode) (x : List ℚ) (k : ℕ) : ℚ :=
  x.getD k 0 - lamQ n e x * e.2.1.getD k 0

/-- The value of a chart, computed from the value `q` in the other directions. -/
def valQ (n : ℕ) (e : ChartCode) (x : List ℚ) (q : ℚ) : ℚ :=
  lamQ n e x * e.2.2.1 + q + e.2.2.2.2.1 * maxAbs (n + 1) (projQ n e x) +
    e.2.2.2.2.2 * max 0 (maxAbs (n + 1) (projQ n e x) - e.2.2.2.1 * lamQ n e x)

section

variable {α : Type*} [Primcodable α]

@[fun_prop]
theorem computable_lamQ {n : α → ℕ} {e : α → ChartCode} {x : α → List ℚ} (hn : Computable n)
    (he : Computable e) (hx : Computable x) : Computable fun a ↦ lamQ (n a) (e a) (x a) := by
  unfold lamQ
  fun_prop

@[fun_prop]
theorem computable_projQ {n k : α → ℕ} {e : α → ChartCode} {x : α → List ℚ} (hn : Computable n)
    (he : Computable e) (hx : Computable x) (hk : Computable k) :
    Computable fun a ↦ projQ (n a) (e a) (x a) (k a) := by
  unfold projQ
  fun_prop

@[fun_prop]
theorem computable_valQ {n : α → ℕ} {e : α → ChartCode} {x : α → List ℚ} {q : α → ℚ}
    (hn : Computable n) (he : Computable e) (hx : Computable x) (hq : Computable q) :
    Computable fun a ↦ valQ (n a) (e a) (x a) (q a) := by
  unfold valQ
  fun_prop

end

variable {n : ℕ}

theorem lam_pt (e : ChartCode) (x : List ℚ) :
    (chartOf n e).lam (cst (pt n x)) = lamQ n e x := by
  simp [chartOf, Chart.lam, cst, pt, lamQ]

theorem P_pt (e : ChartCode) (x : List ℚ) (k : Fin (n + 1)) :
    (chartOf n e).P (cst (pt n x)) k = projQ n e x k := by
  rw [Chart.P_apply, lam_pt]
  simp [chartOf, cst, pt, projQ]

theorem norm_P_pt (e : ChartCode) (x : List ℚ) :
    ‖(chartOf n e).P (cst (pt n x))‖ = maxAbs (n + 1) (projQ n e x) := by
  rw [← norm_eq_nrm]
  exact congrArg _ (funext fun k ↦ P_pt e x k)

theorem norm_pt (x : List ℚ) : ‖cst (pt n x)‖ = maxAbs (n + 1) fun k ↦ x.getD k 0 := by
  rw [← norm_eq_nrm]
  rfl

theorem B_pt (e : ChartCode) (x : List ℚ) {ψ : (Fin (n + 1) → ℝ) → ℝ} {q : ℚ}
    (h : ψ ((chartOf n e).P (cst (pt n x))) = q) :
    (chartOf n e).B ψ (cst (pt n x)) = valQ n e x q := by
  rw [Chart.B, h, lam_pt, norm_P_pt, valQ]
  push_cast
  rfl

theorem exists_proj (e : ChartCode) (x : List ℚ) :
    ∃ y : List ℚ, ∀ k < n + 1, y.getD k 0 = projQ n e x k := by
  obtain ⟨y, hy⟩ := exists_pt (n := n) fun k ↦ projQ n e x k
  exact ⟨y, fun k hk ↦ congrFun hy ⟨k, hk⟩⟩

theorem cst_pt_eq {e : ChartCode} {x y : List ℚ} (h : ∀ k < n + 1, y.getD k 0 = projQ n e x k) :
    cst (pt n y) = (chartOf n e).P (cst (pt n x)) := by
  ext k
  rw [P_pt, ← h k k.2]
  rfl

theorem exists_value (n t : ℕ) : ∀ x : List ℚ, ∃ q : ℚ, fn n t (cst (pt n x)) = q := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x
    rcases Nat.eq_zero_or_pos (len t) with h | h
    · exact ⟨0, by simp [fn_zero h]⟩
    · obtain ⟨-, l, hl, e⟩ := (fn_eq_iff h).1 (rfl : fn n t (cst (pt n x)) = _)
      obtain ⟨y, hy⟩ := exists_proj (n := n) (kid t l).1 x
      obtain ⟨q, hq⟩ := ih _ (kid_lt hl) y
      rw [cst_pt_eq hy] at hq
      exact ⟨_, e.trans (B_pt _ _ hq)⟩

/-- A code of a function, a point and a value. -/
abbrev VJ := ((ℕ × ℕ) × List ℚ) × ℚ

/-- The entry `l` of a list. -/
def vj (w : List VJ) (l : ℕ) : VJ := w.getD l (((0, 0), []), 0)

attribute [local irreducible] Computable

@[fun_prop]
theorem computable_vj {α : Type*} [Primcodable α] {w : α → List VJ} {l : α → ℕ}
    (hw : Computable w) (hl : Computable l) : Computable fun a ↦ vj (w a) (l a) := Cp.getD hw hl

theorem vj_mem {w : List VJ} {l : ℕ} (h : l < w.length) : vj w l ∈ w := by
  rw [vj, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _

theorem exists_vj {w : List VJ} {y : VJ} (h : y ∈ w) : ∃ l < w.length, vj w l = y := by
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨l, hl, List.getD_eq_getElem _ _ hl⟩

/-- The values `w` of the charts give the value of the function. -/
def VStep (p : VJ) (w : List VJ) : Prop :=
  0 < len p.1.1.2 ∧ w.length = len p.1.1.2 ∧
    (∀ l < len p.1.1.2, (vj w l).1.1.1 = p.1.1.1 ∧ (vj w l).1.1.2 = (kid p.1.1.2 l).2 ∧
      (∀ k < p.1.1.1 + 1, (vj w l).1.2.getD k 0 = projQ p.1.1.1 (kid p.1.1.2 l).1 p.1.2 k) ∧
      p.2 ≤ valQ p.1.1.1 (kid p.1.1.2 l).1 p.1.2 (vj w l).2) ∧
    ∃ l < len p.1.1.2, p.2 = valQ p.1.1.1 (kid p.1.1.2 l).1 p.1.2 (vj w l).2

theorem search_vStep : Search fun q : VJ × List VJ ↦ VStep q.1 q.2 := by
  unfold VStep
  srch

/-- The value at the point is the given number. -/
def Val (p : VJ) : Prop := fn p.1.1.1 p.1.1.2 (cst (pt p.1.1.1 p.1.2)) = p.2

/-- A search finds the values at rational points. -/
theorem search_val : Search Val := by
  refine Search.rec (J := VJ) (P := Val) (fun p ↦ p.1.1.2)
    (base := fun p ↦ len p.1.1.2 = 0 ∧ p.2 = 0) (step := VStep) (by srch) search_vStep ?_ ?_
  · rintro p w ⟨-, hw, h, -⟩ y hy
    obtain ⟨l, hl, rfl⟩ := exists_vj hy
    rw [(h l (hw ▸ hl)).2.1]
    exact kid_lt (hw ▸ hl)
  · rintro ⟨⟨⟨n, t⟩, x⟩, q⟩
    dsimp only [VStep, Val]
    rcases Nat.eq_zero_or_pos (len t) with h | h
    · simp only [h, lt_irrefl, false_and, exists_false, or_false, true_and, fn_zero h,
        Pi.zero_apply]
      exact ⟨fun h ↦ by exact_mod_cast h.symm, fun h ↦ by rw [h]; simp⟩
    · simp only [h.ne', false_and, false_or]
      rw [fn_eq_iff h]
      constructor
      · rintro ⟨h1, l₀, hl₀, h2⟩
        choose y hy using fun l ↦ exists_proj (n := n) (kid t l).1 x
        choose v hv using fun l ↦ exists_value n (kid t l).2 (y l)
        have hB : ∀ l, fnB n t l (cst (pt n x)) = valQ n (kid t l).1 x (v l) := fun l ↦
          B_pt _ _ (by rw [← cst_pt_eq (hy l), hv])
        have hg : ∀ l < len t, vj ((List.range (len t)).map fun l ↦
            (((n, (kid t l).2), y l), v l)) l = (((n, (kid t l).2), y l), v l) := fun l hl ↦ by
          rw [vj, List.getD_eq_getElem _ _ (by simpa using hl)]
          simp
        refine ⟨(List.range (len t)).map fun l ↦ (((n, (kid t l).2), y l), v l),
          ⟨h, by simp, fun l hl ↦ ?_, l₀, hl₀, ?_⟩, ?_⟩
        · rw [hg l hl]
          refine ⟨rfl, rfl, hy l, ?_⟩
          have := h1 l hl
          rw [hB] at this
          exact_mod_cast this
        · rw [hg l₀ hl₀]
          rw [hB] at h2
          exact_mod_cast h2
        · intro z hz
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
          exact hv l
      · rintro ⟨w, ⟨-, hw, h1, l₀, hl₀, h2⟩, h3⟩
        have hB : ∀ l < len t, fnB n t l (cst (pt n x)) =
            valQ n (kid t l).1 x (vj w l).2 := by
          intro l hl
          obtain ⟨e1, e2, e3, -⟩ := h1 l hl
          have := h3 (vj w l) (vj_mem (hw ▸ hl))
          rw [e1, e2] at this
          exact B_pt _ _ (by rw [← cst_pt_eq e3, this])
        refine ⟨fun l hl ↦ ?_, l₀, hl₀, ?_⟩
        · rw [hB l hl]
          exact_mod_cast (h1 l hl).2.2.2
        · rw [hB l₀ hl₀]
          exact_mod_cast h2

/-- The value of chart `l` at the point is the given number. -/
def ValB (p : VJ × ℕ) : Prop :=
  fnB p.1.1.1.1 p.1.1.1.2 p.2 (cst (pt p.1.1.1.1 p.1.1.2)) = p.1.2

/-- A search finds the values of the charts at rational points. -/
theorem search_valB : Search ValB := by
  have h : Search fun p : VJ × ℕ ↦ ∃ (y : List ℚ) (q : ℚ),
      (∀ k < p.1.1.1.1 + 1, y.getD k 0 = projQ p.1.1.1.1 (kid p.1.1.1.2 p.2).1 p.1.1.2 k) ∧
      Val (((p.1.1.1.1, (kid p.1.1.1.2 p.2).2), y), q) ∧
      valQ p.1.1.1.1 (kid p.1.1.1.2 p.2).1 p.1.1.2 q = p.1.2 := by
    srch using search_val
  refine h.of_eq ?_
  rintro ⟨⟨⟨⟨n, t⟩, x⟩, q⟩, l⟩
  dsimp only [Val, ValB]
  obtain ⟨y, hy⟩ := exists_proj (n := n) (kid t l).1 x
  constructor
  · rintro ⟨y, q', hy, h1, h2⟩
    rw [cst_pt_eq hy] at h1
    rw [← h2]
    exact B_pt _ _ h1
  · intro h
    obtain ⟨q', hq'⟩ := exists_value n (kid t l).2 y
    refine ⟨y, q', hy, hq', ?_⟩
    rw [cst_pt_eq hy] at hq'
    have := (B_pt _ _ hq').symm.trans h
    exact_mod_cast this

end Steering
