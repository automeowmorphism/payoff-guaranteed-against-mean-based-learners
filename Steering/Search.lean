module

public import Steering.RatArith

/-!
# Properties that a search can confirm

A property is confirmed by a search if some computable test succeeds for some natural number exactly
when the property holds.
-/

@[expose] public section

namespace Steering

variable {α β J : Type*} [Primcodable α] [Primcodable β] [Primcodable J]

/-- A search confirms `p` whenever it holds. -/
def Search (p : α → Prop) : Prop :=
  ∃ T : α → ℕ → Bool, Computable₂ T ∧ ∀ a, p a ↔ ∃ n, T a n = true

/-! ## Computable functions in applied form -/

namespace Cp

variable {γ : Type*} [Primcodable γ]

theorem id' : Computable fun a : α ↦ a := .id

theorem pair {f : α → β} {g : α → γ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ (f a, g a) := hf.pair hg

theorem fst {f : α → β × γ} (hf : Computable f) : Computable fun a ↦ (f a).1 :=
  Computable.fst.comp hf

theorem snd {f : α → β × γ} (hf : Computable f) : Computable fun a ↦ (f a).2 :=
  Computable.snd.comp hf

theorem nadd {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a + g a := Primrec.nat_add.to_comp.comp hf hg

theorem nmul {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a * g a := Primrec.nat_mul.to_comp.comp hf hg

theorem ndiv {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a / g a := Primrec.nat_div.to_comp.comp hf hg

theorem nmod {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a % g a := Primrec.nat_mod.to_comp.comp hf hg

theorem natRec {f : α → ℕ} {g : α → β} {h : α → ℕ → β → β} (hf : Computable f)
    (hg : Computable g) (hh : Computable fun p : α × ℕ × β ↦ h p.1 p.2.1 p.2.2) :
    Computable fun a ↦ (Nat.rec (g a) (fun i b ↦ h a i b) (f a) : β) :=
  Computable.nat_rec (h := fun a p ↦ h a p.1 p.2) hf hg hh

theorem npow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a ^ g a :=
  (natRec hg (.const 1) (h := fun a _ b ↦ b * f a)
    (nmul (snd (snd id')) (hf.comp (fst id')))).of_eq fun a ↦ by
      induction g a with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem natCast {f : α → ℕ} (hf : Computable f) : Computable fun a ↦ (f a : ℚ) :=
  RatEncoding.computable_natCast.comp hf

theorem add {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a + g a := RatEncoding.computable_add.comp hf hg

theorem mul {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a * g a := RatEncoding.computable_mul.comp hf hg

theorem neg {f : α → ℚ} (hf : Computable f) : Computable fun a ↦ -f a :=
  RatEncoding.computable_neg.comp hf

theorem sub {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ f a - g a := (add hf (neg hg)).of_eq fun a ↦ by rw [sub_eq_add_neg]

theorem max {f g : α → ℚ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ Max.max (f a) (g a) :=
  (Computable.cond (RatEncoding.computable_le.comp hf hg) hg hf).of_eq fun a ↦ by
    by_cases h : f a ≤ g a
    · simp [h]
    · simp [h, le_of_not_ge h]

theorem abs {f : α → ℚ} (hf : Computable f) : Computable fun a ↦ |f a| := max hf (neg hf)

theorem getElem? {f : α → List β} {g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ (f a)[g a]? := Computable.list_getElem?.comp hf hg

theorem getD {f : α → List β} {g : α → ℕ} {d : β} (hf : Computable f) (hg : Computable g) :
    Computable fun a ↦ (f a).getD (g a) d :=
  (Computable.option_getD (getElem? hf hg) (.const d)).of_eq fun a ↦ by
    simp [List.getD_eq_getElem?_getD]

theorem length {f : α → List β} (hf : Computable f) : Computable fun a ↦ (f a).length :=
  Computable.list_length.comp hf

theorem sum {f : α → ℕ} {g : α → ℕ → ℚ} (hf : Computable f)
    (hg : Computable fun p : α × ℕ ↦ g p.1 p.2) :
    Computable fun a ↦ ∑ i ∈ Finset.range (f a), g a i := by
  have h0 : Computable fun p : α × ℕ × ℚ ↦ g p.1 p.2.1 :=
    hg.comp (f := fun p : α × ℕ ↦ g p.1 p.2) (g := fun p : α × ℕ × ℚ ↦ (p.1, p.2.1))
      (pair (fst id') (fst (snd id')))
  have h1 : Computable fun p : α × ℕ × ℚ ↦ p.2.2 + g p.1 p.2.1 :=
    add (f := fun p : α × ℕ × ℚ ↦ p.2.2) (Computable.snd.comp .snd) h0
  have h2 : Computable fun a ↦ (Nat.rec 0 (fun i b ↦ b + g a i) (f a) : ℚ) :=
    natRec (h := fun a i b ↦ b + g a i) hf (.const 0) h1
  refine h2.of_eq fun a ↦ ?_
  generalize f a = n
  induction n with
  | zero => exact Finset.sum_range_zero _ |>.symm
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem all {f : α → ℕ} {g : α → ℕ → Bool} (hf : Computable f)
    (hg : Computable fun p : α × ℕ ↦ g p.1 p.2) :
    Computable fun a ↦ decide (∀ i < f a, g a i = true) :=
  (natRec hf (.const true) (h := fun a i b ↦ b && g a i)
    (Primrec.and.to_comp.comp (snd (snd id')) (hg.comp (pair (fst id') (fst (snd id')))))).of_eq
      fun a ↦ by
        induction f a with
        | zero => simp
        | succ n ih =>
          dsimp only at ih ⊢
          rw [ih, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
            Nat.forall_lt_succ_right]

theorem any {f : α → ℕ} {g : α → ℕ → Bool} (hf : Computable f)
    (hg : Computable fun p : α × ℕ ↦ g p.1 p.2) :
    Computable fun a ↦ decide (∃ i < f a, g a i = true) :=
  (Primrec.not.to_comp.comp (all (g := fun a i ↦ !g a i) hf (Primrec.not.to_comp.comp hg))).of_eq
    fun a ↦ by
    rw [Bool.eq_iff_iff]
    simp

end Cp

/-! ## Closure properties -/

namespace Search

theorem of_eq {p q : α → Prop} (h : Search p) (e : ∀ a, p a ↔ q a) : Search q :=
  let ⟨T, hT, H⟩ := h
  ⟨T, hT, fun a ↦ (e a).symm.trans (H a)⟩

theorem dec {p : α → Prop} [DecidablePred p] (h : Computable fun a ↦ decide (p a)) : Search p :=
  ⟨fun a _ ↦ decide (p a), h.comp .fst, fun a ↦ by simp⟩

theorem comp {p : β → Prop} (h : Search p) {f : α → β} (hf : Computable f) :
    Search fun a ↦ p (f a) :=
  let ⟨T, hT, H⟩ := h
  ⟨fun a n ↦ T (f a) n, hT.comp (hf.comp .fst) .snd, fun a ↦ H (f a)⟩

theorem eq [DecidableEq β] {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Search fun a ↦ f a = g a := dec (Primrec.eq.decide.to_comp.comp hf hg)

theorem and {p q : α → Prop} (hp : Search p) (hq : Search q) : Search fun a ↦ p a ∧ q a := by
  obtain ⟨T, hT, H⟩ := hp
  obtain ⟨T', hT', H'⟩ := hq
  refine ⟨fun a n ↦ T a n.unpair.1 && T' a n.unpair.2, Primrec.and.to_comp.comp
    (hT.comp .fst (Computable.fst.comp (Computable.unpair.comp .snd)))
    (hT'.comp .fst (Computable.snd.comp (Computable.unpair.comp .snd))), fun a ↦ ?_⟩
  simp only [H, H', Bool.and_eq_true]
  constructor
  · rintro ⟨⟨n, h⟩, ⟨n', h'⟩⟩
    exact ⟨Nat.pair n n', by simpa using ⟨h, h'⟩⟩
  · rintro ⟨n, h, h'⟩
    exact ⟨⟨_, h⟩, ⟨_, h'⟩⟩

theorem or {p q : α → Prop} (hp : Search p) (hq : Search q) : Search fun a ↦ p a ∨ q a := by
  obtain ⟨T, hT, H⟩ := hp
  obtain ⟨T', hT', H'⟩ := hq
  refine ⟨fun a n ↦ T a n || T' a n, Primrec.or.to_comp.comp hT hT', fun a ↦ ?_⟩
  simp only [H, H', Bool.or_eq_true, exists_or]

theorem ex {p : α → β → Prop} (h : Search fun q : α × β ↦ p q.1 q.2) :
    Search fun a ↦ ∃ b, p a b := by
  obtain ⟨T, hT, H⟩ := h
  refine ⟨fun a n ↦ ((Encodable.decode (α := β) n.unpair.1).map fun b ↦
    T (a, b) n.unpair.2).getD false, ?_, fun a ↦ ?_⟩
  · refine Computable.option_getD (Computable.option_map (Computable.decode.comp
      (Computable.fst.comp (Computable.unpair.comp .snd))) ?_) (.const false)
    exact hT.comp ((Computable.fst.comp .fst).pair .snd)
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp .fst)))
  · constructor
    · rintro ⟨b, hb⟩
      obtain ⟨n, hn⟩ := (H (a, b)).1 hb
      exact ⟨Nat.pair (Encodable.encode b) n, by simpa using hn⟩
    · rintro ⟨n, hn⟩
      cases hd : (Encodable.decode n.unpair.1 : Option β) with
      | none => simp [hd] at hn
      | some b =>
        simp only [hd, Option.map_some, Option.getD_some] at hn
        exact ⟨b, (H (a, b)).2 ⟨_, hn⟩⟩

theorem all {n : α → ℕ} {p : α → ℕ → Prop} (hn : Computable n)
    (h : Search fun q : α × ℕ ↦ p q.1 q.2) : Search fun a ↦ ∀ i < n a, p a i := by
  obtain ⟨T, hT, H⟩ := h
  refine ⟨fun a k ↦ decide (∀ i < n a, decide (∃ l < k, T (a, i) l = true) = true), ?_, fun a ↦ ?_⟩
  · refine Cp.all (f := fun q : α × ℕ ↦ n q.1)
      (g := fun q i ↦ decide (∃ l < q.2, T (q.1, i) l = true)) (hn.comp .fst) ?_
    exact Cp.any (f := fun q : (α × ℕ) × ℕ ↦ q.1.2) (g := fun q l ↦ T (q.1.1, q.2) l)
      (Cp.snd (Cp.fst Cp.id')) (hT.comp (Cp.pair (Cp.fst (Cp.fst (Cp.fst Cp.id')))
        (Cp.snd (Cp.fst Cp.id'))) (Cp.snd Cp.id'))
  · simp only [decide_eq_true_eq]
    have h1 : ∀ i, p a i ↔ ∃ l, T (a, i) l = true := fun i ↦ H (a, i)
    simp only [h1]
    generalize n a = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.forall_lt_succ_right]
      refine (and_congr_left' ih).trans ?_
      constructor
      · rintro ⟨⟨k, hk⟩, l, hl⟩
        refine ⟨Max.max k (l + 1), (Nat.forall_lt_succ_right).2 ⟨fun i hi ↦ ?_, l, by lia, hl⟩⟩
        obtain ⟨l', h, h'⟩ := hk i hi
        exact ⟨l', by lia, h'⟩
      · rintro ⟨k, hk⟩
        obtain ⟨hk, l, -, hl⟩ := (Nat.forall_lt_succ_right).1 hk
        exact ⟨⟨k, hk⟩, l, hl⟩

theorem mem [DecidableEq β] {f : α → β} {l : α → List β} (hf : Computable f) (hl : Computable l) :
    Search fun a ↦ f a ∈ l a := by
  refine of_eq (ex (β := ℕ) (p := fun a i ↦ (l a)[i]? = some (f a)) ?_) fun a ↦
    List.mem_iff_getElem?.symm
  exact eq (Cp.getElem? (hl.comp .fst) .snd) (Computable.option_some.comp (hf.comp .fst))

theorem allMem [DecidableEq β] {l : α → List β} {p : α → β → Prop} (hl : Computable l)
    (h : Search fun q : α × β ↦ p q.1 q.2) : Search fun a ↦ ∀ b ∈ l a, p a b := by
  refine of_eq (all (n := fun a ↦ (l a).length) (p := fun a i ↦ ∃ b, (l a)[i]? = some b ∧ p a b)
    (Cp.length hl) (ex (p := fun (q : α × ℕ) b ↦ (l q.1)[q.2]? = some b ∧ p q.1 b) (and ?_ ?_)))
    fun a ↦ ?_
  · exact eq (Cp.getElem? (hl.comp (Cp.fst (Cp.fst Cp.id'))) (Cp.snd (Cp.fst Cp.id')))
      (Computable.option_some.comp .snd)
  · exact h.comp (Cp.pair (Cp.fst (Cp.fst Cp.id')) (Cp.snd Cp.id'))
  · constructor
    · intro H b hb
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      obtain ⟨b, h1, h2⟩ := H i hi
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h1
      rwa [h1]
    · intro H i hi
      exact ⟨_, List.getElem?_eq_getElem hi, H _ (List.getElem_mem hi)⟩

/-- A property that is defined by a well-founded recursion with finitely many recursive calls. -/
theorem rec [DecidableEq J] {P base : J → Prop} {step : J → List J → Prop} (μ : J → ℕ)
    (hb : Search base) (hs : Search fun q : J × List J ↦ step q.1 q.2)
    (hμ : ∀ x w, step x w → ∀ y ∈ w, μ y < μ x)
    (H : ∀ x, P x ↔ base x ∨ ∃ w, step x w ∧ ∀ y ∈ w, P y) : Search P := by
  have key : Search fun x ↦ ∃ L : List J, x ∈ L ∧
      ∀ y ∈ L, base y ∨ ∃ w : List J, step y w ∧ ∀ z ∈ w, z ∈ L := by
    refine ex (p := fun x (L : List J) ↦ x ∈ L ∧
      ∀ y ∈ L, base y ∨ ∃ w : List J, step y w ∧ ∀ z ∈ w, z ∈ L) (and (mem .fst .snd) ?_)
    refine allMem (l := fun q : J × List J ↦ q.2)
      (p := fun q y ↦ base y ∨ ∃ w : List J, step y w ∧ ∀ z ∈ w, z ∈ q.2) .snd
      (or (hb.comp .snd) ?_)
    refine ex (p := fun (q : (J × List J) × J) (w : List J) ↦ step q.2 w ∧ ∀ z ∈ w, z ∈ q.1.2)
      (and (hs.comp (Cp.pair (Cp.snd (Cp.fst Cp.id')) (Cp.snd Cp.id'))) ?_)
    exact allMem (l := fun q : ((J × List J) × J) × List J ↦ q.2) (p := fun q z ↦ z ∈ q.1.1.2) .snd
      (mem .snd (Cp.snd (Cp.fst (Cp.fst (Cp.fst Cp.id')))))
  refine key.of_eq fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨L, hx, hL⟩
    have : ∀ n, ∀ y ∈ L, μ y < n → P y := by
      intro n
      induction n with
      | zero => exact fun _ _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro y hy hn
        rw [H]
        rcases hL y hy with h | ⟨w, h, hw⟩
        · exact .inl h
        · exact .inr ⟨w, h, fun z hz ↦ ih z (hw z hz) (by have := hμ y w h z hz; lia)⟩
    exact this _ x hx (Nat.lt_succ_self _)
  · have : ∀ n, ∀ x, μ x < n → P x → ∃ L : List J, x ∈ L ∧
        ∀ y ∈ L, base y ∨ ∃ w : List J, step y w ∧ ∀ z ∈ w, z ∈ L := by
      intro n
      induction n with
      | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
      | succ n ih =>
        intro x hn hx
        rcases (H x).1 hx with h | ⟨w, h, hw⟩
        · exact ⟨[x], by simp, by simpa using .inl h⟩
        · choose! L hL using fun z hz ↦ ih z (by have := hμ x w h z hz; lia) (hw z hz)
          refine ⟨x :: w.flatMap L, by simp, ?_⟩
          have hsub : ∀ z ∈ w, z ∈ x :: w.flatMap L := fun z hz ↦
            List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨z, hz, (hL z hz).1⟩)
          intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact .inr ⟨w, h, hsub⟩
          · obtain ⟨z, hz, hy⟩ := List.mem_flatMap.1 hy
            rcases (hL z hz).2 y hy with h' | ⟨w', h', hw'⟩
            · exact .inl h'
            · exact .inr ⟨w', h', fun u hu ↦
                List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨z, hz, hw' u hu⟩)⟩
    exact this _ x (Nat.lt_succ_self _)

/-- A computable partial function that finds a witness if there is one. -/
theorem exists_partrec {p : α → β → Prop} (h : Search fun q : α × β ↦ p q.1 q.2) :
    ∃ f : α → Part β, Partrec f ∧ ∀ a, (∃ b, p a b) → ∃ b ∈ f a, p a b := by
  obtain ⟨T, hT, H⟩ := h
  let g : α → ℕ → Option β := fun a n ↦ (Encodable.decode (α := β) n.unpair.1).bind fun b ↦
    bif T (a, b) n.unpair.2 then some b else none
  have hg : Computable₂ g := by
    refine Computable.option_bind (Computable.decode.comp
      (Computable.fst.comp (Computable.unpair.comp .snd))) ?_
    exact Computable.cond (hT.comp ((Computable.fst.comp .fst).pair .snd)
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp .fst))))
      (Computable.option_some.comp .snd) (.const none)
  refine ⟨fun a ↦ Nat.rfindOpt (g a), Partrec.rfindOpt hg, ?_⟩
  rintro a ⟨b, hb⟩
  obtain ⟨n, hn⟩ := (H (a, b)).1 hb
  have hd : (Nat.rfindOpt (g a)).Dom := by
    rw [Nat.rfindOpt_dom]
    exact ⟨Nat.pair (Encodable.encode b) n, b, by simpa [g] using hn⟩
  refine ⟨_, Part.get_mem hd, ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
  simp only [g, Option.mem_def, Option.bind_eq_some_iff] at hn
  obtain ⟨b', -, hb'⟩ := hn
  cases hT' : T (a, b') n.unpair.2 with
  | false => simp [hT'] at hb'
  | true =>
    simp only [hT', Bool.cond_true, Option.some.injEq] at hb'
    rw [← hb']
    exact (H (a, b')).2 ⟨_, hT'⟩

end Search

end Steering
