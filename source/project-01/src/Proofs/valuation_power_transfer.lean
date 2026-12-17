import Mathlib
import Proofs.valuation_homogeneous
import Proofs.valuation_subring_integrality

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425
noncomputable section

section nilpotent_ideal_membership
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem existence_nonsingular_system [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (a : ι → Ω) (ha : a ≠ 0)
    [FiniteDimensional (adjoin k (ratio_in_field a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ bounded_set_by_valuation k a r) ∧ adjoin k (ratio_in_field q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (q ∘ Sum.inl) = value_group_of_family O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ bounded_set_by_valuation k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s :=
  reduction_valuation_roth.compatible_tau_lie.nilpotent_ideal_membership a ha

theorem comap_valuation_order_iff_reduction_valuation_roth (f : Ω →+* Ω) (O : ValuationSubring Ω) (a b : Ω) :
    (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, le_zero_iff, Valuation.zero_iff]
    exact (map_eq_zero f).symm
  · have hfb : f b ≠ 0 := (map_ne_zero f).2 hb
    have h1 : ∀ (A : ValuationSubring Ω) (x y : Ω), y ≠ 0 →
        (A.valuation x ≤ A.valuation y ↔ x / y ∈ A) := by
      intro A x y hy
      rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_div]
      have kernel_nonzero : A.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
      have hpos : 0 < A.valuation y := by
        first
          | exact zero_lt_iff.2 kernel_nonzero
          | exact pos_iff_ne_zero.2 kernel_nonzero
          | exact lt_of_le_of_ne zero_le' (Ne.symm kernel_nonzero)
      exact (div_le_one₀ hpos).symm
    rw [h1 _ a b hb, h1 O (f a) (f b) hfb, ValuationSubring.mem_comap, map_div₀]

theorem comap_valuation_subring_over_k (φ : Ω →ₐ[k] Ω) (O : ValuationSubring Ω) (hO : Over k O) :
    Over k (O.comap (φ : Ω →+* Ω)) := by
  intro c
  rw [ValuationSubring.mem_comap]
  show φ (algebraMap k Ω c) ∈ O
  rw [φ.commutes]
  exact hO c

theorem existence_valuation_witness {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (x : ι → Ω) :
    ∃ e : Ω, (O.comap f).valuation e = value_group_of_family (O.comap f) x ∧ O.valuation (f e) = value_group_of_family O (f ∘ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨0, ?_, ?_⟩
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero]
      exact le_antisymm zero_le' bot_le
    · show _ = Finset.univ.sup _
      rw [Finset.univ_eq_empty, Finset.sup_empty, map_zero, map_zero]
      exact le_antisymm zero_le' bot_le
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset ι) Finset.univ_nonempty
        (fun i => (O.comap f).valuation (x i))
    refine ⟨x j, hj.symm, ?_⟩
    apply le_antisymm
    · exact Finset.le_sup (f := fun i => O.valuation ((f ∘ x) i)) (Finset.mem_univ j)
    · apply Finset.sup_le
      intro i _
      have hle : (O.comap f).valuation (x i) ≤ (O.comap f).valuation (x j) := by
        rw [← hj]
        exact Finset.le_sup (f := fun i => (O.comap f).valuation (x i)) (Finset.mem_univ i)
      exact (comap_valuation_order_iff_reduction_valuation_roth f O _ _).1 hle

theorem valuation_power_transfer {ι : Type} [Fintype ι] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω) (r : ℕ) (x : Ω)
    (hx : (O.comap f).valuation x ≤ value_group_of_family (O.comap f) a ^ r) : O.valuation (f x) ≤ value_group_of_family O (f ∘ a) ^ r := by
  obtain ⟨e, he, coroot_commutes_with_other_e⟩ := existence_valuation_witness f O a
  rw [← he, ← map_pow (O.comap f).valuation] at hx
  rw [← coroot_commutes_with_other_e, ← map_pow O.valuation, ← map_pow f]
  exact (comap_valuation_order_iff_reduction_valuation_roth f O _ _).1 hx

theorem valuation_power_preservation {ι σ : Type} [Fintype ι] [Fintype σ] (f : Ω →+* Ω) (O : ValuationSubring Ω) (a : ι → Ω)
    (q : σ → Ω) (r : ℕ) (h : value_group_of_family (O.comap f) q = value_group_of_family (O.comap f) a ^ r) :
    value_group_of_family O (f ∘ q) = value_group_of_family O (f ∘ a) ^ r := by
  obtain ⟨e, he, coroot_commutes_with_other_e⟩ := existence_valuation_witness f O a
  obtain ⟨e2, e2_intertwining, valuation_witness⟩ := existence_valuation_witness f O q
  rw [← he, ← e2_intertwining, ← map_pow (O.comap f).valuation] at h
  rw [← coroot_commutes_with_other_e, ← valuation_witness, ← map_pow O.valuation, ← map_pow f]
  exact le_antisymm ((comap_valuation_order_iff_reduction_valuation_roth f O _ _).1 h.le) ((comap_valuation_order_iff_reduction_valuation_roth f O _ _).1 h.ge)

theorem valuation_scalar_multiplication {σ : Type} [Fintype σ] (O : ValuationSubring Ω) (x : σ → Ω) (c : Ω) :
    value_group_of_family O (fun i => x i * c) = value_group_of_family O x * O.valuation c := by
  unfold value_group_of_family
  simp only [Valuation.map_mul]
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · rw [Finset.univ_eq_empty, Finset.sup_empty, Finset.sup_empty]
    have hb : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le'
    rw [hb, zero_mul]
  · apply le_antisymm
    · apply Finset.sup_le
      intro i _
      have hle := Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
      first
        | exact mul_le_mul' hle (le_refl _)
        | exact mul_le_mul_of_nonneg_right hle zero_le'
        | exact mul_le_mul_right hle _
    · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset σ) Finset.univ_nonempty
        (fun i => O.valuation (x i))
      rw [hj]
      exact Finset.le_sup (f := fun i => O.valuation (x i) * O.valuation c) (Finset.mem_univ j)

theorem valuation_membership_under_endomorphism {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (φ ∘ a) = value_group_of_family O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ bounded_set_by_valuation k a r) (i : σ) :
    φ (q i) * (g ^ r)⁻¹ ∈ bounded_set_by_valuation k a (r * d) := by
  intro O hO
  have h_comap_bound := comap_valuation_subring_over_k φ O hO
  have h_inv_ge_one : q i ∈ bounded_set_by_valuation k a r := (hq (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have h1 : O.valuation (φ (q i)) ≤ value_group_of_family O (φ ∘ a) ^ r :=
    valuation_power_transfer (φ : Ω →+* Ω) O a r (q i) (h_inv_ge_one _ h_comap_bound)
  rw [h O hO] at h1
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  calc O.valuation (φ (q i) * (g ^ r)⁻¹) = O.valuation (φ (q i)) * (O.valuation g ^ r)⁻¹ := by
        rw [Valuation.map_mul, map_inv₀, map_pow]
    _ ≤ (value_group_of_family O a ^ d * O.valuation g) ^ r * (O.valuation g ^ r)⁻¹ := by
        first
          | exact mul_le_mul' h1 (le_refl _)
          | exact mul_le_mul_of_nonneg_right h1 zero_le'
          | exact mul_le_mul_right h1 _
    _ = value_group_of_family O a ^ (r * d) := by
        rw [mul_pow, ← pow_mul, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one, mul_comm d r]

theorem valuation_bound_under_alg_automorphism {ι σ : Type} [Fintype ι] [Fintype σ] (φ : Ω →ₐ[k] Ω) {a : ι → Ω} {g : Ω} (hg : g ≠ 0) {d r : ℕ}
    {q : σ → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (φ ∘ a) = value_group_of_family O a ^ d * O.valuation g)
    (hq : ∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ bounded_set_by_valuation k a r) (O : ValuationSubring Ω) (hO : Over k O) :
    value_group_of_family O (fun i => φ (q i) * (g ^ r)⁻¹) = value_group_of_family O q ^ d := by
  have h_comap_bound := comap_valuation_subring_over_k φ O hO
  have hv' : value_group_of_family (O.comap (φ : Ω →+* Ω)) q = value_group_of_family (O.comap (φ : Ω →+* Ω)) a ^ r := valuation_power_relation_reduction_valuation_roth_2 hq _ h_comap_bound
  have hφ : value_group_of_family O (φ ∘ q) = value_group_of_family O (φ ∘ a) ^ r := valuation_power_preservation (φ : Ω →+* Ω) O a q r hv'
  have ratio_le_sum_cross : value_group_of_family O q = value_group_of_family O a ^ r := valuation_power_relation_reduction_valuation_roth_2 hq O hO
  have hg0 : O.valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hmul : value_group_of_family O (fun i => φ (q i) * (g ^ r)⁻¹) = value_group_of_family O (φ ∘ q) * O.valuation ((g ^ r)⁻¹) :=
    valuation_scalar_multiplication O (φ ∘ q) _
  rw [hmul, hφ, h O hO, ratio_le_sum_cross, map_inv₀, map_pow, mul_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hg0), mul_one,
    ← pow_mul, ← pow_mul, mul_comm d r]

theorem existence_of_special_tuple_with_valuation_control [IsAlgClosed k] [CharZero k] {ι : Type} [Fintype ι] (φ : Ω →ₐ[k] Ω) (a : ι → Ω) (ha : a ≠ 0)
    (g : Ω) (hg : g ≠ 0) (d : ℕ) (hd : 2 ≤ d) [FiniteDimensional (adjoin k (ratio_in_field a)) Ω]
    (h : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (φ ∘ a) = value_group_of_family O a ^ d * O.valuation g) :
    ∃ (T : graded_system k) (q : T.ι → Ω) (r : ℕ), T.d = d ∧ 0 < r ∧ adjoin k (ratio_in_field q) = ⊤ ∧
      (∀ (m : ℕ) (P : T.R), P.IsHomogeneous m → (P ∈ T.I ↔ aeval q P = 0)) ∧ φ ∘ q = g ^ r • T.primrec_fst_of_tuple q ∧
      ∀ s : Ω, s ∈ Submodule.span k (Set.range q) ↔
        ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ value_group_of_family O a ^ r := by
  obtain ⟨r, hr, n, M, q, hn, hq, htop, hind, hint, hgen⟩ := existence_nonsingular_system (k := k) a ha
  have ratio_le_sum_cross : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O q = value_group_of_family O a ^ r := fun O hO => valuation_power_relation_reduction_valuation_roth_2 hq O hO
  have hF : ∀ i, ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous d ∧ aeval q P = φ (q i) * (g ^ r)⁻¹ :=
    fun i => hgen d _ (valuation_membership_under_endomorphism φ hg h hq i)
  choose F h_exists_f_2 chosen_property using hF
  have hnorm : ∀ (j : ℕ) (s : Ω), (∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ value_group_of_family O q ^ j) →
      ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
    intro j s hs
    apply hgen j s
    intro O hO
    have hs' := hs O hO
    rwa [ratio_le_sum_cross O hO, ← pow_mul] at hs'
  have hbase : ∀ O : ValuationSubring Ω, Over k O → value_group_of_family O (fun i => aeval q (F i)) = value_group_of_family O q ^ d := by
    intro O hO
    simp only [chosen_property]
    exact valuation_bound_under_alg_automorphism φ hg h hq O hO
  have hmaps : ∀ (m : ℕ) (P : MvPolynomial (Fin n ⊕ Fin M) k), P.IsHomogeneous m → aeval q P = 0 →
      aeval (fun i => aeval q (F i)) P = 0 := by
    intro m P hP h0
    have e : (fun i => aeval q (F i)) = fun i => (g ^ r)⁻¹ * φ (q i) := by
      funext i
      rw [chosen_property, mul_comm]
    have aeval_commutes_phi : aeval (fun i => φ (q i)) P = φ (aeval q P) := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    rw [e, aeval_scaled_homogeneous_reduction_valuation_roth hP, aeval_commutes_phi, h0, map_zero, mul_zero]
  refine ⟨construct_instance_reduction_valuation_roth q d hd hn F h_exists_f_2 hind hint hnorm hbase hmaps, q, r, rfl, hr, htop, ?_, ?_, ?_⟩
  · intro m P hP
    exact mem_homogeneous_vanishing_ideal_iff q hP
  · funext i
    have e : g ^ r * aeval q (F i) = φ (q i) := by
      rw [chosen_property i, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hg), mul_one]
    exact e.symm
  · intro s
    exact hq s

end nilpotent_ideal_membership

section alg_ind_power_lift
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

def iterated_bind_polynomials (S : graded_system k) (b : ℕ) (i : S.ι) : S.R := (bind₁ S.F)^[b] (X i)


theorem aeval_iterated_bind_commutes_reduction_valuation_roth (S : graded_system k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (P : S.R) :
    aeval y ((bind₁ S.F)^[b] P) = aeval (S.primrec_fst_of_tuple^[b] y) P := by
  induction b generalizing y with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', aeval_bind₁, Function.iterate_succ_apply]
    exact ih (S.primrec_fst_of_tuple y)

theorem bind_homogeneous_degree_scales {σ : Type} (F : σ → MvPolynomial σ k) {d m : ℕ} (hF : ∀ i, (F i).IsHomogeneous d)
    (P : MvPolynomial σ k) (hP : P.IsHomogeneous m) : (bind₁ F P).IsHomogeneous (d * m) := by
  have h := hP.eval₂ (algebraMap k (MvPolynomial σ k)) F
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C σ r) hF
  show (aeval F P).IsHomogeneous (d * m)
  rw [aeval_def]
  exact h

theorem bind_iterated_bind_equals_iterated_substitution (S : graded_system k) (b : ℕ) (P : S.R) : bind₁ (iterated_bind_polynomials S b) P = (bind₁ S.F)^[b] P := by
  induction b generalizing P with
  | zero =>
    show bind₁ (fun i => (X i : S.R)) P = P
    rw [bind₁_X_left]
    rfl
  | succ b ih =>
    have e : iterated_bind_polynomials S (b + 1) = fun i => bind₁ S.F (iterated_bind_polynomials S b i) := by
      funext i
      exact Function.iterate_succ_apply' _ _ _
    rw [e, ← bind₁_bind₁, ih, ← Function.iterate_succ_apply' (bind₁ S.F) b P]

theorem iterated_bind_preserves_ideal (S : graded_system k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : (bind₁ S.F)^[b] P ∈ S.I := by
  induction b with
  | zero => exact hP
  | succ b ih =>
    rw [Function.iterate_succ_apply']
    exact S.maps _ ih

theorem substitution_preserves_ideal_membership (S : graded_system k) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (hy : S.I ≤ witt_ideal k y) :
    S.I ≤ witt_ideal k (S.primrec_fst_of_tuple y) := by
  intro P hP
  have h1 : bind₁ S.F P ∈ witt_ideal k y := hy (S.maps P hP)
  rw [witt_ideal, RingHom.mem_ker] at h1 ⊢
  rw [aeval_bind₁] at h1
  exact h1

theorem aeval_of_iterated_bind_is_iterate (S : graded_system k) (b : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (fun i => aeval y (iterated_bind_polynomials S b i)) = S.primrec_fst_of_tuple^[b] y := by
  funext i
  show aeval y ((bind₁ S.F)^[b] (X i)) = _
  rw [aeval_iterated_bind_commutes_reduction_valuation_roth, aeval_X]

theorem iterated_bind_is_homogeneous (S : graded_system k) (b : ℕ) (i : S.ι) : (iterated_bind_polynomials S b i).IsHomogeneous (S.d ^ b) := by
  induction b with
  | zero => exact isHomogeneous_X k i
  | succ b ih =>
    show ((bind₁ S.F)^[b + 1] (X i)).IsHomogeneous (S.d ^ (b + 1))
    rw [Function.iterate_succ_apply', pow_succ, mul_comm]
    exact bind_homogeneous_degree_scales S.F S.map_field_element _ ih

theorem iterated_bind_maps_ideal_to_ideal (S : graded_system k) (b : ℕ) (P : S.R) (hP : P ∈ S.I) : bind₁ (iterated_bind_polynomials S b) P ∈ S.I := by
  rw [bind_iterated_bind_equals_iterated_substitution]
  exact iterated_bind_preserves_ideal S b P hP

theorem valuation_of_iterated_bind_at_ideal_point (S : graded_system k) (b : ℕ) (Ω' : Type) [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') (O : ValuationSubring Ω')
    (hO : Over k O) (hy : S.I ≤ witt_ideal k y) :
    max 1 (value_group_of_family O fun i => aeval y (iterated_bind_polynomials S b (.inl i))) = max 1 (value_group_of_family O fun i => y (.inl i)) ^ (S.d ^ b) := by
  have h1 : (fun i => aeval y (iterated_bind_polynomials S b (.inl i))) = fun i => (S.primrec_fst_of_tuple^[b] y) (.inl i) := by
    funext i
    exact congrFun (aeval_of_iterated_bind_is_iterate S b y) (.inl i)
  rw [h1]
  clear h1
  induction b generalizing y with
  | zero =>
    rw [pow_zero, pow_one]
    rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply, ih (S.primrec_fst_of_tuple y) (substitution_preserves_ideal_membership S y hy)]
    have hp := S.pole Ω' y O hO hy
    have e : (value_group_of_family O fun i => S.primrec_fst_of_tuple y (.inl i)) = value_group_of_family O fun i => aeval y (S.F (.inl i)) := rfl
    rw [e, hp, ← pow_mul, pow_succ']

def power_structure_reduction_valuation_roth (S : graded_system k) (b : ℕ) (hb : 0 < b) : graded_system k :=
  { S with
    d := S.d ^ b
    two_le := le_trans S.two_le (Nat.le_self_pow hb.ne' _)
    F := iterated_bind_polynomials S b
    maps := iterated_bind_maps_ideal_to_ideal S b
    pole := valuation_of_iterated_bind_at_ideal_point S b
    map_field_element := iterated_bind_is_homogeneous S b }

theorem iterate_of_power_structure (S : graded_system k) (b : ℕ) (hb : 0 < b) (j : ℕ) {Ω' : Type} [Field Ω'] [Algebra k Ω'] (y : S.ι → Ω') :
    (power_structure_reduction_valuation_roth S b hb).primrec_fst_of_tuple^[j] y = S.primrec_fst_of_tuple^[b * j] y := by
  have happ : ∀ z : S.ι → Ω', (power_structure_reduction_valuation_roth S b hb).primrec_fst_of_tuple z = S.primrec_fst_of_tuple^[b] z := fun z => aeval_of_iterated_bind_is_iterate S b z
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    show (power_structure_reduction_valuation_roth S b hb).primrec_fst_of_tuple^[j] ((power_structure_reduction_valuation_roth S b hb).primrec_fst_of_tuple y) = _
    rw [ih ((power_structure_reduction_valuation_roth S b hb).primrec_fst_of_tuple y), happ, ← Function.iterate_add_apply, show b * (j + 1) = b * j + b by ring]

def lift_quotient_to_power (S : graded_system k) (b : ℕ) (hb : 0 < b) (Q : Quot (power_structure_reduction_valuation_roth S b hb)) : Quot S where
  T := Q.T
  b := b * Q.b
  m := Q.m
  b_pos := Nat.mul_pos hb Q.b_pos
  deg := by rw [Q.deg, pow_mul]; rfl
  dim := Q.dim
  D := Q.D
  prime := Q.prime
  left := Q.left
  right := Q.right
  scale := Q.scale
  trdeg := Q.trdeg
  step := fun Ω' _ _ y q h => by
    rw [← iterate_of_power_structure S b hb]
    exact Q.step Ω' y q h
  mvpoly_eq_sum_monomials_from_support := fun Ω' _ _ _ y q hy h => by
    rw [← iterate_of_power_structure S b hb] at h
    exact Q.mvpoly_eq_sum_monomials_from_support Ω' y q hy h
  fibre := Q.fibre

end alg_ind_power_lift

end
end reduction_valuation_roth
