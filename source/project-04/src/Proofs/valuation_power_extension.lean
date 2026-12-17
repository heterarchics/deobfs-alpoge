import Proofs.derivation_valuation_frame

noncomputable section

open Polynomial

namespace bounded_height_framework.partial_fraction_and_approximation_framework

open bounded_height_framework.V.extended_scheme_height_properties

section Valuation

variable {K : Type} [Field K] (O : ValuationSubring K)

private lemma valuation_of_polynomial_eval_partial_fraction_and_approximation_framework {p : K[X]} (hp : p ≠ 0)
    (hc : ∀ i, p.coeff i ≠ 0 → O.valuation (p.coeff i) = 1) {t : K} (height_of_finite_family_nonneg : t ≠ 0)
    (ht : O.valuation t < 1) : O.valuation (p.eval t) = O.valuation t ^ p.natTrailingDegree := by
  classical
  have cons_le_sum_pairs : 0 < O.valuation t := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  have hn : p.natTrailingDegree ∈ p.support := natTrailingDegree_mem_support_of_nonzero hp
  rw [eval_eq_sum, Polynomial.sum_def, Valuation.map_sum_eq_of_lt _ hn]
  · rw [map_mul, map_pow, hc _ (mem_support_iff.1 hn), one_mul]
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
    have hi' := mem_support_iff.1 hi.1
    rw [map_mul, map_pow, map_mul, map_pow, hc _ hi', hc _ (mem_support_iff.1 hn), one_mul, one_mul]
    exact pow_lt_pow_right_of_lt_one₀ cons_le_sum_pairs ht
      (lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero hi') (Ne.symm hi.2))

variable {k : Type} [Field k] [Algebra k K]

private lemma aeval_cons_decomposition_partial_fraction_and_approximation_framework {m : ℕ} (t : K) (y : Fin m → K) (P : MvPolynomial (Fin (m + 1)) k) :
    MvPolynomial.aeval (Fin.cons t y : Fin (m + 1) → K) P =
      ((MvPolynomial.finSuccEquiv k m P).map (MvPolynomial.aeval y).toRingHom).eval t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp
  | add p q hp hq => simp [hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hp, MvPolynomial.finSuccEquiv_X_zero]
    · simp [hp, MvPolynomial.finSuccEquiv_X_succ]

variable {m : ℕ} {y : Fin m → K}
  (hy : ∀ P : MvPolynomial (Fin m) k, P ≠ 0 → O.valuation (MvPolynomial.aeval y P) = 1)
  {t : K} (height_of_finite_family_nonneg : t ≠ 0) (ht : O.valuation t < 1)
include hy height_of_finite_family_nonneg ht

private lemma aeval_valuation_is_power {P : MvPolynomial (Fin (m + 1)) k} (hP : P ≠ 0) :
    ∃ n : ℕ, O.valuation (MvPolynomial.aeval (Fin.cons t y : Fin (m + 1) → K) P) =
      O.valuation t ^ n := by
  rw [aeval_cons_decomposition_partial_fraction_and_approximation_framework]
  refine ⟨_, valuation_of_polynomial_eval_partial_fraction_and_approximation_framework O ?_ ?_ height_of_finite_family_nonneg ht⟩
  · intro h
    have hQ : MvPolynomial.finSuccEquiv k m P ≠ 0 := by simpa using hP
    obtain ⟨i, hi⟩ : ∃ i, (MvPolynomial.finSuccEquiv k m P).coeff i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hQ (Polynomial.ext hc)
    have h1 := hy _ hi
    have h2 := congrArg (fun p : K[X] => p.coeff i) h
    simp only [coeff_map, coeff_zero] at h2
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  · intro i hi
    rw [coeff_map] at hi ⊢
    apply hy
    rintro h
    rw [h, map_zero] at hi
    exact hi rfl

private lemma algebraic_independence_cons : AlgebraicIndependent k (Fin.cons t y : Fin (m + 1) → K) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra kernel_nonzero
  obtain ⟨n, hn⟩ := aeval_valuation_is_power O hy height_of_finite_family_nonneg ht kernel_nonzero
  rw [hP, map_zero] at hn
  exact pow_ne_zero n ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg) hn.symm

private lemma adjoin_element_valuation_power_partial_fraction_and_approximation_framework {c : K}
    (hc : c ∈ IntermediateField.adjoin k (Set.range (Fin.cons t y : Fin (m + 1) → K)))
    (hc0 : c ≠ 0) : ∃ a : ℤ, O.valuation c = O.valuation t ^ a := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k _ c).1 hc
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hc0
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hc0
  obtain ⟨a, ha⟩ := aeval_valuation_is_power O hy height_of_finite_family_nonneg ht hr
  obtain ⟨b, hb⟩ := aeval_valuation_is_power O hy height_of_finite_family_nonneg ht hs
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [map_div₀, ha, hb, zpow_sub₀ ((Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg), zpow_natCast, zpow_natCast]

end Valuation

private lemma cancel_powers_eq {G : Type*} [CommGroupWithZero G] {q γ : G} (hq : q ≠ 0)
    (hγ : γ ≠ 0) {a b : ℤ} {i d : ℕ} (h : q ^ a * γ ^ i = q ^ b * γ ^ (i + d)) :
    γ ^ d = q ^ (a - b) := by
  rw [pow_add] at h
  rw [zpow_sub₀ hq, eq_div_iff (zpow_ne_zero _ hq)]
  apply mul_right_cancel₀ (pow_ne_zero i hγ)
  calc γ ^ d * q ^ b * γ ^ i = q ^ b * (γ ^ i * γ ^ d) := by ac_rfl
    _ = q ^ a * γ ^ i := h.symm

section Finite

variable {K : Type} [Field K] (O : ValuationSubring K) {k : Type} [Field k] [Algebra k K]

private lemma valuation_power_bounded_degree (L : IntermediateField k K) [FiniteDimensional L K] {t : K}
    (height_of_finite_family_nonneg : t ≠ 0) (hL : ∀ c : K, c ∈ L → c ≠ 0 → ∃ a : ℤ, O.valuation c = O.valuation t ^ a)
    {x : K} (hx : x ≠ 0) : ∃ d : ℕ, 0 < d ∧ d ≤ Module.finrank L K ∧
      ∃ a : ℤ, O.valuation x ^ d = O.valuation t ^ a := by
  classical
  have hq : O.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  have hγ : O.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have not_lin_indep : ¬ LinearIndependent L (fun i : Fin (Module.finrank L K + 1) => x ^ (i : ℕ)) := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.1 not_lin_indep
  set f : Fin (Module.finrank L K + 1) → K := fun i => (g i : K) * x ^ (i : ℕ) with hf
  have hsum : ∑ i, f i = 0 := by simpa [f, Algebra.smul_def] using hg
  set S := Finset.univ.filter (fun i => g i ≠ 0) with hS
  have nonempty_set : S.Nonempty := ⟨i₁, by simp [S, hi₁]⟩
  obtain ⟨j, h_mem_filter_10, h_max_image_3⟩ := S.exists_max_image (fun i => O.valuation (f i)) nonempty_set
  have h_gj_eq_zero : g j ≠ 0 := (Finset.mem_filter.1 h_mem_filter_10).2
  have base_sieve_def : ∑ i ∈ S, f i = 0 := by
    rw [← hsum, Finset.sum_filter_of_ne]
    intro i _ hfi h
    apply hfi
    simp [f, h]
  have h_filter_cond : O.valuation (f j) ≠ 0 := by
    simp only [f, map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff _).2 (by simpa using h_gj_eq_zero)) (pow_ne_zero _ hγ)
  obtain ⟨i, hiS, hij, heq⟩ : ∃ i ∈ S, i ≠ j ∧ O.valuation (f i) = O.valuation (f j) := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have := Valuation.map_sum_eq_of_lt O.valuation h_mem_filter_10 (fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      exact lt_of_le_of_ne (h_max_image_3 i hi.1) (kernel_nonzero i hi.1 hi.2))
    rw [base_sieve_def, map_zero] at this
    exact h_filter_cond this.symm
  have hgi : g i ≠ 0 := (Finset.mem_filter.1 hiS).2
  obtain ⟨a, ha⟩ := hL (g i) (g i).2 (by simpa using hgi)
  obtain ⟨b, hb⟩ := hL (g j) (g j).2 (by simpa using h_gj_eq_zero)
  simp only [f, map_mul, map_pow, ha, hb] at heq
  have hi := i.2
  have hj := j.2
  rcases lt_or_gt_of_ne hij with h | h
  · have h' : (j : ℕ) = i + ((j : ℕ) - i) := by omega
    rw [h'] at heq
    exact ⟨(j : ℕ) - i, by omega, by omega, a - b, cancel_powers_eq hq hγ heq⟩
  · have h' : (i : ℕ) = j + ((i : ℕ) - j) := by omega
    rw [h'] at heq
    exact ⟨(i : ℕ) - j, by omega, by omega, b - a, cancel_powers_eq hq hγ heq.symm⟩

end Finite

section Generator

variable {K : Type} [Field K] (O : ValuationSubring K)

private lemma ideal_sheaf_local_principal {t : K} (height_of_finite_family_nonneg : t ≠ 0) (ht : O.valuation t < 1) {M : ℕ} (hM : 0 < M)
    (hK : ∀ x : K, x ≠ 0 → ∃ a : ℤ, O.valuation x ^ M = O.valuation t ^ a) :
    ∃ π : K, π ≠ 0 ∧ O.valuation π < 1 ∧
      ∀ x : K, x ≠ 0 → ∃ c : ℤ, O.valuation x = O.valuation π ^ c := by
  classical
  have zero_character_bounded_denominator : O.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  have hex : ∃ a : ℕ, 0 < a ∧ ∃ π : K, π ≠ 0 ∧ O.valuation π ^ M = O.valuation t ^ (a : ℤ) :=
    ⟨M, hM, t, height_of_finite_family_nonneg, by rw [zpow_natCast]⟩
  obtain ⟨ha₀, π, pi_ne_zero_2, hπ⟩ := Nat.find_spec hex
  have h_val_ne_zero : O.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 pi_ne_zero_2
  have value_group_pow_lt_one : ∀ γ : O.ValueGroup, γ < 1 → ∀ n : ℕ, n ≠ 0 → γ ^ n < 1 :=
    fun γ h n hn => pow_lt_one₀ zero_le h hn
  have val_pow_gt_one : ∀ γ : O.ValueGroup, 1 < γ → ∀ n : ℕ, n ≠ 0 → 1 < γ ^ n :=
    fun γ h n hn => one_lt_pow₀ h hn
  have h_level_bound_2 : O.valuation π < 1 := by
    rcases lt_trichotomy (O.valuation π) 1 with h | h | h
    · exact h
    · have := value_group_pow_lt_one _ ht (Nat.find hex) ha₀.ne'
      rw [← zpow_natCast, ← hπ, h, one_pow] at this
      exact absurd this (lt_irrefl 1)
    · have := value_group_pow_lt_one _ ht (Nat.find hex) ha₀.ne'
      rw [← zpow_natCast, ← hπ] at this
      exact absurd this (not_lt.2 (val_pow_gt_one _ h M hM.ne').le)
  refine ⟨π, pi_ne_zero_2, h_level_bound_2, fun x hx => ?_⟩
  obtain ⟨b, hb⟩ := hK x hx
  set a₀ := Nat.find hex with h_find
  set c := b / (a₀ : ℤ)
  set r := b % (a₀ : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast ha₀.ne')
  have hr1 : r < a₀ := Int.emod_lt_of_pos _ (by exact_mod_cast ha₀)
  have h_div_mod_eq : b = a₀ * c + r := (Int.mul_ediv_add_emod b a₀).symm
  set u := x * (π ^ c)⁻¹ with h_u_exists_2
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero (zpow_ne_zero _ pi_ne_zero_2))
  have hu : O.valuation u ^ M = O.valuation t ^ r := by
    have hc : (O.valuation π ^ c) ^ M = O.valuation t ^ ((a₀ : ℤ) * c) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hπ, ← zpow_mul]
    rw [h_u_exists_2, map_mul, map_inv₀, map_zpow₀, mul_pow, inv_pow, hc, hb, h_div_mod_eq, zpow_add₀ zero_character_bounded_denominator]
    field_simp
  have hr : r = 0 := by
    by_contra hr'
    have finrank_pos_6 : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr')
    refine Nat.find_min hex (m := r.toNat) (by omega) ⟨by omega, u, hu0, ?_⟩
    rw [Int.toNat_of_nonneg hr0]
    exact hu
  rw [hr, zpow_zero] at hu
  have hu1 : O.valuation u = 1 := by
    rcases lt_trichotomy (O.valuation u) 1 with h | h | h
    · exact absurd hu (value_group_pow_lt_one _ h M hM.ne').ne
    · exact h
    · exact absurd hu (val_pow_gt_one _ h M hM.ne').ne'
  refine ⟨c, ?_⟩
  have hx' : x = u * π ^ c := by
    rw [h_u_exists_2, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ pi_ne_zero_2), mul_one]
  rw [hx', map_mul, hu1, one_mul, map_zpow₀]

end Generator

theorem valuation_frame_existence : existence_of_frame_partial_fraction_and_approximation_framework := by
  unfold existence_of_frame_partial_fraction_and_approximation_framework derivation_extension_lattice_reduction
  intro k K _ _ _ _ e he pred_trace hfg O hO
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  obtain ⟨_, kernel_nonzero, y, h_key_input, hy⟩ := hO
  obtain ⟨x, hx⟩ : ∃ x, x ∉ O := by
    by_contra h
    push Not at h
    exact kernel_nonzero (eq_top_iff.2 fun x _ => h x)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx O.zero_mem
  have height_of_finite_family_nonneg : x⁻¹ ≠ 0 := inv_ne_zero hx0
  have ht : O.valuation x⁻¹ < 1 := by
    have hxv : 1 < O.valuation x := by
      rw [← not_le, O.valuation_le_one_iff]
      exact hx
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hxv
  have hy' : ∀ P : MvPolynomial (Fin m) k, P ≠ 0 → O.valuation (MvPolynomial.aeval y P) = 1 := hy
  set L := IntermediateField.adjoin k (Set.range (Fin.cons x⁻¹ y : Fin (m + 1) → K))
  have hind := algebraic_independence_cons O hy' height_of_finite_family_nonneg ht
  obtain ⟨s, hs⟩ := pred_trace
  have hbasis : IsTranscendenceBasis k (Fin.cons x⁻¹ y : Fin (m + 1) → K) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← hs.cardinalMk_eq_trdeg])
  have : Algebra.IsAlgebraic L K := hbasis.isAlgebraic_field
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hK : ∀ w : K, w ≠ 0 → ∃ a : ℤ, O.valuation w ^ (Module.finrank L K).factorial =
      O.valuation x⁻¹ ^ a := by
    intro w hw
    obtain ⟨d, moller_character_formula, term_rhlwzk, a, ha⟩ := valuation_power_bounded_degree O L height_of_finite_family_nonneg
      (fun c hc hc0 => adjoin_element_valuation_power_partial_fraction_and_approximation_framework O hy' height_of_finite_family_nonneg ht hc hc0) hw
    obtain ⟨l, hl⟩ := Nat.dvd_factorial moller_character_formula term_rhlwzk
    refine ⟨a * l, ?_⟩
    rw [hl, pow_mul, ha, ← zpow_natCast, ← zpow_mul]
  obtain ⟨π, pi_ne_zero_2, h_level_bound_2, hπ⟩ := ideal_sheaf_local_principal O height_of_finite_family_nonneg ht (Nat.factorial_pos _) hK
  refine ⟨Fin.cons π y, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact O.mem_of_valuation_le_one _ h_level_bound_2.le
    · simpa using h_key_input j
  · simpa using pi_ne_zero_2
  · simpa using h_level_bound_2
  · simpa using hπ
  · intro P hP
    set E := finSuccAboveEquiv (0 : Fin (m + 1))
    have h_one_le_prod : P = MvPolynomial.rename E (MvPolynomial.rename E.symm P) := by
      rw [MvPolynomial.rename_rename]
      simp
    have hP' : MvPolynomial.rename E.symm P ≠ 0 := by
      intro h
      rw [h, map_zero] at h_one_le_prod
      exact hP h_one_le_prod
    rw [h_one_le_prod, MvPolynomial.aeval_rename]
    have h_sum_elim_eq : (fun i : {i : Fin (m + 1) // i ≠ 0} => (Fin.cons π y : Fin (m + 1) → K) i.1) ∘ E = y := by
      funext j
      simp only [Function.comp_apply, E, finSuccAboveEquiv_apply, Fin.succAbove_zero]
      exact Fin.cons_succ (α := fun _ => K) π y j
    rw [h_sum_elim_eq]
    exact hy' _ hP'

end bounded_height_framework.partial_fraction_and_approximation_framework
