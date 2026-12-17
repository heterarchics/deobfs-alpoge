import Proofs.eigenvalue_decomposition
import Proofs.valuation_reduction_map_2
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_main

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace galois_action_on_primes

variable {L K : Type} [Field L] [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K]

theorem galois_action_on_prime_membership (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) (x : K) : x ∈ (base_tag_true φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem mulVec_mul_assoc (φ ψ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) : base_tag_true (φ * ψ) P = base_tag_true φ (base_tag_true ψ P) := by
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  ext x
  rw [galois_action_on_prime_membership, galois_action_on_prime_membership, galois_action_on_prime_membership]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem mulVec_one_x (P : valuation_subring_data_reduced_basis_valuation L K) : base_tag_true 1 P = P := by
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  ext x
  rw [galois_action_on_prime_membership]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem galois_action_on_prime_power (φ : K ≃ₐ[L] K) (n : ℕ) : base_tag_true (φ ^ n) = (base_tag_true φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact mulVec_one_x P
  | succ n ih => funext P; rw [pow_succ, mulVec_mul_assoc, ih, Function.iterate_succ_apply]

theorem bijective_scalar_multiplication (φ : K ≃ₐ[L] K) : Function.Bijective (base_tag_true φ) :=
  Function.bijective_iff_has_inverse.2 ⟨base_tag_true φ⁻¹, fun P => by rw [← mulVec_mul_assoc, inv_mul_cancel, mulVec_one_x],
    fun P => by rw [← mulVec_mul_assoc, mul_inv_cancel, mulVec_one_x]⟩

theorem galois_action_on_prime_orbit_divides_order (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : valuation_subring_data_reduced_basis_valuation L K) :
    0 < galois_action_period φ P ∧ galois_action_period φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (base_tag_true φ) (orderOf φ) P := by
    show (base_tag_true φ)^[orderOf φ] P = P
    rw [← galois_action_on_prime_power, pow_orderOf_eq_one, mulVec_one_x]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem pull_apply_eq_mul (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem pull_identity_is_identity (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [pull_apply_eq_mul, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem pull_multiplicative (degree_upper_bound : permutation_agreement_data) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, pull_apply_eq_mul, pull_apply_eq_mul, pull_apply_eq_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (degree_upper_bound L K K X X φ).2.1 (ψ X.x)]
  ring

theorem pull_power (degree_upper_bound : permutation_agreement_data) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact pull_identity_is_identity X
  | succ n ih => rw [pow_succ, pow_succ, pull_multiplicative degree_upper_bound, ih]

theorem sqrt_eight_lambda_eta (hC : conjecture_bundle_reduced_basis_valuation) (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) (f : K) :
    (base_tag_true φ P).to_fin_conversion (φ f) = P.to_fin_conversion f ∧ (base_tag_true φ P).val (φ f) = P.val f :=
  hC.frame_place_compat L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem holds_operator_norm_indicator_properties (hC : conjecture_bundle_reduced_basis_valuation) (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) (h : base_tag_true φ P = P) (f : K) :
    P.to_fin_conversion (φ f) = P.to_fin_conversion f ∧ P.val (φ f) = P.val f := by
  have := sqrt_eight_lambda_eta hC φ P f
  rw [h] at this
  exact this

theorem identity_is_one (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) : galois_ratio_value 1 P = 1 := by
  unfold galois_ratio_value
  rw [AlgEquiv.one_apply, div_self (P.valuation_uniformizer_is_nonzero hC.h_val_surjective), P.ring_hom_preserves_one_discriminant_height_main hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem valuation_of_galois_ratio (hC : conjecture_bundle_reduced_basis_valuation) (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) (h : base_tag_true φ P = P) (f : K) (hf : f ≠ 0) :
    P.to_fin_conversion (φ f / f) = 0 ∧ P.val (φ f / f) = galois_ratio_value φ P ^ P.to_fin_conversion f := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  refine ⟨by rw [P.valuation_div_subtracts hM (inj φ f hf) hf, (holds_operator_norm_indicator_properties hC φ P h f).1, sub_self], ?_⟩
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨m, hm⟩ : ∃ m, m = P.to_fin_conversion f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.frame_K_of_other_place ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ norm_nonneg_z)
  have height_bounded_of_strict : P.to_fin_conversion u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hM norm_nonneg_z, hz, hm]; ring
  have hfu : f = u * P.frame_K_of_other_place ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ norm_nonneg_z, neg_add_cancel, zpow_zero, mul_one]
  have h_phi_prop_3 := inj φ _ norm_nonneg_z
  have hs0 : φ P.frame_K_of_other_place / P.frame_K_of_other_place ≠ 0 := div_ne_zero h_phi_prop_3 norm_nonneg_z
  have ha : P.to_fin_conversion (φ P.frame_K_of_other_place / P.frame_K_of_other_place) = 0 := by
    rw [P.valuation_div_subtracts hM h_phi_prop_3 norm_nonneg_z, (holds_operator_norm_indicator_properties hC φ P h _).1, sub_self]
  have hb : P.to_fin_conversion (φ u / u) = 0 := by rw [P.valuation_div_subtracts hM (inj φ _ hu0) hu0, (holds_operator_norm_indicator_properties hC φ P h _).1, sub_self]
  have fiber_product_construction : φ f / f = φ u / u * (φ P.frame_K_of_other_place / P.frame_K_of_other_place) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.embedding_commutes_with_rational_function hC (Or.inr ((holds_operator_norm_indicator_properties hC φ P h u).1.trans height_bounded_of_strict).ge) hu0 height_bounded_of_strict, (holds_operator_norm_indicator_properties hC φ P h u).2]
    exact div_self ((P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC hu0 (Or.inr height_bounded_of_strict.ge)).2 height_bounded_of_strict)
  have h_cross_block : P.to_fin_conversion ((φ P.frame_K_of_other_place / P.frame_K_of_other_place) ^ m) = 0 := by rw [P.valuation_int_pow_scales hM hs0, ha, mul_zero]
  rw [fiber_product_construction, P.valuation_val_mul hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr hb.ge) (Or.inr h_cross_block.ge), hvb, one_mul,
    P.valuation_of_power_valuation_power_properties hC hs0 ha]
  rfl

theorem valuation_of_pull_galois_ratio (hC : conjecture_bundle_reduced_basis_valuation) (degree_upper_bound : permutation_agreement_data) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K)
    (h : base_tag_true φ P = P) (q : K) (hq : q ≠ 0) :
    P.to_fin_conversion (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = galois_ratio_value φ P ^ (P.to_fin_conversion q + 2 * X.K P + 2) := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hz := P.valuation_uniformizer_val hC.h_val_surjective
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  obtain ⟨hDz, hK⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hz
  have hu : P.to_fin_conversion (φ P.frame_K_of_other_place) = 1 := (holds_operator_norm_indicator_properties hC φ P h _).1.trans hz
  have hu0 := inj φ _ norm_nonneg_z
  obtain ⟨h_dual_deriv_3, hK'⟩ := X.frame_derivative_and_K_identity hC.trivial_on_base hC.exists_derivation_unit hC.derivation_scaling_value hC.frame_k_formula P hu
  have hc := (degree_upper_bound L K K X X φ).1
  have h_uniformizer := (degree_upper_bound L K K X X φ).2.1 P.frame_K_of_other_place
  have phi_is_injective := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.frame_K_of_other_place) / φ P.frame_K_of_other_place * P.frame_K_of_other_place / X.D P.frame_K_of_other_place := ⟨_, rfl⟩
  have ha0 : X.D (φ P.frame_K_of_other_place) / φ P.frame_K_of_other_place ≠ 0 := div_ne_zero h_dual_deriv_3 hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 norm_nonneg_z) hDz
  have maximal_ideal_to_height_one_spectrum : P.to_fin_conversion s = 0 := by
    rw [hs, P.valuation_div_subtracts hM (mul_ne_zero ha0 norm_nonneg_z) hDz, hM L K P _ _ ha0 norm_nonneg_z, P.valuation_div_subtracts hM h_dual_deriv_3 hu0, hz, hu]
    linarith [hK, hK']
  have h_ring_map_eval := hC.residue_log_deriv L K X P (φ P.frame_K_of_other_place) hu0
  rw [hu, Int.cast_one] at h_ring_map_eval
  have independent_on_Z : P.upper_tail_sup (-(X.K P) - 1) (X.D (φ P.frame_K_of_other_place) / φ P.frame_K_of_other_place) := by
    rw [P.iff_le_valuation ha0, P.valuation_div_subtracts hM h_dual_deriv_3 hu0, hu, hK']
    linarith
  have h_forall_ideal_sheaf := hC.frame_eval_formula L K X P P.frame_K_of_other_place _ hz independent_on_Z
  have hvs : P.val s = 1 := by rw [hs, ← h_forall_ideal_sheaf, h_ring_map_eval]
  have hw0 : (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero norm_nonneg_z hDz)
  have rational_in_zmultiples_implies_zero : q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, frame_derivative_formula⟩ := valuation_of_galois_ratio hC φ P h _ rational_in_zmultiples_implies_zero
  have upper_half_apply : P.to_fin_conversion (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) = P.to_fin_conversion q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.valuation_nat_pow_scales hM (div_ne_zero norm_nonneg_z hDz), P.valuation_div_subtracts hM norm_nonneg_z hDz, hz, hK]
    push_cast; ring
  have fiber_product_construction : pull X φ q / q =
      φ (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) / (q * (P.frame_K_of_other_place / X.D P.frame_K_of_other_place) ^ 2) * s ^ 2 := by
    rw [pull_apply_eq_mul, hs, map_mul, map_pow, map_div₀, h_uniformizer]
    field_simp
    try ring
  have pfaffian_as_determinant_of_submatrix : P.to_fin_conversion (s ^ 2) = 0 := by rw [P.valuation_nat_pow_scales hM hs0, maximal_ideal_to_height_one_spectrum, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [fiber_product_construction, hM L K P _ _ (div_ne_zero (inj φ _ rational_in_zmultiples_implies_zero) rational_in_zmultiples_implies_zero) (pow_ne_zero _ hs0), ho, pfaffian_as_determinant_of_submatrix, add_zero]
  · rw [fiber_product_construction, P.valuation_val_mul hM hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr ho.ge) (Or.inr pfaffian_as_determinant_of_submatrix.ge), frame_derivative_formula,
      P.ring_hom_preserves_pow_discriminant_height_main hC (Or.inr maximal_ideal_to_height_one_spectrum.ge), hvs, one_pow, mul_one, upper_half_apply]

theorem galois_factor_multiplicative (hC : conjecture_bundle_reduced_basis_valuation) (φ ψ : K ≃ₐ[L] K) (P : valuation_subring_data_reduced_basis_valuation L K) (h : base_tag_true φ P = P) (h' : base_tag_true ψ P = P) :
    galois_ratio_value (φ * ψ) P = galois_ratio_value φ P * galois_ratio_value ψ P := by
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hC.h_val_surjective
  have hu0 := inj φ _ norm_nonneg_z
  have ho := (valuation_of_galois_ratio hC ψ P h' P.frame_K_of_other_place norm_nonneg_z).1
  have bilinear_form_add_left_pointwise_product_bilinear_shift := holds_operator_norm_indicator_properties hC φ P h (ψ P.frame_K_of_other_place / P.frame_K_of_other_place)
  have fiber_product_construction : (φ * ψ) P.frame_K_of_other_place / P.frame_K_of_other_place = φ (ψ P.frame_K_of_other_place / P.frame_K_of_other_place) * (φ P.frame_K_of_other_place / P.frame_K_of_other_place) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.to_fin_conversion (φ P.frame_K_of_other_place / P.frame_K_of_other_place) = 0 := (valuation_of_galois_ratio hC φ P h _ norm_nonneg_z).1
  unfold galois_ratio_value
  rw [fiber_product_construction, P.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (Or.inr (bilinear_form_add_left_pointwise_product_bilinear_shift.1.trans ho).ge) (Or.inr hb.ge),
    bilinear_form_add_left_pointwise_product_bilinear_shift.2, mul_comm]

end galois_action_on_primes

theorem main_result_144 : implication_i_j_to_k_prop := by
  intro hC degree_upper_bound L K _ _ _ _ X
  exact ⟨fun P => ⟨galois_action_on_primes.mulVec_one_x P, galois_action_on_primes.identity_is_one hC P⟩, galois_action_on_primes.pull_identity_is_identity X, fun φ ψ =>
    ⟨galois_action_on_primes.mulVec_mul_assoc φ ψ, galois_action_on_primes.pull_multiplicative degree_upper_bound X φ ψ, fun n => ⟨galois_action_on_primes.galois_action_on_prime_power φ n, galois_action_on_primes.pull_power degree_upper_bound X φ n⟩,
      galois_action_on_primes.bijective_scalar_multiplication φ, galois_action_on_primes.sqrt_eight_lambda_eta hC φ, fun hφ P => galois_action_on_primes.galois_action_on_prime_orbit_divides_order φ hφ P,
      fun P h => ⟨galois_action_on_primes.valuation_of_galois_ratio hC φ P h, galois_action_on_primes.valuation_of_pull_galois_ratio hC degree_upper_bound X φ P h, galois_action_on_primes.galois_factor_multiplicative hC φ ψ P h⟩⟩⟩

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_main
