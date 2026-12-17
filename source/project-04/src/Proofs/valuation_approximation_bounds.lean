import Proofs.valuation_transfer_reindex
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_approx_bounds.C
open derivation_approximation_framework derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function transcendence_bounded_freeness.dual_pair_separation.J
theorem approximation_division_rule {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} (lo : IsLocalHom φ) {a a' : L} {b b' : S}
    (h : reduction_structure_residue_map_module_structure φ a b) (h' : reduction_structure_residue_map_module_structure φ a' b') (n : b' ≠ 0) : reduction_structure_residue_map_module_structure φ (a / a') (b / b') := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨m', rfl⟩ := h'
  obtain ⟨v, e⟩ := (lo.1 _ n.isUnit).exists_right_inv
  have e1 : a / a' = a * v := by rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (congrArg Subtype.val e : a' * v = 1)]
  have e2 := congrArg φ e
  rw [map_mul, map_one] at e2
  rw [e1, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right e2, ← map_mul]
  exact ⟨mul_mem m v.2, rfl⟩
theorem algebraic_identity_TEPQ {S τ : Type} [Field S] [Fintype τ] {v : τ → S} (n : ∀ i, v i ≠ 0) (γ : τ → ℕ) (g P J : S) {θ : S} (theta_nonvanishing_teichmuller_lift_congruence : θ ≠ 0) (r : ℕ) :
    g / (∏ i, v i) * ∏ i, v i = g ∧ g ^ r * P / (∏ i, v i ^ γ i) * (J / ∏ i, v i) / θ * θ = g ^ r * P / (∏ i, v i ^ (γ i + 1)) * J ∧
      g / (∏ i, v i) * J = g * (J / ∏ i, v i) := by
  refine ⟨div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => n i), ?_, by ring⟩
  simp only [div_mul_cancel₀ _ theta_nonvanishing_teichmuller_lift_congruence, pow_succ, Finset.prod_mul_distrib]
  ring
variable (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ] {u : σ → L} {E : σ → Derivation k L L}
  (f : tangent_space_structure u E) {U : ValuationSubring L} (d : derivation_on_ideal_derivation_extension_algebraic k U) {Θ a b m : L} (h_theta_ne_zero : Θ ≠ 0) (good_subring_from_det_bound : ∀ g, cone_small_valuation E U 1 g 1 → U.valuation g ≤ U.valuation Θ) {n r : ℕ}
  (H : ∀ β ≠ (0 : L), U.valuation a < U.valuation β ^ n ∨ U.valuation a ≤ U.valuation β ^ n ∧ cone_small_valuation E U 1 (b * Θ) (U.valuation β ^ r) →
    cone_small_valuation E U 1 m (U.valuation β))
include height_function_diameter_properties_from_analyticity f d h_theta_ne_zero good_subring_from_det_bound
theorem index_three {β : L} (h_beta_3 : β ≠ 0) (h : cone_small_valuation E U 1 m (U.valuation β)) : U.valuation (m / Θ) ≤ U.valuation β := by
  have p := (Valuation.pos_iff U.valuation).2 h_beta_3
  have := good_subring_from_det_bound _ (((height_function_diameter_properties_from_analyticity k L f.fg σ u E f U d).2.2 _ _ _ h).2.2 β⁻¹ 1 (by rw [map_inv₀, inv_mul_cancel₀ p.ne']))
  rw [map_mul, map_inv₀, inv_mul_le_iff₀ p] at this
  rwa [map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 h_theta_ne_zero)]
include H
theorem box_power {γ : U.ValueGroup} (h_gamma_nonneg : γ ≠ 0) (h : U.valuation a < γ ^ n) : U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_beta_3 := (Valuation.ne_zero_iff _).1 h_gamma_nonneg
  exact index_three height_function_diameter_properties_from_analyticity f d h_theta_ne_zero good_subring_from_det_bound h_beta_3 (H β h_beta_3 (.inl h))
theorem box_scalar_multiple (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (n0 : 0 < n) {γ : U.ValueGroup} (h_gamma_nonneg : γ ≠ 0) (h : U.valuation a ≤ γ ^ n) (h' : U.valuation b ≤ γ ^ r) :
    U.valuation (m / Θ) ≤ γ := by
  obtain ⟨β, rfl⟩ := U.valuation_surjective γ
  have h_beta_3 := (Valuation.ne_zero_iff _).1 h_gamma_nonneg
  obtain ⟨-, large_exponent_constant, degree_formula_local_embedding_approximation⟩ := height_function_diameter_properties_from_analyticity k L f.fg σ u E f U d
  by_cases c : cone_small_valuation E U 1 Θ 1
  · exact index_three height_function_diameter_properties_from_analyticity f d h_theta_ne_zero good_subring_from_det_bound h_beta_3 (H β h_beta_3 (.inr ⟨h, (degree_formula_local_embedding_approximation _ _ _ c).2.2 b _ (by rwa [mul_one])⟩))
  obtain ⟨z, i, monomial_weight, un⟩ := (derivation_valuation_dichotomy k L f.fg σ u E f U d).resolve_left fun x => c (x Θ)
  have p := (Valuation.pos_iff U.valuation).2 un.1
  have q := (Valuation.pos_iff U.valuation).2 h_theta_ne_zero
  have t := H (β / z i) (div_ne_zero h_beta_3 un.1) (.inl (h.trans_lt (pow_lt_pow_left₀ (by
    rw [map_div₀, lt_div_iff₀ p]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 h_gamma_nonneg) un.2.1) zero_le n0.ne')))
  rw [large_exponent_constant z i _ _ _ monomial_weight un, pow_one] at c t
  rw [one_mul, not_le] at c
  have s := un.2.2 (wronskian_det_derivation_valuation_bounds_6 E z / Θ) (by rwa [map_div₀, div_lt_one₀ q])
  rw [map_div₀, div_le_iff₀ q] at s
  rw [map_div₀, div_le_iff₀ q]
  refine (t.trans (mul_le_mul_right s _)).trans_eq ?_
  rw [map_div₀, ← mul_assoc, div_mul_cancel₀ _ p.ne']
end transcendence_main_conjectures.valuation_approx_bounds.C
