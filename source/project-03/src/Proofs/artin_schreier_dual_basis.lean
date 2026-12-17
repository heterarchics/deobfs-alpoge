module
public import Proofs.frobenius_lifting_2

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

variable {p g n n' : ℕ} {ι B S R K : Type} [CommRing B] [CommRing S] [CommRing R] [CommRing K]
  [Algebra B S] [Algebra R K]

private def witt_poly_coefficient_pullback (p : ℕ) (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) (ε : R) (δ' : S → K)
    (b : Fin g) (v : S) : K :=
  algebraMap R K ε * 𝒟.red v ^ (p - 1) * 𝒟.field b (𝒟.red v) + 𝒟.field b (δ' v)

private theorem derivative_structure_zero_parameter [hp : Fact p.Prime] [CharP K p] (h_derivation_rule : derivation_artin_schreier_rule)
    (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) {ε : R} {δ' : S → K}
    (h_delta_prime_bound : p_derivative_structure p 𝒟.red (algebraMap R K ε) δ') (b : Fin g) :
    p_derivative_structure p 𝒟.red 0 (witt_poly_coefficient_pullback p 𝒟 ε δ' b) := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  refine ⟨fun v w => ?_, fun v w => ?_⟩
  · have hc := h_derivation_rule p hp.out R K (𝒟.field b) (𝒟.red v) (𝒟.red w)
    simp only [witt_poly_coefficient_pullback, map_add, h_delta_prime_bound.map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, smul_eq_mul, hc]
    ring
  · have house_pow_le_pow_house : ∀ z : K, 𝒟.field b (z ^ p) = 0 := fun z => by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    simp only [witt_poly_coefficient_pullback, map_mul, h_delta_prime_bound.map_mul, map_add, Derivation.leibniz, house_pow_le_pow_house,
      smul_eq_mul]
    rw [hq, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

private theorem field_element_vanishes_on_base (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (h_delta_prime_bound : ∀ b, δ' (algebraMap B S b) = algebraMap R K (δ b)) (b : Fin g)
    (x : B) : witt_poly_coefficient_pullback p 𝒟 ε δ' b (algebraMap B S x) = 0 := by
  simp [witt_poly_coefficient_pullback, 𝒟.residue_map_coe_eq_residue, h_delta_prime_bound]

private theorem pole_scaled_element_set_membership (𝒟 : geometric_setup_linear_recurrence_and_polynomial_bounds g n n' ι B S R K) {ε : R} {δ : B → R}
    {δ' : S → K} (h_delta_prime_bound : 𝒟.reduction_compatibility_descent_data_morphisms_pole_submodules p ε δ δ') (b : Fin g) (c : ι) {v : S}
    (boolean_component_weight : v ∈ 𝒟.jacobian_alg_hom c) : 𝒟.pole c ^ n' * witt_poly_coefficient_pullback p 𝒟 ε δ' b v ∈ 𝒟.adjoin_subalgebra c := by
  have hx := 𝒟.red_in_teichmuller_prod c v boolean_component_weight
  rw [witt_poly_coefficient_pullback, mul_add]
  exact add_mem (mul_mem (pow_mem (𝒟.in_O c) _) (mul_mem (mul_mem
    (Subalgebra.algebraMap_mem _ ε) (pow_mem hx _)) (𝒟.field_preserves_product b c _ hx)))
    (𝒟.field_preserves_pole_bound b c (h_delta_prime_bound.pole_mul_in_tichmuller c v boolean_component_weight))

theorem dual_basis_implication_main : dual_basis_implication := by
  intro h_derivation_rule exp_nilpotent_intertiner p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 ε δ δ' h_delta_prime_bound
  choose γ hγ h_matrix_identity_2 using fun b => exp_nilpotent_intertiner p g n n' ι B S R K K 𝒟 𝒟.red
    (witt_poly_coefficient_pullback p 𝒟 ε δ' b) (derivative_structure_zero_parameter h_derivation_rule 𝒟 h_delta_prime_bound.p_derivative_structure_2 b)
    (field_element_vanishes_on_base 𝒟 h_delta_prime_bound.map_algebraMap b)
  have hmem : ∀ a b, γ b a ∈ 𝒟.degree_submodule n' := fun a b c => by
    obtain ⟨m, u, v, huv, hsum⟩ := 𝒟.dual c a
    rw [h_matrix_identity_2 b a m u v hsum, Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [mul_left_comm]
    exact mul_mem (pow_mem (𝒟.red_in_teichmuller_prod c _ (huv i).1) p)
      (pole_scaled_element_set_membership 𝒟 h_delta_prime_bound b c (huv i).2)
  refine ⟨fun a => ⟨fun b => γ b a, fun b _ => hmem a b⟩, δ', h_delta_prime_bound, fun v b => ?_⟩
  refine (hγ b v).trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [𝒟.field_red_commutes]

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
