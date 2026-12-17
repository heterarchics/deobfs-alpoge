import Proofs.eigenspace_integral_lift
import Proofs.bounded_field_degree_2
import Proofs.p_adic_condition_levels
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.H
open Polynomial Finset Matrix data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L
variable {n : ℕ} {L : structure_alt_jac n} {S : Finset ℂ} {P : ℚ[X]}
theorem principal_generator_and_unit_eigenvalue_implies_integral_denominator (sp : expressible_by_small_shifted_circuit.uniqueness_via_bilinear_form) (property_N : expressible_by_small_shifted_circuit.unit_eigenvalue_condition) : condition_level_1_integral_denominator := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' max_bound_bounded_arithmetic_instances_3_2 h₀ h ⟨triangular_action_conditions, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, is_toroidal_homomorphism D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ exists_root_at_places δ, ‖b‖ = 1 := fun δ h =>
    have := property_N D x max_bound_bounded_arithmetic_instances_3_2.1.1 δ h.1.1 h.2.1 ((real_span_le_iff (W := LinearMap.eqLocus (toLin' (map_to_real_x δ)) LinearMap.id)).2
      (fun a m => (coe_matrix_vecMul_commute δ a).trans (congrArg int_to_rat_coe (h.2.2 a m))) max_bound_bounded_arithmetic_instances_3_2.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨hom_zero_case _, mem_complex_roots_iff_minpoly_root.1 m⟩)⟩
  have submatrix_2 : ∀ {g : sq_matrix D.n ℚ} {v : vec_2 D.n ℂ} {b : ℂ} (N : ℕ), mod_p_ring_hom ℂ g *ᵥ v = b • v → mod_p_ring_hom ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, choice_q_H_pi_bound⟩ := tensor_balance_indicator_extended s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun height_bound_implications i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (complex_roots_split_minpoly s).den of_lb_and complex_roots_finite (R := N) complex_roots_card_le_dim triangular_action_conditions (fun i j => by
    have := congrArg (fun B : sq_matrix D.n ℚ => (B i j : ℂ)) hA
    simp only [frobenius_lift_framework.map_int_to_rat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ integer_is_integral_matrix_eigenvalue_integrality _) fun b m => by
      obtain ⟨v, v0, e⟩ := root_gives_eigenvector m
      exact ⟨factorial_scalar_matrix_integral (hA ▸ matrix_entry_is_integral A) (submatrix_2 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x max_bound_bounded_arithmetic_instances_3_2
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ exists_root_at_places δ₀, ∃ a : ℂ, inductive_closure_under_ad (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, mod_p_ring_hom ℂ δ₀ *ᵥ v = b • v → mod_p_ring_hom ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := choice_q_H_pi_bound δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := root_gives_eigenvector m
    exact ⟨r, factorial_scalar_matrix_integral i (submatrix_2 N' (hr v e)) v0, (a δ h).2 r ((complex_roots_split_minpoly (a δ h).1).lift_zero_mem (hr v e) v0), hr⟩
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => submatrix_2 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => submatrix_2 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 height_bound_implications, h.2.1, of Z, of Z', Matrix.ext fun i j => (one_point_weighted_sum_probabilistic_independence_bounds i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.H
