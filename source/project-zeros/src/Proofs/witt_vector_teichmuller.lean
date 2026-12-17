module

public import Proofs.witt_vector_teichmuller_axioms
public import Proofs.probabilistic_independence

@[expose] public section

open scoped NNReal
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant spectral_character_approximation.witt_vector_p_adic_framework

namespace teichmuller_unit_factorization

variable {p : ℕ} [Fact p.Prime]

theorem p_divides_zero_coeff_witt_vector {x : witt_vector_over_Zp p} (hx : x.coeff 0 = 0) : (p : witt_vector_over_Zp p) ∣ x := by
  have existence_of_differentiable_determinant_function : x ∈ RingHom.ker (WittVector.constantCoeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at existence_of_differentiable_determinant_function

def witt_vector_unit_to_ring_unit {u : witt_vector_over_Zp p} (hu : IsUnit u) : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ :=
  (hu.map (WittVector.constantCoeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).unit

theorem witt_vector_unit_coe_eq_coeff_zero {u : witt_vector_over_Zp p} (hu : IsUnit u) : (witt_vector_unit_to_ring_unit hu : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) = u.coeff 0 := by
  simp [witt_vector_unit_to_ring_unit, WittVector.constantCoeff_apply]

def teichmuller_unit_complement {u : witt_vector_over_Zp p} (hu : IsUnit u) : witt_vector_over_Zp p :=
  WittVector.teichmuller p (((witt_vector_unit_to_ring_unit hu)⁻¹ : (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * u

theorem teichmuller_unit_factorization_2 {u : witt_vector_over_Zp p} (hu : IsUnit u) :
    WittVector.teichmuller p (witt_vector_unit_to_ring_unit hu : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) * teichmuller_unit_complement hu = u := by
  rw [teichmuller_unit_complement, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem teichmuller_complement_coeff_zero {u : witt_vector_over_Zp p} (hu : IsUnit u) : (teichmuller_unit_complement hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, teichmuller_unit_complement, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← witt_vector_unit_coe_eq_coeff_zero hu, Units.inv_mul]

theorem teichmuller_complement_congruent_one {u : witt_vector_over_Zp p} (hu : IsUnit u) : (p : witt_vector_over_Zp p) ∣ teichmuller_unit_complement hu - 1 := by
  apply p_divides_zero_coeff_witt_vector
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply, teichmuller_complement_coeff_zero, sub_self]

theorem teichmuller_complement_is_unit {u : witt_vector_over_Zp p} (hu : IsUnit u) : IsUnit (teichmuller_unit_complement hu) :=
  ((witt_vector_unit_to_ring_unit hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem diagonal_preserves_unimodular {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → witt_vector_over_Zp p}
    (boolean_component_weight : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (witt_vector_over_Zp p)} (hw : matrix_linear_independent w) : matrix_linear_independent (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul, WittVector.constantCoeff_apply, boolean_component_weight, one_mul,
      WittVector.constantCoeff_apply]
  unfold matrix_linear_independent
  rw [hrows]
  exact hw

end teichmuller_unit_factorization

open teichmuller_unit_factorization in
theorem witt_unit_decomposition_bundle_witt_vector_teichmuller_main_properties : teichmuller_unit_factorization := by
  intro h_intro_8 valuation_shift h_intro_12 h_identity_fixes_period p _ _ W n ζ ξ κ hn hp2 hex h_g_d_c hT A σ _ _ _ Z w a u one_point_weighted_sum_probabilistic_independence_bounds hw hu
  classical
  set t : σ → (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ := fun α => witt_vector_unit_to_ring_unit (hu α)
  set v : σ → witt_vector_over_Zp p := fun α => teichmuller_unit_complement (hu α)
  have h_matrix_def_2 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) * (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc, teichmuller_unit_factorization_2]
  have h_nu_det_bounded : IsUnit (Matrix.diagonal fun α => WittVector.teichmuller p (t α : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have diag_det_is_unit : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => teichmuller_complement_is_unit (hu α)
  rw [h_matrix_def_2, valuation_shift h_intro_8 p W n ζ ξ κ hn hp2 hex h_g_d_c hT _ a h_nu_det_bounded
      (fun E hE => h_intro_12 h_intro_8 p W n ζ ξ κ hn hp2 hex h_g_d_c hT E a t hE) Z _ one_point_weighted_sum_probabilistic_independence_bounds
      (diagonal_preserves_unimodular (fun α => teichmuller_complement_coeff_zero (hu α)) hw),
    valuation_shift h_intro_8 p W n ζ ξ κ hn hp2 hex h_g_d_c hT _ a diag_det_is_unit
      (fun E hE => h_identity_fixes_period h_intro_8 p W n ζ ξ κ hn hp2 hex h_g_d_c hT E a v hE fun α => teichmuller_complement_congruent_one (hu α)) Z w one_point_weighted_sum_probabilistic_independence_bounds hw]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
