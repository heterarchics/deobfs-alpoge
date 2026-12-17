import Proofs.height_bound_nullstellensatz
import Proofs.height_log_height_bound
import Proofs.homogeneous_poly_height_bound
set_option autoImplicit false

attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

namespace parametrization_bound_main_framework.diophantine_log_height_bounds
end parametrization_bound_main_framework.diophantine_log_height_bounds
namespace effective_nullstellensatz_2.diophantine_log_height_bounds
open parametrization_bound_main_framework parametrization_bound_main_framework.diophantine_log_height_bounds
variable [height_bound_class]
open MvPolynomial Height Matrix
open E291425 (dual_algebraic_closure_Q)
noncomputable section

theorem ideal_containment_preserved_under_scaling {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) dual_algebraic_closure_Q)) (hI : reduction_valuation_roth.Hom I)
    (x : Fin (M + 1) → dual_algebraic_closure_Q) (t : dual_algebraic_closure_Q) (h : I ≤ reduction_valuation_roth.witt_ideal dual_algebraic_closure_Q x) : I ≤ reduction_valuation_roth.witt_ideal dual_algebraic_closure_Q (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [reduction_valuation_roth.witt_ideal, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [reduction_valuation_roth.witt_ideal, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem normalized_sequence_has_mean_property {M : ℕ} (r : Fin (M + 1) → carrier_type) (j : Fin (M + 1)) :
    effective_nullstellensatz_2.M.ge_pow_two (height_chain_conjectures.log_house r) (fun i => r i / r j) := fun i => log_height_division_bound r i j

theorem lo_le_p_mul_lo {ι : Type} {U V : ℝ} {q : ι → carrier_type} (h : effective_nullstellensatz_2.M.ge_pow_two U q) (hUV : U ≤ V) : effective_nullstellensatz_2.M.ge_pow_two V q := by
  intro i
  exact (h i).trans hUV

theorem scaled_y0 : effective_nullstellensatz_2.M.local_meromorphic_solution := by
  intro M κ δ D k G h_theta_param ideal_restriction U ideal_restriction_norm_bound H hH
  have := h_theta_param.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := h_theta_param.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, next_witness⟩ := h_theta_param.next (l := 1) (D.P_monotone_decreasing (by omega) hxP)
  have hxU := ideal_restriction_norm_bound x (D.P_monotone_decreasing (by omega) hxP)
  have hyU := ideal_restriction_norm_bound _ next_witness
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, fr_implies_property, -⟩ := next_witness
  choose q hq using hxq
  choose q' hq' using fr_implies_property
  have ex : x = algebraMap carrier_type dual_algebraic_closure_Q ∘ q := funext hq
  have eval_mv_poly_map : c • transcendence_bounded_freeness.primrec_fst_of_tuple D.F x = algebraMap carrier_type dual_algebraic_closure_Q ∘ q' := funext hq'
  rw [ex, hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding] at hxU
  rw [eval_mv_poly_map, hilbert_function_degree_bounds.C.jacobian_nonvanishing_height_bounds.norm_compatible_with_embedding] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : carrier_type) : dual_algebraic_closure_Q) ≠ 0 := cast_ne_zero_2 hm
  have h_q_ne_zero_4 : ((q' m' : carrier_type) : dual_algebraic_closure_Q) ≠ 0 := cast_ne_zero_2 hm'
  have height_of_finite_family_nonneg : ((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ≠ 0 := inv_ne_zero hm0
  have int_mv_polynomial_eval : (fun i => ((q i / q m : carrier_type) : dual_algebraic_closure_Q)) = ((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, division_cast_commutes, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : carrier_type) : dual_algebraic_closure_Q), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [int_mv_polynomial_eval]; exact ideal_containment_preserved_under_scaling D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ)⁻¹ * ((q' m' : carrier_type) : dual_algebraic_closure_Q)⁻¹,
      lo_le_p_mul_lo (normalized_sequence_has_mean_property q m) hxU, lo_le_p_mul_lo (normalized_sequence_has_mean_property q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg))) (inv_ne_zero h_q_ne_zero_4), rfl, ?_⟩
    funext j
    dsimp only
    have happ : transcendence_bounded_freeness.primrec_fst_of_tuple D.F (((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ • x) j =
        ((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ * transcendence_bounded_freeness.primrec_fst_of_tuple D.F x j := E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 (D.map_field_element j) _ x
    have h_rxj_in_o : c * transcendence_bounded_freeness.primrec_fst_of_tuple D.F x j = ((q' j : carrier_type) : dual_algebraic_closure_Q) := hq' j
    have htd : ((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ height_of_finite_family_nonneg
    rw [int_mv_polynomial_eval, Pi.smul_apply, smul_eq_mul, happ, division_cast_commutes, div_eq_mul_inv, ← h_rxj_in_o]
    rw [show c * (((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ)⁻¹ * ((q' m' : carrier_type) : dual_algebraic_closure_Q)⁻¹ *
        (((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ * transcendence_bounded_freeness.primrec_fst_of_tuple D.F x j) = c * transcendence_bounded_freeness.primrec_fst_of_tuple D.F x j * ((q' m' : carrier_type) : dual_algebraic_closure_Q)⁻¹ *
        ((((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ) * (((q m : carrier_type) : dual_algebraic_closure_Q)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [int_mv_polynomial_eval, height_chain_conjectures.eval_smul_homogeneous_height_chain_conjectures he]
    exact mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) hxH

end
end effective_nullstellensatz_2.diophantine_log_height_bounds

