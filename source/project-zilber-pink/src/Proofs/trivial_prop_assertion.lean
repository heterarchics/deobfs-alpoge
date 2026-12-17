import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y b : vec_2 D.n ℝ} {w : vec_2 D.n ℂ}

theorem trivial_prop_assertion : N.step_two_vanishing_transfer := fun D ι _ e t y h o' embed_to_r_vector => by
  have p := X_mem_domain_of_L h
  have o : sl2_triple_structure_simultaneous_diagonalization_lie D.L y e := ⟨o'.mapped_G_satisfies_condition, o'.def_complement_element, o'.sl2⟩
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie p) ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (e := e) p fun i => Real.log (t i)).sym p)
  have a := o.primrec_fst_of_tuple p _ c Real.exp
  have q := eigenvalue_I_of_ad_plus_I_v (map_compatibility_x p (weighted_sum_satisfies_condition_simultaneous_diagonalization_lie p _) (weighted_sum_satisfies_condition_simultaneous_diagonalization_lie p fun i => -(t i - 1)) (o.h_lift_zmod p (fun i => Real.log (t i)) _))
  have m := exp_ad_preserves_set (lattice_reindexing_linear_maps D.L y e fun i => Real.log (t i)) h
  simp only [← (ex_eq_ad_exp c).1, Real.exp_neg, Real.exp_log (embed_to_r_vector _), Real.exp_zero, one_smul] at a
  have a' : y + ∑ i, ((t i - 1) • e i + ((t i)⁻¹ - 1) • N.coefficient_true_branch D y *ᵥ e i) = exp (ad D.L ℝ (lattice_reindexing_linear_maps D.L y e fun i => Real.log (t i))) *ᵥ y := by
    rw [a, y0_in_domain_X, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.coefficient_true_branch D y = left_mult_conjugation D.L y from rfl]; module)
  have n1 : ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ y = -lattice_reindexing_linear_maps D.L y e fun i => -(t i - 1) := by
    rw [ad_finset_sum, sum_mulVec, lattice_reindexing_linear_maps, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := o.def_complement_element i
    rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_sub, mulVec_sum, sum_eq_single i (fun j _ d => by rw [mulVec_add, (o.mapped_G_satisfies_condition i j).1, (o.mapped_G_satisfies_condition i j).2 d.symm, add_zero])
      (by simp), mulVec_add, (o.mapped_G_satisfies_condition i i).1, zero_add, neg_eq_zero, sub_eq_zero] at this
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, this, construct_H_from_e]; module
  have shift_two := congrArg (real_to_complex_linear_map_simultaneous_diagonalization_lie _) (show exp (ad D.L ℝ (lattice_reindexing_linear_maps D.L y e fun i => Real.log (t i))) *ᵥ y - y + (2 : ℝ)⁻¹ •
      ad D.L ℝ (∑ i, (-2 * (t i - 1)) • e i) *ᵥ -(lattice_reindexing_linear_maps D.L y e fun i => -(t i - 1)) =
      ad D.L ℝ (exp (ad D.L ℝ (lattice_reindexing_linear_maps D.L y e fun i => Real.log (t i))) *ᵥ y) *ᵥ lattice_reindexing_linear_maps D.L y e fun i => -(t i - 1) by
    nth_rw 1 [← a']
    rw [mulVec_neg, ← ad_antisymmetric_simultaneous_diagonalization_lie, ad_antisymmetric_simultaneous_diagonalization_lie (exp _ *ᵥ y), a, add_sub_cancel_left]
    simp only [mulVec_add, mulVec_sum, mulVec_smul, o.weighted_ad_eigenvalue, o.unit_factor_of_two p, o.h_nonzero p, zero_smul, zero_add, smul_sum, ← sum_add_distrib,
      ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show N.coefficient_true_branch D y = left_mult_conjugation D.L y from rfl]
    linear_combination (norm := module) mul_inv_cancel₀ (embed_to_r_vector i).ne' • left_mult_conjugation D.L y *ᵥ e i)
  rw [a']
  refine ⟨m, ?_⟩
  convert (eigenvector_pm_and q).2 <;>
  · rw [data_bundle_almost_complex_lattice_automorphic.e2, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_pow, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec,
      one_mulVec, ← data_bundle_almost_complex_lattice_automorphic.embed_right_real, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie, n1, I_sq]
    simp only [eq_real_to_complex, ← shift_two, map_add, map_sub, map_smul, map_neg, ← Complex.coe_smul]
    push_cast
    module

end almost_complex_lattice_automorphic.L
