module

public import Proofs.mass_distribution_step_fn
import Proofs.lattice_valuation_measure

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x : path_x N}

private theorem weight_nonneg_entropy_decomposition_determinant (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : 0 ≤ matrix_eq_entrywise I Y := by
  unfold matrix_eq_entrywise
  refine Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) ?_)
  exact_mod_cast Finset.dens_le_one

private theorem self_inner_nonneg (I : Finset N) (x : path_x N) :
    0 ≤ path_x.pairing_formula_via_coefficients I x x :=
  intervalIntegral.integral_nonneg (weight_nonneg_entropy_decomposition_determinant I _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem implies_refl_public (h : x.is_valid_path I) : path_x.comparable_admissible_path_inner_product I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun st => sup_le_sup_right (h.mono st) _)
    fun existence_of_torsion_free_subalgebra => sup_le_sup_right (h.mono existence_of_torsion_free_subalgebra) _⟩

theorem vanishing_on_isotropic {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {Q : path_x N → Prop}
    {F : path_x N → M.F}
    (h : intersection_formula Q F) (hx : Q x) (hI : x.is_valid_path I) : (F x).step_mean = 0 := by
  set p := √(path_x.pairing_formula_via_coefficients I x x)
  have hp : p ^ 2 = path_x.pairing_formula_via_coefficients I x x := Real.sq_sqrt (self_inner_nonneg I x)
  have hc := h I x x hx hx (implies_refl_public hI) p p 0 hp (by rw [← sq, hp]) (by simpa using hp)
  have analyticity_hyp_2 : (F x).measure_m_equals_opaque_constant = (gaussianReal 0 1).map (p * ·) := by
    refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
    have e := hc a a
    rw [inf_idem] at e
    have hs : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} =
        ((p * ·) ⁻¹' Set.Ici a) ×ˢ Set.univ := by
      ext; simp
    rw [finite_strict_complete_distance.val_unfold, e, bivariate_gaussian_probability, hs, measureReal_prod_prod,
      map_measureReal_apply (measurable_const_mul p) measurableSet_Ici]
    simp
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, analyticity_hyp_2, gaussianReal_map_const_mul, integral_id_gaussianReal, mul_zero]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
