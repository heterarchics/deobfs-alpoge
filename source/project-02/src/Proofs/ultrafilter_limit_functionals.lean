module

public import Proofs.mass_distribution_step_fn
import Proofs.lattice_val_measure

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
universe u

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {I : Finset N} {x : path_2 N}

private theorem nonneg_ultrafilter_limit_functionals_2 (I : Finset N) (Y : tree_node_tree_pullback_submodule N) : 0 ≤ transition_coefficient_transition_coefficients I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (by exact_mod_cast Finset.dens_le_one))

private theorem self_inner_nonneg (I : Finset N) (x : path_2 N) : 0 ≤ path_2.step_repr_inner_product_formula I x x :=
  intervalIntegral.integral_nonneg (nonneg_ultrafilter_limit_functionals_2 _ _) fun _ _ => mul_self_nonneg _

omit [DecidableEq N] in
private theorem coupling_reflexive (h : x.is_valid_path I) : path_2.comparable_admissible_path_inner_product I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun e => sup_le_sup_right (h.mono e) _) fun e => sup_le_sup_right (h.mono e) _⟩

theorem field_elem_zero {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {Q : path_2 N → Prop} {F : path_2 N → M.F}
    (h : intersection_formula Q F) (hx : Q x) (hI : x.is_valid_path I) : (F x).step_mean = 0 := by
  set p := √(path_2.step_repr_inner_product_formula I x x)
  have sq : p ^ 2 = path_2.step_repr_inner_product_formula I x x := Real.sq_sqrt (self_inner_nonneg I x)
  have law : (F x).C_measure_equals = (gaussianReal 0 1).map fun z => p * z := step_function_structure_entropy_decomposition_determinant.unique_by_step _ fun a => by
    have corner := h I x x hx hx (coupling_reflexive hI) p p 0 sq (by rw [← sq, pow_two]) (by simp [sq]) a a
    have quadratic_poly_def : {z : ℝ × ℝ | a ≤ p * z.1 ∧ a ≤ p * z.1 + 0 * z.2} = {z | a ≤ p * z} ×ˢ Set.univ := by
      ext
      simp
    rw [inf_idem, bivariate_gaussian_probability, quadratic_poly_def, measureReal_prod_prod, probReal_univ, mul_one] at corner
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, finite_strict_complete_distance.val_unfold, corner]
    rfl
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, law, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal, mul_zero]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.ultrafilter_limit_functionals
