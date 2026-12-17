module

public import Proofs.quadrant_measure_gaussian
public import Proofs.joint_measure_shifts

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space

theorem invariant_of_pqr {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) :
    bivariate_gaussian_probability p q r a b = bivariate_gaussian_probability p' q' r' a b := by
  rw [← Ici_measure_formula, ← Ici_measure_formula, bivariate_measure_uniqueness_from_mgf (gaussian_bivariate_mgf_integrable p q r)
    (gaussian_bivariate_mgf_integrable p' q' r') fun s _ t _ => ?_]
  have e : (s * p + t * q) ^ 2 + (t * r) ^ 2 = (s * p' + t * q') ^ 2 + (t * r') ^ 2 := by
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [gaussian_bivariate_mgf_formula, gaussian_bivariate_mgf_formula, e]

theorem integral_first_coord_squared (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂gaussian_triangular_measure p q r = p ^ 2 := by
  have h := linear_transform_gaussian_integral p 0 0 (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [difference_second_moment] at h
  simpa [linear_transform_gaussian_integral p q r (f := fun z => z.1 ^ 2) (by fun_prop)] using h.symm

theorem integral_second_coord_squared (p q r : ℝ) :
    ∫ z, z.2 ^ 2 ∂gaussian_triangular_measure p q r = q ^ 2 + r ^ 2 := by
  have h := linear_transform_gaussian_integral 0 q r (f := fun z => (z.1 - z.2) ^ 2) (by fun_prop)
  rw [difference_second_moment] at h
  simpa [linear_transform_gaussian_integral p q r (f := fun z => z.2 ^ 2) (by fun_prop), ← neg_add_rev, neg_sq]
    using h.symm

theorem step_function_structure_entropy_decomposition_determinant.lattice_step_inner_product_relations {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariate_gaussian_probability p q r a b) :
    p_adic_norm_formula x ^ 2 = p ^ 2 ∧ fin_sum_inclusion x y = p * q ∧ p_adic_norm_formula y ^ 2 = q ^ 2 + r ^ 2 := by
  have analyticity_hyp_2 := joint_measure_uniqueness x y fun a b => (Ici_measure_formula p q r a b).trans (h a b).symm
  have hx : p_adic_norm_formula x ^ 2 = p ^ 2 := by
    rw [second_moment_as_integral, ← joint_measure_fst_marginal_eq x y, integral_map (by fun_prop) (by fun_prop), analyticity_hyp_2,
      integral_first_coord_squared]
  have hy : p_adic_norm_formula y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [second_moment_as_integral, ← product_measure_snd_eq_second x y, integral_map (by fun_prop) (by fun_prop), analyticity_hyp_2,
      integral_second_coord_squared]
  refine ⟨hx, ?_, hy⟩
  rw [normed_smul_metric_space.fin_sum_inclusion, hx, hy, integral_distance_squared_formula, analyticity_hyp_2, difference_second_moment]
  ring

end entropy_decomposition_determinant
