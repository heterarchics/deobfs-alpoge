import Proofs.cone_bound_implication_chain

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.gram_determinant.homogeneous_scaling_homogeneity

open bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

variable {N n : ℕ}

lemma eval_homogeneous_scalar_mul_gaussian_theta_transformations {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : complex_vector_main_multivariable_approximation N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma poly_eval_smul_linear {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) (a : ℂ)
    (c : complex_vector_main_multivariable_approximation R) : eval_polynomial_family σ y (a • c) = a • eval_polynomial_family σ y c := by
  funext l
  simp only [eval_polynomial_family, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma compose_linear_in_sum {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) {ι : Type}
    (s : Finset ι) (c : ι → complex_vector_main_multivariable_approximation R) : eval_polynomial_family σ y (∑ i ∈ s, c i) = ∑ i ∈ s, eval_polynomial_family σ y (c i) := by
  funext l
  simp only [eval_polynomial_family, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma compose_homogeneous_scaling {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation R) :
    eval_polynomial_family σ (a • y) c = a ^ d • eval_polynomial_family σ y c := by
  funext l
  simp only [eval_polynomial_family, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, eval_homogeneous_scalar_mul_gaussian_theta_transformations (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma pair_field_scaled_homogeneity (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : complex_vector_main_multivariable_approximation N) (c : complex_vector_main_multivariable_approximation C.R) :
    eval_polynomial_family C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • eval_polynomial_family C.field y c := by
  rw [poly_eval_smul_linear, compose_homogeneous_scaling C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma mu_map_smul (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : complex_vector_main_multivariable_approximation N) (c : Fin n → complex_vector_main_multivariable_approximation C.R) :
    C.eval_variable_type (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.eval_variable_type y c := by
  have ratio_le_sum_cross : ∀ d, eval_polynomial_family C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • eval_polynomial_family C.value y d := by
    intro d
    rw [poly_eval_smul_linear, compose_homogeneous_scaling C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.eval_variable_type, eval_homogeneous_scalar_mul_gaussian_theta_transformations (C.degrees.2.2 l)]
  · simp only [Pair.eval_variable_type, Fin.cons_succ, Pi.smul_apply]
    rw [ratio_le_sum_cross]
    rfl

lemma pair_preserved_under_scaling (hC : homogeneous_fiber_properties) {C : Pair N n} {y : complex_vector_main_multivariable_approximation N}
    {c : Fin n → complex_vector_main_multivariable_approximation C.R} {a : ℂ} (ha : a ≠ 0) (h : C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 y c) :
    C.dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [mu_map_smul C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma compose_continuous {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : complex_vector_main_multivariable_approximation R) :
    Continuous fun z : complex_vector_main_multivariable_approximation N => eval_polynomial_family σ z b := by
  refine continuous_pi fun l => ?_
  simp only [eval_polynomial_family]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma pair_continuous (C : Pair N n) (c : Fin n → complex_vector_main_multivariable_approximation C.R) :
    Continuous fun z : complex_vector_main_multivariable_approximation N => C.eval_variable_type z c := by
  unfold Pair.eval_variable_type
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => compose_continuous _ _)

lemma vandermonde_smul_C (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (a : ℂ) (V : complex_vector_main_multivariable_approximation N) :
    C.eval_2 δ φ y (a • V) = ‖a‖ ^ 2 * C.eval_2 δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [product_upper_set, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma vanishes_on_direction (hF : hermitian_metric_and_integral_formula) {C : kahler_pair N n} {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.matrix_factorization_consequence) (a : ℂ) : C.eval_2 δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using vandermonde_smul_C hF (δ := δ) hφ hy 0 0

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.smooth_approximation_tools_2.gram_determinant.homogeneous_scaling_homogeneity
