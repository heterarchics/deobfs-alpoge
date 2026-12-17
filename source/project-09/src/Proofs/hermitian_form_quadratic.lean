import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.hermitian_form_quadratic

open bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

def hermitian_form_from_quadratic (q : complex_vector_main_multivariable_approximation N → ℝ) (j k : Fin N) : ℂ :=
  ((q (standard_basis_vector_main_multivariable_approximation j + standard_basis_vector_main_multivariable_approximation k) - q (standard_basis_vector_main_multivariable_approximation j - standard_basis_vector_main_multivariable_approximation k) : ℝ) : ℂ) / 4 -
    I * ((q (standard_basis_vector_main_multivariable_approximation j + I • standard_basis_vector_main_multivariable_approximation k) - q (standard_basis_vector_main_multivariable_approximation j - I • standard_basis_vector_main_multivariable_approximation k) : ℝ) : ℂ) / 4

theorem hermitian_matrix_reconstruction {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    Matrix.of (hermitian_form_from_quadratic fun V => product_upper_set A V) = A := by
  have key : ∀ w : complex_vector_main_multivariable_approximation N, ((product_upper_set A w : ℝ) : ℂ) = star w ⬝ᵥ A.mulVec w := by
    intro w
    apply Complex.ext
    · simp [product_upper_set]
    · simpa [product_upper_set] using (hA.im_star_dotProduct_mulVec_self w).symm
  ext j k
  simp only [Matrix.of_apply, hermitian_form_from_quadratic, Complex.ofReal_sub, key]
  simp [standard_basis_vector_main_multivariable_approximation, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct, sub_dotProduct]
  ring_nf
  rw [I_sq]
  ring

private lemma smooth_2 : ContDiff ℝ 2 (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private lemma norm_pos_on_sphere {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) : 0 < squared_norm_sum_main_multivariable_approximation y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

theorem hermitian_matrix_existence (hL : second_derivative_axioms) (h_weight_bound_3 : weight_bound_properties) (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {y : complex_vector_main_multivariable_approximation N} (hy : y ∈ C.cone_set) :
    ∃ A : Matrix (Fin N) (Fin N) ℂ, A.IsHermitian ∧ ∀ V, C.submodule_x δ φ y V = product_upper_set A V := by
  have hy0 : y ≠ 0 := hy.1
  obtain ⟨F, hF, chosen_property⟩ := hL.1 N (fun z => Real.log (squared_norm_sum_main_multivariable_approximation z)) y
    (smooth_2.contDiffAt.log (norm_pos_on_sphere hy0).ne')
  obtain ⟨L, h_l_bound, h_l_exists_2⟩ := hL.1 N φ y
    ((hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy0)).of_le (by norm_num))
  have hK : (Matrix.of (C.cone_connection_matrix y)).IsHermitian := (C.valuation_membership_property_perturbed_var_map_bounds.2.1 y hy).1.isHermitian
  refine ⟨(1 + δ) • Matrix.of (C.cone_connection_matrix y) - ((n : ℝ) + 1 - δ) • F + L,
    ((hK.smul (IsSelfAdjoint.all _)).sub (hF.smul (IsSelfAdjoint.all _))).add h_l_bound, fun V => ?_⟩
  rw [cone_with_dual_gauss_kernel.submodule_x, ← (((h_weight_bound_3 N 0).2 y hy0).2 V).1, chosen_property, h_l_exists_2]
  simp only [product_upper_set, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, Complex.add_re, Complex.sub_re, Complex.smul_re, smul_eq_mul]

theorem hermitian_form_continuous (C : cone_with_dual_gauss_kernel N n) (δ : ℝ) {φ : complex_vector_main_multivariable_approximation N → ℝ} (hφ : smooth_scale_invariant φ) (V : complex_vector_main_multivariable_approximation N) :
    ContinuousOn (fun y => C.submodule_x δ φ y V) C.cone_set := by
  have hsub : C.cone_set ⊆ {0}ᶜ := fun y hy => hy.1
  have hg : ∀ i j, ContinuousOn (fun y => C.cone_connection_matrix y i j) C.cone_set := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn C.valuation_membership_property_perturbed_var_map_bounds.1)
  have hK : ContinuousOn (fun y => product_upper_set (Matrix.of (C.cone_connection_matrix y)) V) C.cone_set := by
    unfold product_upper_set Matrix.mulVec dotProduct
    simp only [Matrix.of_apply]
    fun_prop (disch := assumption)
  have hn : Continuous (squared_norm_sum_main_multivariable_approximation : complex_vector_main_multivariable_approximation N → ℝ) := smooth_2.continuous
  have hF : ContinuousOn (fun y => normalized_schur_complement y V) C.cone_set := by
    unfold normalized_schur_complement
    refine ContinuousOn.div (by unfold dotProduct; fun_prop) (by fun_prop) fun y hy => ?_
    exact pow_ne_zero 2 (norm_pos_on_sphere hy.1).ne'
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    (hφ.1.fderiv_of_isOpen isOpen_compl_singleton (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  have hl : ContinuousOn (fun y => complex_hessian_quadratic_form_main_multivariable_approximation φ y V) C.cone_set := by
    unfold complex_hessian_quadratic_form_main_multivariable_approximation
    refine (ContinuousOn.div_const ?_ _).mono hsub
    exact ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const).add
      ((hD.clm_apply continuousOn_const).clm_apply continuousOn_const)
  unfold cone_with_dual_gauss_kernel.submodule_x
  exact ((continuousOn_const.mul hK).sub (continuousOn_const.mul hF)).add hl

end bounded_height_framework.main_multivariable_approximation.hermitian_form_quadratic
