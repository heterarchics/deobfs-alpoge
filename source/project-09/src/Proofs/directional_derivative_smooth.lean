import Proofs.viscosity_solution_equiv
import Proofs.smooth_compensation_identity
import Proofs.directional_derivative_symmetry
import Proofs.complex_linear_decomposition

noncomputable section

open MeasureTheory Complex ComplexConjugate
open scoped ContDiff
open bounded_height_framework.main_multivariable_approximation.compensation_identity bounded_height_framework.main_multivariable_approximation.directional_derivative_properties bounded_height_framework.main_multivariable_approximation.complex_linear_decomposition

namespace bounded_height_framework.main_multivariable_approximation

variable {n : ℕ}

private theorem contdiff_of_directional_derivative {g : complex_vector_main_multivariable_approximation n → ℂ} (hg : ContDiff ℝ ∞ g) (u : complex_vector_main_multivariable_approximation n) :
    ContDiff ℝ ∞ (fun z => complex_anti_holomorphic_derivative g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold complex_anti_holomorphic_derivative
  exact ((h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem contdiff_of_second_directional_derivative {g : complex_vector_main_multivariable_approximation n → ℂ} (hg : ContDiff ℝ ∞ g) (u : complex_vector_main_multivariable_approximation n) :
    ContDiff ℝ ∞ (fun z => complex_holomorphic_derivative g z u) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  unfold complex_holomorphic_derivative
  exact ((h.clm_apply contDiff_const).add (contDiff_const.mul (h.clm_apply contDiff_const))).div_const 2

private theorem fderiv_zero_outside_support {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hy : y ∉ tsupport g) :
    fderiv ℝ g y = 0 := by
  by_contra h
  exact hy (support_fderiv_subset ℝ h)

private theorem directional_derivative_zero_outside_support {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hy : y ∉ tsupport g) (u : complex_vector_main_multivariable_approximation n) :
    complex_anti_holomorphic_derivative g y u = 0 := by
  simp [complex_anti_holomorphic_derivative, fderiv_zero_outside_support hy]

private theorem second_directional_derivative_zero_outside_support {g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (hy : y ∉ tsupport g) (u : complex_vector_main_multivariable_approximation n) :
    complex_holomorphic_derivative g y u = 0 := by
  simp [complex_holomorphic_derivative, fderiv_zero_outside_support hy]

private theorem has_compact_support_of_transformed_g {g : complex_vector_main_multivariable_approximation n → ℂ} (hg : HasCompactSupport g) (u : complex_vector_main_multivariable_approximation n) :
    HasCompactSupport (fun z => complex_holomorphic_derivative g z u) :=
  HasCompactSupport.intro hg fun _ hy => second_directional_derivative_zero_outside_support hy u

private theorem integrable_of_compact_support_continuous {f : complex_vector_main_multivariable_approximation n → ℂ} {K : Set (complex_vector_main_multivariable_approximation n)} (hK : IsCompact K)
    (hf : Continuous f) (h : ∀ y ∉ K, f y = 0) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h)


private theorem integral_identity_covariant_derivative {φ : complex_vector_main_multivariable_approximation n → ℝ} {A B : complex_vector_main_multivariable_approximation n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hA : ContDiff ℝ ∞ A) (h_chart_def : HasCompactSupport A) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u v : complex_vector_main_multivariable_approximation n) :
    ∫ y, (complex_anti_holomorphic_derivative A y u - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y u * A y) *
        conj (complex_anti_holomorphic_derivative B y v - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y v * B y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, A y * conj (B y) * conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z v) y u) *
          (Real.exp (-φ y) : ℂ)) +
        ∫ y, complex_holomorphic_derivative A y v * conj (complex_holomorphic_derivative B y u) * (Real.exp (-φ y) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hW : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have hG : ContDiff ℝ ∞ (fun z => complex_anti_holomorphic_derivative B z v - complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z v * B z) :=
    (contdiff_of_directional_derivative hB v).sub ((contdiff_of_directional_derivative hφc v).mul hB)
  have hC := contdiff_of_second_directional_derivative hB u
  have h_poly_coeff_nonneg := hA.continuous
  have hB0 := hB.continuous
  have valuation_compat_3 := hC.continuous
  have spectrum_map_comp := (contdiff_of_directional_derivative hC v).continuous
  have hQ := (contdiff_of_second_directional_derivative (contdiff_of_directional_derivative hφc v) u).continuous
  have hP := (contdiff_of_directional_derivative hφc v).continuous
  have hD := (contdiff_of_second_directional_derivative hA v).continuous
  rw [compensation_identity_smooth hφ hA h_chart_def hG u]
  have h3 := compensation_identity_smooth hφ hC (has_compact_support_of_transformed_g hBc u) hA v
  have key : ∀ y, A y * conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative B z v - complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z v * B z) y u) *
      (Real.exp (-φ y) : ℂ) =
      conj ((complex_anti_holomorphic_derivative (fun z => complex_holomorphic_derivative B z u) y v - complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) y v * complex_holomorphic_derivative B y u) * conj (A y) *
        (Real.exp (-φ y) : ℂ)) -
      A y * conj (B y) * conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [directional_derivative_with_real_scalar hφ hB y v u]
    simp only [map_sub, map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [key]
  have choice_I2_lower_bound : Integrable fun y => conj ((complex_anti_holomorphic_derivative (fun z => complex_holomorphic_derivative B z u) y v - complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) y v *
      complex_holomorphic_derivative B y u) * conj (A y) * (Real.exp (-φ y) : ℂ)) :=
    integrable_of_compact_support_continuous h_chart_def (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  have choice_alpha_exponential_bound : Integrable fun y => A y * conj (B y) *
      conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z v) y u) * (Real.exp (-φ y) : ℂ) :=
    integrable_of_compact_support_continuous h_chart_def (by fun_prop) fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
  rw [integral_sub choice_I2_lower_bound choice_alpha_exponential_bound, integral_conj, h3, map_neg, ← integral_conj]
  have e : ∀ y, conj (complex_holomorphic_derivative B y u * conj (complex_holomorphic_derivative A y v) * (Real.exp (-φ y) : ℂ)) =
      complex_holomorphic_derivative A y v * conj (complex_holomorphic_derivative B y u) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [map_mul, conj_conj, conj_ofReal]
    ring
  simp_rw [e]
  ring

private theorem integral_of_double_sum_equals_double_integral {f : Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ} (hf : ∀ j k, Integrable (f j k)) :
    ∫ y, ∑ j, ∑ k, f j k y = ∑ j, ∑ k, ∫ y, f j k y := by
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf j k]
  exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun k _ => hf j k

private theorem norm_squared_antisymmetric_part_identity (p : Fin n → Fin n → ℂ) :
    (((∑ j, ∑ k, ‖p k j - p j k‖ ^ 2) / 2 : ℝ) : ℂ) =
      ∑ j, ∑ k, p j k * conj (p j k) - ∑ j, ∑ k, p j k * conj (p k j) := by
  have e : ∀ j k, ((‖p k j - p j k‖ ^ 2 : ℝ) : ℂ) = p k j * conj (p k j) + p j k * conj (p j k) -
      p k j * conj (p j k) - p j k * conj (p k j) := by
    intro j k
    rw [ofReal_pow, ← mul_conj', map_sub]
    ring
  simp only [ofReal_div, ofReal_sum, e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k => p k j * conj (p k j)),
    Finset.sum_comm (f := fun j k => p k j * conj (p j k))]
  push_cast
  ring

private theorem quadratic_form_expansion_main_multivariable_approximation {φ : complex_vector_main_multivariable_approximation n → ℝ} (hφ : ContDiff ℝ ∞ φ) (y a : complex_vector_main_multivariable_approximation n) :
    (complex_hessian_quadratic_form_main_multivariable_approximation φ y a : ℂ) = ∑ j, ∑ k, a j * conj (a k) *
      conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (standard_basis_vector_main_multivariable_approximation k)) y (standard_basis_vector_main_multivariable_approximation j)) := by
  have h := congrArg conj (complex_lift_bilinear_expansion hφ y a)
  rw [conj_ofReal] at h
  rw [h]
  simp only [map_sum, map_mul, conj_conj]

theorem bochner_inequality_main_theorem : bochner_inequality_main_multivariable_approximation_2 := by
  intro n φ α hφ hα
  have hs : ∀ j, ContDiff ℝ ∞ (α j) := fun j => (hα j).1
  have hc : ∀ j, HasCompactSupport (α j) := fun j => (hα j).2.1
  have hφc : ContDiff ℝ ∞ (fun z => (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hK : IsCompact (⋃ j, tsupport (α j)) := isCompact_iUnion fun j => hc j
  have h0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, y ∉ tsupport (α j) :=
    fun y hy j h => hy (Set.mem_iUnion.2 ⟨j, h⟩)
  have z0 : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j, α j y = 0 :=
    fun y hy j => image_eq_zero_of_notMem_tsupport (h0 y hy j)
  have derivation_pair_in_closure : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, complex_anti_holomorphic_derivative (α j) y u = 0 := fun y hy j => directional_derivative_zero_outside_support (h0 y hy j)
  have total_scale : ∀ y ∉ ⋃ j, tsupport (α j), ∀ j u, complex_holomorphic_derivative (α j) y u = 0 := fun y hy j => second_directional_derivative_zero_outside_support (h0 y hy j)
  have cα : ∀ j, Continuous (α j) := fun j => (hs j).continuous
  have c1 : ∀ j u, Continuous fun y => complex_anti_holomorphic_derivative (α j) y u := fun j u => (contdiff_of_directional_derivative (hs j) u).continuous
  have c2 : ∀ j u, Continuous fun y => complex_holomorphic_derivative (α j) y u := fun j u => (contdiff_of_second_directional_derivative (hs j) u).continuous
  have matrix_divisibility_implies_subspace_preservation : ∀ u, Continuous fun y => complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y u := fun u => (contdiff_of_directional_derivative hφc u).continuous
  have four_element_fin_vector : ∀ u v, Continuous fun y => complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z u) y v :=
    fun u v => (contdiff_of_second_directional_derivative (contdiff_of_directional_derivative hφc u) v).continuous
  have power_of_two_bound_approximation_framework : Continuous fun y => (Real.exp (-φ y) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg)
  have integrable_on_sum_div : ∀ f : complex_vector_main_multivariable_approximation n → ℂ, Continuous f → (∀ y ∉ ⋃ j, tsupport (α j), f y = 0) → Integrable f :=
    fun f hf h => integrable_of_compact_support_continuous hK hf h
  have hN : 0 ≤ ∫ y, (∑ j, ∑ k, ‖complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k)‖ ^ 2) * Real.exp (-φ y) :=
    integral_nonneg fun y => mul_nonneg (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _) (Real.exp_pos _).le
  suffices h : (∫ y, (‖∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)‖ ^ 2 +
      (∑ j, ∑ k, ‖complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j) - complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k)‖ ^ 2) / 2) * Real.exp (-φ y)) =
      (∫ y, complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => α j y) * Real.exp (-φ y)) +
        ∫ y, (∑ j, ∑ k, ‖complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k)‖ ^ 2) * Real.exp (-φ y) by
    rw [h]
    linarith

  apply ofReal_injective
  rw [ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
  have pt : ∀ y, (((‖(∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y))‖ ^ 2 +
      (∑ j, ∑ k, ‖complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j) - complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k)‖ ^ 2) / 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * conj (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * (Real.exp (-φ y) : ℂ) +
        (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k))) * (Real.exp (-φ y) : ℂ) -
        (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    have e := norm_squared_antisymmetric_part_identity (fun j k => complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k))
    rw [ofReal_mul, ofReal_add, e, ofReal_pow, ← mul_conj']
    ring
  have transform_neg_I_smul_composition : ∀ y, (((∑ j, ∑ k, ‖complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k)‖ ^ 2) * Real.exp (-φ y) : ℝ) : ℂ) =
      (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k))) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp only [ofReal_mul, ofReal_sum, ofReal_pow, mul_conj']
  have graph_subalgebra : ∀ y, ((complex_hessian_quadratic_form_main_multivariable_approximation φ y (fun j => α j y) * Real.exp (-φ y) : ℝ) : ℂ) =
      ∑ j, ∑ k, α j y * conj (α k y) *
        conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (standard_basis_vector_main_multivariable_approximation k)) y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [ofReal_mul, quadratic_form_expansion_main_multivariable_approximation hφ]
    simp only [Finset.sum_mul]
  simp_rw [pt, transform_neg_I_smul_composition, graph_subalgebra]
  have t_injective : Integrable fun y => (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * conj (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * (Real.exp (-φ y) : ℂ) :=
    integrable_on_sum_div _ (by fun_prop) fun y hy => by simp [z0 y hy, derivation_pair_in_closure y hy]
  have iN : Integrable fun y => (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k))) * (Real.exp (-φ y) : ℂ) :=
    integrable_on_sum_div _ (by fun_prop) fun y hy => by simp [total_scale y hy]
  have iM : Integrable fun y => (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j))) * (Real.exp (-φ y) : ℂ) :=
    integrable_on_sum_div _ (by fun_prop) fun y hy => by simp [total_scale y hy]
  have h_integrable : Integrable fun y => (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * conj (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * (Real.exp (-φ y) : ℂ) +
      (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k))) * (Real.exp (-φ y) : ℂ) := t_injective.add iN
  rw [integral_sub h_integrable iM, integral_add t_injective iN]
  have total_index_bound : ∀ j k, Integrable fun y => (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y) * conj (complex_anti_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation k) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation k) * α k y) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_on_sum_div _ (by fun_prop) fun y hy => by simp [z0 y hy, derivation_pair_in_closure y hy]
  have choice_I2_lower_bound : ∀ j k, Integrable fun y => α j y * conj (α k y) *
      conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (standard_basis_vector_main_multivariable_approximation k)) y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_on_sum_div _ (by fun_prop) fun y hy => by simp [z0 y hy]
  have choice_alpha_exponential_bound : ∀ j k, Integrable fun y => complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integrable_on_sum_div _ (by fun_prop) fun y hy => by simp [total_scale y hy]
  have e1 : ∀ y, (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * conj (∑ j, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y)) * (Real.exp (-φ y) : ℂ) = ∑ j, ∑ k, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y) * conj (complex_anti_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation k) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation k) * α k y) * (Real.exp (-φ y) : ℂ) := by
    intro y
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
  have e2 : ∀ y, (∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j))) * (Real.exp (-φ y) : ℂ) =
      ∑ j, ∑ k, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-φ y) : ℂ) := by
    intro y
    simp_rw [Finset.sum_mul]
  simp_rw [e1, e2]
  rw [integral_of_double_sum_equals_double_integral total_index_bound, integral_of_double_sum_equals_double_integral choice_I2_lower_bound, integral_of_double_sum_equals_double_integral choice_alpha_exponential_bound]
  have hp : ∀ j k, ∫ y, (complex_anti_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation j) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) * α j y) * conj (complex_anti_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation k) - complex_anti_holomorphic_derivative (fun z => (φ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation k) * α k y) * (Real.exp (-φ y) : ℂ) =
      (∫ y, α j y * conj (α k y) *
        conj (complex_holomorphic_derivative (fun z => complex_anti_holomorphic_derivative (fun x => (φ x : ℂ)) z (standard_basis_vector_main_multivariable_approximation k)) y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-φ y) : ℂ)) +
      ∫ y, complex_holomorphic_derivative (α j) y (standard_basis_vector_main_multivariable_approximation k) * conj (complex_holomorphic_derivative (α k) y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-φ y) : ℂ) :=
    fun j k => integral_identity_covariant_derivative hφ (hs j) (hc j) (hs k) (hc k) (standard_basis_vector_main_multivariable_approximation j) (standard_basis_vector_main_multivariable_approximation k)
  simp only [hp, Finset.sum_add_distrib]
  ring

end bounded_height_framework.main_multivariable_approximation
