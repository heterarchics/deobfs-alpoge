import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace coords_instance

open main_multivariable_approximation Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def complex_linear_part_one (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def extend_by_finite_type (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem complex_smul_decomposition_complex_differentiability (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem sub_map_decomposition (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [complex_smul_decomposition_complex_differentiability, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem real_linear_map_complex_smul_by_I (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, sub_map_decomposition, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem dol_c_complex_linear (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : complex_linear_part_one L (c • v) = c * complex_linear_part_one L v := by
  unfold complex_linear_part_one
  rw [real_linear_map_complex_smul_by_I, sub_map_decomposition]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem dbar_c_anti_linear (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : extend_by_finite_type L (c • v) = conj c * extend_by_finite_type L v := by
  unfold extend_by_finite_type
  rw [real_linear_map_complex_smul_by_I, sub_map_decomposition]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem dol_c_finset_sum {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    complex_linear_part_one L (∑ i ∈ s, w i) = ∑ i ∈ s, complex_linear_part_one L (w i) := by
  unfold complex_linear_part_one
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem dbar_finset_sum {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    extend_by_finite_type L (∑ i ∈ s, w i) = ∑ i ∈ s, extend_by_finite_type L (w i) := by
  unfold extend_by_finite_type
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem fderiv_real_to_complex_coe (f : E → ℝ) (y : E) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have h := (ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
    have e : (⇑ofRealCLM ∘ f) = fun z => (f z : ℂ) := by funext z; simp
    rw [e] at h
    exact h.fderiv
  · have h : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := by
      intro h'
      apply hf
      have h2 := reCLM.differentiableAt.comp y h'
      have e : (⇑reCLM ∘ fun z => (f z : ℂ)) = f := by funext z; simp
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

end Linear

variable {n : ℕ}

theorem mv_poly_decompose_const_and_var0 (v : complex_vector_main_multivariable_approximation n) : v = ∑ j, v j • pigeonhole_large_coordinate j := by
  ext k
  simp [pigeonhole_large_coordinate, Pi.single_apply]

theorem pad_with_one (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) :
    pderiv_addMonoidHom g y v = ∑ j, v j * pderiv_addMonoidHom g y (pigeonhole_large_coordinate j) ∧ complex_holomorphic_derivative g y v = shifted_pair (braid_vector g y) v := by
  constructor
  · show complex_linear_part_one (fderiv ℝ g y) v = ∑ j, v j * complex_linear_part_one (fderiv ℝ g y) (pigeonhole_large_coordinate j)
    conv_lhs => rw [mv_poly_decompose_const_and_var0 v]
    rw [dol_c_finset_sum]
    exact Finset.sum_congr rfl fun j _ => dol_c_complex_linear _ _ _
  · show extend_by_finite_type (fderiv ℝ g y) v = ∑ j, extend_by_finite_type (fderiv ℝ g y) (pigeonhole_large_coordinate j) * conj (v j)
    conv_lhs => rw [mv_poly_decompose_const_and_var0 v]
    rw [dbar_finset_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [dbar_c_anti_linear, mul_comm]

theorem star (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) :
    pderiv_addMonoidHom (fun z => conj (g z)) y v = conj (complex_holomorphic_derivative g y v) ∧
      complex_holomorphic_derivative (fun z => conj (g z)) y v = conj (pderiv_addMonoidHom g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [pderiv_addMonoidHom, complex_holomorphic_derivative, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    pderiv_addMonoidHom (fun z => f z + g z) y v = pderiv_addMonoidHom f y v + pderiv_addMonoidHom g y v ∧
      complex_holomorphic_derivative (fun z => f z + g z) y v = complex_holomorphic_derivative f y v + complex_holomorphic_derivative g y v ∧
      pderiv_addMonoidHom (fun z => f z - g z) y v = pderiv_addMonoidHom f y v - pderiv_addMonoidHom g y v ∧
      complex_holomorphic_derivative (fun z => f z - g z) y v = complex_holomorphic_derivative f y v - complex_holomorphic_derivative g y v ∧
      pderiv_addMonoidHom (fun z => f z * g z) y v = f y * pderiv_addMonoidHom g y v + pderiv_addMonoidHom f y v * g y ∧
      complex_holomorphic_derivative (fun z => f z * g z) y v = f y * complex_holomorphic_derivative g y v + complex_holomorphic_derivative f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [pderiv_addMonoidHom, complex_holomorphic_derivative, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem cauchy_riemann_defect_zero_iff (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) :
    braid_vector g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : complex_holomorphic_derivative g y v = 0 := by
      rw [(pad_with_one g y v).2, h]
      simp [shifted_pair]
    simp only [complex_holomorphic_derivative] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [braid_vector, complex_holomorphic_derivative, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (pigeonhole_large_coordinate j) / 2) * I_sq

theorem V_smoothness_transfer (g : complex_vector_main_multivariable_approximation n → ℂ) (y : complex_vector_main_multivariable_approximation n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ braid_vector g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, cauchy_riemann_defect_zero_iff]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (c : ℂ) (v : complex_vector_main_multivariable_approximation n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [sub_map_decomposition, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := aeval_homogeneous_scaling_span_integrality_transcendence
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem chain_property (h : ℂ → ℂ) (l : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    complex_holomorphic_derivative (fun z => h (l z)) y v = complex_holomorphic_derivative h (l y) 1 * conj (fderiv ℂ l y v) := by
  have l_eq_x : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh l_eq_x
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : complex_holomorphic_derivative (fun z => h (l z)) y v = extend_by_finite_type (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [complex_holomorphic_derivative, extend_by_finite_type, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := dbar_c_anti_linear (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem chain_rule_real_composite (χ : ℝ → ℝ) (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    complex_derivative_of_real (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * complex_derivative_of_real f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [complex_derivative_of_real, pderiv_addMonoidHom, fderiv_real_to_complex_coe, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem fderiv_bound_complex_differentiability (f : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) :
    ‖complex_derivative_of_real f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : complex_derivative_of_real f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [complex_derivative_of_real, pderiv_addMonoidHom, fderiv_real_to_complex_coe, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem bilinear_form_cauchy_schwarz_complex_differentiability (v a : complex_vector_main_multivariable_approximation n) : ‖shifted_pair v a‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v * squared_norm_sum_main_multivariable_approximation a := by
  unfold shifted_pair squared_norm_sum_main_multivariable_approximation
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_sq_le_quadratic_form_complex_differentiability (v : complex_vector_main_multivariable_approximation n) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  have hs : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = squared_norm_sum_main_multivariable_approximation v := Real.sq_sqrt hs

theorem quadratic_form_le_n_norm_sq (v : complex_vector_main_multivariable_approximation n) : squared_norm_sum_main_multivariable_approximation v ≤ n * ‖v‖ ^ 2 := by
  calc squared_norm_sum_main_multivariable_approximation v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem directional_derivative_smooth (g : complex_vector_main_multivariable_approximation n → ℂ) (y v : complex_vector_main_multivariable_approximation n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => pderiv_addMonoidHom g z v) y ∧ ContDiffAt ℝ ∞ (fun z => complex_holomorphic_derivative g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end coords_instance

theorem coords_instance : directional_derivative_properties where
  coords := fun _ g y v => coords_instance.pad_with_one g y v
  star := fun _ g y v => coords_instance.star g y v
  ring := fun _ f g y v hf hg => coords_instance.ring f g y v hf hg
  V_smoothness_transfer := fun _ g y hg => coords_instance.V_smoothness_transfer g y hg
  chain := fun _ h l y v hh hl => coords_instance.chain_property h l y v hh hl
  real := fun _ χ f y v hf hχ => coords_instance.chain_rule_real_composite χ f y v hf hχ
  bound := fun _ f y v a => ⟨coords_instance.fderiv_bound_complex_differentiability f y v, coords_instance.bilinear_form_cauchy_schwarz_complex_differentiability v a,
    coords_instance.norm_sq_le_quadratic_form_complex_differentiability v, coords_instance.quadratic_form_le_n_norm_sq v⟩
  smooth := fun _ g y v hg => coords_instance.directional_derivative_smooth g y v hg

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
