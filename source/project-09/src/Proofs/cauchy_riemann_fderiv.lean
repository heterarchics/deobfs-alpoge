import Proofs.viscosity_solution_equiv

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex

namespace bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.cauchy_riemann_frechet_derivative

def complex_linear_map_pq (p q : ℂ) : ℂ →L[ℝ] ℂ := p • ContinuousLinearMap.id ℝ ℂ + q • (conjCLE : ℂ →L[ℝ] ℂ)

theorem complex_linear_map_apply (p q h : ℂ) : complex_linear_map_pq p q h = p * h + q * (starRingEnd ℂ) h := by
  simp [complex_linear_map_pq]

theorem cauchy_riemann_pair_add (p q p' q' : ℂ) : complex_linear_map_pq p q + complex_linear_map_pq p' q' = complex_linear_map_pq (p + p') (q + q') := by
  ext1 h; simp only [add_apply, complex_linear_map_apply]; ring

theorem cauchy_riemann_pair_smul (c p q : ℂ) : c • complex_linear_map_pq p q = complex_linear_map_pq (c * p) (c * q) := by
  ext1 h; simp only [smul_apply, complex_linear_map_apply, smul_eq_mul]; ring

theorem fderiv_real_part_of_cr_pair {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complex_linear_map_pq p q) z) : bounded_height_framework.main_multivariable_approximation.complex_anti_holomorphic_derivative f z 1 = p := by
  simp only [bounded_height_framework.main_multivariable_approximation.complex_anti_holomorphic_derivative, h.fderiv, complex_linear_map_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem fderiv_imag_part_of_cr_pair {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complex_linear_map_pq p q) z) : bounded_height_framework.main_multivariable_approximation.complex_holomorphic_derivative f z 1 = q := by
  simp only [bounded_height_framework.main_multivariable_approximation.complex_holomorphic_derivative, h.fderiv, complex_linear_map_apply, smul_eq_mul, mul_one, map_one, Complex.conj_I]
  ring_nf; simp only [Complex.I_sq]; ring

theorem has_deriv_at_implies_has_fderiv_at_cr {g : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt g d z) :
    HasFDerivAt g (complex_linear_map_pq d 0) z := by
  refine (h.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
  ext1 k; simp [complex_linear_map_apply, mul_comm]

theorem has_fderiv_at_star_conj {f : ℂ → ℂ} {p q z : ℂ} (h : HasFDerivAt f (complex_linear_map_pq p q) z) :
    HasFDerivAt (fun t => (starRingEnd ℂ) (f t)) (complex_linear_map_pq ((starRingEnd ℂ) q) ((starRingEnd ℂ) p)) z := by
  refine ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z h).congr_fderiv ?_
  ext1 k; simp [complex_linear_map_apply]; ring

theorem has_fderiv_at_mul_cr {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complex_linear_map_pq p q) z)
    (hg : HasFDerivAt g (complex_linear_map_pq p' q') z) :
    HasFDerivAt (fun t => f t * g t) (complex_linear_map_pq (p * g z + f z * p') (q * g z + f z * q')) z := by
  refine (hf.mul hg).congr_fderiv ?_
  ext1 k; simp only [add_apply, smul_apply, complex_linear_map_apply, smul_eq_mul]; ring

theorem has_fderiv_at_comp_cr {g f : ℂ → ℂ} {d p q z : ℂ} (hg : HasDerivAt g d (f z)) (hf : HasFDerivAt f (complex_linear_map_pq p q) z) :
    HasFDerivAt (fun t => g (f t)) (complex_linear_map_pq (d * p) (d * q)) z := by
  refine ((has_deriv_at_implies_has_fderiv_at_cr hg).comp z hf).congr_fderiv ?_
  ext1 k; simp only [ContinuousLinearMap.comp_apply, complex_linear_map_apply, zero_mul, add_zero]; ring

theorem has_fderiv_at_finset_sum_cr {ι : Type} (s : Finset ι) {f : ι → ℂ → ℂ} {p q : ι → ℂ} {z : ℂ}
    (h : ∀ i ∈ s, HasFDerivAt (f i) (complex_linear_map_pq (p i) (q i)) z) :
    HasFDerivAt (fun t => ∑ i ∈ s, f i t) (complex_linear_map_pq (∑ i ∈ s, p i) (∑ i ∈ s, q i)) z := by
  refine (HasFDerivAt.fun_sum h).congr_fderiv ?_
  ext1 k; simp only [sum_apply, complex_linear_map_apply, Finset.sum_add_distrib, Finset.sum_mul]

theorem has_fderiv_at_inner_product_cr {N : ℕ} {U Y : ℂ → complex_vector_main_multivariable_approximation N} {z : ℂ} (hU : DifferentiableAt ℂ U z)
    (hY : DifferentiableAt ℂ Y z) :
    HasFDerivAt (fun t => star (U t) ⬝ᵥ Y t)
      (complex_linear_map_pq (star (U z) ⬝ᵥ deriv Y z) (star (deriv U z) ⬝ᵥ Y z)) z := by
  have hU' := hasDerivAt_pi.1 hU.hasDerivAt
  have hY' := hasDerivAt_pi.1 hY.hasDerivAt
  have := has_fderiv_at_finset_sum_cr Finset.univ (f := fun i t => (starRingEnd ℂ) (U t i) * Y t i)
    (fun i _ => has_fderiv_at_mul_cr (has_fderiv_at_star_conj (has_deriv_at_implies_has_fderiv_at_cr (hU' i)))
      (has_deriv_at_implies_has_fderiv_at_cr (hY' i)))
  convert this using 2 <;> simp [dotProduct, mul_comm]

theorem real_valued_fderiv_cr_condition {F : ℂ → ℝ} {p q t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (complex_linear_map_pq p q) t) :
    q = (starRingEnd ℂ) p := by
  have h1 : HasFDerivAt (fun s => ((F s : ℂ)).im) (Complex.imCLM.comp (complex_linear_map_pq p q)) t :=
    Complex.imCLM.hasFDerivAt.comp t h
  have h2 : HasFDerivAt (fun s => ((F s : ℂ)).im) (0 : ℂ →L[ℝ] ℝ) t := by
    simp only [Complex.ofReal_im]; exact hasFDerivAt_const 0 t
  have h3 := h1.unique h2
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h3
  have e2 := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) h3
  simp [complex_linear_map_apply] at e1 e2
  apply Complex.ext <;> simp <;> linarith

def real_inner_bilinear_form : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • (Complex.reCLM.smulRight Complex.reCLM - Complex.imCLM.smulRight Complex.imCLM)

theorem real_inner_bilinear_form_eval (w h : ℂ) : real_inner_bilinear_form w h = 2 * (w * h).re := by
  simp [real_inner_bilinear_form]

theorem real_valued_fderiv_real_part {F : ℂ → ℝ} {p : ℂ → ℂ} {p₁ q₁ z : ℂ}
    (hF : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (F s : ℂ)) (complex_linear_map_pq (p t) ((starRingEnd ℂ) (p t))) t)
    (hp : HasFDerivAt p (complex_linear_map_pq p₁ q₁) z) : bounded_height_framework.main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation F z 1 = q₁.re := by
  have hd : fderiv ℝ F =ᶠ[𝓝 z] fun t => real_inner_bilinear_form (p t) := by
    filter_upwards [hF] with t ht
    have h1 : HasFDerivAt (fun s => ((F s : ℂ)).re) (Complex.reCLM.comp (complex_linear_map_pq (p t) ((starRingEnd ℂ) (p t)))) t :=
      Complex.reCLM.hasFDerivAt.comp t ht
    simp only [Complex.ofReal_re] at h1
    rw [h1.fderiv]
    ext1 h; simp [complex_linear_map_apply, real_inner_bilinear_form_eval]; ring
  have h2 : HasFDerivAt (fun t => real_inner_bilinear_form (p t)) (real_inner_bilinear_form.comp (complex_linear_map_pq p₁ q₁)) z :=
    real_inner_bilinear_form.hasFDerivAt.comp z hp
  have h3 := (h2.congr_of_eventuallyEq hd).fderiv
  simp only [bounded_height_framework.main_multivariable_approximation.complex_hessian_quadratic_form_main_multivariable_approximation, h3, ContinuousLinearMap.comp_apply, real_inner_bilinear_form_eval, complex_linear_map_apply,
    smul_eq_mul, mul_one, map_one, Complex.conj_I]
  simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
    Complex.add_im, Complex.mul_im]
  ring

theorem norm_sq_eq_star_dot_self {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : ((bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem inner_conj_swap {N : ℕ} (u w : complex_vector_main_multivariable_approximation N) : (starRingEnd ℂ) (star u ⬝ᵥ w) = star w ⬝ᵥ u := by
  simp [dotProduct, map_sum, mul_comm]

theorem squared_norm_projection_formula {N : ℕ} (y V : complex_vector_main_multivariable_approximation N) : ((bounded_height_framework.main_multivariable_approximation.normalized_schur_complement y V : ℝ) : ℂ) =
    ((star y ⬝ᵥ y) * (star V ⬝ᵥ V) - (star y ⬝ᵥ V) * (star V ⬝ᵥ y)) / (star y ⬝ᵥ y) ^ 2 := by
  simp only [bounded_height_framework.main_multivariable_approximation.normalized_schur_complement, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    norm_sq_eq_star_dot_self]
  rw [← Complex.conj_mul', inner_conj_swap]; ring

theorem has_fderiv_at_sub {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complex_linear_map_pq p q) z)
    (hg : HasFDerivAt g (complex_linear_map_pq p' q') z) :
    HasFDerivAt (fun t => f t - g t) (complex_linear_map_pq (p - p') (q - q')) z := by
  refine (hf.sub hg).congr_fderiv ?_
  ext1 k; simp only [sub_apply, complex_linear_map_apply]; ring

theorem has_fderiv_at_inv {f : ℂ → ℂ} {p q z : ℂ} (hf : HasFDerivAt f (complex_linear_map_pq p q) z) (h0 : f z ≠ 0) :
    HasFDerivAt (fun t => (f t)⁻¹) (complex_linear_map_pq (-(f z ^ 2)⁻¹ * p) (-(f z ^ 2)⁻¹ * q)) z :=
  has_fderiv_at_comp_cr (hasDerivAt_inv h0) hf

def swap_properties {N : ℕ} (U Y : ℂ → complex_vector_main_multivariable_approximation N) (t : ℂ) : ℂ := star (U t) ⬝ᵥ Y t

theorem has_fderiv_at_inner_product_pairing {N : ℕ} {U Y : ℂ → complex_vector_main_multivariable_approximation N} {t : ℂ} (hU : AnalyticAt ℂ U t) (hY : AnalyticAt ℂ Y t) :
    HasFDerivAt (swap_properties U Y) (complex_linear_map_pq (swap_properties U (deriv Y) t) (swap_properties (deriv U) Y t)) t :=
  has_fderiv_at_inner_product_cr hU.differentiableAt hY.differentiableAt

theorem norm_pos_on_sphere {N : ℕ} {v : complex_vector_main_multivariable_approximation N} (boolean_component_weight : v ≠ 0) : 0 < bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 boolean_component_weight
  have : 0 < ‖v i‖ ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

theorem inner_product_self_ne_zero {N : ℕ} {X : ℂ → complex_vector_main_multivariable_approximation N} {t : ℂ} (h : X t ≠ 0) : swap_properties X X t ≠ 0 := by
  rw [swap_properties, ← norm_sq_eq_star_dot_self]; exact_mod_cast (norm_pos_on_sphere h).ne'

theorem has_fderiv_at_add {f g : ℂ → ℂ} {p q p' q' z : ℂ} (hf : HasFDerivAt f (complex_linear_map_pq p q) z)
    (hg : HasFDerivAt g (complex_linear_map_pq p' q') z) :
    HasFDerivAt (fun t => f t + g t) (complex_linear_map_pq (p + p') (q + q')) z := by
  refine (hf.add hg).congr_fderiv ?_
  exact cauchy_riemann_pair_add p q p' q'

theorem has_fderiv_at_const (c z : ℂ) : HasFDerivAt (fun _ : ℂ => c) (complex_linear_map_pq 0 0) z := by
  refine (hasFDerivAt_const c z).congr_fderiv ?_
  ext1 k; simp [complex_linear_map_apply]

theorem has_fderiv_at_real_coe {F : ℂ → ℝ} {p q r t : ℂ} (h : HasFDerivAt (fun s => (F s : ℂ)) (complex_linear_map_pq p q) t)
    (hr : p = r) : HasFDerivAt (fun s => (F s : ℂ)) (complex_linear_map_pq r ((starRingEnd ℂ) r)) t := by
  rw [← hr, ← real_valued_fderiv_cr_condition h]; exact h

theorem norm_squared_nonneg {N : ℕ} (v : complex_vector_main_multivariable_approximation N) : 0 ≤ bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem cauchy_schwarz_ineq {N : ℕ} (u w : complex_vector_main_multivariable_approximation N) :
    ‖star u ⬝ᵥ w‖ ^ 2 ≤ bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation u * bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation w := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)
  have e1 : (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 w)) = star u ⬝ᵥ w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have e2 : ∀ v : complex_vector_main_multivariable_approximation N, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 = bounded_height_framework.main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation v := by
    intro v; rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e1] at h
  calc ‖star u ⬝ᵥ w‖ ^ 2 ≤ (‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, e2, e2]

open bounded_height_framework.main_multivariable_approximation in
theorem second_derivative_decomposition {N : ℕ} (X V : ℂ → complex_vector_main_multivariable_approximation N) (a : ℂ → ℂ) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_log_height_nonneg_2 : X z ≠ 0) :
    (squared_norm_sum_main_multivariable_approximation (deriv V z - deriv a z • X z - (star (X z) ⬝ᵥ V z / squared_norm_sum_main_multivariable_approximation (X z)) • deriv X z) -
      normalized_schur_complement (X z) (V z) * squared_norm_sum_main_multivariable_approximation (deriv X z)) / squared_norm_sum_main_multivariable_approximation (X z) =
    ‖complex_anti_holomorphic_derivative (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1 - deriv a z‖ ^ 2 +
      complex_hessian_quadratic_form_main_multivariable_approximation (fun t => normalized_schur_complement (X t) (V t)) z 1 +
      ‖complex_holomorphic_derivative (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1‖ ^ 2 +
      2 * (complex_anti_holomorphic_derivative (fun t => (normalized_schur_complement (X t) (V t) : ℂ)) z 1 * complex_holomorphic_derivative (fun t => (Real.log (squared_norm_sum_main_multivariable_approximation (X t)) : ℂ)) z 1).re := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (squared_norm_sum_main_multivariable_approximation (X t) : ℂ)) = fun t => swap_properties X V t * (swap_properties X X t)⁻¹ := by
    funext t; rw [norm_sq_eq_star_dot_self, div_eq_mul_inv]; rfl
  have h_delta_bound_3 := inner_product_self_ne_zero h_log_height_nonneg_2
  have hρ := has_fderiv_at_inner_product_pairing hX hX
  have hi := has_fderiv_at_inv hρ h_delta_bound_3
  have h_divides := has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing hX hV) hi
  rw [hP, fderiv_real_part_of_cr_pair h_divides, fderiv_imag_part_of_cr_pair h_divides]
  have hL : (fun t => ((Real.log (squared_norm_sum_main_multivariable_approximation (X t)) : ℝ) : ℂ)) = fun t => Complex.log (swap_properties X X t) := by
    funext t; rw [Complex.ofReal_log (norm_squared_nonneg _), norm_sq_eq_star_dot_self]; rfl
  have h_swap_in_slit_plane : swap_properties X X z ∈ Complex.slitPlane := by
    rw [swap_properties, ← norm_sq_eq_star_dot_self]; exact Complex.ofReal_mem_slitPlane.2 (norm_pos_on_sphere h_log_height_nonneg_2)
  have h_theta_3 := has_fderiv_at_comp_cr (Complex.hasDerivAt_log h_swap_in_slit_plane) hρ
  rw [hL, fderiv_imag_part_of_cr_pair h_theta_3]
  set F_j_maps_into_G : ℂ → ℂ := fun t => ((swap_properties X (deriv X) t * swap_properties V V t + swap_properties X X t * swap_properties V (deriv V) t -
      swap_properties X (deriv V) t * swap_properties V X t - swap_properties X V t * swap_properties V (deriv X) t) * swap_properties X X t -
      2 * (swap_properties X X t * swap_properties V V t - swap_properties X V t * swap_properties V X t) * swap_properties X (deriv X) t) *
      ((swap_properties X X t)⁻¹ * (swap_properties X X t)⁻¹ * (swap_properties X X t)⁻¹) with uniformizer_prop
  have factorization_eq : ∀ᶠ t in 𝓝 z, HasFDerivAt (fun s => (normalized_schur_complement (X s) (V s) : ℂ))
      (complex_linear_map_pq (F_j_maps_into_G t) ((starRingEnd ℂ) (F_j_maps_into_G t))) t := by
    filter_upwards [hX.eventually_analyticAt, hV.eventually_analyticAt,
      hX.continuousAt.eventually_ne h_log_height_nonneg_2] with t fderiv_input h_good_limit_2 h_inner_product_ne_zero
    have inner_prod_ne_zero := inner_product_self_ne_zero h_inner_product_ne_zero
    have h_final_bound_5 := has_fderiv_at_inner_product_pairing fderiv_input fderiv_input
    have is_match_at := has_fderiv_at_inv h_final_bound_5 inner_prod_ne_zero
    have h := has_fderiv_at_mul_cr (has_fderiv_at_sub (has_fderiv_at_mul_cr h_final_bound_5 (has_fderiv_at_inner_product_pairing h_good_limit_2 h_good_limit_2))
      (has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing fderiv_input h_good_limit_2) (has_fderiv_at_inner_product_pairing h_good_limit_2 fderiv_input))) (has_fderiv_at_mul_cr is_match_at is_match_at)
    have h_sum_elim_eq : (fun s => (normalized_schur_complement (X s) (V s) : ℂ)) = fun s => (swap_properties X X s * swap_properties V V s -
        swap_properties X V s * swap_properties V X s) * ((swap_properties X X s)⁻¹ * (swap_properties X X s)⁻¹) := by
      funext s; rw [squared_norm_projection_formula, div_eq_mul_inv, pow_two, mul_inv]; rfl
    rw [← h_sum_elim_eq] at h
    refine has_fderiv_at_real_coe h ?_
    simp only [uniformizer_prop]
    field_simp
    ring
  have has_fderiv_2 : HasFDerivAt F_j_maps_into_G _ z :=
    has_fderiv_at_mul_cr (has_fderiv_at_sub (has_fderiv_at_mul_cr (has_fderiv_at_sub (has_fderiv_at_sub (has_fderiv_at_add
      (has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing hX hX.deriv) (has_fderiv_at_inner_product_pairing hV hV))
      (has_fderiv_at_mul_cr hρ (has_fderiv_at_inner_product_pairing hV hV.deriv)))
      (has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing hX hV.deriv) (has_fderiv_at_inner_product_pairing hV hX)))
      (has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing hX hV) (has_fderiv_at_inner_product_pairing hV hX.deriv))) hρ)
      (has_fderiv_at_mul_cr (has_fderiv_at_mul_cr (has_fderiv_at_const 2 z) (has_fderiv_at_sub
        (has_fderiv_at_mul_cr hρ (has_fderiv_at_inner_product_pairing hV hV))
        (has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing hX hV) (has_fderiv_at_inner_product_pairing hV hX))))
        (has_fderiv_at_inner_product_pairing hX hX.deriv)))
      (has_fderiv_at_mul_cr (has_fderiv_at_mul_cr hi hi) hi)
  rw [real_valued_fderiv_real_part factorization_eq has_fderiv_2, fderiv_real_part_of_cr_pair factorization_eq.self_of_nhds]
  have real_eq_re : ∀ (L : ℝ) (E : ℂ), (L : ℂ) = E → L = E.re := fun L E h => by rw [← h, Complex.ofReal_re]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = (w * (starRingEnd ℂ) w).re := fun w => by rw [Complex.mul_conj']; norm_cast
  have h2 : ∀ w : ℂ, 2 * w.re = (w + (starRingEnd ℂ) w).re := fun w => by rw [Complex.add_conj]; simp
  have h4 : ∀ a b c d : ℂ, a.re + b.re + c.re + d.re = (a + b + c + d).re := fun a b c d => by simp
  rw [hn, hn, h2, h4]
  apply real_eq_re
  push_cast [norm_sq_eq_star_dot_self, squared_norm_projection_formula]
  simp only [uniformizer_prop, swap_properties, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, map_sub, map_add, map_mul, map_neg, map_inv₀, map_div₀, map_pow, map_ofNat, inner_conj_swap,
    Complex.star_def, zero_mul, zero_add]
  have h0 : star (X z) ⬝ᵥ X z ≠ 0 := h_delta_bound_3
  field_simp
  ring

open bounded_height_framework.main_multivariable_approximation in
theorem projection_norm_bound {N : ℕ} (X V : ℂ → complex_vector_main_multivariable_approximation N) (z : ℂ) (hX : AnalyticAt ℂ X z)
    (hV : AnalyticAt ℂ V z) (h_log_height_nonneg_2 : X z ≠ 0) :
    ‖complex_holomorphic_derivative (fun t => star (X t) ⬝ᵥ V t / squared_norm_sum_main_multivariable_approximation (X t)) z 1‖ ^ 2 ≤ normalized_schur_complement (X z) (deriv X z) * normalized_schur_complement (X z) (V z) := by
  have hP : (fun t => star (X t) ⬝ᵥ V t / (squared_norm_sum_main_multivariable_approximation (X t) : ℂ)) = fun t => swap_properties X V t * (swap_properties X X t)⁻¹ := by
    funext t; rw [norm_sq_eq_star_dot_self, div_eq_mul_inv]; rfl
  have h_delta_bound_3 := inner_product_self_ne_zero h_log_height_nonneg_2
  have h_divides := has_fderiv_at_mul_cr (has_fderiv_at_inner_product_pairing hX hV) (has_fderiv_at_inv (has_fderiv_at_inner_product_pairing hX hX) h_delta_bound_3)
  rw [hP, fderiv_imag_part_of_cr_pair h_divides]
  have hr : 0 < squared_norm_sum_main_multivariable_approximation (X z) := norm_pos_on_sphere h_log_height_nonneg_2
  have hρ : star (X z) ⬝ᵥ X z ≠ 0 := h_delta_bound_3
  set u := deriv X z - (star (X z) ⬝ᵥ deriv X z / star (X z) ⬝ᵥ X z) • X z with hu
  set w := V z - (star (X z) ⬝ᵥ V z / star (X z) ⬝ᵥ X z) • X z with hw
  set q := swap_properties (deriv X) V z * (swap_properties X X z)⁻¹ +
    swap_properties X V z * (-(swap_properties X X z ^ 2)⁻¹ * swap_properties (deriv X) X z) with hq
  have c1 : q * (squared_norm_sum_main_multivariable_approximation (X z) : ℂ) = star u ⬝ᵥ w := by
    simp only [hq, hu, hw, swap_properties, norm_sq_eq_star_dot_self, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, inner_conj_swap, Complex.star_def]
    field_simp
    ring
  have c2 : ((normalized_schur_complement (X z) (deriv X z) * squared_norm_sum_main_multivariable_approximation (X z) : ℝ) : ℂ) = ((squared_norm_sum_main_multivariable_approximation u : ℝ) : ℂ) := by
    push_cast [norm_sq_eq_star_dot_self, squared_norm_projection_formula]
    simp only [hu, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, inner_conj_swap, Complex.star_def]
    field_simp
    ring
  have matrix_divisibility_implies_subspace_preservation : ((normalized_schur_complement (X z) (V z) * squared_norm_sum_main_multivariable_approximation (X z) : ℝ) : ℂ) = ((squared_norm_sum_main_multivariable_approximation w : ℝ) : ℂ) := by
    push_cast [norm_sq_eq_star_dot_self, squared_norm_projection_formula]
    simp only [hw, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, map_div₀, inner_conj_swap, Complex.star_def]
    field_simp
    ring
  have ceiling_quotient_formula : ‖q‖ * squared_norm_sum_main_multivariable_approximation (X z) = ‖star u ⬝ᵥ w‖ := by
    rw [← c1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have degree_formula_local_embedding_approximation : normalized_schur_complement (X z) (deriv X z) * squared_norm_sum_main_multivariable_approximation (X z) = squared_norm_sum_main_multivariable_approximation u := by exact_mod_cast c2
  have unit_shift_lemma : normalized_schur_complement (X z) (V z) * squared_norm_sum_main_multivariable_approximation (X z) = squared_norm_sum_main_multivariable_approximation w := by exact_mod_cast matrix_divisibility_implies_subspace_preservation
  have cs := cauchy_schwarz_ineq u w
  rw [← ceiling_quotient_formula, ← degree_formula_local_embedding_approximation, ← unit_shift_lemma] at cs
  have h5 : ‖q‖ ^ 2 * squared_norm_sum_main_multivariable_approximation (X z) ^ 2 ≤ (normalized_schur_complement (X z) (deriv X z) * normalized_schur_complement (X z) (V z)) * squared_norm_sum_main_multivariable_approximation (X z) ^ 2 := by
    nlinarith [cs]
  exact le_of_mul_le_mul_right h5 (by positivity)

end bounded_height_framework.main_multivariable_approximation.complex_derivative_regularity.cauchy_riemann_frechet_derivative
