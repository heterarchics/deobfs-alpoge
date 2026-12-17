module
public import Proofs.adelic_height_formula

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MeasureTheory Matrix Complex UnitAddTorus MvPolynomial

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma pos_def_matrix_lower_bound.pos_def_matrix_lower_bound_gaussian_theta_transformations_2 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  set S := Metric.sphere (0 : Fin g → ℝ) 1
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by fun_prop
  have hpos : ∀ v ∈ S, 0 < v ⬝ᵥ Y *ᵥ v := by
    intro v boolean_component_weight
    have cons_le_sum_pairs : v ≠ 0 := by
      rintro rfl
      simp [S] at boolean_component_weight
    simpa using hY.dotProduct_mulVec_pos cons_le_sum_pairs
  obtain ⟨B, hB⟩ : BddAbove ((fun v => (v ⬝ᵥ Y *ᵥ v)⁻¹) '' S) :=
    (isCompact_sphere 0 1).bddAbove_image
      (hcont.continuousOn.inv₀ fun v boolean_component_weight => (hpos v boolean_component_weight).ne')
  refine ⟨(max B 1)⁻¹, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | boolean_component_weight
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr boolean_component_weight
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ S := by
    simp [S, u, norm_smul, hn.ne']
  have vec_dot_prop : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * (u ⬝ᵥ Y *ᵥ u) := by
    simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hle : (u ⬝ᵥ Y *ᵥ u)⁻¹ ≤ max B 1 := (hB ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  have hpu := hpos u hu
  have : (max B 1)⁻¹ ≤ u ⬝ᵥ Y *ᵥ u := by
    rw [inv_le_comm₀ (by positivity) hpu]
    exact hle
  rw [vec_dot_prop]
  nlinarith [sq_nonneg ‖v‖]

private lemma summable_product_of_nonneg_seq {h : ℤ → ℝ} (h0 : ∀ k, 0 ≤ h k) (hs : Summable h) (g : ℕ) :
    Summable fun n : Fin g → ℤ => ∏ i, h (n i) := by
  induction g with
  | zero => exact Summable.of_finite
  | succ g ih =>
    have k_nonneg : 0 ≤ h := Pi.le_def.mpr fun k => by simpa using h0 k
    have h_coeff_eq_9 : 0 ≤ fun n : Fin g → ℤ => ∏ i, h (n i) :=
      Pi.le_def.mpr fun n => by simpa using Finset.prod_nonneg fun i _ => h0 (n i)
    have hp : Summable fun p : ℤ × (Fin g → ℤ) => h p.1 * ∏ i, h (p.2 i) :=
      Summable.mul_of_nonneg (f := h) (g := fun n : Fin g → ℤ => ∏ i, h (n i)) hs ih k_nonneg h_coeff_eq_9
    refine ((Fin.consEquiv fun _ => ℤ).summable_iff).mp (hp.congr fun p => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private lemma imaginary_part_real_vector_complex_matrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ (τ.map Complex.im) *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma norm_of_theta_term {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ)
    (x : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ)) +
        2 * Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 := imaginary_part_real_vector_complex_matrix τ (fun j => (n j : ℝ))
  have h2 : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)) =
      (((fun j => (n j : ℝ)) ⬝ᵥ x : ℝ) : ℂ) := by
    simp [dotProduct]
  simp only [Complex.ofReal_intCast] at h1
  rw [h2, add_re, mul_re, mul_re, mul_re]
  simp [h1]

private lemma summable_under_property {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_imag τ) :
    Summable fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  obtain ⟨c, hc, h_s_c_ne_zero⟩ := pos_def_matrix_lower_bound.pos_def_matrix_lower_bound_gaussian_theta_transformations_2 hτ.2
  set T : ℝ := c / (g + 1)
  have hT : 0 < T := by positivity
  have h1 : Summable fun k : ℤ => Real.exp (-Real.pi * (T * (k : ℝ) ^ 2)) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0
  refine (summable_product_of_nonneg_seq (fun _ => (Real.exp_pos _).le) h1 g).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  set v : Fin g → ℝ := fun j => (n j : ℝ)
  have hsum : ∑ i, v i ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (v i), sq_abs (v i)]
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have := h_s_c_ne_zero v
  have hTs : T * ∑ i, v i ^ 2 ≤ c * ‖v‖ ^ 2 := by
    calc T * ∑ i, v i ^ 2 ≤ T * ((g + 1) * ‖v‖ ^ 2) := by gcongr
      _ = c * ‖v‖ ^ 2 := by simp only [T]; field_simp
  have hpi := Real.pi_pos
  have boolean_component_weight : ∑ i, -Real.pi * (T * (n i : ℝ) ^ 2) = -Real.pi * (T * ∑ i, v i ^ 2) := by
    simp [v, Finset.mul_sum]
  rw [boolean_component_weight]
  nlinarith

private lemma orthogonality_of_fourier_basis {g : ℕ} (n : Fin g → ℤ) :
    ∫ t, mFourier n t = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin g))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simpa [mFourier_zero, eq_comm] using h

private lemma theta_nonvanishing_gaussian_theta_transformations_2 {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_imag τ) : ∃ x : Fin g → ℝ,
      theta_series_with_shift_gaussian_theta_transformations_3 M τ (fun j => (x j : ℂ)) ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) :
        derivation_rank_kernel_structure g M) ≠ 0 := by
  by_contra! hx
  set q : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ)))
  set F : (Fin g → ℤ) → UnitAddTorus (Fin g) → ℂ := fun n t => q n * mFourier n t
  have hq : ∀ n, ‖q n‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
    intro n
    simpa [q] using norm_of_theta_term τ n 0
  have hF_int : ∀ n, Integrable (F n) := fun n =>
    ((mFourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul (q n)
  have hF_le : ∀ n t, ‖F n t‖ ≤ ‖q n‖ := fun n t => by
    rw [norm_mul]
    calc ‖q n‖ * ‖mFourier n t‖ ≤ ‖q n‖ * ‖mFourier n‖ := by
          gcongr; exact (mFourier n).norm_coe_le_norm t
      _ = ‖q n‖ := by rw [mFourier_norm, mul_one]
  have hF_sum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine (summable_under_property hτ).of_nonneg_of_le (fun n => integral_nonneg fun _ =>
      norm_nonneg _) fun n => ?_
    rw [← hq n]
    calc ∫ t, ‖F n t‖ ≤ ∫ _t : UnitAddTorus (Fin g), ‖q n‖ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_le n)
      _ = ‖q n‖ := by simp
  have house_one_le_one_house_function_and_theta_polynomials : ∫ t, ∑' n, F n t = 1 := by
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single 0]
    · simp [F, q, orthogonality_of_fourier_basis]
    · intro n hn
      simp [F, integral_const_mul, orthogonality_of_fourier_basis, hn]
  have finrank_eq_3 : ∀ x : Fin g → ℝ, ∑' n, F n (fun i => (x i : UnitAddCircle)) = 0 := by
    intro x
    rw [← hx x, theta_series_with_shift_gaussian_theta_transformations_3]
    refine tsum_congr fun n => ?_
    simp only [F, q, mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp [dotProduct, Finset.mul_sum]
    ring_nf
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∫ t, ∑' n, F n t = 0 := by
    rw [integral_preimage _ 0]
    simp [finrank_eq_3]
  exact one_ne_zero (house_one_le_one_house_function_and_theta_polynomials.symm.trans house_zero_eq_zero_house_function_and_theta_polynomials)

public theorem zero_monomial_not_in_ideal_gaussian_theta_transformations_2 : zero_monomial_not_in_ideal_gaussian_theta_transformations_4 := by
  intro g M hM L _ i τ hτ hX
  rw [extended_vanishing_ideal, RingHom.mem_ker, MvPolynomial.eval₂Hom_X'] at hX
  obtain ⟨x, hx⟩ := theta_nonvanishing_gaussian_theta_transformations_2 hM hτ
  exact hx (congrFun hX _)

end bounded_height_framework.gaussian_theta_transformations
