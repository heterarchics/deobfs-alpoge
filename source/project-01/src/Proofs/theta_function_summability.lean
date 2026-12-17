module
public import Proofs.gaussian_theta_transformations_8

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MeasureTheory Matrix Complex UnitAddTorus

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma pos_def_matrix_lower_bound.pos_def_matrix_lower_bound_gaussian_theta_transformations_2 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  set S := Metric.sphere (0 : Fin g → ℝ) 1
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by fun_prop
  have hpos : ∀ v ∈ S, 0 < v ⬝ᵥ Y *ᵥ v := by
    intro v ratio_le_sum_cross
    have cons_le_sum_pairs : v ≠ 0 := by
      rintro rfl
      simp [S] at ratio_le_sum_cross
    simpa using hY.dotProduct_mulVec_pos cons_le_sum_pairs
  obtain ⟨B, hB⟩ : BddAbove ((fun v => (v ⬝ᵥ Y *ᵥ v)⁻¹) '' S) :=
    (isCompact_sphere 0 1).bddAbove_image
      (hcont.continuousOn.inv₀ fun v ratio_le_sum_cross => (hpos v ratio_le_sum_cross).ne')
  refine ⟨(max B 1)⁻¹, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | ratio_le_sum_cross
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr ratio_le_sum_cross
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
    have k_nonneg_2 : 0 ≤ h := Pi.le_def.mpr fun k => by simpa using h0 k
    have h_coeff_eq_13 : 0 ≤ fun n : Fin g → ℤ => ∏ i, h (n i) :=
      Pi.le_def.mpr fun n => by simpa using Finset.prod_nonneg fun i _ => h0 (n i)
    have hp : Summable fun p : ℤ × (Fin g → ℤ) => h p.1 * ∏ i, h (p.2 i) :=
      Summable.mul_of_nonneg (f := h) (g := fun n : Fin g → ℤ => ∏ i, h (n i)) hs ih k_nonneg_2 h_coeff_eq_13
    refine ((Fin.consEquiv fun _ => ℤ).summable_iff).mp (hp.congr fun p => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private lemma imaginary_part_real_vector_complex_matrix {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ (τ.map Complex.im) *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private def theta_function_exponential {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ)
    (n : Fin g → ℤ) : ℂ :=
  exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ)) +
    2 * Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)))

private lemma norm_of_theta_exponential {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (y : Fin g → ℝ)
    (n : Fin g → ℤ) : ‖theta_function_exponential τ y n‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  rw [theta_function_exponential, Complex.norm_exp]
  congr 1
  have h1 := imaginary_part_real_vector_complex_matrix τ (fun j => (n j : ℝ))
  have h2 : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) =
      (((fun j => (n j : ℝ)) ⬝ᵥ y : ℝ) : ℂ) := by
    simp [dotProduct]
  simp only [Complex.ofReal_intCast] at h1
  rw [h2, add_re, mul_re, mul_re, mul_re]
  simp [h1]

private lemma summable_gaussian_form {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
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
  have ratio_le_sum_cross : ∑ i, -Real.pi * (T * (n i : ℝ) ^ 2) = -Real.pi * (T * ∑ i, v i ^ 2) := by
    simp [v, Finset.mul_sum]
  rw [ratio_le_sum_cross]
  nlinarith

private lemma summable_theta_exponential_norm {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ)
    (y : Fin g → ℝ) : Summable fun n => ‖theta_function_exponential τ y n‖ := by
  simpa only [norm_of_theta_exponential] using summable_gaussian_form hτ

private lemma orthogonality_of_fourier_basis {g : ℕ} (n : Fin g → ℤ) :
    ∫ t, mFourier n t = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin g))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simpa [mFourier_zero, eq_comm] using h

private lemma theta_series_nonzero_gaussian_theta_transformations {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) : ∃ x : Fin g → ℝ, ∑' n, theta_function_exponential τ x n ≠ 0 := by
  by_contra! hx
  set q : (Fin g → ℤ) → ℂ := fun n => theta_function_exponential τ 0 n
  set F : (Fin g → ℤ) → UnitAddTorus (Fin g) → ℂ := fun n t => q n * mFourier n t
  have hF_int : ∀ n, Integrable (F n) := fun n =>
    ((mFourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul (q n)
  have hF_le : ∀ n t, ‖F n t‖ ≤ ‖q n‖ := fun n t => by
    rw [norm_mul]
    calc ‖q n‖ * ‖mFourier n t‖ ≤ ‖q n‖ * ‖mFourier n‖ := by
          gcongr; exact (mFourier n).norm_coe_le_norm t
      _ = ‖q n‖ := by rw [mFourier_norm, mul_one]
  have hF_sum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine (summable_theta_exponential_norm hτ 0).of_nonneg_of_le (fun n => integral_nonneg fun _ =>
      norm_nonneg _) fun n => ?_
    calc ∫ t, ‖F n t‖ ≤ ∫ _t : UnitAddTorus (Fin g), ‖q n‖ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_le n)
      _ = ‖q n‖ := by simp
  have house_one_le_one_house_function_and_theta_polynomials : ∫ t, ∑' n, F n t = 1 := by
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single 0]
    · simp [F, q, theta_function_exponential, orthogonality_of_fourier_basis]
    · intro n hn
      simp [F, integral_const_mul, orthogonality_of_fourier_basis, hn]
  have finrank_eq_3 : ∀ x : Fin g → ℝ, ∑' n, F n (fun i => (x i : UnitAddCircle)) = 0 := by
    intro x
    rw [← hx x]
    refine tsum_congr fun n => ?_
    simp only [F, q, theta_function_exponential, mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp [dotProduct, Finset.mul_sum]
    ring_nf
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∫ t, ∑' n, F n t = 0 := by
    rw [integral_preimage _ 0]
    simp [finrank_eq_3]
  exact one_ne_zero (house_one_le_one_house_function_and_theta_polynomials.symm.trans house_zero_eq_zero_house_function_and_theta_polynomials)

private def binary_to_half {g : ℕ} (e : Fin g → Fin 2) : Fin g → ℝ := fun j => ((e j : ℕ) : ℝ) / 2

private lemma one_plus_exp_pi_odd {k : ℤ} (hk : Odd k) :
    1 + exp (Real.pi * I * k) = 0 := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I, hk.neg_one_zpow]
  ring

private lemma one_plus_exp_pi_even {k : ℤ} (hk : Even k) :
    1 + exp (Real.pi * I * k) = 2 := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I, hk.neg_one_zpow]
  ring

private lemma sum_exp_dot_product_equals_product {g : ℕ} (w : Fin g → ℤ) :
    ∑ e : Fin g → Fin 2,
        exp (2 * Real.pi * I * ((fun j => (w j : ℂ)) ⬝ᵥ fun j => (binary_to_half e j : ℂ))) =
      ∏ j, (1 + exp (Real.pi * I * w j)) := by
  have h : ∀ e : Fin g → Fin 2,
      exp (2 * Real.pi * I * ((fun j => (w j : ℂ)) ⬝ᵥ fun j => (binary_to_half e j : ℂ))) =
        ∏ j, exp (Real.pi * I * w j * ((e j : ℕ) : ℂ)) := by
    intro e
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct, binary_to_half, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [h]
  rw [← Fintype.prod_sum (fun j (k : Fin 2) => exp (Real.pi * I * w j * ((k : ℕ) : ℂ)))]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two]

private lemma theta_shift_product_formula {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x y : Fin g → ℝ)
    (u v : Fin g → ℤ) :
    theta_function_exponential τ (x + y) u * theta_function_exponential τ y v =
      exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
          Real.pi * I * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)) +
          2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (x j : ℂ))) *
        exp (2 * Real.pi * I * ((fun j => ((u + v) j : ℂ)) ⬝ᵥ fun j => (y j : ℂ))) := by
  have h1 : ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (((x + y) j : ℝ) : ℂ)) =
      ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)) +
        ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  have h2 : ((fun j => ((u + v) j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) =
      ((fun j => (u j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) +
        ((fun j => (v j : ℂ)) ⬝ᵥ fun j => (y j : ℂ)) := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  rw [theta_function_exponential, theta_function_exponential, ← Complex.exp_add, ← Complex.exp_add, h1, h2]
  congr 1
  ring

private lemma polarization_identity_gaussian_theta_transformations {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) :
    (a + b) ⬝ᵥ τ *ᵥ (a + b) + (a - b) ⬝ᵥ τ *ᵥ (a - b) =
      a ⬝ᵥ ((2 : ℂ) • τ) *ᵥ a + b ⬝ᵥ ((2 : ℂ) • τ) *ᵥ b := by
  simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub,
    sub_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

private lemma theta_doubling_identity_gaussian_theta_transformations {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (hτ2 : symmetric_positive_definite_complex_matrix ((2 : ℂ) • τ)) (x : Fin g → ℝ) :
    (2 : ℂ) ^ g * (∑' n, theta_function_exponential ((2 : ℂ) • τ) x n) ^ 2 =
      ∑ e : Fin g → Fin 2, (∑' u, theta_function_exponential τ (x + binary_to_half e) u) *
        ∑' v, theta_function_exponential τ (binary_to_half e) v := by
  set G : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun p =>
    ∑ e : Fin g → Fin 2, theta_function_exponential τ (x + binary_to_half e) p.1 * theta_function_exponential τ (binary_to_half e) p.2
  set Q : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun p =>
    exp (Real.pi * I * ((fun j => (p.1 j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p.1 j : ℂ)) +
      Real.pi * I * ((fun j => (p.2 j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p.2 j : ℂ)) +
      2 * Real.pi * I * ((fun j => (p.1 j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))
  have hG : ∀ p, G p = Q p * ∏ j, (1 + exp (Real.pi * I * ((p.1 + p.2) j : ℤ))) := by
    intro p
    simp only [G, theta_shift_product_formula, ← Finset.mul_sum, Q]
    rw [← sum_exp_dot_product_equals_product]
  set φ : (Fin g → ℤ) × (Fin g → ℤ) → (Fin g → ℤ) × (Fin g → ℤ) := fun q => (q.1 + q.2, q.1 - q.2)
  have hinj : Function.Injective φ := by
    rintro ⟨n, m⟩ ⟨n', m'⟩ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hn : n = n' := by
      funext j
      have := congrFun h1 j
      have := congrFun h2 j
      simp only [Pi.add_apply, Pi.sub_apply] at *
      omega
    subst hn
    simp_all
  have hsupp : Function.support G ⊆ Set.range φ := by
    intro p hp
    have heven : ∀ j, Even ((p.1 + p.2) j) := by
      intro j
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      apply hp
      rw [hG, Finset.prod_eq_zero (Finset.mem_univ j) (one_plus_exp_pi_odd hodd), mul_zero]
    choose k hk using heven
    refine ⟨(k, fun j => p.1 j - k j), ?_⟩
    ext j
    · simp [φ]
    · have := hk j
      simp only [Pi.add_apply] at this
      simp only [φ, Pi.sub_apply]
      omega
  have hφ : ∀ q, G (φ q) =
      (2 : ℂ) ^ g * (theta_function_exponential ((2 : ℂ) • τ) x q.1 * theta_function_exponential ((2 : ℂ) • τ) x q.2) := by
    rintro ⟨n, m⟩
    rw [hG]
    have H_product_rule : ∏ j, (1 + exp (Real.pi * I * (((φ (n, m)).1 + (φ (n, m)).2) j : ℤ))) =
        (2 : ℂ) ^ g := by
      rw [Finset.prod_congr rfl fun j _ => one_plus_exp_pi_even
        ⟨n j, by simp only [φ, Pi.add_apply, Pi.sub_apply]; ring⟩]
      simp
    rw [H_product_rule, mul_comm]
    congr 1
    simp only [Q, theta_function_exponential, φ, ← Complex.exp_add]
    congr 1
    have hc1 : (fun j => (((n + m) j : ℤ) : ℂ)) = (fun j => (n j : ℂ)) + fun j => (m j : ℂ) := by
      funext j; simp
    have norm_inv_two_complex_le_one : (fun j => (((n - m) j : ℤ) : ℂ)) = (fun j => (n j : ℂ)) - fun j => (m j : ℂ) := by
      funext j; simp
    have hq := polarization_identity_gaussian_theta_transformations τ (fun j => (n j : ℂ)) (fun j => (m j : ℂ))
    have h_linear_map : ((fun j => (n j : ℂ)) + fun j => (m j : ℂ)) ⬝ᵥ (fun j => (x j : ℂ)) =
        ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)) + (fun j => (m j : ℂ)) ⬝ᵥ fun j => (x j : ℂ) :=
      add_dotProduct _ _ _
    rw [hc1, norm_inv_two_complex_le_one, h_linear_map]
    linear_combination Real.pi * I * hq
  have hR : ∑ e : Fin g → Fin 2, (∑' u, theta_function_exponential τ (x + binary_to_half e) u) *
      ∑' v, theta_function_exponential τ (binary_to_half e) v = ∑' p, G p := by
    simp only [G]
    rw [Summable.tsum_finsetSum fun e _ => summable_mul_of_summable_norm
      (summable_theta_exponential_norm hτ _) (summable_theta_exponential_norm hτ _)]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact tsum_mul_tsum_of_summable_norm (summable_theta_exponential_norm hτ _)
      (summable_theta_exponential_norm hτ _)
  rw [hR, ← hinj.tsum_eq hsupp]
  simp_rw [hφ]
  rw [tsum_mul_left, sq, tsum_mul_tsum_of_summable_norm (summable_theta_exponential_norm hτ2 _)
    (summable_theta_exponential_norm hτ2 _)]

private lemma two_tau_inherits_property {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : symmetric_positive_definite_complex_matrix τ) :
    symmetric_positive_definite_complex_matrix ((2 : ℂ) • τ) := by
  refine ⟨hτ.1.smul 2, ?_⟩
  have h : ((2 : ℂ) • τ).map Complex.im = (2 : ℝ) • τ.map Complex.im := by
    ext i j
    simp
  rw [h]
  exact hτ.2.smul two_pos

private def binary_vector_to_lattice_point {g k : ℕ} (hk : 0 < k) (e : Fin g → Fin 2) :
    derivation_rank_kernel_structure g (2 * k) :=
  (fun _ => ⟨0, by omega⟩, fun j => ⟨k * (e j : ℕ), by
    have := (e j).isLt
    nlinarith⟩)

private lemma lattice_sum_equals_theta {g k : ℕ} (hk : 0 < k)
    (τ : Matrix (Fin g) (Fin g) ℂ) (e : Fin g → Fin 2) :
    theta_series_zero_linear_term (2 * k) τ (binary_vector_to_lattice_point hk e) = ∑' n, theta_function_exponential τ (binary_to_half e) n := by
  rw [theta_series_zero_linear_term, theta_series_with_shift_gaussian_theta_transformations_3]
  refine tsum_congr fun n => ?_
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : (fun j => (0 : Fin g → ℂ) j + (((binary_vector_to_lattice_point hk e).2 j : ℕ) : ℂ) / (2 * k : ℕ)) =
      fun j => ((binary_to_half e j : ℝ) : ℂ) := by
    funext j
    simp only [binary_vector_to_lattice_point, binary_to_half, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  simp only [theta_function_exponential, h]
  congr 3 <;> simp [binary_vector_to_lattice_point]

public theorem theta_function_nonvanishing_gaussian_theta_transformations : theta_nonvanishing_gaussian_theta_transformations_3 := by
  intro g M hM omega1_relation τ hτ
  obtain ⟨k, rfl⟩ := hM
  have hk : 0 < k := by omega
  by_contra! house_zero_eq_zero_house_function_and_theta_polynomials
  have hτ2 := two_tau_inherits_property hτ
  have half_r_s_eq : ∀ e : Fin g → Fin 2, ∑' n, theta_function_exponential τ (binary_to_half e) n = 0 := fun e => by
    rw [← lattice_sum_equals_theta hk, house_zero_eq_zero_house_function_and_theta_polynomials]
  obtain ⟨x, hx⟩ := theta_series_nonzero_gaussian_theta_transformations hτ2
  have h := theta_doubling_identity_gaussian_theta_transformations hτ hτ2 x
  simp only [half_r_s_eq, mul_zero, Finset.sum_const_zero] at h
  exact hx (pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h).resolve_left (by simp)))

end bounded_height_framework_2.gaussian_theta_transformations
