module

public import Proofs.symplectic_reduction_properties

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Complex Matrix Real

variable {g : ℕ}

private lemma summable_product_over_finite_index_gaussian_summability_theta_differentiability :
    ∀ (g : ℕ) (f : Fin g → ℤ → ℝ), (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable fun n : Fin g → ℤ => ∏ j, f j (n j)
  | 0, _, _, _ => Summable.of_finite
  | g + 1, f, hf, hs => by
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun n => (n 0, Fin.tail n)
        left_inv := fun p => by simp
        right_inv := fun n => by simp [Fin.cons_self_tail] }
    rw [← e.summable_iff]
    have h_prod_bound := summable_product_over_finite_index_gaussian_summability_theta_differentiability g (fun j => f j.succ) (fun j k => hf _ _)
      (fun j => hs _)
    refine (Summable.mul_of_nonneg (hs 0) h_prod_bound (fun k => hf 0 k)
      (fun n => Finset.prod_nonneg fun j _ => hf _ _)).congr fun p => ?_
    simp [e, Fin.prod_univ_succ]

private lemma summable_gaussian_with_linear_exponent_gaussian_summability_theta_differentiability {lam C : ℝ} (is_homogeneous_5 : 0 < lam) (hC : 0 ≤ C) (a : ℝ) :
    Summable fun n : ℤ => Real.exp (-lam * ((n : ℝ) + a) ^ 2 + C * |(n : ℝ) + a|) := by
  have hs := (summable_pow_mul_jacobiTheta₂_term_bound ((2 * lam * |a| + C) / (2 * π))
    (div_pos is_homogeneous_5 pi_pos) 0).mul_left (Real.exp (C * |a|))
  refine hs.of_nonneg_of_le (fun n => (Real.exp_pos _).le) fun n => ?_
  rw [pow_zero, one_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 := mul_le_mul_of_nonneg_left (abs_add_le (n : ℝ) a) hC
  have h3 := mul_le_mul_of_nonneg_left h1 is_homogeneous_5.le
  have hpi : π ≠ 0 := pi_pos.ne'
  have h4 : -π * (lam / π * (n : ℝ) ^ 2 - 2 * ((2 * lam * |a| + C) / (2 * π)) * |(n : ℝ)|) =
      -lam * (n : ℝ) ^ 2 + (2 * lam * |a| + C) * |(n : ℝ)| := by
    field_simp
    ring
  rw [Int.cast_abs, h4]
  nlinarith [mul_nonneg is_homogeneous_5.le (sq_nonneg a)]

private lemma posdef_lower_bound_exists (A : Matrix (Fin g) (Fin g) ℝ) (hA : A.PosDef) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun x => by simp⟩
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hq : Continuous fun x : Fin g → ℝ => x ⬝ᵥ A *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨y, hyS, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn
    ((NormedSpace.sphere_nonempty).2 zero_le_one) hq.continuousOn
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyS
  have hm : 0 < y ⬝ᵥ A *ᵥ y := by simpa using hA.dotProduct_mulVec_pos hy0
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨(y ⬝ᵥ A *ᵥ y) / g, div_pos hm hg', fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  set r := ‖x‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr hx
  have hxS : r⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, ← hr, hr0.ne', abs_of_pos hr0]
  have hle : y ⬝ᵥ A *ᵥ y ≤ (r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x) := exists_orthogonal_nilpotent_element hxS
  have homogeneous_scaling_identity : x ⬝ᵥ A *ᵥ x = r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := by
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hsum : ∑ j, x j ^ 2 ≤ g * r ^ 2 := by
    calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin g, r ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x j) 2
      _ = g * r ^ 2 := by simp
  calc (y ⬝ᵥ A *ᵥ y) / g * ∑ j, x j ^ 2 ≤ (y ⬝ᵥ A *ᵥ y) / g * (g * r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (div_pos hm hg').le
    _ = r ^ 2 * (y ⬝ᵥ A *ᵥ y) := by field_simp
    _ ≤ r ^ 2 * ((r⁻¹ • x) ⬝ᵥ A *ᵥ (r⁻¹ • x)) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    _ = x ⬝ᵥ A *ᵥ x := homogeneous_scaling_identity.symm

private def dot_product_clm (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dot_product_clm_apply_gaussian_summability_theta_differentiability (u v : Fin g → ℂ) : dot_product_clm u v = u ⬝ᵥ v := by
  simp [dot_product_clm, dotProduct]

private lemma dot_product_clm_norm_bound (u : Fin g → ℂ) : ‖dot_product_clm u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dot_product_clm_apply_gaussian_summability_theta_differentiability, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def shifted_real_vector_gaussian_theta_transformations_4 (a : ℕ) (u n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + (u j : ℝ) / a

private def theta_term_single (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  cexp (π * I * a * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)) +
    2 * π * I * a * ((fun j => (v j : ℂ)) ⬝ᵥ z))

private lemma theta_series_decomposition_gaussian_theta_transformations_5 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    theta_series_sum_gaussian_theta_transformations_3 a τ u = fun z => ∑' n, theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u n) z := by
  funext z
  simp only [theta_series_sum_gaussian_theta_transformations_3, theta_term_single, shifted_real_vector_gaussian_theta_transformations_4]
  push_cast
  rfl

private lemma real_part_of_exponent (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ)
    (z : Fin g → ℂ) :
    (π * I * a * ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)) +
      2 * π * I * a * ((fun j => (v j : ℂ)) ⬝ᵥ z)).re =
      -(π * a) * (v ⬝ᵥ τ.map Complex.im *ᵥ v) - 2 * π * a * ∑ j, v j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma theta_summand_norm_bound (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {lam R C : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (main_result_ref : 2 * π * a * R ≤ C) (v : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖theta_term_single a τ v z‖ ≤ ∏ j, Real.exp (-(π * a * lam) * v j ^ 2 + C * |v j|) := by
  rw [theta_term_single, Complex.norm_exp, real_part_of_exponent, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have log_height_bound_2 : ∀ j, -(v j * (z j).im) ≤ R * |v j| := fun j => by
    calc -(v j * (z j).im) ≤ |v j * (z j).im| := neg_le_abs _
      _ = |v j| * |(z j).im| := abs_mul _ _
      _ ≤ |v j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |v j| := mul_comm _ _
  have h1 : -∑ j, v j * (z j).im ≤ R * ∑ j, |v j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => log_height_bound_2 j
  have h2 : (2 * π * a * R) * ∑ j, |v j| ≤ C * ∑ j, |v j| :=
    mul_le_mul_of_nonneg_right main_result_ref (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hpa : 0 ≤ π * a := by positivity
  have h3 := mul_le_mul_of_nonneg_left (hq v) hpa
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π * a)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith

private lemma theta_summand_has_fderiv (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (theta_term_single a τ v)
      (theta_term_single a τ v z • ((2 * π * I * a) • dot_product_clm fun j => (v j : ℂ))) z := by
  have he : theta_term_single a τ v = fun x => cexp (π * I * a * ((fun j => (v j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (v j : ℂ)) + ((2 * π * I * a) • dot_product_clm fun j => (v j : ℂ)) x) := by
    funext x
    simp only [theta_term_single, _root_.smul_apply, dot_product_clm_apply_gaussian_summability_theta_differentiability, smul_eq_mul]
  rw [he]
  exact (((2 * π * I * a) • dot_product_clm fun j => (v j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma derivative_norm_bound (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (v : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖theta_term_single a τ v z • ((2 * π * I * a) • dot_product_clm fun j => (v j : ℂ))‖ ≤
      2 * π * a * ∏ j, Real.exp (-(π * a * lam) * v j ^ 2 + (2 * π * a * R + 1) * |v j|) := by
  have hT := theta_summand_norm_bound a τ hq le_rfl v z hz
  have hL : ‖dot_product_clm fun j => (v j : ℂ)‖ ≤ ∏ j, Real.exp |v j| := by
    refine (dot_product_clm_norm_bound _).trans ?_
    rw [← Real.exp_sum]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |v j|)]
  have h2π : ‖(2 * π * I * a : ℂ)‖ = 2 * π * a := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖theta_term_single a τ v z‖ * (2 * π * a * ‖dot_product_clm fun j => (v j : ℂ)‖)
      ≤ (∏ j, Real.exp (-(π * a * lam) * v j ^ 2 + 2 * π * a * R * |v j|)) *
          (2 * π * a * ∏ j, Real.exp |v j|) := by
        gcongr
    _ = 2 * π * a * ∏ j, Real.exp (-(π * a * lam) * v j ^ 2 + (2 * π * a * R + 1) * |v j|) := by
        rw [mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← Real.exp_add]
        ring_nf

private lemma theta_series_differentiable_gaussian_theta_transformations_2 {a : ℕ} (ha : 0 < a) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : symmetric_positive_definite_complex_matrix τ) (u : Fin g → ℤ) : Differentiable ℂ (theta_series_sum_gaussian_theta_transformations_3 a τ u) := by
  obtain ⟨lam, is_homogeneous_5, hq⟩ := posdef_lower_bound_exists _ hτ.2
  rw [theta_series_decomposition_gaussian_theta_transformations_5]
  intro z₀
  obtain ⟨R, r_def⟩ : ∃ R : ℝ, R = ‖z₀‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [r_def]; positivity
  have hpos : 0 < π * a * lam := by positivity
  have H_product_rule : Summable fun n : Fin g → ℤ =>
      ∏ j, Real.exp (-(π * a * lam) * shifted_real_vector_gaussian_theta_transformations_4 a u n j ^ 2 +
        (2 * π * a * R + 1) * |shifted_real_vector_gaussian_theta_transformations_4 a u n j|) :=
    summable_product_over_finite_index_gaussian_summability_theta_differentiability g
      (fun j k => Real.exp (-(π * a * lam) * ((k : ℝ) + (u j : ℝ) / a) ^ 2 +
        (2 * π * a * R + 1) * |(k : ℝ) + (u j : ℝ) / a|))
      (fun _ _ => (Real.exp_pos _).le)
      fun j => summable_gaussian_with_linear_exponent_gaussian_summability_theta_differentiability hpos (by positivity) _
  have hball : ∀ x ∈ Metric.ball z₀ 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z₀‖ + ‖x - z₀‖ := norm_le_norm_add_norm_sub' x z₀
      _ ≤ R := by rw [r_def]; linarith
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have rational_in_zmultiples_implies_zero : Summable fun n => theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u n) z₀ := by
    have hC : 2 * π * a * R ≤ 2 * π * a * R + 1 := by linarith
    have hnorm : Summable fun n => ‖theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u n) z₀‖ :=
      H_product_rule.of_nonneg_of_le (fun n => norm_nonneg _)
        fun n => theta_summand_norm_bound a τ hq hC _ z₀ (hball z₀ hz₀)
    exact hnorm.of_norm
  exact (hasFDerivAt_tsum_of_isPreconnected (H_product_rule.mul_left (2 * π * a)) Metric.isOpen_ball
    (convex_ball z₀ 1).isPreconnected
    (fun n x _ => theta_summand_has_fderiv a τ _ x)
    (fun n x hx => derivative_norm_bound a τ hq _ x (hball x hx)) hz₀ rational_in_zmultiples_implies_zero
    hz₀).differentiableAt

private lemma theta_summand_periodic_in_z {a : ℕ} (ha : 0 < a) (τ : Matrix (Fin g) (Fin g) ℂ)
    (u n m : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u n) (z + int_to_complex_embedding_gaussian_theta_transformations_2 m) =
      theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u n) z := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hint : (a : ℂ) * ((fun j => ((shifted_real_vector_gaussian_theta_transformations_4 a u n j : ℝ) : ℂ)) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) =
      ((∑ j, (a * n j + u j) * m j : ℤ) : ℂ) := by
    simp only [shifted_real_vector_gaussian_theta_transformations_4, int_to_complex_embedding_gaussian_theta_transformations_2, dotProduct, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  simp only [theta_term_single]
  rw [dotProduct_add, mul_add, ← add_assoc, Complex.exp_add]
  have h1 : cexp (2 * π * I * a * ((fun j => ((shifted_real_vector_gaussian_theta_transformations_4 a u n j : ℝ) : ℂ)) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) =
      1 := by
    rw [show 2 * π * I * a * ((fun j => ((shifted_real_vector_gaussian_theta_transformations_4 a u n j : ℝ) : ℂ)) ⬝ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) =
      ((∑ j, (a * n j + u j) * m j : ℤ) : ℂ) * (2 * π * I) by rw [← hint]; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h1, mul_one]

private lemma theta_summand_quasi_periodicity {a : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (u n m : Fin g → ℤ) (z : Fin g → ℂ) :
    theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u n) (z + τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m) =
      cexp (-(π * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ τ *ᵥ int_to_complex_embedding_gaussian_theta_transformations_2 m)) -
        2 * π * I * a * (int_to_complex_embedding_gaussian_theta_transformations_2 m ⬝ᵥ z)) * theta_term_single a τ (shifted_real_vector_gaussian_theta_transformations_4 a u (n + m)) z := by
  simp only [theta_term_single]
  rw [← Complex.exp_add]
  congr 1
  set p : Fin g → ℂ := fun j => ((shifted_real_vector_gaussian_theta_transformations_4 a u n j : ℝ) : ℂ)
  set q : Fin g → ℂ := int_to_complex_embedding_gaussian_theta_transformations_2 m
  have hc : (fun j => ((shifted_real_vector_gaussian_theta_transformations_4 a u (n + m) j : ℝ) : ℂ)) = p + q := by
    funext j
    simp only [p, q, shifted_real_vector_gaussian_theta_transformations_4, int_to_complex_embedding_gaussian_theta_transformations_2, Pi.add_apply]
    push_cast
    ring
  rw [hc]
  have hsym : q ⬝ᵥ τ *ᵥ p = p ⬝ᵥ τ *ᵥ q := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

theorem theta_spanning_property_conclusion : theta_spanning_property_gaussian_theta_transformations_2 := by
  intro g a τ ha hτ u
  refine ⟨theta_series_differentiable_gaussian_theta_transformations_2 ha hτ u, fun m z => ⟨?_, ?_⟩⟩
  · rw [theta_series_decomposition_gaussian_theta_transformations_5]
    exact tsum_congr fun n => theta_summand_periodic_in_z ha τ u n m z
  · rw [theta_series_decomposition_gaussian_theta_transformations_5]
    beta_reduce
    conv_rhs => rw [← (Equiv.addRight m).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun n => theta_summand_quasi_periodicity hτ.1 u n m z

end bounded_height_framework_2.gaussian_theta_transformations
