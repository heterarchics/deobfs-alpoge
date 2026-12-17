module
public import Proofs.period_matrix_continuity

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Filter Topology

variable {g : ℕ}

private def matrix_difference_half_diag (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : upper_triangle_indices g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma matrix_difference_continuous (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (matrix_difference_half_diag τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [matrix_difference_half_diag, h, ↓reduceIte]
    fun_prop
  · simp only [matrix_difference_half_diag, h, ↓reduceIte]
    fun_prop

private lemma matrix_difference_self_zero (τ₀ : Matrix (Fin g) (Fin g) ℂ) : matrix_difference_half_diag τ₀ τ₀ = 0 := by
  funext p
  simp [matrix_difference_half_diag]

private lemma matrix_symmetric_reconstruction {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : tau_deformation_by_basis τ₀ (matrix_difference_half_diag τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with hd_def
  suffices hs : ∑ p, matrix_difference_half_diag τ₀ τ p • symmetric_single_entry_matrix p = D by
    rw [tau_deformation_by_basis, hs, hd_def, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, symmetric_single_entry_matrix, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [matrix_difference_half_diag, hij.ne, hij.ne', hd_def]
    · rintro ⟨⟨a, b⟩, hab⟩ - kernel_nonzero
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) kernel_nonzero
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [matrix_difference_half_diag, hd_def]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - kernel_nonzero
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) kernel_nonzero
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [matrix_difference_half_diag, hij.ne, hij.ne', hd_def]
      simpa [hd_def, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - kernel_nonzero
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) kernel_nonzero
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma fderiv_partial_composition {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma continuous_on_domain_gaussian_theta_transformations (hsmooth : local_smoothness_prop) (g M : ℕ)
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => extended_jacobian_determinant M p.1 p.2 I)
      {p | symmetric_positive_definite_complex_matrix p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : symmetric_positive_definite_complex_matrix τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((upper_triangle_indices g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with submatrix_def
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (upper_triangle_indices g → ℂ) × (Fin g → ℂ) :=
    fun q => (matrix_difference_half_diag τ₀ q.1, q.2) with mobius_periodicity_diff
  have hΦ : Continuous Φ := (matrix_difference_continuous τ₀).comp continuous_fst |>.prodMk continuous_snd
  have frac_ring_lift : Φ (τ₀, z₀) ∈ U := by
    simp [mobius_periodicity_diff, submatrix_def, matrix_difference_self_zero, hε]
  have mem_nhds_image : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds frac_ring_lift
  set F : derivation_rank_kernel_structure g M → (upper_triangle_indices g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => theta_series_with_shift_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ₀ p.1) p.2 c with h_theta_zero_linear
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (upper_triangle_indices g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with h_zero
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (upper_triangle_indices g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt mem_nhds_image).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt mem_nhds_image).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | symmetric_positive_definite_complex_matrix p.1}] (τ₀, z₀),
      extended_jacobian_determinant M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds mem_nhds_image)] with q hq tail_in_u
    obtain ⟨τ, z⟩ := q
    have hτ : symmetric_positive_definite_complex_matrix τ := hq
    have eventually_near_zero : tau_deformation_by_basis τ₀ (matrix_difference_half_diag τ₀ τ) = τ := matrix_symmetric_reconstruction h₀.1 hτ.1
    simp only [h_zero, extended_jacobian_determinant]
    congr 1
    ext s t
    cases t with
    | none => simp [h_theta_zero_linear, mobius_periodicity_diff, eventually_near_zero]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds tail_in_u)
      have := fderiv_partial_composition hd
      simp only [Matrix.of_apply, Option.elim_some, mobius_periodicity_diff]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [h_theta_zero_linear, eventually_near_zero]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def weighted_product_expression_gaussian_theta_transformations (M : ℕ) (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (extended_jacobian_determinant M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma theta_transform_identity {M : ℕ} (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    (integrality_under_hasse_derivative_property : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), symmetric_positive_definite_complex_matrix τ₁ → symmetric_positive_definite_complex_matrix τ₂ →
      sum_elim_linear_map_gaussian_theta_transformations_3 M τ₁ z₁ s₁ t₁ = sum_elim_linear_map_gaussian_theta_transformations_3 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * extended_jacobian_determinant M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * extended_jacobian_determinant M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : symmetric_positive_definite_complex_matrix p.1) :
    weighted_invariant_function M I (sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2) = weighted_product_expression_gaussian_theta_transformations M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      symmetric_positive_definite_complex_matrix p'.1 ∧ sum_elim_linear_map_gaussian_theta_transformations_3 M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        sum_elim_linear_map_gaussian_theta_transformations_3 M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [weighted_invariant_function, dite_eq_left_of_eq_true (eq_true h), weighted_product_expression_gaussian_theta_transformations, ← mul_div_assoc,
    ← mul_div_assoc, integrality_under_hasse_derivative_property _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma theta_transform_continuous_on (hsmooth : local_smoothness_prop) {M : ℕ}
    (I : Option (Fin g) → derivation_rank_kernel_structure g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      weighted_product_expression_gaussian_theta_transformations M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | symmetric_positive_definite_complex_matrix (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | symmetric_positive_definite_complex_matrix (Matrix.of w.1)} {p | symmetric_positive_definite_complex_matrix p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      extended_jacobian_determinant M (Matrix.of w.1) w.2.1 I) {w | symmetric_positive_definite_complex_matrix (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => extended_jacobian_determinant M p.1 p.2 I)
      (continuous_on_domain_gaussian_theta_transformations hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold weighted_product_expression_gaussian_theta_transformations
  exact h2.continuousOn.mul (h1.div_const _)

private def sum_elim_scaled {M : ℕ} (a c : ℂ) (y : derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma sum_elim_scaled_continuous {M : ℕ} (a c : ℂ) :
    Continuous (sum_elim_scaled (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [sum_elim_scaled, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [sum_elim_scaled, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma sum_elim_scaled_eval {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    sum_elim_scaled a c (sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s t) = sum_elim_linear_map_gaussian_theta_transformations_3 M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [sum_elim_scaled, sum_elim_linear_map_gaussian_theta_transformations_3, mul_assoc]

private lemma unit_params {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    sum_elim_linear_map_gaussian_theta_transformations_3 M τ z 1 1 = theta_function_gaussian_theta_transformations_2 M τ z := by
  funext k
  cases k <;> simp [sum_elim_linear_map_gaussian_theta_transformations_3, theta_function_gaussian_theta_transformations_2, eval_tau_at_c]

private lemma nonvanishing_implies_s_nonzero {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (derivation_rank_kernel_structure g M), good_finset_gaussian_theta_transformations M T ∧
      MvPolynomial.eval (fun c => sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s r (Sum.inl c)) (product_of_variables_gaussian_theta_transformations T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, kernel_nonzero⟩ := h
  have house_zero_eq_zero_house_function_and_theta_polynomials : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn house_zero_eq_zero_house_function_and_theta_polynomials
  apply kernel_nonzero
  simp only [product_of_variables_gaussian_theta_transformations, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [sum_elim_linear_map_gaussian_theta_transformations_3])

public theorem main_result_gaussian_theta_transformations_4 (integrality_under_hasse_derivative_property : invariant_equality_conjecture)
    (hsmooth : local_smoothness_prop) (himage : zero_locus_membership_prop)
    (box_extension_bound : period_matrix_continuity) : invariant_continuity_conjecture := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := integrality_under_hasse_derivative_property g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, h_m3_exists, h₃⟩ := box_extension_bound g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have dvd_chain := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have divisibility_result := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have h_dvd_trans_2 := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, theta_diff_eq⟩ := divisibility_result x hx.1 hx.2.1 hx.2.2
  have hx' : x = sum_elim_linear_map_gaussian_theta_transformations_3 M τ z s r := theta_diff_eq
  have hs : s ≠ 0 := nonvanishing_implies_s_nonzero (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [sum_elim_linear_map_gaussian_theta_transformations_3, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, h_continuous_within⟩ := Metric.continuousWithinAt_iff.1
    (theta_transform_continuous_on hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with set_eps
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have h_second_component_5 : ‖s‖ * ε < δ := by
    rw [set_eps, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [set_eps, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, h_open_bound⟩ := h_dvd_trans_2 τ z hτ hθ ε hε
  have h_config_exists : sum_elim_scaled s⁻¹ r⁻¹ x = theta_function_gaussian_theta_transformations_2 M τ z := by
    rw [hx', sum_elim_scaled_eval, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, unit_params]
  have hpre : sum_elim_scaled s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (sum_elim_scaled_continuous s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [h_config_exists])
  obtain ⟨δ', h_delta_prime_bound, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', h_delta_prime_bound, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, second_component_3⟩ := divisibility_result y hy.1 hy.2.1 hy.2.2
  have hy' : y = sum_elim_linear_map_gaussian_theta_transformations_3 M τ' z' s₁ r₁ := second_component_3
  have h_key_input : sum_elim_scaled s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', sum_elim_scaled_eval] at h_key_input
  obtain ⟨τ'', h_inductive_3, s', r', h_in_image, heq, h_scaling_factor, coeff_complex_height_bound, aeval_homogeneous_scalar_mul_polynomial_kernel_quotient, hrc⟩ := h_open_bound τ' z' _ _ hτ' h_key_input
  have h_destructured_2 : y = sum_elim_linear_map_gaussian_theta_transformations_3 M τ'' h_inductive_3 (s * s') (r * r') := by
    rw [← sum_elim_scaled_eval, heq, sum_elim_scaled_eval, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [h_destructured_2, hx', theta_transform_identity I dvd_chain (τ'', h_inductive_3, s * s', r * r') h_in_image,
    theta_transform_identity I dvd_chain (τ, z, s, r) hτ]
  refine h_continuous_within (x := (fun i j => τ'' i j, h_inductive_3, s * s', r * r')) h_in_image ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (h_scaling_factor i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (coeff_complex_height_bound j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left aeval_homogeneous_scalar_mul_polynomial_kernel_quotient.le (norm_nonneg s)).trans_lt h_second_component_5
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end bounded_height_framework_2.gaussian_theta_transformations
