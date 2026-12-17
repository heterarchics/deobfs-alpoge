import Proofs.kahler_cone_potential

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.derivation_stability_relation

variable {N M : ℕ}

theorem relation_scalar_mul_right {S : Set (complex_vector_main_multivariable_approximation M)} {L : ℝ} {p q : complex_vector_main_multivariable_approximation M} (hpq : chain_of_boxes S L p q) {c : ℂ}
    (hc : c ≠ 0) : chain_of_boxes S L p (c • q) := by
  induction hpq with
  | refl p c' hc' => rw [smul_smul]; exact chain_of_boxes.refl p _ (mul_ne_zero hc hc')
  | step L p X a c' hX h_step_cond ha hc' hch _ =>
    rw [smul_smul]; exact chain_of_boxes.step L p X a _ hX h_step_cond ha (mul_ne_zero hc hc') hch

theorem relation_additive_transitivity {S : Set (complex_vector_main_multivariable_approximation M)} {L L' : ℝ} {p q r : complex_vector_main_multivariable_approximation M} (h₁ : chain_of_boxes S L p q)
    (h₂ : chain_of_boxes S L' q r) : chain_of_boxes S (L + L') p r := by
  induction h₂ with
  | refl q c hc => simpa using relation_scalar_mul_right h₁ hc
  | step L' q X a c hX h_step_cond ha hc _ ih =>
    rw [← add_assoc]; exact chain_of_boxes.step _ p X a c hX h_step_cond ha hc (ih h₁)

theorem relation_log_bound_unit_ball {S : Set (complex_vector_main_multivariable_approximation M)} (X : ℂ → complex_vector_main_multivariable_approximation M) (hX : DifferentiableOn ℂ X (ball 0 1))
    (h_step_cond : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) {a c : ℂ} (ha : ‖a‖ < 1) (hc : c ≠ 0) :
    chain_of_boxes S (Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (X 0) (c • X a) := by
  have h0 : chain_of_boxes S 0 (X 0) (X 0) := by simpa using chain_of_boxes.refl (S := S) (X 0) 1 one_ne_zero
  simpa using chain_of_boxes.step _ (X 0) X a c hX h_step_cond ha hc h0

theorem relation_log_bound_cone {n : ℕ} {C : Cone N n} {S : Set (complex_vector_main_multivariable_approximation M)}
    (h_s_exists_2 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S)
    {A : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation M} (hA : Differentiable ℂ A) {U : Set (complex_vector_main_multivariable_approximation N)}
    (analytic_bound : ∀ x ∈ C.matrix_factorization_consequence ∩ U, A x ∈ S) {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {R : ℝ} (hR : 0 < R)
    (hχ : ∀ t ∈ ball (0 : complex_vector_main_multivariable_approximation n) R, DifferentiableAt ℂ χ t ∧ χ t ∈ C.matrix_factorization_consequence ∩ U)
    {t₁ t₂ : complex_vector_main_multivariable_approximation n} (h₁ : t₁ ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R / 4)) (h₂ : t₂ ∈ ball (0 : complex_vector_main_multivariable_approximation n) (R / 4))
    {k c : ℂ} (hk : k ≠ 0) (hc : c ≠ 0) :
    chain_of_boxes S (Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R))) (k • A (χ t₁))
      (c • A (χ t₂)) := by
  rcases eq_or_ne t₁ t₂ with rfl | kernel_nonzero
  · have h0 := chain_of_boxes.refl (S := S) (k • A (χ t₁)) (c / k) (div_ne_zero hc hk)
    rw [smul_smul, div_mul_cancel₀ c hk] at h0
    simpa using h0
  set exponent_phase := t₂ - t₁ with iterated_deriv_eq
  have hd : 0 < ‖exponent_phase‖ := norm_pos_iff.2 (sub_ne_zero.2 kernel_nonzero.symm)
  set u : complex_vector_main_multivariable_approximation n := ((R / (2 * ‖exponent_phase‖) : ℝ) : ℂ) • exponent_phase with hu
  have norm_sq_eq_4 : ‖u‖ = R / 2 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, t₁ + z • u ∈ ball (0 : complex_vector_main_multivariable_approximation n) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz h₁ ⊢
    calc ‖t₁ + z • u‖ ≤ ‖t₁‖ + ‖z‖ * ‖u‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R / 4 + R / 2 := add_lt_add_of_lt_of_le h₁ (by rw [norm_sq_eq_4]; nlinarith [norm_nonneg z])
      _ < R := by linarith
  set D : ℂ → complex_vector_main_multivariable_approximation M := fun z => k • A (χ (t₁ + z • u)) with hd_def
  have hD : DifferentiableOn ℂ D (ball 0 1) := fun z hz =>
    (((hA _).comp z ((hχ _ (hmem z hz)).1.comp z (by fun_prop))).const_smul k).differentiableWithinAt
  have h_last_hyp_5 : ∀ z ∈ ball (0 : ℂ) 1, D z ∈ S := fun z hz =>
    h_s_exists_2 _ (analytic_bound _ (hχ _ (hmem z hz)).2) k hk
  set s : ℝ := 2 * ‖exponent_phase‖ / R with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s < 1 := by
    rw [mem_ball_zero_iff] at h₁ h₂
    rw [hs, div_lt_one hR]
    linarith [norm_sub_le t₂ t₁]
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hch := relation_log_bound_unit_ball D hD h_last_hyp_5 (a := (s : ℂ)) (c := c / k) (by rwa [hns])
    (div_ne_zero hc hk)
  have transcendence_basis_implies_intermediate_field_generation : (s : ℂ) • u = exponent_phase := by
    rw [hu, smul_smul, ← Complex.ofReal_mul, show s * (R / (2 * ‖exponent_phase‖)) = 1 by
      rw [hs]; field_simp, Complex.ofReal_one, one_smul]
  have hD0 : D 0 = k • A (χ t₁) := by simp [D]
  have algebra_map_prod : (c / k) • D s = c • A (χ t₂) := by
    simp only [D]
    rw [transcendence_basis_implies_intermediate_field_generation, iterated_deriv_eq, add_sub_cancel, smul_smul, div_mul_cancel₀ c hk]
  rw [hns, hD0, algebra_map_prod] at hch
  exact hch

theorem relation_local_bound_homogeneous (orbit_separation : homogeneous_fiber_properties) {n : ℕ} {C : Cone N n} {S : Set (complex_vector_main_multivariable_approximation M)}
    (h_s_exists_2 : ∀ y ∈ S, ∀ c : ℂ, c ≠ 0 → c • y ∈ S) {A : complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation M} {d : ℕ} (hA : Differentiable ℂ A)
    (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (complex_vector_main_multivariable_approximation N)} (hU : IsOpen U)
    (analytic_bound : ∀ x ∈ C.matrix_factorization_consequence ∩ U, A x ∈ S) {x₀ : complex_vector_main_multivariable_approximation N} (hx₀ : x₀ ∈ C.matrix_factorization_consequence) (hx0_in_u : x₀ ∈ U) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ x in 𝓝[C.matrix_factorization_consequence] x₀, ∀ c : ℂ, c ≠ 0 →
      (∃ L < η, chain_of_boxes S L (A x₀) (c • A x)) ∧ ∃ L < η, chain_of_boxes S L (A x) (c • A x₀) := by
  obtain ⟨V, hV⟩ := ((orbit_separation N n C).2.2 x₀ hx₀).2.1
  obtain ⟨χ, h_chi_3, h_sum_eq_6, hfr⟩ := ((orbit_separation N n C).2.2 x₀ hx₀).2.2.2.1 V hV
  have h_embed_exists : χ 0 = x₀ := by simpa [analytic_jacobian_extension] using congrFun h_sum_eq_6 0
  have hcov := ((orbit_separation N n C).2.2 x₀ hx₀).2.2.2.2 χ 0 h_chi_3 h_embed_exists hfr
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ t in 𝓝 (0 : complex_vector_main_multivariable_approximation n), DifferentiableAt ℂ χ t ∧ χ t ∈ C.matrix_factorization_consequence ∩ U := by
    filter_upwards [h_chi_3.eventually_analyticAt, hfr,
      h_chi_3.continuousAt.preimage_mem_nhds (hU.mem_nhds (h_embed_exists ▸ hx0_in_u))] with t h1 h2 h3
    exact ⟨h1.differentiableAt, h2.1, h3⟩
  obtain ⟨R, hR, hRb⟩ := Metric.eventually_nhds_iff_ball.1 aeval_homogeneous_scaling_independence_valuation
  have hfc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ ?_
    · exact (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num)
    · norm_num
  obtain ⟨δ₀, hδ₀, h_delta_bound_2⟩ := Metric.continuousAt_iff.1 hfc η hη
  set r := min (R / 4) (δ₀ * R / 4) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hlen : ∀ t₁ t₂ : complex_vector_main_multivariable_approximation n, ‖t₂ - t₁‖ < 2 * r →
      Real.log ((1 + 2 * ‖t₂ - t₁‖ / R) / (1 - 2 * ‖t₂ - t₁‖ / R)) < η := by
    intro t₁ t₂ ht
    have hs : dist (2 * ‖t₂ - t₁‖ / R) 0 < δ₀ := by
      rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity), div_lt_iff₀ hR]
      nlinarith [min_le_right (R / 4) (δ₀ * R / 4)]
    have h1 := h_delta_bound_2 hs
    rw [Real.dist_eq] at h1
    simp only [add_zero, sub_zero, div_one, Real.log_one] at h1
    exact (le_abs_self _).trans_lt h1
  have zero_in_ball_4 : (0 : complex_vector_main_multivariable_approximation n) ∈ ball (0 : complex_vector_main_multivariable_approximation n) r := mem_ball_self hr0
  have hsub : ball (0 : complex_vector_main_multivariable_approximation n) r ⊆ ball 0 (R / 4) := ball_subset_ball (min_le_left _ _)
  have hd : ∀ t₁ ∈ ball (0 : complex_vector_main_multivariable_approximation n) r, ∀ t₂ ∈ ball (0 : complex_vector_main_multivariable_approximation n) r, ‖t₂ - t₁‖ < 2 * r := by
    intro t₁ h₁ t₂ h₂
    rw [mem_ball_zero_iff] at h₁ h₂
    linarith [norm_sub_le t₂ t₁]
  filter_upwards [hcov (ball 0 r) (ball_mem_nhds 0 hr0), self_mem_nhdsWithin] with x hx hxC
  obtain ⟨t, ht, c', rfl⟩ := hx
  intro c hc
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact hxC.1 (zero_smul _ _)
  rw [hAs]
  refine ⟨⟨_, hlen 0 t (hd 0 zero_in_ball_4 t ht), ?_⟩, ⟨_, hlen t 0 (hd t ht 0 zero_in_ball_4), ?_⟩⟩
  · have h1 := relation_log_bound_cone h_s_exists_2 hA analytic_bound hR hRb (hsub zero_in_ball_4) (hsub ht) one_ne_zero
      (mul_ne_zero hc (pow_ne_zero d hc'))
    rwa [one_smul, h_embed_exists, ← smul_smul] at h1
  · have h1 := relation_log_bound_cone h_s_exists_2 hA analytic_bound hR hRb (hsub ht) (hsub zero_in_ball_4) (pow_ne_zero d hc') hc
    rwa [h_embed_exists] at h1

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.derivation_stability_relation
