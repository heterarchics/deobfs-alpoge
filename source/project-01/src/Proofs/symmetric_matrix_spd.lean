module

public import Proofs.character_variety_prime_ideal

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial Filter Topology

private def scaled_sum_elim {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    derivation_rank_kernel_structure g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * theta_series_zero_linear_term M τ c) (fun f => s ^ dimension_formula_g g * extended_frame_determinant M τ f)

private lemma symmetric_pair_matrix_entry {g : ℕ} (p : upper_triangle_indices g) (a b : Fin g) :
    symmetric_single_entry_matrix p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [symmetric_single_entry_matrix, Matrix.single_apply]

private lemma symmetric_matrix_decomposition_gaussian_theta_transformations_2 {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : upper_triangle_indices g → ℂ, ∑ q, t q • symmetric_single_entry_matrix q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, symmetric_pair_matrix_entry]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : upper_triangle_indices g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : upper_triangle_indices g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma imaginary_unit_matrix_property_gaussian_theta_transformations_2 (g : ℕ) : symmetric_positive_definite_complex_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma convex_combination_preserves_property_gaussian_theta_transformations {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : symmetric_positive_definite_complex_matrix A)
    (hB : symmetric_positive_definite_complex_matrix B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    symmetric_positive_definite_complex_matrix (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma analyticity_of_matrix_family {g M : ℕ} (hθ : theta_local_analyticity) (hW : smooth_perturbation_property)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : symmetric_positive_definite_complex_matrix (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, symmetric_positive_definite_complex_matrix (τ₀ + z • D)) ∧
    (∀ c : derivation_rank_kernel_structure g M,
      DifferentiableAt ℂ (fun z => theta_series_zero_linear_term M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => extended_frame_determinant M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := symmetric_matrix_decomposition_gaussian_theta_transformations_2 hD
  set σ := τ₀ + z₀ • D with hσ
  have has_deriv_at_smul_single : ∀ z : ℂ, τ₀ + z • D = tau_deformation_by_basis σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • symmetric_single_entry_matrix p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [tau_deformation_by_basis, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [has_deriv_at_smul_single]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => theta_series_zero_linear_term M (tau_deformation_by_basis σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => theta_series_zero_linear_term M (τ₀ + z • D) c) =
        (fun u => theta_series_zero_linear_term M (tau_deformation_by_basis σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, has_deriv_at_smul_single z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => extended_frame_determinant M (tau_deformation_by_basis σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => extended_frame_determinant M (τ₀ + z • D) f) =
        (fun u => extended_frame_determinant M (tau_deformation_by_basis σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, has_deriv_at_smul_single z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma aeval_differentiable {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma polynomial_vanishing_transfer_gaussian_theta_transformations {g M : ℕ} (hθ : theta_local_analyticity) (hW : smooth_perturbation_property)
    {P Q : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ character_variety_points g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (h_tau0_nonneg : symmetric_positive_definite_complex_matrix τ₀) (hτ₁ : symmetric_positive_definite_complex_matrix τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (scaled_sum_elim M s₀ τ₀) P ≠ 0) : aeval (scaled_sum_elim M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with hd_def
  have hD : D.IsSymm := hτ₁.1.sub h_tau0_nonneg.1
  set Ω : Set ℂ := {z | symmetric_positive_definite_complex_matrix (τ₀ + z • D)} with sym_implies
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (analyticity_of_matrix_family (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show symmetric_positive_definite_complex_matrix _
    rw [e]
    exact convex_combination_preserves_property_gaussian_theta_transformations hz hw ha hb hab
  have h_sum_elim_eq : ∀ R : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (scaled_sum_elim M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := analyticity_of_matrix_family (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (aeval_differentiable (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set polynomial_expression_quadratic_form_packing_bounds := fun z => aeval (scaled_sum_elim M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set eval_mv_poly_times_discriminant_power := fun z => aeval (scaled_sum_elim M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [sym_implies] using h_tau0_nonneg
  have h1 : (1 : ℂ) ∈ Ω := by simpa [sym_implies, hd_def] using hτ₁
  have H_product_rule : ∀ z ∈ Ω, polynomial_expression_quadratic_form_packing_bounds z * eval_mv_poly_times_discriminant_power z = 0 := by
    intro z hz
    have := hPQ (scaled_sum_elim M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [polynomial_expression_quadratic_form_packing_bounds, eval_mv_poly_times_discriminant_power, scaled_sum_elim] using this
  have hP0 : polynomial_expression_quadratic_form_packing_bounds 0 ≠ 0 := by simpa [polynomial_expression_quadratic_form_packing_bounds] using hP
  have poly_nonzero_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), polynomial_expression_quadratic_form_packing_bounds z ≠ 0 :=
    ((h_sum_elim_eq P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have h_eval_vanishes_near : eval_mv_poly_times_discriminant_power =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [poly_nonzero_nhds, hopen.mem_nhds h0] with z hz h_product_rule_2
    exact (mul_eq_zero.1 (H_product_rule z h_product_rule_2)).resolve_left hz
  have house_zero_eq_zero_house_function_and_theta_polynomials := ((h_sum_elim_eq Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 h_eval_vanishes_near h1
  simpa [eval_mv_poly_times_discriminant_power, hd_def] using house_zero_eq_zero_house_function_and_theta_polynomials

public theorem prime_from_smoothness_gaussian_theta_transformations_2 : prime_from_smoothness_gaussian_theta_transformations_3 := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (derivation_rank_kernel_structure g M ⊕ Frame g M) ℂ) ∈ vanishing_ideal_gaussian_theta_transformations_3 g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [vanishing_ideal_gaussian_theta_transformations_3, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, imaginary_unit_matrix_property_gaussian_theta_transformations_2 g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [vanishing_ideal_gaussian_theta_transformations_3, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, h_tau0_nonneg, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact polynomial_vanishing_transfer_gaussian_theta_transformations hθ hW hPQ h_tau0_nonneg hτ₁ s₁ hx₀

end bounded_height_framework_2.gaussian_theta_transformations
