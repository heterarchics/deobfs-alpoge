module
public import Proofs.symplectic_theta_conjecture

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem symmetric_matrix_decomposition_gaussian_theta_transformations_4 (D : Matrix (Fin g) (Fin g) ℂ) (hD : D.IsSymm) :
    ∃ v : upper_triangle_indices g → ℂ, ∑ p, v p • symmetric_single_entry_matrix p = D := by
  refine ⟨fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.2 / 2 else D p.1.1 p.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : upper_triangle_indices g)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [symmetric_single_entry_matrix, min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp only [symmetric_single_entry_matrix, min_self, max_self, ite_true, Matrix.smul_apply,
        Matrix.add_apply, single_apply, and_self, smul_eq_mul]
      ring
    · simp [symmetric_single_entry_matrix, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hD.apply b a]
  · rintro ⟨⟨i, j⟩, hij⟩ - hp
    have h1 : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_left hij, max_eq_right hij]))
    have h2 : ¬(j = a ∧ i = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_right hij, max_eq_left hij]))
    simp [symmetric_single_entry_matrix, h1, h2]
  · simp

private theorem convexity_of_positive_definite_condition {A B : Matrix (Fin g) (Fin g) ℂ} (hA : symmetric_positive_definite_complex_matrix A)
    (hB : symmetric_positive_definite_complex_matrix B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    symmetric_positive_definite_complex_matrix ((a : ℂ) • A + (b : ℂ) • B) := by
  unfold symmetric_positive_definite_complex_matrix at *
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, etale_lifting_3⟩ := hB
  refine ⟨(hA1.smul _).add (hB1.smul _), ?_⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ((a : ℂ) • A + (b : ℂ) • B).map Complex.im =
      a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions]
  rcases ha.lt_or_eq with ha' | rfl
  · exact (hA2.smul ha').add_posSemidef (etale_lifting_3.posSemidef.smul hb)
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using etale_lifting_3

private theorem convex_set_of_shifted_matrices (τ₀ D : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ {z : ℂ | symmetric_positive_definite_complex_matrix (τ₀ + z • D)} := by
  intro x hx y hy a b ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : τ₀ + (a • x + b • y) • D = (a : ℂ) • (τ₀ + x • D) + (b : ℂ) • (τ₀ + y • D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(τ₀ i j)) * hab'
  rw [Set.mem_ofPred_eq, key]
  exact convexity_of_positive_definite_condition hx hy ha hb hab

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 : symmetric_positive_definite_complex_matrix (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [h]
  exact PosDef.one

private theorem local_openness_and_differentiability (hS : theta_local_analyticity) (M : ℕ)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : symmetric_positive_definite_complex_matrix (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, symmetric_positive_definite_complex_matrix (τ₀ + z • D)) ∧
      ∀ c : derivation_rank_kernel_structure g M,
        DifferentiableAt ℂ (fun z => theta_series_zero_linear_term M (τ₀ + z • D) c) z₀ := by
  obtain ⟨v, ratio_le_sum_cross⟩ := symmetric_matrix_decomposition_gaussian_theta_transformations_4 D hD
  obtain ⟨ε, hε, hball, hC⟩ := hS g M _ hz₀
  have has_deriv_at_smul_single : ∀ z : ℂ, τ₀ + z • D = tau_deformation_by_basis (τ₀ + z₀ • D) ((z - z₀) • v) := by
    intro z
    have hsum : ∑ p, ((z - z₀) • v) p • symmetric_single_entry_matrix p = (z - z₀) • D := by
      rw [← ratio_le_sum_cross, Finset.smul_sum]
      simp [smul_smul]
    unfold tau_deformation_by_basis
    rw [hsum, sub_smul]
    abel
  have hdl : Differentiable ℂ fun z : ℂ => (z - z₀) • v := by fun_prop
  have hmem : ∀ᶠ z in 𝓝 z₀, (z - z₀) • v ∈ Metric.ball (0 : upper_triangle_indices g → ℂ) ε := by
    refine hdl.continuous.continuousAt.eventually_mem ?_
    simpa using Metric.ball_mem_nhds (0 : upper_triangle_indices g → ℂ) hε
  refine ⟨hmem.mono fun z hz => ?_, fun c => ?_⟩
  · rw [has_deriv_at_smul_single z]
    exact hball _ (mem_ball_zero_iff.mp hz)
  · have hd : DifferentiableAt ℂ (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis (τ₀ + z₀ • D) t) c)
        ((z₀ - z₀) • v) := by
      rw [sub_self, zero_smul]
      exact ((hC c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero
    have heq : (fun z => theta_series_zero_linear_term M (τ₀ + z • D) c) =
        (fun t => theta_series_zero_linear_term M (tau_deformation_by_basis (τ₀ + z₀ • D) t) c) ∘ fun z => (z - z₀) • v := by
      funext z
      simp only [Function.comp_apply, ← has_deriv_at_smul_single z]
    rw [heq]
    exact hd.comp z₀ (hdl z₀)

private theorem differentiability_of_mv_polynomial_eval {ι : Type*} (F : ℂ → ι → ℂ) {z₀ : ℂ}
    (hF : ∀ i, DifferentiableAt ℂ (fun z => F z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (F z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    fun_prop

theorem primality_from_hypothesis : primality_from_theta_analyticity := by
  intro hS g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) ∈ vanishing_ideal_of_tau_set g M := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : eval_tau_at_c M (I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ tau_eigenvalue_span g M :=
      ⟨_, imaginary_unit_matrix_property_gaussian_theta_transformations_2, 1, by simp⟩
    have := (mem_vanishingIdeal_iff.mp h1) _ hmem
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    unfold vanishing_ideal_of_tau_set at hP hPQ ⊢
    rw [mem_vanishingIdeal_iff] at hP hPQ ⊢
    push Not at hP
    obtain ⟨x₀, ⟨τ₀, h_tau0_nonneg, s₀, rfl⟩, hx₀⟩ := hP
    rintro x ⟨τ₁, hτ₁, s₁, rfl⟩
    set D := τ₁ - τ₀ with hd_def
    have hD : D.IsSymm := hτ₁.1.sub h_tau0_nonneg.1
    set Ω : Set ℂ := {z : ℂ | symmetric_positive_definite_complex_matrix (τ₀ + z • D)} with sym_implies
    let F : ℂ → derivation_rank_kernel_structure g M → ℂ := fun z c =>
      (s₀ + z * (s₁ - s₀)) * theta_series_zero_linear_term M (τ₀ + z • D) c
    have h_eigenvalue_span : ∀ z ∈ Ω, F z ∈ tau_eigenvalue_span g M := fun z hz =>
      ⟨τ₀ + z • D, hz, s₀ + z * (s₁ - s₀), by funext c; simp [F, eval_tau_at_c]⟩
    have h_exists_f_2 : ∀ z ∈ Ω, ∀ c, DifferentiableAt ℂ (fun w => F w c) z := by
      intro z hz c
      exact ((differentiableAt_const s₀).add (differentiableAt_id.mul_const _)).mul
        ((local_openness_and_differentiability hS M hD hz).2 c)
    have hopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => (local_openness_and_differentiability hS M hD hz).1
    have h0 : (0 : ℂ) ∈ Ω := by simpa [sym_implies] using h_tau0_nonneg
    have h1 : (1 : ℂ) ∈ Ω := by simpa [sym_implies, hd_def] using hτ₁
    have hF0 : F 0 = s₀ • eval_tau_at_c M τ₀ := by funext c; simp [F, eval_tau_at_c]
    have spectrum_map_composition : F 1 = s₁ • eval_tau_at_c M τ₁ := by funext c; simp [F, eval_tau_at_c, hd_def]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ Ω, aeval (F z) P * aeval (F z) Q = 0 := by
      intro z hz
      have h := hPQ (F z) (h_eigenvalue_span z hz)
      rwa [map_mul] at h
    have hfne : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (F z) P ≠ 0 :=
      (differentiability_of_mv_polynomial_eval F (h_exists_f_2 0 h0) P).continuousAt.eventually_ne (by rwa [hF0])
    have aeval_homogeneous_scaling_independence_valuation : (fun z => aeval (F z) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hopen.mem_nhds h0, hfne] with z hz hfz
      exact (mul_eq_zero.mp (house_zero_eq_zero_house_function_and_theta_polynomials z hz)).resolve_left hfz
    have hdiff : DifferentiableOn ℂ (fun z => aeval (F z) Q) Ω := fun z hz =>
      (differentiability_of_mv_polynomial_eval F (h_exists_f_2 z hz) Q).differentiableWithinAt
    have cubic_diophantine_bound_for_helper_fn := (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_set_of_shifted_matrices τ₀ D).isPreconnected h0 aeval_homogeneous_scaling_independence_valuation
    simpa [spectrum_map_composition] using cubic_diophantine_bound_for_helper_fn h1

end bounded_height_framework_2.gaussian_theta_transformations
