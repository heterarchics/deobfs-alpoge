module
public import Proofs.spinning_action_symplectic

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix MvPolynomial Filter Topology

private theorem mv_poly_in_ideal_iff_vanishing {g M : ℕ} (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :
    P ∈ theta_ideal g M ↔
      ∀ (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ → eval (s • theta_series_zero_linear_term M τ) P = 0 := by
  have key : ∀ σ : ℂ × {τ : Matrix (Fin g) (Fin g) ℂ // symmetric_positive_definite_complex_matrix τ},
      theta_evaluation_map g M P σ = eval (σ.1 • theta_series_zero_linear_term M σ.2.1) P := by
    intro σ
    induction P using MvPolynomial.induction_on with
    | C a => simp [theta_evaluation_map]
    | add p q hp hq => simp [hp, hq]
    | mul_X p c hp =>
      rw [map_mul, Pi.mul_apply, hp]
      simp [theta_evaluation_map]
  rw [theta_ideal, RingHom.mem_ker]
  constructor
  · intro h s τ hτ
    rw [← key ⟨s, ⟨τ, hτ⟩⟩]
    exact congrFun h ⟨s, ⟨τ, hτ⟩⟩
  · intro h
    funext σ
    rw [key]
    exact h σ.1 σ.2.1 σ.2.2

private theorem imaginary_unit_matrix_property_gaussian_theta_transformations_2 (g : ℕ) :
    symmetric_positive_definite_complex_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij]
  rw [h]
  exact PosDef.one

private def row_add_scaled {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (x : Fin g → ℝ) : ℝ :=
  x ⬝ᵥ (τ.map Complex.im *ᵥ x) + t.re * (x ⬝ᵥ (Δ.map Complex.im *ᵥ x)) +
    t.im * (x ⬝ᵥ (Δ.map Complex.re *ᵥ x))

private def positive_definite_t_set {g : ℕ} (τ Δ : Matrix (Fin g) (Fin g) ℂ) : Set ℂ :=
  {t | ∀ x ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < row_add_scaled τ Δ t x}

variable {g : ℕ}

private theorem im_part_linear_perturbation (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) :
    (τ + t • Δ).map Complex.im =
      τ.map Complex.im + t.re • Δ.map Complex.im + t.im • Δ.map Complex.re := by
  ext i j
  simp [Complex.mul_im]
  ring

private theorem quadratic_form_eq_im_part (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (x : Fin g → ℝ) :
    x ⬝ᵥ ((τ + t • Δ).map Complex.im *ᵥ x) = row_add_scaled τ Δ t x := by
  rw [im_part_linear_perturbation]
  simp [row_add_scaled, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]

private theorem quadratic_form_homogeneous_gaussian_theta_transformations (τ Δ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (c : ℝ)
    (x : Fin g → ℝ) : row_add_scaled τ Δ t (c • x) = c ^ 2 * row_add_scaled τ Δ t x := by
  simp only [row_add_scaled, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

private theorem pos_def_implies_t_in_set {τ Δ : Matrix (Fin g) (Fin g) ℂ} {t : ℂ}
    (h : symmetric_positive_definite_complex_matrix (τ + t • Δ)) : t ∈ positive_definite_t_set τ Δ := by
  intro x hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [← quadratic_form_eq_im_part]
  simpa using h.2.dotProduct_mulVec_pos hx0

private theorem t_in_set_implies_pos_def {τ Δ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hΔ : Δ.IsSymm) {t : ℂ} (ht : t ∈ positive_definite_t_set τ Δ) : symmetric_positive_definite_complex_matrix (τ + t • Δ) := by
  have hs : (τ + t • Δ).IsSymm := hτ.add (hΔ.smul t)
  refine ⟨hs, PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · change ((τ + t • Δ).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hs.eq]
  · rw [star_trivial, quadratic_form_eq_im_part]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, hn]
    have hpos := ht _ hy
    have e : row_add_scaled τ Δ t x = ‖x‖ ^ 2 * row_add_scaled τ Δ t (‖x‖⁻¹ • x) := by
      rw [quadratic_form_homogeneous_gaussian_theta_transformations, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]
    rw [e]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hx) 2) hpos

private theorem pos_def_t_set_is_open (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    IsOpen (positive_definite_t_set τ Δ) := by
  have hq : ∀ A : Matrix (Fin g) (Fin g) ℝ,
      Continuous fun p : ℂ × (Fin g → ℝ) => p.2 ⬝ᵥ (A *ᵥ p.2) := fun A =>
    continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)
  have hc : Continuous fun p : ℂ × (Fin g → ℝ) => row_add_scaled τ Δ p.1 p.2 :=
    ((hq _).add ((Complex.continuous_re.comp continuous_fst).mul (hq _))).add
      ((Complex.continuous_im.comp continuous_fst).mul (hq _))
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun s x => 0 < row_add_scaled τ Δ s x) fun x hx =>
      (isOpen_lt continuous_const hc).mem_nhds (ht x hx)

private theorem pos_def_t_set_is_convex (τ Δ : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ (positive_definite_t_set τ Δ) := by
  intro s hs t ht a b ha hb hab x hx
  have e : row_add_scaled τ Δ (a • s + b • t) x = a * row_add_scaled τ Δ s x + b * row_add_scaled τ Δ t x := by
    simp only [row_add_scaled, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    linear_combination (-(x ⬝ᵥ (τ.map Complex.im *ᵥ x))) * hab
  rw [e]
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using ht x hx
  · exact add_pos_of_pos_of_nonneg (mul_pos h (hs x hx)) (mul_nonneg hb (ht x hx).le)

private theorem eval_composition_differentiable (hθ : differentiability_of_theta_series) {M : ℕ}
    (a b : ℂ) (τ Δ : Matrix (Fin g) (Fin g) ℂ) (hΔ : Δ.IsSymm)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) :
    DifferentiableOn ℂ (fun t : ℂ => eval ((a + t * b) • theta_series_zero_linear_term M (τ + t • Δ)) P)
      {t | symmetric_positive_definite_complex_matrix (τ + t • Δ)} := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact differentiableOn_const a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq
  | mul_X p c hp =>
    simp only [eval_mul, eval_X, Pi.smul_apply, smul_eq_mul]
    exact hp.mul (((differentiableOn_const a).add (differentiableOn_id.mul
      (differentiableOn_const b))).mul (hθ g M c τ Δ hΔ))

theorem differentiability_implies_prime_ideal_main : differentiability_implies_prime_ideal := by
  intro hθ g M
  refine ⟨?_, fun {P Q} hPQ => ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (derivation_rank_kernel_structure g M) ℂ) ∈ theta_ideal g M := htop ▸ Submodule.mem_top
    have := (mv_poly_in_ideal_iff_vanishing 1).1 h1 1 _ (imaginary_unit_matrix_property_gaussian_theta_transformations_2 g)
    simp at this
  · by_contra kernel_nonzero
    obtain ⟨hP, hQ⟩ := not_or.1 kernel_nonzero
    simp only [mv_poly_in_ideal_iff_vanishing, not_forall] at hP hQ
    obtain ⟨s₁, τ₁, hτ₁, hP₁⟩ := hP
    obtain ⟨s₂, τ₂, hτ₂, hQ₂⟩ := hQ
    have hΔ : (τ₂ - τ₁).IsSymm := hτ₂.1.sub hτ₁.1
    have hUS : positive_definite_t_set τ₁ (τ₂ - τ₁) ⊆ {t | symmetric_positive_definite_complex_matrix (τ₁ + t • (τ₂ - τ₁))} :=
      fun t ht => t_in_set_implies_pos_def hτ₁.1 hΔ ht
    have h0 : (0 : ℂ) ∈ positive_definite_t_set τ₁ (τ₂ - τ₁) := pos_def_implies_t_in_set (by simpa using hτ₁)
    have h1 : (1 : ℂ) ∈ positive_definite_t_set τ₁ (τ₂ - τ₁) := pos_def_implies_t_in_set (by simpa using hτ₂)
    have hUo := pos_def_t_set_is_open τ₁ (τ₂ - τ₁)
    have hf := (eval_composition_differentiable hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ P).mono hUS
    have hh := (eval_composition_differentiable hθ s₁ (s₂ - s₁) τ₁ (τ₂ - τ₁) hΔ Q).mono hUS
    have rational_in_zmultiples_implies_zero : eval ((s₁ + (0 : ℂ) * (s₂ - s₁)) • theta_series_zero_linear_term M (τ₁ + (0 : ℂ) • (τ₂ - τ₁))) P
        ≠ 0 := by simpa using hP₁
    have aeval_homogeneous_scaling_independence_valuation : (fun t : ℂ => eval ((s₁ + t * (s₂ - s₁)) •
        theta_series_zero_linear_term M (τ₁ + t • (τ₂ - τ₁))) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [(hf.continuousOn.continuousAt (hUo.mem_nhds h0)).eventually_ne rational_in_zmultiples_implies_zero,
        hUo.mem_nhds h0] with t hft htU
      have hz := (mv_poly_in_ideal_iff_vanishing (P * Q)).1 hPQ (s₁ + t * (s₂ - s₁)) _ (hUS htU)
      rw [eval_mul] at hz
      exact (mul_eq_zero.1 hz).resolve_left hft
    have house_zero_eq_zero_house_function_and_theta_polynomials := (hh.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (pos_def_t_set_is_convex τ₁ (τ₂ - τ₁)).isPreconnected h0 aeval_homogeneous_scaling_independence_valuation h1
    exact hQ₂ (by simpa using house_zero_eq_zero_house_function_and_theta_polynomials)

end bounded_height_framework_2.gaussian_theta_transformations
