import Proofs.empty_module_23
import Proofs.hermitian_theta_determinant_bound
import Proofs.transcendence_degree_bound_2

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations MvPolynomial MeasureTheory

variable {g M : ℕ}

theorem lower_bound_for_even_M (hL : def_factorial_power_bound g ≤ M) (h₂ : Even M) :
    lower_bound_on_supremum g M (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) :=
  fun _ h => sup_norm_det_lower_bound hL h₂ h

theorem existence_of_delta_for_divisible_M (hM : 0 < M) (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) :
    ∃ δ, algebraic_independence_rank_property g M hM δ := by
  obtain ⟨δ, h⟩ := transcendence_degree_bound_matrix_quadratic_forms_3 hM hL h₄
  refine ⟨δ, fun τ hτ L _ _ i y hy F _ _ ρ hρ L'' _ _ K'' _ _ _ _ _ _ a => ?_⟩
  exact h τ hτ L i y hy F ρ hρ L'' K'' a (fun j => sum_over_coefficient_times_generator hM ρ (a j)) fun _ => rfl

section
variable {L F : Type} [Field L] [Field F] [Algebra L F] {s : L →+* ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
  {σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M} {ε : derivation_rank_kernel_structure g M → ℂ}
  {ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F}

private theorem differentiability_of_evaluation_map (h : symmetric_positive_definite_complex_matrix τ) (P : MvPolynomial (derivation_rank_kernel_structure g M) L) :
    Differentiable ℂ (twisted_polynomial_eval s τ σ ε P) := by
  unfold twisted_polynomial_eval
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simpa only [eval₂_add] using hP.fun_add hQ
  | mul_X P c hP =>
    simpa only [eval₂_mul, eval₂_X] using hP.fun_mul ((differentiability_of_complex_matrix_function h (σ c)).const_mul (ε c))

private theorem eval_zero_iff_map_eval_zero (ker : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    (P : MvPolynomial (derivation_rank_kernel_structure g M) L) : ρ P = 0 ↔ twisted_polynomial_eval s τ σ ε P = 0 := by
  rw [← RingHom.mem_ker, ker, evaluation_ideal_gaussian_theta_transformations_4, RingHom.mem_ker]
  refine Eq.congr_left (funext fun z => ?_)
  exact eval₂_comp_left (Pi.evalRingHom (fun _ => ℂ) z) _ _ P

private theorem ratio_of_evaluations_off_null_set (h : symmetric_positive_definite_complex_matrix τ) (ker : RingHom.ker ρ = evaluation_ideal_gaussian_theta_transformations_4 L s τ M σ ε)
    {o : derivation_rank_kernel_structure g M} (ho : ρ (X o) ≠ 0) (c : derivation_rank_kernel_structure g M) : ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧
      ∀ z ∉ Z, ε o * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ o) ≠ 0 → twisted_rational_eval s τ σ ε ρ (ρ (X c) / ρ (X o)) z =
        ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ c) / (ε o * theta_series_with_shift_gaussian_theta_transformations_3 M τ z (σ o)) := by
  have e : ∃ PQ : MvPolynomial (derivation_rank_kernel_structure g M) L × MvPolynomial (derivation_rank_kernel_structure g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ (X c) / ρ (X o) = ρ PQ.1 / ρ PQ.2 := ⟨(X c, X o), ho, rfl⟩
  obtain ⟨p, q⟩ := e.choose_spec
  refine ⟨_, zero_set_measure_zero_matrix_quadratic_forms (differentiability_of_evaluation_map h e.choose.2) (mt (eval_zero_iff_map_eval_zero ker _).2 p),
    fun z hz n => ?_⟩
  have := congrFun ((eval_zero_iff_map_eval_zero ker (e.choose.1 * X o - X c * e.choose.2)).1 (by
    rw [map_sub, map_mul, map_mul, (div_eq_div_iff ho p).1 q, sub_self])) z
  rw [twisted_rational_eval, dite_eq_left e, div_eq_div_iff hz n, ← sub_eq_zero]
  simpa only [twisted_polynomial_eval, eval₂_sub, eval₂_mul, eval₂_X, Pi.zero_apply] using this

end

theorem property_for_even_M (hM : 0 < M) (h₂ : Even M) : injectivity_property_holds g M hM := by
  intro _ _ L _ _ _ _ _ F _ _ ρ _ s τ σ ε hτ hε ker
  have ε₀ (c) : ε c ≠ 0 := norm_ne_zero_iff.1 ((hε c).trans_ne one_ne_zero)
  obtain ⟨Z, morphism_evaluation_at_points, ne, sep⟩ := distinct_theta_ratios_on_fundamental_domain hτ hM.ne' h₂ (σ (zero_cocycle hM))
  have ho : ρ (X (zero_cocycle hM)) ≠ 0 := fun e => theta_function_nonvanishing_matrix_quadratic_forms hτ (σ (zero_cocycle hM))
    (funext fun z => by simpa [twisted_polynomial_eval, ε₀] using congrFun ((eval_zero_iff_map_eval_zero ker _).1 e) z)
  choose W hW k using ratio_of_evaluations_off_null_set hτ ker ho
  refine ⟨Z ∪ ⋃ c, W c, measure_union_null morphism_evaluation_at_points (measure_iUnion_null hW), ?_⟩
  rintro z ⟨⟨p, q, b, e⟩, m⟩ z' ⟨⟨p', q', b', e'⟩, m'⟩ o
  rw [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at m m'
  obtain ⟨c, hc⟩ := sep p q p' q' b b' z m.1 z' m'.1 e e' o
  obtain ⟨c, rfl⟩ := σ.surjective c
  refine ⟨c, fun f => hc ?_⟩
  rw [k c z (m.2 c) (mul_ne_zero (ε₀ _) (ne z m.1)), k c z' (m'.2 c) (mul_ne_zero (ε₀ _) (ne z' m'.1)),
    mul_div_mul_comm, mul_div_mul_comm] at f
  exact mul_left_cancel₀ (div_ne_zero (ε₀ _) (ε₀ _)) f

theorem uniform_M0_existence (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ (δ : ℕ) (b₀ : ℝ), 0 < b₀ ∧
    lower_bound_on_supremum g M b₀ ∧ algebraic_independence_rank_property g M hM δ ∧ injectivity_property_holds g M hM := by
  refine ⟨4 * def_factorial_power_bound g, by unfold def_factorial_power_bound; positivity, fun M hM hd => ?_⟩
  have hL : def_factorial_power_bound g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  obtain ⟨δ, h⟩ := existence_of_delta_for_divisible_M hM hL h₄
  exact ⟨δ, _, by positivity, lower_bound_for_even_M hL h₂, h, property_for_even_M hM h₂⟩

end matrix_quadratic_forms_2
