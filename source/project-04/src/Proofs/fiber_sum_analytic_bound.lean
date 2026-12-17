import Proofs.discriminant_local_sections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace fiber_sum_analytic_growth

variable {X ι : Type} [TopologicalSpace X] [Fintype ι] {n : ℕ} {U : structure_with_polynomial_data X n} {f : ι → X → ℂ}

theorem zero_set_of_polynomial_along_line_is_finite {Δ : MvPolynomial (Fin n) ℂ} {ξ : complex_vector_main_multivariable_approximation n} (hξ : MvPolynomial.eval ξ Δ ≠ 0) (v : complex_vector_main_multivariable_approximation n) :
    {s : ℂ | MvPolynomial.eval (ξ + s • v) Δ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun i => Polynomial.C (ξ i) + Polynomial.C (v i) * Polynomial.X) Δ
  have hP : ∀ s : ℂ, P.eval s = MvPolynomial.eval (ξ + s • v) Δ := fun s => by
    simp only [P]
    clear hξ P
    induction Δ using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, mul_comm s]
  have h0 : P ≠ 0 := fun h => hξ (by simpa [h] using (hP 0).symm)
  simpa only [Polynomial.IsRoot, hP] using Polynomial.finite_setOfPred_isRoot h0

theorem local_analytic_representation_of_sum (sh : covering_basic_properties) (hU : U.valid_branch_chart) (hf : ∀ i, U.holomorphic_on_chart (f i)) (ξ v : complex_vector_main_multivariable_approximation n) {s : ℂ}
    (hs : MvPolynomial.eval (ξ + s • v) U.Δ ≠ 0) : ∃ (k : ℕ) (g : Fin k → ℂ → ℂ), (∀ i, AnalyticAt ℂ (g i) s) ∧
      ∀ᶠ z in 𝓝 s, ∑ᶠ x ∈ U.fiber_of_p (ξ + z • v), le_sq_bound f x = le_sq_bound g z := by
  obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hs
  have hl : Differentiable ℂ fun z : ℂ => ξ + z • v := by fun_prop
  have ho : IsOpen ((fun z : ℂ => ξ + z • v) ⁻¹' ball (ξ + s • v) r) := isOpen_ball.preimage hl.continuous
  have hm := ho.mem_nhds (show s ∈ _ from mem_ball_self hr)
  let e := Fintype.equivFin (Fin U.max_fiber_cardinality × ι)
  refine ⟨_, fun j z => f (e.symm j).2 (σ (e.symm j).1 (ξ + z • v)), fun j => ?_, ?_⟩
  · exact ((hf _ _ _ (h1 _)).comp hl.differentiableOn fun _ hz => hz).analyticAt hm
  · filter_upwards [hm] with z hz
    rw [finsum_bijection_reindex_add (h2 _ hz)]
    simp only [le_sq_bound, main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation]
    rw [e.symm.sum_comp fun j => ‖f j.2 (σ j.1 (ξ + z • v))‖ ^ 2, Fintype.sum_prod_type]

theorem polynomial_growth_bound_on_fiber_sum (sh : covering_basic_properties) (hU : U.valid_branch_chart) {m : ℕ} (hf : ∀ i, f i ∈ U.cauchy_bounded_distance ((m : ℝ) • U.α))
    (ξ v : complex_vector_main_multivariable_approximation n) : ∃ C : ℝ, ∀ s : ℂ, ∑ᶠ x ∈ U.fiber_of_p (ξ + s • v), le_sq_bound f x ≤ C * (1 + ‖s‖ ^ 2) ^ m := by
  choose C hC using fun i => (hf i).2.2
  have hK : ∀ s : ℂ, 1 + squared_norm_sum_main_multivariable_approximation (ξ + s • v) ≤ (1 + 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation v) * (1 + ‖s‖ ^ 2) := fun s => by
    have h := variance_triangle_inequality ξ (s • v)
    rw [norm_sq_smul_norm_sq_properties_and_scaling] at h
    nlinarith [cone_squared_norm_nonnegativity v, mul_nonneg (cone_squared_norm_nonnegativity ξ) (sq_nonneg ‖s‖), sq_nonneg ‖s‖]
  have hK₀ : 0 ≤ 1 + 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation v := by linarith [cone_squared_norm_nonnegativity ξ, cone_squared_norm_nonnegativity v]
  refine ⟨U.max_fiber_cardinality * ((∑ i, |C i|) * (1 + 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation v) ^ m), fun s => ?_⟩
  by_cases hs : MvPolynomial.eval (ξ + s • v) U.Δ = 0
  · rw [fiber_empty_when_discriminant_vanishes hU hs, finsum_mem_empty]
    positivity
  obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hs
  have hm := mem_ball_self (x := ξ + s • v) hr
  rw [finsum_bijection_reindex_add (h2 _ hm), mul_assoc, mul_assoc, ← mul_pow, Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (∑ i, |C i| * ((1 + 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * squared_norm_sum_main_multivariable_approximation v) * (1 + ‖s‖ ^ 2)) ^ m)
    fun j _ => Finset.sum_le_sum fun i _ => ?_).trans_eq (by simp)
  have h := hC i _ ((h1 j).2.2 _ hm).1
  rw [Pi.smul_apply, smul_eq_mul, exp_m_alpha_eq_one_plus_p_pow_m, ((h1 j).2.2 _ hm).2] at h
  have h0 := one_plus_sum_sq_norms_pos (ξ + s • v)
  exact h.trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ h0.le (hK s) m) (by positivity) (abs_nonneg _))

end fiber_sum_analytic_growth

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
