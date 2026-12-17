import Proofs.liouville_chart_bounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section Length
variable {ι : Type} [Fintype ι]

theorem cone_squared_norm_nonnegativity (v : ι → ℂ) : 0 ≤ squared_norm_sum_main_multivariable_approximation v := Finset.sum_nonneg fun _ _ => by positivity

theorem one_le_one_plus_norm_bound (v : ι → ℂ) : 1 ≤ 1 + squared_norm_sum_main_multivariable_approximation v := le_add_of_nonneg_right (cone_squared_norm_nonnegativity v)

theorem one_plus_sum_sq_norms_pos (v : ι → ℂ) : 0 < 1 + squared_norm_sum_main_multivariable_approximation v := one_pos.trans_le (one_le_one_plus_norm_bound v)

theorem sum_sq_norms_continuous : Continuous (squared_norm_sum_main_multivariable_approximation : (ι → ℂ) → ℝ) := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  fun_prop

theorem sum_sq_norms_eq_zero_iff (v : ι → ℂ) : squared_norm_sum_main_multivariable_approximation v = 0 ↔ v = 0 := by
  unfold main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  simp [funext_iff]

theorem component_sq_le_sum_sq_norms (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem norm_sq_bounded_by_component_sum (v : ι → ℂ) : ‖v‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation v := by
  rw [← Real.le_sqrt (norm_nonneg _) (cone_squared_norm_nonnegativity v), pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun i => (Real.le_sqrt (norm_nonneg _) (cone_squared_norm_nonnegativity v)).2 (component_sq_le_sum_sq_norms v i)

theorem sum_sq_norms_le_card_mul_norm_sq (v : ι → ℂ) : squared_norm_sum_main_multivariable_approximation v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  have h : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := fun i _ => by
    gcongr
    exact norm_le_pi_norm v i
  simpa [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation] using Finset.sum_le_card_nsmul _ _ _ h

theorem sum_sq_norms_smul (c : ℂ) (v : ι → ℂ) : squared_norm_sum_main_multivariable_approximation (c • v) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation v := by
  simp [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, mul_pow, Finset.mul_sum]

theorem sum_sq_norms_add_le (v w : ι → ℂ) : squared_norm_sum_main_multivariable_approximation (v + w) ≤ 2 * squared_norm_sum_main_multivariable_approximation v + 2 * squared_norm_sum_main_multivariable_approximation w := by
  simp only [main_multivariable_approximation.squared_norm_sum_main_multivariable_approximation, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖(v + w) i‖ ^ 2 ≤ (‖v i‖ + ‖w i‖) ^ 2 := by
    gcongr
    exact norm_add_le _ _
  nlinarith [sq_nonneg (‖v i‖ - ‖w i‖)]

theorem weight_close_points_bound {v w : ι → ℂ} (h : ‖w - v‖ ≤ 1) :
    1 + squared_norm_sum_main_multivariable_approximation w ≤ (2 * Fintype.card ι + 2) * (1 + squared_norm_sum_main_multivariable_approximation v) := by
  have h1 := sum_sq_norms_add_le v (w - v)
  have h2 := sum_sq_norms_le_card_mul_norm_sq (w - v)
  have h3 : ‖w - v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h
  have h4 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [add_sub_cancel] at h1
  nlinarith [cone_squared_norm_nonnegativity v, mul_nonneg h4 (cone_squared_norm_nonnegativity v), mul_le_mul_of_nonneg_left h3 h4]

end Length

variable {n : ℕ}

theorem mv_poly_eval_differentiable_monodromy_covering_lifts (Q : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : lifting_data_valuation_ring_axioms n => MvPolynomial.eval ξ Q := by
  simp only [MvPolynomial.eval_eq']
  fun_prop

theorem mv_polynomial_nonzero_set_open (Q : MvPolynomial (Fin n) ℂ) : IsOpen {ξ : lifting_data_valuation_ring_axioms n | MvPolynomial.eval ξ Q ≠ 0} :=
  isOpen_ne_fun (mv_poly_eval_differentiable_monodromy_covering_lifts Q).continuous continuous_const

theorem exists_eval_ne_zero_charZero {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) : ∃ ξ : lifting_data_valuation_ring_axioms n, MvPolynomial.eval ξ Q ≠ 0 := by
  by_contra! h
  exact hQ (MvPolynomial.funext fun ξ => by simpa using h ξ)

theorem nonzero_polynomial_nonvanishing_dense {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    Dense {ξ : lifting_data_valuation_ring_axioms n | MvPolynomial.eval ξ Q ≠ 0} := by
  obtain ⟨poly_family, h₀⟩ := exists_eval_ne_zero_charZero hQ
  have ha : AnalyticOnNhd ℂ (fun ξ : lifting_data_valuation_ring_axioms n => MvPolynomial.eval ξ Q) univ := AnalyticOnNhd.eval_mvPolynomial Q
  intro ξ
  rw [mem_closure_iff_frequently]
  intro h
  exact h₀ (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ξ)
    (h.mono fun ζ hζ => by simpa using hζ) (mem_univ poly_family))

private theorem mv_polynomial_eval_growth_bound_sqrt (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : lifting_data_valuation_ring_axioms n, ‖MvPolynomial.eval ξ Q‖ ≤ C * √(1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖ + 1, by positivity, fun ξ => ?_⟩
  have h1 : 1 ≤ √(1 + squared_norm_sum_main_multivariable_approximation ξ) := Real.one_le_sqrt.2 (one_le_one_plus_norm_bound ξ)
  have h2 : ∀ i, ‖ξ i‖ ≤ √(1 + squared_norm_sum_main_multivariable_approximation ξ) := fun i =>
    Real.le_sqrt_of_sq_le (by linarith [component_sq_le_sum_sq_norms ξ i])
  calc ‖MvPolynomial.eval ξ Q‖ ≤ ∑ d ∈ Q.support, ‖Q.coeff d‖ * √(1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
        rw [MvPolynomial.eval_eq]
        refine norm_sum_le_of_le _ fun d hd => ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ ≤ ∏ i ∈ d.support, √(1 + squared_norm_sum_main_multivariable_approximation ξ) ^ d i := by
              simp only [norm_pow]
              gcongr with i
              exact h2 i
          _ ≤ _ := by
              rw [Finset.prod_pow_eq_pow_sum]
              exact pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        gcongr
        linarith

theorem mvpoly_complex_growth_bound (Q : MvPolynomial (Fin n) ℂ) :
    ∃ C > (0 : ℝ), ∀ ξ : lifting_data_valuation_ring_axioms n, ‖MvPolynomial.eval ξ Q‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation ξ) ^ Q.totalDegree := by
  obtain ⟨C, hC, h⟩ := mv_polynomial_eval_growth_bound_sqrt Q
  refine ⟨C, hC, fun ξ => (h ξ).trans ?_⟩
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr (one_le_one_plus_norm_bound ξ))

theorem open_set_is_countable_union_of_balls {O : Set (lifting_data_valuation_ring_axioms n)} (hO : IsOpen O) :
    ∃ (c : ℕ → lifting_data_valuation_ring_axioms n) (r : ℕ → ℝ), ⋃ k, ball (c k) (r k) = O := by
  obtain ⟨T, hT, hU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : {z : lifting_data_valuation_ring_axioms n × ℝ // ball z.1 z.2 ⊆ O} => ball z.1.1 z.1.2) fun _ => isOpen_ball
  let z₀ : {z : lifting_data_valuation_ring_axioms n × ℝ // ball z.1 z.2 ⊆ O} := ⟨(0, 0), by simp⟩
  obtain ⟨e, he⟩ := (hT.insert z₀).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun k => (e k).1.1, fun k => (e k).1.2, subset_antisymm (iUnion_subset fun k => (e k).2) fun ξ hξ => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO ξ hξ
  have hm : ξ ∈ ⋃ z ∈ T, ball z.1.1 z.1.2 := hU ▸ mem_iUnion.2 ⟨⟨(ξ, r), hb⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, h_specializes⟩ := mem_iUnion₂.1 hm
  obtain ⟨k, rfl⟩ : z ∈ range e := he ▸ mem_insert_of_mem _ hz
  exact mem_iUnion.2 ⟨k, h_specializes⟩

theorem valuation_nonneg_on_module {X : Type} (U : structure_with_polynomial_data X n) (x : X) : 0 ≤ U.α x := Real.log_nonneg (one_le_one_plus_norm_bound _)

theorem exp_m_alpha_eq_one_plus_p_pow_m {X : Type} (U : structure_with_polynomial_data X n) (m : ℕ) (x : X) :
    Real.exp (m * U.α x) = (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m := by
  rw [Real.exp_nat_mul, structure_with_polynomial_data.α, Real.exp_log (one_plus_sum_sq_norms_pos _)]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
