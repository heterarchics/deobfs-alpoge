import Proofs.discriminant_local_sections

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

namespace finite_dim_span_polynomial_bound

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n}

omit [TopologicalSpace X] in
private theorem unit_indexed_norm_squared (f : X → ℂ) (x : X) : le_sq_bound (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
  simp [le_sq_bound, squared_norm_sum_main_multivariable_approximation]

omit [TopologicalSpace X] in
private theorem finite_sum_bounded_by_card_times_bound {S : Set X} (hS : S.Finite) {g : X → ℝ} {c : ℝ} (h : ∀ x ∈ S, g x ≤ c) :
    ∑ᶠ x ∈ S, g x ≤ S.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS, Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => h x (hS.mem_toFinset.1 hx)

omit [TopologicalSpace X] in
private theorem nonneg_term_le_finite_sum {S : Set X} (hS : S.Finite) {g : X → ℝ} (h : ∀ x, 0 ≤ g x) {x : X} (hx : x ∈ S) :
    g x ≤ ∑ᶠ x ∈ S, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS]
  exact Finset.single_le_sum (fun y _ => h y) (hS.mem_toFinset.2 hx)

private theorem max_one_div_mul_le_one_add {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) : max 1 (t / r) * r ≤ 1 + t := by
  rw [max_mul_of_nonneg _ _ hr.le, div_mul_cancel₀ _ hr.ne', one_mul]
  exact max_le (by linarith) (by linarith)

theorem vanishing_from_high_order_bound (sh : covering_basic_properties) (be : covering_local_bound_estimate) (hU : U.valid_branch_chart) {m : ℕ} {f : X → ℂ}
    (hf : f ∈ U.cauchy_bounded_distance ((m : ℝ) • U.α)) {ξ : complex_vector_main_multivariable_approximation n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) {C : ℝ}
    (h : ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.fiber_of_p ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ (m + 1)) : f = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and ((mv_polynomial_nonzero_set_open U.Δ).mem_nhds hξ))
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hf.2.1 x hx
  set t := ‖U.p x - ξ‖ with ht
  set K := (U.max_fiber_cardinality : ℝ) * C ^ 2 * (1 + t) ^ (2 * m) with hK
  have key : ∀ r, 0 < r → r < r₀ → r ≤ 1 → ‖f x‖ ^ 2 ≤ K * r ^ 2 := by
    intro r hr hr₁ hr₂
    have hb := be n X U Unit (fun _ => f) m ξ r (U.max_fiber_cardinality * (C ^ 2 * r ^ (2 * m + 2))) hU (fun _ => hf) hr
      (fun ζ hζ => by
        obtain ⟨h₁, h₂⟩ := hball ζ (closedBall_subset_ball hr₁ hζ)
        refine ⟨h₂, ?_⟩
        rw [← (sh n X U hU).2.1 ζ h₂]
        refine finite_sum_bounded_by_card_times_bound (hU.2.2.2 ζ) fun y hy => ?_
        rw [unit_indexed_norm_squared]
        have h₃ : ‖ζ - ξ‖ ≤ r := mem_closedBall_iff_norm.1 hζ
        calc ‖f y‖ ^ 2 ≤ (|C| * r ^ (m + 1)) ^ 2 := by
              gcongr
              exact (h₁ y hy).trans (by gcongr; exact le_abs_self C)
          _ = C ^ 2 * r ^ (2 * m + 2) := by rw [mul_pow, sq_abs]; ring) (U.p x)
    have h₁ := nonneg_term_le_finite_sum (hU.2.2.2 (U.p x)) (g := le_sq_bound fun _ : Unit => f) (fun y => cone_squared_norm_nonnegativity _)
      (x := x) ⟨hx, rfl⟩
    rw [unit_indexed_norm_squared] at h₁
    calc ‖f x‖ ^ 2 ≤ _ := h₁.trans hb
      _ = U.max_fiber_cardinality * C ^ 2 * (max 1 (t / r) * r) ^ (2 * m) * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := by
        have := max_one_div_mul_le_one_add hr hr₂ (norm_nonneg (U.p x - ξ))
        rw [hK]
        gcongr
  have lim : Tendsto (fun r : ℝ => K * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => K * r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₀ : ‖f x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
    exact key r hr.1 (hr.2.trans_le (min_le_left _ _)) (hr.2.le.trans (min_le_right _ _))
  simpa using le_antisymm h₀ (sq_nonneg _)

theorem finite_dim_span_bound (sh : covering_basic_properties) (upper_half_digit : covering_measure_properties) (be : covering_local_bound_estimate) (j_sigma_mul_epsilon_sigma : vanishing_order_bound_height_bound_conjectures_3) (hU : U.valid_branch_chart) (m : ℕ) :
    Module.Finite ℂ (Submodule.span ℂ (U.cauchy_bounded_distance ((m : ℝ) • U.α))) ∧
      dim (U.cauchy_bounded_distance ((m : ℝ) • U.α)) ≤ U.max_fiber_cardinality * (m + n).choose n := by
  obtain ⟨ξ, hξ⟩ := nonzero_polynomial_has_nonzero_point hU.1
  have hA : ∀ f ∈ Submodule.span ℂ (U.cauchy_bounded_distance ((m : ℝ) • U.α)), f ∈ U.cauchy_bounded_distance ((m : ℝ) • U.α) := fun f hf => by
    rw [← (upper_half_digit n X U hU).2.2.1]
    exact hf
  obtain ⟨l, hl⟩ := j_sigma_mul_epsilon_sigma n (m + 1) X U _ ξ hU hξ fun f hf => (hA f hf).1
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨C, hC⟩ := hl f hf
    exact Subtype.ext (vanishing_from_high_order_bound sh be hU (hA f.1 f.2) hξ hC)
  refine ⟨Module.Finite.of_injective l inj, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fin_fun, show m + 1 + n - 1 = m + n by omega] at this

end finite_dim_span_polynomial_bound

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
