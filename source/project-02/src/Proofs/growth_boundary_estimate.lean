import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core.norm_sum_bounds_and_growth_estimates
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X]

private lemma squared_norm_sum_bounded_by_N_times_norm {N : ℕ} (v : lifting_data_valuation_ring_axioms N) : squared_norm_sum_main_multivariable_approximation v ≤ N * ‖v‖ ^ 2 := by
  unfold squared_norm_sum_main_multivariable_approximation
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

theorem growth_estimate_from_boundary_bound (hS : covering_basic_properties) {N : ℕ} {U : structure_with_polynomial_data X N} (hU : U.valid_branch_chart) {D : Set X}
    (hD : U.Ω ⊆ closure D) (h_mul_le_12 : D ⊆ U.Ω) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) {g e : X → ℂ} (hg : U.monodromy_around_circle g)
    (he : U.monodromy_around_circle e) (he1 : e x₀ = 1) {Λ : X → ℝ} (hΛ : ContinuousOn Λ U.Ω) {C : ℝ} (μ : ℕ)
    (hb : ∀ w ∈ D, ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (squared_norm_sum_main_multivariable_approximation (U.p w - U.p x₀) + ‖1 - e w‖ ^ 2) ^ μ) :
    U.integral_element_at_point g x₀ μ := by
  obtain ⟨hpc, -, -, h_sig_le_lam, non_splitting_chain, hcont, -, -⟩ := hS N X U hU
  obtain ⟨O, σ, hσ, h_x_ne_zero, h_val_ge_one, hdiff⟩ := (non_splitting_chain e).1 he x₀ hx₀
  set poly_family := U.p x₀
  have h_val_nonneg : DifferentiableAt ℂ (e ∘ σ) poly_family := hdiff.differentiableAt (hσ.1.mem_nhds h_x_ne_zero)
  obtain ⟨K, hK⟩ := h_val_nonneg.hasFDerivAt.isBigO_sub.bound
  have htend : Tendsto U.p (𝓝[U.Ω] x₀) (𝓝 poly_family) := hpc x₀ hx₀
  have h1 : ∀ᶠ w in 𝓝[U.Ω] x₀, ‖e (σ (U.p w)) - e (σ poly_family)‖ ≤ K * ‖U.p w - poly_family‖ := htend.eventually hK
  have h2 : ∀ᶠ w in 𝓝[U.Ω] x₀, σ (U.p w) = w := by
    have := h_sig_le_lam O σ hσ poly_family h_x_ne_zero
    rwa [h_val_ge_one] at this
  have h3 : ∀ᶠ w in 𝓝[U.Ω] x₀, Λ w < Λ x₀ + 1 :=
    (hΛ x₀ hx₀).eventually (gt_mem_nhds (lt_add_one (Λ x₀)))
  set A : ℝ := max C 0 * Real.exp (Λ x₀ + 1) * (N + K ^ 2) ^ μ with hA
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  have hloc : ∀ᶠ w in 𝓝[U.Ω] x₀, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - poly_family‖ ^ μ := by
    filter_upwards [h1, h2, h3] with w hw1 exists_lift_with_decomposition h_decomp_7 h_witness_93
    rw [exists_lift_with_decomposition, h_val_ge_one, he1] at hw1
    have h_box_count_ineq : ‖1 - e w‖ ^ 2 ≤ K ^ 2 * ‖U.p w - poly_family‖ ^ 2 := by
      rw [norm_sub_rev, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hw1 2
    have hsum : squared_norm_sum_main_multivariable_approximation (U.p w - poly_family) + ‖1 - e w‖ ^ 2 ≤ (N + K ^ 2) * ‖U.p w - poly_family‖ ^ 2 := by
      have := squared_norm_sum_bounded_by_N_times_norm (U.p w - poly_family)
      nlinarith
    have hnn : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p w - poly_family) + ‖1 - e w‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    have house_pow_le_pow_house : (squared_norm_sum_main_multivariable_approximation (U.p w - poly_family) + ‖1 - e w‖ ^ 2) ^ μ ≤ (N + K ^ 2) ^ μ * (‖U.p w - poly_family‖ ^ μ) ^ 2 := by
      calc _ ≤ ((N + K ^ 2) * ‖U.p w - poly_family‖ ^ 2) ^ μ := pow_le_pow_left₀ hnn hsum μ
        _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 μ]
    have exp_nilpotent_intertiner : Real.exp (Λ w) ≤ Real.exp (Λ x₀ + 1) := Real.exp_le_exp.2 h_decomp_7.le
    have hsq : ‖g w‖ ^ 2 ≤ A * (‖U.p w - poly_family‖ ^ μ) ^ 2 := by
      calc ‖g w‖ ^ 2 ≤ C * Real.exp (Λ w) * (squared_norm_sum_main_multivariable_approximation (U.p w - poly_family) + ‖1 - e w‖ ^ 2) ^ μ := hb w h_witness_93
        _ ≤ max C 0 * Real.exp (Λ w) * (squared_norm_sum_main_multivariable_approximation (U.p w - poly_family) + ‖1 - e w‖ ^ 2) ^ μ := by
          gcongr
          · exact le_max_left _ _
        _ ≤ max C 0 * Real.exp (Λ x₀ + 1) * ((N + K ^ 2) ^ μ * (‖U.p w - poly_family‖ ^ μ) ^ 2) := by
          gcongr
        _ = A * (‖U.p w - poly_family‖ ^ μ) ^ 2 := by rw [hA]; ring
    calc ‖g w‖ = Real.sqrt (‖g w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (A * (‖U.p w - poly_family‖ ^ μ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * ‖U.p w - poly_family‖ ^ μ := by
        rw [Real.sqrt_mul h_poly_coeff_nonneg, Real.sqrt_sq (by positivity)]
  obtain ⟨S, hS, h_ball_sphere_product⟩ : ∃ S ∈ 𝓝[U.Ω] x₀, ∀ w ∈ S, w ∈ D → ‖g w‖ ≤ Real.sqrt A * ‖U.p w - poly_family‖ ^ μ :=
    ⟨_, hloc, fun w hw => hw⟩
  obtain ⟨t, ht, hxt, htS⟩ := mem_nhdsWithin.1 hS
  refine ⟨Real.sqrt A, ?_⟩
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (ht.mem_nhds hxt)) self_mem_nhdsWithin] with z hz
  obtain ⟨hzt, h_product_rule_2⟩ := hz
  have h_mem_closure_4 : z ∈ closure (t ∩ D) := ht.inter_closure ⟨hzt, hD h_product_rule_2⟩
  have h_subset_domain : t ∩ D ⊆ U.Ω := fun w hw => h_mul_le_12 hw.2
  have alg_elem_in_bot_over_alg_closed : ContinuousWithinAt (fun w => ‖g w‖) (t ∩ D) z :=
    ((hcont g hg z h_product_rule_2).norm).mono h_subset_domain
  have p_prime_complex_def : ContinuousWithinAt (fun w => Real.sqrt A * ‖U.p w - poly_family‖ ^ μ) (t ∩ D) z :=
    (((((hpc z h_product_rule_2).sub continuousWithinAt_const).norm).pow μ).const_smul (Real.sqrt A)).mono h_subset_domain
  exact ContinuousWithinAt.closure_le h_mem_closure_4 alg_elem_in_bot_over_alg_closed p_prime_complex_def fun w hw => h_ball_sphere_product w (htS ⟨hw.1, h_subset_domain hw⟩) hw.2

end bounded_height_framework.height_bound_conjectures_2.Core.norm_sum_bounds_and_growth_estimates
