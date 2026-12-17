module
public import Proofs.rational_approximation_3
public import Proofs.perm_homomorphism_commutes

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

theorem weighted_bound_scaling (ω : prime_weight_structure) {f : Nat.Primes → ℝ} (hf : ∀ P, 0 ≤ f P) {M t : ℝ} (ht : 0 < t)
    (hM : ∑ P ∈ ω.S, ω.w P * f P ≤ M) : ω.weight_exception_sum_bound (M / t) fun P => f P ≤ t := by
  unfold prime_weight_structure.weight_exception_sum_bound
  rw [le_div_iff₀ ht, Finset.sum_mul]
  refine le_trans (le_trans (Finset.sum_le_sum fun P hP => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun P _ _ => mul_nonneg (ω.nonneg P) (hf P))) hM
  exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 (Finset.mem_filter.1 hP).2)) (ω.nonneg P)

theorem approximation_with_local_data (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {v : A.M.F} (boolean_component_weight : IsRat d v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_growth_3 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ w, IsRat d w (R + δ) (B + 4 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧
      dist w (preserves_truncation Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.weight_exception_sum_bound (σ + δ) fun P => dist (A.field_map P w) (preserves_truncation Z (A.field_map P v)) ≤ δ + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have norm_sq_le_bound : p_adic_norm_formula v ≤ R := (boolean_component_weight.range.ball_bounds (submodule_index_one A)).1
  have r_nonneg : 0 ≤ R := boolean_component_weight.range.power_six_bound (submodule_index_one A)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hε : 0 < δ / 4 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds v hε).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds (A.field_map P v) hε)).exists
  haveI : Finite (Lift.renaming_subgroup_2 Z I) := Lift.lift_finite_index_set Z I
  letI : Fintype (Lift.renaming_subgroup_2 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.renaming_subgroup_2 Z I) → ℝ := fun θ =>
    dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ v) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.renaming_subgroup_2 Z I) → ℝ := fun P θ =>
    dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (A.field_map P v)) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (A.field_map P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.averaged_projection_variance_bound _ norm_sq_le_bound hN₀
  have eisenstein_e2 : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.averaged_projection_variance_bound _ (by rw [(map_preserves_lattice_configuration_box_element_3 P v).2]; exact norm_sq_le_bound) hN₀
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (eisenstein_e2 P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hS2 : 100 ≤ S ^ 2 := by nlinarith
  have h_delta_le_s : 1 ≤ δ * S := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hδ2 : 1 / S ^ 2 ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hu : ∀ i < N, IsRat d (Lift.random_group_action_step θ v i) R B := fun i hi => by
    unfold Lift.random_group_action_step
    rw [dif_pos hi]
    exact boolean_component_weight.g hA _
  obtain ⟨w, hw, h_wd_eq, h_bound_result_3⟩ := rat_approx_nat_sequence hA ω hS2 hδ2 (by linarith) hN₀ (by nlinarith) hu
    (by nlinarith) (by nlinarith) (by rw [← pow_mul]; exact hΛ)
  have nonvanishing_log_representation : Real.log (S ^ 2) = 2 * Real.log S := by rw [Real.log_pow]; norm_num
  have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_pos_n.le]; ring
  have h_s_eq_2 : 0 ≤ R ^ 2 / N := by positivity
  have h₁ : dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ v) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) ≤ 2 * R / Real.sqrt N :=
    key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
  refine ⟨w, hw.mono (by linarith) (le_of_eq (by rw [nonvanishing_log_representation]; ring)), ?_, ?_⟩
  · linarith [dist_triangle4 w (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ v) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) (preserves_truncation Z v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + δ ^ 2 / 16 with h_t_def_2
    have ratio_nonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos ratio_nonneg (by positivity)
    have hMk := weighted_bound_scaling ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have sigma_tendsto : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_t_def_2, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ δ ^ 2 / 16 * σ := by positivity
      linarith
    refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.tower_le_prod ω h_bound_result_3 hMk) (by linarith) fun P hP hQ => ?_
    obtain ⟨h₂, h₃⟩ := hQ
    have e : (fun i => A.field_map P (Lift.random_group_action_step θ v i)) = Lift.random_group_action_step θ (A.field_map P v) :=
      funext fun i => Lift.random_action_commutes_with_map P θ v i
    rw [e] at h₂
    have h_scale_bound_3 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_pos_n.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_scale_bound_3]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (A.field_map P v)) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (A.field_map P v)) ≤
        2 * R / Real.sqrt (N * σ) + δ / 4 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := h₃
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε.le]
    linarith [hIP P hP, dist_triangle4 (A.field_map P w) (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (A.field_map P v)) N)
      (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (A.field_map P v)) (preserves_truncation Z (A.field_map P v))]

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_core_bound (W : main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R B : ℝ} (hR : R ≤ S) (hB : B ≤ S)
    {Γ : Type} {Z : saturation_set → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) {v : W.A.M.F} (boolean_component_weight : IsRat W.d v R B) {N : ℕ} (hN₀ : 0 < N)
    (hN : (N : ℝ) ≤ S) {σ : ℝ} (hσ : 0 < σ) (h_growth_3 : σ ≤ 1) (hΛ : S ^ 140 ≤ ω.Λ) :
    ∃ u, IsRat W.d u (R + δ) (B + 4 * 10 ^ 5 * N * (R + 1) * Real.log S) ∧
      dist u (preserves_truncation Z v) ≤ δ + 2 * R / Real.sqrt N ∧
      ω.weight_exception_sum_bound (σ + δ) fun P => ∀ x : (W.core P).W'.M.F,
        dist (W.A.field_map P u) ((W.core P).core_morphism_map (preserves_truncation Z x)) ≤
          dist (W.A.field_map P v) ((W.core P).core_morphism_map x) + (δ + 2 * R / Real.sqrt (N * σ)) := by
  obtain ⟨u, hu, hud, h_u_in_m⟩ := approximation_with_local_data W.f_prime_additive ω hS hδ hδ₁ hR hB one_point_weighted_sum_probabilistic_independence_bounds boolean_component_weight hN₀ hN hσ h_growth_3 hΛ
  refine ⟨u, hu, hud, prime_weight_structure.weight_exception_sum_bound.mono ω h_u_in_m le_rfl fun P _ hP x => ?_⟩
  rw [map_commutes_with_local_zeta (W.core P) one_point_weighted_sum_probabilistic_independence_bounds x]
  have hl : dist (preserves_truncation Z (W.A.field_map P v)) (preserves_truncation Z ((W.core P).core_morphism_map x)) ≤ dist (W.A.field_map P v) ((W.core P).core_morphism_map x) := by
    have := (katet_metric_space.proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed Z).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).2)).dist_le_mul (W.A.field_map P v) ((W.core P).core_morphism_map x)
    simpa [preserves_truncation] using this
  linarith [dist_triangle (W.A.field_map P u) (preserves_truncation Z (W.A.field_map P v)) (preserves_truncation Z ((W.core P).core_morphism_map x))]

end additive_combinatorics_sieve
