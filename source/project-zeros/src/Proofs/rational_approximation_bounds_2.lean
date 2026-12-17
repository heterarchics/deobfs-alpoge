module
public import Proofs.sieve_weighted_indicator
public import Proofs.rational_approximation_bounds_3
public import Proofs.rational_approximation_projection
public import Proofs.projection_norm_lipschitz
public import Proofs.group_action_independence
public import Proofs.renaming_group_projection
public import Proofs.admissible_density_projection
public import Proofs.riemann_sum_norm_bounds
public import Proofs.step_function_integration
public import Proofs.parametric_inequality_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.rational_approximation_bounds_3
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

private theorem norm_triangle_ineq_norm_group_action_properties {X : Type} [MetricSpace X] [normed_smul_metric_space X] (a b : X) : norm_from_origin a ≤ norm_from_origin b + dist a b := by
  unfold norm_from_origin
  linarith [dist_triangle a b 0]

private theorem add_step_in_D (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.weight_exception_sum_bound ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.field_map P v) (w.A.field_map P p ⊞₂ w.A.field_map P u) ≤ 9 * δ := by
  have hm := submodule_index_one w.A
  have r_nonneg : 0 ≤ R := hp.range.ball_radius_nonneg_probabilistic_independence_bounds_3 hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, h_ae_nonsingular⟩ :=
    w.sum_approximation_with_local_control (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have monomial_degree_lt := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm y' p
  have h_convolution_2 := step_function_structure_entropy_decomposition_determinant.abs_val_le_dist hm z' u
  rw [hp.mean, sub_zero] at monomial_degree_lt
  rw [hu.mean, sub_zero] at h_convolution_2
  have h_sieve_weight_2 : |(y' ⊞₂ z').step_mean| ≤ 4 * δ := by
    rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
    have := abs_add_le y'.step_mean z'.step_mean
    linarith
  have hc := field_lifting_and_implicit_function.dist_eq_abs_val (y' ⊞₂ z')
  have h_place_height := normed_smul_metric_space.op_lipschitz y' z' p u
  refine ⟨(y' ⊞₂ z').is_rat_of, ?_, ?_, ?_⟩
  · refine (IsRat.is_rat_of w.f_prime_additive hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').is_rat_of (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine prime_weight_structure.weight_exception_sum_bound.mono ω (h_ae_nonsingular ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have h_coeff_eq_5 : dist (w.A.field_map P (y' ⊞₂ z')) (w.A.field_map P y' ⊞₂ w.A.field_map P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.field_map P (y' ⊞₂ z')) (y := w.A.field_map P y' ⊞₂ w.A.field_map P z')]
    have r1 := restriction_is_contraction P (y' ⊞₂ z').is_rat_of (y' ⊞₂ z')
    have r2 := restriction_is_contraction P y' p
    have real_inequality_convexity := restriction_is_contraction P z' u
    have zmod4_eval_ring_hom := normed_smul_metric_space.op_lipschitz (w.A.field_map P y') (w.A.field_map P z') (w.A.field_map P p) (w.A.field_map P u)
    linarith [dist_triangle4 (w.A.field_map P (y' ⊞₂ z').is_rat_of) (w.A.field_map P (y' ⊞₂ z'))
      (w.A.field_map P y' ⊞₂ w.A.field_map P z') (w.A.field_map P p ⊞₂ w.A.field_map P u)]

private theorem rational_approximation_sequence (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (probabilistic_independence_bounds.average_in_convex_set u j) ≤ j * (8 * δ) ∧
      ω.weight_exception_sum_bound (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.field_map P p) (probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) j) ≤ j * (9 * δ) := by
  have hm := submodule_index_one w.A
  have h_delta_nonneg_3 : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.zero_2 w.f_prime_additive
    · simp [probabilistic_independence_bounds.average_in_convex_set]
    · simpa [probabilistic_independence_bounds.average_in_convex_set] using
        prime_weight_structure.zero_of_all ω (Q := fun P => dist (w.A.field_map P 0) 0 ≤ 0) fun P _ => distance_nonpositive P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have h_power_eq_3 : j < N := by omega
    have r_nonneg : 0 ≤ R := (hu j h_power_eq_3).range.ball_radius_nonneg_probabilistic_independence_bounds_3 hm
    have h_j_plus_one : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast h_power_eq_3
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, boolean_component_weight, h_val_lt_one_6, hvm⟩ := add_step_in_D w ω hp (hu j h_power_eq_3) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have h_alg_indep_apply : 0 ≤ H := by positivity
    have h_compact : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.h_lambda_positive
    refine ⟨v, boolean_component_weight.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : probabilistic_independence_bounds.average_in_convex_set u (j + 1) = probabilistic_independence_bounds.average_in_convex_set u j ⊞₂ u j := rfl
      rw [e]
      have := normed_smul_metric_space.op_lipschitz p (u j) (probabilistic_independence_bounds.average_in_convex_set u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (probabilistic_independence_bounds.average_in_convex_set u j ⊞₂ u j)]
    · have h_approx_cond_14 : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have h_component_weight_2 : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right h_approx_cond_14 h_compact.le
      refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) (j + 1)  =
          probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) j ⊞₂ w.A.field_map P (u j) := rfl
      rw [e]
      have := normed_smul_metric_space.op_lipschitz (w.A.field_map P p) (w.A.field_map P (u j)) (probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) j)
        (w.A.field_map P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.field_map P v) (w.A.field_map P p ⊞₂ w.A.field_map P (u j))
        (probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) j ⊞₂ w.A.field_map P (u j))]

private theorem norm_approximation_of_sum (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.weight_exception_sum_bound (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      norm_from_origin (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => w.A.field_map P (u i)) N) ≤ norm_from_origin (scaled_partial_sum_probabilistic_independence_bounds_3 u N) + 17 * δ := by
  obtain ⟨p, -, hpd, pm_intertwining⟩ := rational_approximation_sequence w ω hu hδ hS N le_rfl
  refine prime_weight_structure.weight_exception_sum_bound.mono ω pm_intertwining le_rfl ?_
  rintro P - h
  have term_cyqaoq : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : norm_from_origin (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => w.A.field_map P (u i)) N) =
      (N : ℝ)⁻¹ * norm_from_origin (probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) N) := by
    unfold scaled_partial_sum_probabilistic_independence_bounds_3; rw [norm_smul_nnreal]; simp
  have e2 : norm_from_origin (scaled_partial_sum_probabilistic_independence_bounds_3 u N) = (N : ℝ)⁻¹ * norm_from_origin (probabilistic_independence_bounds.average_in_convex_set u N) := by
    unfold scaled_partial_sum_probabilistic_independence_bounds_3; rw [norm_smul_nnreal]; simp
  have a1 := norm_triangle_ineq_norm_group_action_properties (probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) N) (w.A.field_map P p)
  have a2 := norm_triangle_ineq_norm_group_action_properties p (probabilistic_independence_bounds.average_in_convex_set u N)
  rw [(restriction_preserves_invariants P p).2] at a1
  rw [dist_comm] at a1
  have hb : norm_from_origin (probabilistic_independence_bounds.average_in_convex_set (fun i => w.A.field_map P (u i)) N) ≤ norm_from_origin (probabilistic_independence_bounds.average_in_convex_set u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 term_cyqaoq.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ term_cyqaoq.ne', one_mul] at this
  exact this

private theorem flat_measure_construction (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {v : w.A.M.F} {R B : ℝ} (boolean_component_weight : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (scaled_partial_sum_probabilistic_independence_bounds_3 u N) (proj_onto_set v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.weight_exception_sum_bound σ fun P => dist (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => w.A.field_map P (u i)) N) (proj_onto_set (w.A.field_map P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : product_finite_type → ℕ := fun _ => 0 with h_diff_on_ball
  have one_point_weighted_sum_probabilistic_independence_bounds : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have norm_sq_le_bound : norm_from_origin v ≤ R := (boolean_component_weight.range.ball_bounds (submodule_index_one _)).1
  have r_nonneg : 0 ≤ R := boolean_component_weight.range.ball_radius_nonneg_probabilistic_independence_bounds_3 (submodule_index_one _)
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.projection_convergence one_point_weighted_sum_probabilistic_independence_bounds (w.A.field_map P v) hε2)).exists
  have : Finite (Lift.renaming_subgroup_2 Z I) := Lift.lift_finite_index_set Z I
  let : Fintype (Lift.renaming_subgroup_2 Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.renaming_subgroup_2 Z I) → ℝ := fun θ =>
    dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ v) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.renaming_subgroup_2 Z I) → ℝ := fun P θ =>
    dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (w.A.field_map P v)) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (w.A.field_map P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.averaged_projection_variance_bound _ norm_sq_le_bound hN
  have nonvanishing_product_lambda_action_and_filtration : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.averaged_projection_variance_bound _ (by rw [(restriction_preserves_invariants P v).2]; exact norm_sq_le_bound) hN
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (nonvanishing_product_lambda_action_and_filtration P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.gaussian_sum_one_dim_bound, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have h_s_eq : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.random_group_action_step θ v i) R B := fun i hi => by
    unfold Lift.random_group_action_step
    simp only [hi, ↓reduceDIte]
    exact boolean_component_weight.g w.f_prime_additive _
  have hpr : ∀ u : w.A.M.F, preserves_truncation Z u = proj_onto_set u := fun u => barycenter_constant_eq_projection 0 u
  have h_destructured_2 : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, preserves_truncation Z u = proj_onto_set u := fun P u => barycenter_constant_eq_projection 0 u
  refine ⟨Lift.random_group_action_step θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt h_pos_n.le]; ring
    have h₁ : dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ v) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ v) N) (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) v) (proj_onto_set v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with h_t_def_2
    have ratio_nonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos ratio_nonneg (by positivity)
    have hMk := weighted_bound_scaling ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have sigma_tendsto_2 : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, h_t_def_2, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine prime_weight_structure.weight_exception_sum_bound.mono ω hMk sigma_tendsto_2 fun P hP hQ => ?_
    have e : (fun i => w.A.field_map P (Lift.random_group_action_step θ v i)) = Lift.random_group_action_step θ (w.A.field_map P v) :=
      funext fun i => Lift.random_action_commutes_with_map P θ v i
    rw [e]
    have h_scale_bound_6 : 0 ≤ (N : ℝ) * σ := mul_nonneg h_pos_n.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt h_scale_bound_6]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (w.A.field_map P v)) N)
        (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (w.A.field_map P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [h_destructured_2 P] at h₆
    linarith [dist_triangle (probabilistic_independence_bounds.scaled_partial_sum_probabilistic_independence_bounds_3 (Lift.random_group_action_step θ (w.A.field_map P v)) N)
      (Lift.proj_fixed_points (Lift.renaming_subgroup_2 Z I) (w.A.field_map P v)) (proj_onto_set (w.A.field_map P v))]

theorem reduction_norm_bound (hT : zmod_equidistribution_main.sieve_condition sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : uniform_random_variable X) {x : w.A.M.F}
    (hx0 : x.step_mean = 0) (x_eq_phi_zero : stabilizer_of_coloring X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.approximation_sequence x sc.G sc.G o) :
    sc.ω.weight_exception_sum_bound (zmod_equidistribution_main.sieve_decay_power sc 1) fun P => norm_from_origin (proj_onto_set (w.A.field_map P x)) ≤ 4 * o + zmod_equidistribution_main.sieve_decay_power sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, h_approx_cond_14, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := spectral_character_approximation.truncation_scaling_distortion_bounds.epsilon_bound_from_condition hT
  set ε := zmod_equidistribution_main.sieve_decay_power sc 1 with h_coeff_zero_2
  set δ := ε / 100 with h_delta_pow_le_bound
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with h_det_nonzero
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have h_o_nonneg : 0 ≤ o := dist_nonneg.trans hyx
  have coeff_ne_zero_x : norm_from_origin (proj_onto_set x) ≤ 0 := by
    have := field_lifting_and_implicit_function.norm_of_projection_le_self x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : norm_from_origin (proj_onto_set y) ≤ o := by
    have := weighted_triple_approximation.norm_of_projection_le_self y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := flat_measure_construction w sc.ω hy hN hε0 hδ
  have h_main_bound_3 := norm_approximation_of_sum w sc.ω hN hu hδ le_rfl
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hum h_main_bound_3) h_approx_cond_14 ?_
  rintro P - ⟨h1, h2⟩
  have a1 := weighted_triple_approximation.norm_of_projection_le_self (w.A.field_map P x) (w.A.field_map P y)
  have a2 := restriction_is_contraction P x y
  have a3 := norm_triangle_ineq_norm_group_action_properties (proj_onto_set (w.A.field_map P y)) (scaled_partial_sum_probabilistic_independence_bounds_3 (fun i => w.A.field_map P (u i)) N)
  have a_le_t_minus_invR_times_J_with_Q := norm_triangle_ineq_norm_group_action_properties (scaled_partial_sum_probabilistic_independence_bounds_3 u N) (proj_onto_set y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end spectral_character_approximation.normalization_structure.rational_approximation_bounds_3
