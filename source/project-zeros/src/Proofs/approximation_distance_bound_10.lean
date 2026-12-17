module

public import Proofs.exponential_interval_sieve
import Proofs.diophantine_cone_estimate
import Proofs.sieve_auxiliary_monotone
import Proofs.rational_approximation_bounds_5
import Proofs.rational_approx_sum
import Proofs.rational_approximation_bounds_3
import Proofs.perm_group_action_commutes
import Proofs.convolution_measurable_entropy
import Proofs.independent_rename_partition
import Proofs.coordinate_dependence_reindex
import Proofs.kernel_equivariance_local
import Proofs.equidistribution_relabeling
import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.approximation_distance_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

section large_parameter_constraints

theorem box_card_log_bound {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (ultrametric_germ_davenport (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : is_norm_on_R2 κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ∑ _α : is_norm_on_R2 κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]

theorem inverse_T_le (sc : sieve_parameter_context) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have h_t_sq_ge_9 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) h_t_sq_ge_9
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos valuation_subring_integral _
  have u_pow_eq_t : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 3 = u⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [hu, ← Real.rpow_neg valuation_subring_integral.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have h_pos_anti : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [h_sum_bound_3, ← u_pow_eq_t, div_le_iff₀ (by positivity), hk]
  linarith

theorem predicate_monotone_in_K_approximation_distance_bounds_2 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : modulus_growth_condition_sieve_constructions K Q) :
    modulus_growth_condition_sieve_constructions K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem inverse_T_squared_bounds {T θ : ℝ} (hT : 100 ≤ T) (h_siegel_exists : 0 ≤ θ) (h_eventually_3 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have iterated_tower_bounds_2 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have eval_rename_sum_inr_eq_aeval_map : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have h_log_abs_norm : Real.log T ≤ T := (Real.log_le_sub_one_of_pos valuation_subring_integral).trans (by linarith)
  have h_log_nonneg_30 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [eval_rename_sum_inr_eq_aeval_map, Real.log_pow]
    push_cast
    nlinarith
  have h_pos_product_3 : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [eval_rename_sum_inr_eq_aeval_map, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) iterated_tower_bounds_2,
    one_div_le_one_div_of_le valuation_subring_integral (by nlinarith), ?_, ?_, h_pos_product_3, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) valuation_subring_integral]
    nlinarith
  · have := mul_le_mul h_eventually_3 hRs h_pos_product_3 (by linarith)
    nlinarith
  · have := mul_le_mul h_eventually_3 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem power_G_bounds {T G adjoin_set w_power_g_bound : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (h_eval_zero_5 : adjoin_set ≤ 400 * T ^ 3) (h_nonneg_8 : 0 ≤ adjoin_set)
    (h_b_theta_nonneg : w_power_g_bound ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ adjoin_set ≤ G ^ 30 ∧ w_power_g_bound ≤ G ^ 30 ∧
      G ^ 10 + adjoin_set + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + w_power_g_bound + 10 ^ 4 * (G ^ 10 + adjoin_set + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + adjoin_set + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + adjoin_set + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_scale_lower : (100 : ℝ) ≤ G := by linarith
  have implies_chain_step : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 3
  have sc_sq_le_g_sq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
  have field_descent_to_valuation : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) h_scale_lower 3
  have term_pfijol : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) h_scale_lower 2
  have h_g_le_iterate : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (field_descent_to_valuation.trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have h_pow_le_pow_23 : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have h_pow_le_26 : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h_galois_scaling : G ^ 10 + adjoin_set + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have h_two_g_le_iter : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_scale_lower 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have h_b_theta_eq : w_power_g_bound ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
    nlinarith
  have h_log_le_7 : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos h_min_spec]
  have h_log_nonneg_5 : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ wronskian_valuation_bounds_2)
  have h_bounded_2 : G ^ 10 + w_power_g_bound + 10 ^ 4 * (G ^ 10 + adjoin_set + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + adjoin_set + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + adjoin_set + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) h_log_le_7 h_log_nonneg_5 (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_scale_lower 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have reduction_coordinate_height_dichotomy : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have le_ceil_bound_3 : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have valuation_bound_submodule_2 : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) le_ceil_bound_3
    exact_mod_cast this
  have h_contradiction : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) wronskian_valuation_bounds_2]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_scale_lower 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have power_twelve_bound : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos h_min_spec 12]
    nlinarith
  have h_norm_sq_bound_9 : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos h_min_spec 12).le]; exact Real.sqrt_le_sqrt power_twelve_bound
  have term_vyzblb : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    h_norm_sq_bound_9.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + adjoin_set + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have zero_character_bounded_denominator : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ zero_character_bounded_denominator valuation_subring_integral]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + adjoin_set + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (sc_sq_le_g_sq.trans (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num))),
    h_pow_le_pow_23, by nlinarith, by linarith, h_galois_scaling.trans h_two_g_le_iter, h_bounded_2, valuation_bound_submodule_2, h_contradiction, hq _ term_vyzblb, hq _ h_norm_sq_bound_9⟩

end large_parameter_constraints

section h_section_3

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} (c : Core W)

theorem dist_triangle_inequality_approximation_distance_bounds_2 {Γ : Type} {X : product_finite_type → Γ} {matrix_block_diagonal_support : partition_block} (hB : matrix_block_diagonal_support.Is X) (θ : ℝ≥0) {q : path_x pair_index_type_entropy_decomposition_determinant} (hq : q.is_admissible_path_admissible_path_inner_product)
    (hneg : matrix_block_diagonal_support.tag_negate c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : stabilizer_of_coloring X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.core_morphism_map (preserves_truncation X z)) ≤ dist μ (c.core_morphism_map z) + δ₂)
    (y : c.W'.M.F) (hy : exists_coloring_stabilizer_probabilistic_independence_bounds_3 y) :
    dist μ' (c.core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps c.W' θ y)) ≤ 3 * dist a (c.core_morphism_map y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.depends_on
  set y' := preserves_truncation X y with hy'
  have numerator_block_neg : stabilizer_of_coloring X y' := iterated_step.holds_for_shifted X y
  have h_inc_zero_off_diag : c.core_morphism_map y' = preserves_truncation X (c.core_morphism_map y) := additive_combinatorics_sieve.map_commutes_with_local_zeta c hloc y
  have hda : dist a (c.core_morphism_map y') ≤ dist a (c.core_morphism_map y) := by
    have hl := (katet_metric_space.proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed X).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed X).2)).dist_le_mul a (c.core_morphism_map y)
    have hpa : preserves_truncation X a = a := iterated_step.fixed_point_implies_projection_identity ha
    rw [h_inc_zero_off_diag]
    calc dist a (preserves_truncation X (c.core_morphism_map y)) = dist (preserves_truncation X a) (preserves_truncation X (c.core_morphism_map y)) := by rw [hpa]
      _ ≤ dist a (c.core_morphism_map y) := by simpa [preserves_truncation] using hl
  have h_eval_pair : dist y' y ≤ 2 * dist a (c.core_morphism_map y) := by
    rw [← c.core_map_is_isometry.dist_eq]
    have := dist_triangle (c.core_morphism_map y') a (c.core_morphism_map y)
    rw [dist_comm (c.core_morphism_map y') a] at this
    linarith
  have h_eval_inf : step_indicator_diff_orthogonal_pair_lattice_steps c.W' θ y' = preserves_truncation X (y' ⊞₂ θ • c.W'.F q) := by
    rw [eq_G_minus hB numerator_block_neg θ, hneg]
  have hz : c.core_morphism_map (y' ⊞₂ θ • c.W'.F q) = c.core_morphism_map y' ⊞₂ θ • W.F q := by
    rw [c.additive_probabilistic_independence_bounds, c.nnonneg_smul]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.core_morphism_map (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.core_morphism_map y) + θ * δ) := by
    rw [hz]
    have hb := normed_smul_metric_space.op_lipschitz ρ (θ • σ) (c.core_morphism_map y') (θ • W.F q)
    rw [normed_smul_metric_space.dist_smul_nnreal] at hb
    have hρ := dist_triangle ρ a (c.core_morphism_map y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.core_morphism_map y' ⊞₂ θ • W.F q)]
  have reduce_polynomial_identity_to_S := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← h_eval_inf] at reduce_polynomial_identity_to_S
  have hlip : dist (step_indicator_diff_orthogonal_pair_lattice_steps c.W' θ y') (step_indicator_diff_orthogonal_pair_lattice_steps c.W' θ y) ≤ dist y' y := flow_is_contraction (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer numerator_block_neg hloc) hy θ
  rw [← c.core_map_is_isometry.dist_eq] at hlip
  have moller_character_formula : 0 ≤ dist a (c.core_morphism_map y) := dist_nonneg
  linarith [dist_triangle μ' (c.core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps c.W' θ y')) (c.core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps c.W' θ y))]

end h_section_3

section main_construction_data_additive_combinatorics_sieve

set_option maxHeartbeats 800000 in
theorem dist_bound_with_error_term (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (ω : prime_weight_structure) {Γ : Type} [Fintype Γ] {X : product_finite_type → Γ} (hX : uniform_random_variable X)
    {x : w.A.M.F} (hx : stabilizer_of_coloring X x) {T G : ℝ} (hT : 100 ≤ T) (h_ideal_gen_prop : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (dist_bound : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (h_eventually_3 : (θ : ℝ) ≤ 5 * T) :
    ω.weight_exception_sum_bound (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 y →
      dist (w.A.field_map P (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x)) ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' θ y)) ≤
        3 * dist (w.A.field_map P x) ((w.core P).core_morphism_map y) + 270 / T := by
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have h_min_spec : (0 : ℝ) < G := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  have h_siegel_exists : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : probabilistic_independence_bounds.Indep X (fun _ : product_finite_type => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [independent_family_measure.probability_of_true_event (A := fun ω => (fun _ : product_finite_type => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact independent_family_measure.probability_congr (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨matrix_block_diagonal_support, hb_cast_k, -⟩ := uniform_random_variable.indep_implies_exists_basis hX hind
  have det_function_exists : ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1).is_admissible_path_admissible_path_inner_product := (top_level_finset_satisfies_property matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.2
  have h_admissible_prop : ∀ {K' : Type} [Field K'] (W : admissible_structure_entropy_decomposition_determinant K'),
      matrix_block_diagonal_support.tag_negate W = W.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1) := by
    intro K' _ W
    rw [partition_block.tag_negate, indexed_module_construction]
    exact smul_F_eq_F_move matrix_block_diagonal_support.g (top_level_finset_satisfies_property matrix_block_diagonal_support.I)
  have h_k_g_snd : step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x =
      preserves_truncation X (x ⊞₂ θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1)) := by
    rw [eq_G_minus hb_cast_k hx θ, h_admissible_prop]
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ≤ T := by
    have h2 : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) ^ 2 ≤ T ^ 2 := by
      rw [norm_sq_W_eq_H hX.1, uniform_random_variable.H hX]; exact hcard
    nlinarith [norm_nonneg_normed_cone_structure_3 (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X)]
  have hnN : norm_from_origin (matrix_block_diagonal_support.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) = norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
    have ho : matrix_block_diagonal_support.top w.A.toadmissible_structure_entropy_decomposition_determinant ⊞₂ matrix_block_diagonal_support.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = 0 := partition_block.top_relation (W := w.A.toadmissible_structure_entropy_decomposition_determinant) matrix_block_diagonal_support
    have e := dist_op_right (matrix_block_diagonal_support.top w.A.toadmissible_structure_entropy_decomposition_determinant) (matrix_block_diagonal_support.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)
    rw [ho] at e
    have e2 := dist_op_right (0 : w.A.M.F) (matrix_block_diagonal_support.top w.A.toadmissible_structure_entropy_decomposition_determinant)
    rw [midpoint_zero_left] at e2
    rw [← e, dist_comm, e2, partition_block.Is.top hb_cast_k]
  obtain ⟨h_delta_nonneg_3, hδ1, delta_in_t, h_delta_in_prime, h_eval_zero_5, h_pos_product_3, h_b_theta_nonneg⟩ := inverse_T_squared_bounds hT h_siegel_exists h_eventually_3
  obtain ⟨s, hs, theorem_aux, hsP⟩ := rational_approximation_of_point w.f_prime_additive det_function_exists (σ := T) (by linarith) h_delta_nonneg_3 (by linarith)
    (by rw [← h_admissible_prop, hnN]; exact log_lead_exists)
  have hθs := IsRat.smul w.f_prime_additive hs θ
  obtain ⟨h_height_bound_6, h_basic_open, h_pow_le_pow_23, h_bound_46, h_fifth, h_bounded_denominator_2, h_bounded_2, valuation_bound_submodule_2, h_contradiction, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ :=
    power_G_bounds hT h_ideal_gen_prop h_eval_zero_5 (mul_nonneg h_siegel_exists h_pos_product_3) h_b_theta_nonneg
  have h_complex_ineq : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)).trans hΛ
  have h_g_pow_le_lambda : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, h_u_in_m⟩ := rational_approximation_sum_existence w.f_prime_additive ω h_height_bound_6 h_basic_open (by linarith) h_pow_le_pow_23 h_bound_46 h_pow_le_pow_23 h_fifth h_complex_ineq hr₀ hθs
  obtain ⟨u', hu', core_bound, h_approx_core_bound⟩ := w.approximation_with_core_bound ω h_height_bound_6 h_basic_open (by linarith) h_bounded_denominator_2 h_bounded_2 hX.1 hu
    valuation_bound_submodule_2 h_contradiction (σ := 1 / 32) (by norm_num) (by norm_num) h_g_pow_le_lambda
  refine prime_weight_structure.weight_exception_sum_bound.mono ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω h_u_in_m h_approx_core_bound) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, h_approx_cond_14⟩ := hP
  intro y hy
  have hw : dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [h_k_g_snd]
    have hl := (katet_metric_space.proj_is_lipschitz_one ((fixed_set_of_cocycle_nonempty_closed X).1.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1)) u
    have hl' : dist (preserves_truncation X (x ⊞₂ θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1))) (preserves_truncation X u) ≤
        dist (x ⊞₂ θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1)) u := by simpa [preserves_truncation] using hl
    have hb := normed_smul_metric_space.op_lipschitz x (θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1)) r₀ (θ • s)
    rw [normed_smul_metric_space.dist_smul_nnreal] at hb
    have hs' : dist (w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact theorem_aux
    have h_mul_le_20 := mul_le_mul_of_nonneg_left hs' h_siegel_exists
    have t1 := dist_triangle (x ⊞₂ θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (preserves_truncation X (x ⊞₂ θ • w.A.toadmissible_structure_entropy_decomposition_determinant.F ((path_x.transcendence_degree ⊤ matrix_block_diagonal_support.I).move matrix_block_diagonal_support.g.1))) (preserves_truncation X u) u'
    rw [dist_comm r₀ x] at dist_bound
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (preserves_truncation X u) u'] at *
    linarith
  have h_main_bound_3 : dist (w.A.field_map P (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x)) (w.A.field_map P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (restriction_is_contraction P _ _).trans hw
  have ha : stabilizer_of_coloring X (w.A.field_map P x) := by
    intro g hg
    rw [← projection_commutes_with_smul_probabilistic_independence_bounds_3, hx g hg]
  have h1 : dist (w.A.field_map P u) (w.A.field_map P r₀ ⊞₂ θ • w.A.field_map P s) ≤ (1 / T ^ 2) := by
    rw [← matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul]; exact hb1
  have h2 : dist (w.A.field_map P r₀) (w.A.field_map P x) ≤ 100 / T := (restriction_is_contraction P r₀ x).trans dist_bound
  have hc := dist_triangle_inequality_approximation_distance_bounds_2 (w.core P) hb_cast_k θ det_function_exists (h_admissible_prop _) ha h1 h2 (hsP P) h_approx_cond_14 y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have h_perturbed : 100 / T = 100 * (1 / T) := by ring
  have h_div_rewrite_5 : 270 / T = 270 * (1 / T) := by ring
  have h_div_rewrite_4 : 4 / T = 4 * (1 / T) := by ring
  have h_div_rewrite : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.field_map P (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ x)) (w.A.field_map P u')
    ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' θ y))]

end main_construction_data_additive_combinatorics_sieve

theorem main_approximation_bound_approximation_distance_bounds_2_3 (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : sieve_parameter_context, filter_condition_structure c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.field_sieve_data sc' (Q' i) (Cone.truncate_at_j sc'.n ((filter_union_over_range g i₀ kl uniform_zero_bound).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q', uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 y →
        dist (w.A.field_map P ((sieve_construction (κ := κ) ϖ R' K).Y B)) ((w.core P).core_morphism_map (step_indicator_diff_orthogonal_pair_lattice_steps (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.field_map P ((scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).Y B)) ((w.core P).core_morphism_map y) + zmod_equidistribution_main.sieve_decay_power sc 3 := by
  obtain ⟨c₁, hc₁⟩ := spectral_character_approximation.Filter.approximation_bounds.existence_of_uniform_constant_cone_evaluation_bounds_2
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS R' hR1 valuation_compat sc' h_k_exists_2 hω hT hG hn Q' _ hQ h_log_eq K B hB
  have h_tail_sum_nonneg_3 : 270 / sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := inverse_T_le sc hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.scale_bound
  have hΘ := hS.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_m_le_theta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.m_le_r).trans hS.r_le
  have h_third_3 : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_defect_lower_bound hk).trans hS.theta_power_le_threshold
  obtain ⟨⟨⟨-, -⟩, -, k_eta_bound_2, h_bound_122, -⟩, -, -, -⟩ := id hE
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have h_continuous_3 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := h_continuous_3.trans h_bound_122
  have h_all_e_in_k2 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) k_eta_bound_2
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ uniform_zero_bound).trans hS.h_i0_plus_w_le_k
    exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.h_eta_pos_4.le; positivity)
  have h_open_condition : sc'.T ≤ ϖ := by
    rw [hT, hS.approx_weight_eq]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have le_bound_x : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.approx_weight_eq]
    have beta_ne_zero : 0 ≤ g.β := g.beta_pos_x.le
    nlinarith
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T := h_third_3 3 (by omega)
  have h_applied_8 : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ h_defect_lower_bound (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (h_k_exists_2.mono (by omega)) Θ hΘ (by rw [hT]; exact h_third_3 c₁ (by omega)) κ m hS.m_ge_one
    h_m_le_theta hS.kappa_le_theta_3 ϖ R' h_open_condition le_bound_x (by rw [hG]; exact hR1) (by rw [hG]; exact valuation_compat) Q'
    (by rw [hT]; exact predicate_monotone_in_K_approximation_distance_bounds_2 (pow_le_pow_right₀ h_product_ge_one (by omega)) hQ) (by rw [hT]; exact h_log_eq)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, dist_bound⟩ := hx
  have hfix := (scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (ultrametric_germ_davenport (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (box_card_log_bound (κ := κ) (L := sc.T) Q' fun i => (h_log_eq i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have h_lambda_nonneg_2 : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ wronskian_valuation_bounds_2 (by omega)).trans hΛ
  have h_eventually_3 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have construction_bound := dist_bound_with_error_term w sc.ω hB hfix h_sc_lower_bound h_ideal_gen_prop h_lambda_nonneg_2 hcard hr₀ dist_bound (5 * (m : ℝ≥0)) h_eventually_3
  refine prime_weight_structure.weight_exception_sum_bound.mono _ construction_bound le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (sieve_construction (κ := κ) ϖ R' K).Y B =
      step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant (5 * (m : ℝ≥0)) ((scaled_combination_filter ϖ R' fun v => filter_construction_from_bijective (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end spectral_character_approximation.Filter.approximation_distance_bounds
