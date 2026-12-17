module
public import Proofs.rational_approximation_regime
public import Proofs.probabilistic_energy_bounds
public import Proofs.schanuel_growth_parameters
public import Proofs.eventual_approximation_bounds
public import Proofs.iterative_mass_reduction
public import Proofs.almost_everywhere_iterate_bounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {n C₀ : ℕ} (hA : good_curve_structure d C) (h₀ : 10 ≤ C₀)
theorem _root_.bounded_height_framework.schanuel_constants_2.monotonicity_in_epsilon {s : Sc} {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s} {j : ℕ} {B : box_of_consecutive_weights s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : bounded_height_framework.schanuel_constants_2.structure_rational_lift_with_offset d 𝒮 B G ε D) (hε : ε ≤ ε') : bounded_height_framework.schanuel_constants_2.structure_rational_lift_with_offset d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem _root_.bounded_height_framework.schanuel_constants_2.radius_error_monotonicity {s : Sc} (hs : bounded_height_framework.schanuel_constants_2.good_state_structure s) {𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s} {j : ℕ} {B : box_of_consecutive_weights s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : bounded_height_framework.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    bounded_height_framework.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lam_pos_parameter_bounds_inequalities.le
  ⟨h.rat.mono hR hD, h.h_proj_dist_bound, h.shadow.mono hε fun _ ⟨yo, sh, range, Z_satisfies_relation⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, Z_satisfies_relation.trans hl⟩⟩
theorem _root_.bounded_height_framework.schanuel_constants_2.box_move_bound {s : Sc} {p : Nat.Primes} (S : dense_embedding_data (p := p) (A.res p) n s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s)) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (saturation_set → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (Z_satisfies_relation : dist y (S.core_morphism_map (yo B.X)) ≤ δ)
    (lift : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist G (S.core_morphism_map (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • G)) (y ⊞₂ epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam • G) ≤ e) :
    equivariant_projection S.T s j (e + 2 * δ + 2 * (epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam * ε)) q' yo := by
  set ϱ := epsilon_bound_v2 (bounded_height_framework.schanuel_constants_2.inv_sq s) s.lam
  have hX := shift_preserves_property_good_regime_eventual_bounds hq B.box_dim
  have hY := locality_preserved_under_transform (shift_preserves_property_good_regime_eventual_bounds hq' B.box_nat).1
  have close : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist (y ⊞₂ ϱ • G) (S.core_morphism_map (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.additive_probabilistic_independence_bounds, S.nnonneg_smul]
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add Z_satisfies_relation ?_)
    rw [normed_smul_metric_space.dist_smul_nnreal]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, zmod_equidistribution_main s E (inv_apply_2 B.Y) → dist (yo (loc_action (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have h_k_exists_3 : zmod_equidistribution_main s (loc_action (B.g p)⁻¹ E) (inv_apply_2 B.Y) := by
      have := hE.loc_action hY (B.g p)⁻¹
      rwa [show loc_action (B.g p)⁻¹ (inv_apply_2 B.Y) = inv_apply_2 B.Y from
        congrArg inv_apply_2 ((congrArg (loc_action (B.g p)⁻¹) (B.shifted_power_bound p).symm).trans (inverse_action_cancellation _ _))] at this
    have exists_structure_with_range_property : yo (loc_action (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (loc_action (B.g p)⁻¹ E)) := by
      rw [smul_add_distributive, smul_comm, eqv _ _ hX, (S.T.G_satisfies_property j hj).eqv _ _ h_k_exists_3.1, rename_involutive]
    have h₁ := close _ h_k_exists_3
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [exists_structure_with_range_property, ← S.embedding_is_isometry, S.group_smul_x]
    linarith [close E hE, dist_triangle4 (B.g p • S.core_morphism_map (yo B.X ⊞₂ ϱ • S.T.G j (loc_action (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.core_morphism_map (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.equiv_extension_preserves_injectivity hq hq').1 hXY.1 fun c => ((B.equiv_extension_preserves_injectivity hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = loc_action g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = loc_action g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have h_k_exists_3 : zmod_equidistribution_main s (loc_action g⁻¹ E) (inv_apply_2 B.Y) := inverse_action_cancellation g (inv_apply_2 B.Y) ▸ hE.loc_action (hY.loc_action g) g⁻¹
  have shift : (coprimality_of_Z_up (loc_action g B.X) fun ω => (p : ℕ) * inv_apply_2 (loc_action g B.Y) ω) = loc_action g (loc_action (B.g p) B.X) := by
    rw [B.variable_inl]
    rfl
  have := box _ h_k_exists_3
  rwa [← dist_smul g, smul_add_distributive, smul_add_distributive, smul_comm, eqv _ _ hX, eqv _ _ (hX.loc_action _), (S.T.G_satisfies_property j hj).eqv _ _ h_k_exists_3.1,
    rename_involutive, ← shift] at this
include h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.affine_transform
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ), j < n → ∀ (B : box_of_consecutive_weights s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), bounded_height_framework.schanuel_constants_2.structure_rational_lift_with_offset d 𝒮 B G ε' D' → bounded_height_framework.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y R D ε → bounded_height_framework.schanuel_constants_2.row_op_closed_property B y G ς e →
    weight_exception_sum_bound (ε + ε' + ς) fun p => ∃ yo, approx_condition_A (𝒮 p).T j (ε * s.lam) yo ∧
      equivariant_projection (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ (ex n j)) yo ∧
      dist (A.field_map p.1 y) ((𝒮 p).core_morphism_map (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    bounded_height_framework.schanuel_constants_2.eventually_exists_E n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.tower_le_prod hG.lift).tower_le_prod move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, Z_satisfies_relation⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.box_nat (ex_at_least_one n j) p
  have weight := mul_le_mul_of_nonneg_right hs.bound_by_lam (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (bounded_height_framework.schanuel_constants_2.box_move_bound (𝒮 p) (s.sc_field_size_at_least_two n C₀ _) (s.sc_field_size_at_least_two n C₀ _) B hj.le sh.eqv Z_satisfies_relation lift move).mono
    (by linarith), Z_satisfies_relation⟩
include hA
theorem _root_.bounded_height_framework.schanuel_constants_2.iterate (b : ℕ) (hb : 0 < b)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : 9 * b + 18 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (𝒮 : bounded_height_framework.schanuel_constants_2.compatible_family_truncated_gauge_approximation A n C₀ s) (j : ℕ),
    j < n → ∀ (B : box_of_consecutive_weights s n C₀ j) (G : A.M.F), bounded_height_framework.schanuel_constants_2.structure_rational_lift_with_offset d 𝒮 B G ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) a) (s.lam ^ c) →
    ∃ y, bounded_height_framework.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) b) ∧ bounded_height_framework.schanuel_constants_2.row_op_closed_property B y G ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) b) (3 * ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) b * s.lam) + 1))) := by
  obtain ⟨a₁, normalized_approx, house_one_le_one_house_function_and_theta_polynomials⟩ := bounded_height_framework.schanuel_constants_2.one_2 (n := n) hA h₀ (b + (2 * b + 3)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨a₂, h_m, reduce_polynomial_identity_to_S⟩ := bounded_height_framework.schanuel_constants_2.energy_decrease_step (n := n) hA h₀ (b + (2 * b + 3)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨C₁, h_c3, house_one_le_one_house_function_and_theta_polynomials⟩ := house_one_le_one_house_function_and_theta_polynomials c (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  obtain ⟨C₂, h_c2, reduce_polynomial_identity_to_S⟩ := reduce_polynomial_identity_to_S c (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    house_one_le_one_house_function_and_theta_polynomials,
    reduce_polynomial_identity_to_S,
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 1 (2 * b + 3) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.lam_pow_a_le_j_eventually 1 (C₁ + C₂ + 2) (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))]
    with s hs house_one_le_one_house_function_and_theta_polynomials reduce_polynomial_identity_to_S is_homogeneous_2 left_kernel_of_one_minus_eps 𝒮 j hj B G hG
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m h_c3 h_c2
  set ε := (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (b + (2 * b + 3)) with hε
  have hl := hs.lam_pos_parameter_bounds_inequalities
  have ht := hs.t
  have hε0 : 0 < ε := hs.w_pos _
  set M := ⌊2 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 2)⌋₊ + 1 with hM
  have house_pow_le_pow_house : 1 ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have h_pow_lt_m : 2 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have size_le_t_pow : (M : ℝ) ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) (2 * b + 2)]
    push_cast
    nlinarith
  have round_gamma_bounds : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) size_le_t_pow
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.t_power_times_shift _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) ≤ s.lam * (4 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.lambda_power_antitone (show 2 < 3 by omega), hs.q_pow_ge_one 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.nat_sum_power_bound (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : (bounded_height_framework.schanuel_constants_2.scaled_lambda s) b ^ 2 = (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (2 * b) := by rw [bounded_height_framework.schanuel_constants_2.scaled_lambda, bounded_height_framework.schanuel_constants_2.scaled_lambda, ← pow_mul, mul_comm]
  refine (potential_decrease_lemma (M := M) (N := fun y => p_adic_norm_formula y ^ 2) (N₀ := ((bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * s.lam) ^ 2)
    (κ := (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => bounded_height_framework.schanuel_constants_2.galois_descent_data_galois_descent_heights d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s))) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (good_function_structure_probabilistic_independence_bounds := fun y => bounded_height_framework.schanuel_constants_2.row_op_closed_property B y G ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) b) (3 * ((bounded_height_framework.schanuel_constants_2.scaled_lambda s) b * s.lam) + 1))
    (by have := hs.w_pos (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, bounded_height_framework.schanuel_constants_2.radius_error_monotonicity hs hy (round_gamma_bounds i hi).1 (round_gamma_bounds i hi).2.1 (round_gamma_bounds i hi).2.2, move⟩
  · have h₁ : (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ (2 * b + 2) * (bounded_height_framework.schanuel_constants_2.scaled_lambda s) (2 * b) = (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := by
      have := hs.t_power_times_shift (2 * b) 0
      rw [zero_add, bounded_height_framework.schanuel_constants_2.scaled_lambda, bounded_height_framework.schanuel_constants_2.scaled_lambda, pow_zero] at this
      rw [pow_add, mul_right_comm, bounded_height_framework.schanuel_constants_2.scaled_lambda, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right h_pow_lt_m (half_pos (mul_pos (hs.w_pos (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, h_red⟩ := house_one_le_one_house_function_and_theta_polynomials 𝒮 j hj B G (bounded_height_framework.schanuel_constants_2.monotonicity_in_epsilon hG (hs.w_antitone (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) h_red 2⟩
  · intro i hi y hy h_red
    obtain ⟨hR, hD, he⟩ := round_gamma_bounds i hi
    have h_norm_sq_eq_bilinear : p_adic_norm_formula y ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) * s.lam := (abs_le_of_sq_le_sq' h_red (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', h_degree_bound_33, move⟩ := reduce_polynomial_identity_to_S 𝒮 j hj B G y _ _ _ (bounded_height_framework.schanuel_constants_2.monotonicity_in_epsilon hG (hs.w_antitone (by omega))) hy hR
      (by linarith) (by linarith [hs.f_pos_le_one hb]) (by nlinarith)
    rcases le_or_gt Ψ (((bounded_height_framework.schanuel_constants_2.scaled_lambda s) b * s.lam) ^ 2) with small | cubic_growth_bound
    · have : √Ψ ≤ (bounded_height_framework.schanuel_constants_2.scaled_lambda s) b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.w_pos b) hl).le, small⟩
      exact .inl (weight_exception_sum_bound.mono move (hs.w_antitone (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', bounded_height_framework.schanuel_constants_2.radius_error_monotonicity hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at cubic_growth_bound
      linarith [mul_le_mul_of_nonneg_right (hs.f_strict_decay (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.bounded_height_framework.schanuel_constants_2.iterate_R_ge_two {j : ℕ} (hj : j < n) (a' : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C : ℝ)] (h_growth_bound_2 : 9 * a' + 27 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ bounded_height_framework.schanuel_constants_2.OpSubgroupStructure.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (bounded_height_framework.schanuel_constants_2.eventually_rational_approximation_probabilistic_independence_bounds d n C₀ j a c → bounded_height_framework.schanuel_constants_2.paired_relation_structure d n C₀ j a' C')) := by
  obtain ⟨a, normalized_approx, is_match_at⟩ := bounded_height_framework.schanuel_constants_2.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c h_shift_bound_3 => ?_⟩
  obtain ⟨C', h_m, is_match_at⟩ := is_match_at c (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [bounded_height_framework.schanuel_constants_2.good_state_ae,
    bounded_height_framework.schanuel_constants_2.eventually_exists_b_g (n := n) h₀ h,
    is_match_at,
    bounded_height_framework.schanuel_constants_2.affine_transform (d := d) (n := n) h₀,
    bounded_height_framework.schanuel_constants_2.times_lam_ge_one (a' + 1) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega))]
    with s hs h_exists_basis is_match_at hper one 𝒮
  clear h_growth_bound_2 h_shift_bound_3 normalized_approx h_m
  obtain ⟨B, G, hG⟩ := h_exists_basis 𝒮
  obtain ⟨y, hy, move⟩ := is_match_at 𝒮 j hj B G (bounded_height_framework.schanuel_constants_2.monotonicity_in_epsilon hG (hs.w_antitone (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.step_decay a') hs.lam_pos_parameter_bounds_inequalities.le
  refine ⟨B.box_dim, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (bounded_height_framework.schanuel_constants_2.monotonicity_in_epsilon hG (hs.w_antitone (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.step_decay a', hs.w_pos (a' + 1)]) fun p ⟨yo, sh, hp, Z_satisfies_relation⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), Z_satisfies_relation.trans (by linarith)⟩⟩
end entropy_decomposition_determinant.probabilistic_independence_bounds.chain_of_boxes
