module

public import Proofs.distance_embedding_bound
import Proofs.kernel_zeta_orthogonality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open ultrafilter_growth_data inductive_step_and_zeta_orthogonality

private theorem lift_epsilon_nonneg (n r : ℕ) : 0 ≤ unit_sum_mod_p n r := by
  unfold unit_sum_mod_p
  exact Real.sqrt_nonneg _

private theorem squared_identity_measure_minkowski_constructions_3 (n : ℕ) {r : ℕ} (hr : 0 < r) : (unit_sum_mod_p n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, unit_sum_mod_p, Real.sq_sqrt (by positivity)]
  field_simp

private theorem le_measure_minkowski_constructions_3 (n r : ℕ) : unit_sum_mod_p n r ≤ scaled_sqrt_expression n r := by
  unfold scaled_sqrt_expression
  have he := lift_epsilon_nonneg n r
  have h2 : 2 * unit_sum_mod_p n r ≤ √(8 * unit_sum_mod_p n r + 4 * unit_sum_mod_p n r ^ 2) := by
    calc 2 * unit_sum_mod_p n r = √((2 * unit_sum_mod_p n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * unit_sum_mod_p n r + 4 * unit_sum_mod_p n r ^ 2)]

private theorem sq_le_sq_imp_le_measure_minkowski_constructions {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem j_at_least_one (R : ultrafilter_growth_data) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.left_kernel_of_one_minus_eps.eventually_ge_atTop 1)

namespace cone_framework
variable {R : ultrafilter_growth_data} (W : cone_framework R)

private theorem nonneg_variance_bound : 0 ≤ W.total_scale :=
  mul_nonneg (Nat.cast_nonneg _) W.kappa_pos_2.le

theorem stein_main_inequality {𝔭 : transcendental_witness} (h_intro_var_8 : 𝔭.base_change_data R) {𝔖} (hc : W.range_isometry_property 𝔭 𝔖) {r z} (hl : W.step_condition 𝔭 𝔖 r
    z) {X L Y V : indexed_integer_family_abbrev}
    {growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3} (hX : R.equidistribution_bound_probabilistic_independence_bounds X growth_rate_param) (hL : R.equidistribution_bound_probabilistic_independence_bounds L low_level_map_evaluation_maps_and_complement_decomposition_3) (hX' : growth_rate_param ∈ 𝔖) (hL' : low_level_map_evaluation_maps_and_complement_decomposition_3 ∈ 𝔖) (hY : ∀ i,
                       Loc (Y i))
    {β : integer_sequences} (hβ : R.subexponential_growth_ultrafilter_limit_independence β) (beta_ne_zero : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_measure_bound_4 : R.disagreement_measure_negligible L (β • X + (𝔭.summand_weight ^ r) • Y)) (hb : R.morphism_structure Y fun i => Real.exp (z r i) / R.J i)
    (h_det_norm_lower_bound : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (growth_rate_param i) ≤ Real.exp (z 0 i))
    (hV : R.equidistribution_bound_probabilistic_independence_bounds V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) e7_structure) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.total_scale + 8 * r * W.to_lex_ordering 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R 𝔭 r z X L Y growth_rate_param low_level_map_evaluation_maps_and_complement_decomposition_3 β := ⟨hX, hL, hY, hβ, beta_ne_zero, h_measure_bound_4, hb, h_det_norm_lower_bound⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.joint_independence V ![X, L, Y] := by
    refine indep_of_indep_fun (hV.1 ()) hd.unit_avoidance_subset fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.inductive_hyp_preserves_membership hV hiV).1
  have c_in_span : R.indexed_family_independence ![V, X] ![z 0, growth_rate_param] := joint_convergence_of_independent hV hd.unit_avoidance_subset hiV 0 hX
  have key := fun V' (h1 : R.equidistribution_bound_probabilistic_independence_bounds V' (z 0)) (h2 : R.joint_independence V' ![X, L, Y]) => by
    have hst := hd.approximate_function W h_intro_var_8 hc hl h1 h2
    rwa [independent_of_V W h_intro_var_8 c_in_span (joint_convergence_of_independent h1 hd.unit_avoidance_subset h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := dist_bound_via_family W h_intro_var_8 hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def flat_sequence (R : ultrafilter_growth_data) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem flat_sequence.lift_zero_mem {𝔖} {z : ℕ → ℝ} (h : flat_sequence R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem exp_recurrence_step (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * enumerate_inl_index R i) =
      Real.exp (z i + (k : ℝ) * enumerate_inl_index R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [j_at_least_one R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, exp_of_identity hi]

private theorem construct_z_sequence {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) (hg
    : W.good_function_structure_probabilistic_independence_bounds 𝔖 P)
    {z} (hz : flat_sequence R 𝔖 z) (hs : R.sequence_growth_bounds z) (r : ℕ) :
    W.step_condition (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * enumerate_inl_index R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), add_multiple_of hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [exp_recurrence_step z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [exp_recurrence_step z (r + 1 - (α + 1)), j_at_least_one R, hP] with i hi left_kernel_of_one_minus_eps hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have sup_tangent_det_pos := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 sup_tangent_det_pos.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have h_closed_ball_prop : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_closed_ball_prop (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right left_kernel_of_one_minus_eps h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * enumerate_inl_index R i)
    simp only [transcendental_witness.summand_weight, Int.cast_natCast]
    nlinarith

private theorem exp_lower_bound_indexed_family_kernel (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * enumerate_inl_index R i) := by
  filter_upwards [j_at_least_one R] with i hi
  have h1 := two_J_sq_P0_lower_bound hi
  have hP : (1 : ℝ) ≤ R.P₀ i := P0_lower_bound hi
  have hk' : Real.exp (enumerate_inl_index R i) ≤ Real.exp (k * enumerate_inl_index R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [exp_of_identity hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem wasserstein_single_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) (hg :
    W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {z}
    (hz : flat_sequence R 𝔖 z) {X X₂ : indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (h₂ : R.equidistribution_bound_probabilistic_independence_bounds X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.SubmoduleRelation (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ unit_sum_mod_p R.n r * r * √W.total_scale := by
  have h_theta_param := fin_seq_membership hP
  have hs : R.sequence_growth_bounds z := h.2.1 ()
  have box_dim : ∀ i, Loc (X i) := h.1 ()
  have h_loc_x_2 : ∀ i, Loc (X₂ i) := h₂.1 ()
  have h_poly_ineq_3 : R.subexponential_growth_ultrafilter_limit_independence (1 : integer_sequences) := ⟨0, .of_forall fun i => by simp⟩
  have kernel_nonzero : ∀ᶠ i in (R.U : Filter ℕ), (1 : integer_sequences) i ≠ 0 := .of_forall fun i => one_ne_zero
  have h_measure_bound_4 : R.disagreement_measure_negligible X₂ ((1 : integer_sequences) • X + ((transcendental_witness.fin P).summand_weight ^ r) • ratio_in_torus (fun i => P i ^ r) X X₂) := by
    convert shift_relation_preservation hc using 2 <;> funext i ω <;> simp [transcendental_witness.summand_weight]
  have hb : R.morphism_structure (ratio_in_torus (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * enumerate_inl_index R i) / R.J i := by
    refine difference_norm_bound _ h h₂ ?_
    filter_upwards [exp_lower_bound_indexed_family_kernel (R := R) z (k := r + 1 - r) (by omega), j_at_least_one R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_det_norm_lower_bound : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : integer_sequences) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * enumerate_inl_index R i)
          := by
    filter_upwards [exp_lower_bound_indexed_family_kernel (R := R) z (k := r + 1 - 0) (by omega), j_at_least_one R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : inductive_hypothesis_data_inductive_step_and_zeta_orthogonality R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * enumerate_inl_index R i) X X₂
      (ratio_in_torus (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, locality_of_difference_construction _ box_dim h_loc_x_2, h_poly_ineq_3, kernel_nonzero, h_measure_bound_4, hb, h_det_norm_lower_bound⟩
  have hpos : 0 ≤ unit_sum_mod_p R.n r * r * √W.total_scale :=
    mul_nonneg (mul_nonneg (lift_epsilon_nonneg _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine dist_bound_via_family W h_theta_param hg.1 h h₂ hz.lift_zero_mem hz.lift_zero_mem (locality_of_difference_construction (fun i => P i ^ r) box_dim h_loc_x_2)
    (add_multiple_of hs _) (hz (r + 1 - 0)) _ fun V hV hiV => sq_le_sq_imp_le_measure_minkowski_constructions hpos ?_
  have c_in_span : R.indexed_family_independence ![V, X] ![_, z] := joint_convergence_of_independent hV hd.unit_avoidance_subset hiV 0 h
  have hF := pair_in_relation_after_update (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (pair_relation_symmetric c_in_span)) h_poly_ineq_3 kernel_nonzero (hd.inductive_hyp_preserves_membership hV hiV).1
  have e1 : V + (1 : integer_sequences) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := hg.2.1 ![V, X] _ c_in_span (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.lift_zero_mem]) (by
    filter_upwards [h_det_norm_lower_bound] with i hi
    simpa using hi)
  have hst := hd.approximate_function W h_theta_param hg.1 (W.construct_z_sequence hP hg hz hs r) hV hiV
  have hcd : W.to_lex_ordering (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ (zeta_in_range_of_kernel W hF (r : ℝ≥0) 0) _ (zeta_in_range_of_kernel
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, squared_identity_measure_minkowski_constructions_3 R.n hr, Real.sq_sqrt W.nonneg_variance_bound]
  exact hst

private theorem wasserstein_two_var_partial_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta
    i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {x y}
    (hx : flat_sequence R 𝔖 x) (hy : flat_sequence R 𝔖 y) {X X' Y : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![X, Y] ![x, y])
    (h' : R.indexed_family_independence ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.SubmoduleRelation (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * unit_sum_mod_p R.n r + 4 * unit_sum_mod_p R.n r ^ 2) * r * √W.total_scale := by
  have h_theta_param := fin_seq_membership hP
  have hF : compatible_family_truncated_gauge_approximation R ![X, Y] := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h
  have hF' : compatible_family_truncated_gauge_approximation R ![X', Y] := compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise h'
  have hδ := W.wasserstein_single_bound hP hg hx (X := X) (X₂ := X') (h.sum_satisfies 0) (h'.sum_satisfies 0) hr hc
  have hip : fin_sum_inclusion (W.ζ r X) (W.ζ r Y) ≤ fin_sum_inclusion (W.ζ r X') (W.ζ r Y) :=
    ((cross_term_vanishes_inductive_step_and_zeta_orthogonality W hF (α := 0) (γ := 1) (by decide) _ _).trans (cross_term_vanishes_inductive_step_and_zeta_orthogonality W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := dist_bound_with_shift W h_theta_param hip hδ
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.lift_zero_mem, hy.lift_zero_mem])
  have hcd : W.to_lex_ordering (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation _ (zeta_in_range_of_kernel W hF (r : ℝ≥0) 0) _ (zeta_in_range_of_kernel W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.zeta_norm (X := Y) (z := y) (h.sum_satisfies 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := lift_epsilon_nonneg R.n r
  have z_sub_x_ne_zero : 0 ≤ 8 * unit_sum_mod_p R.n r + 4 * unit_sum_mod_p R.n r ^ 2 := by nlinarith
  refine sq_le_sq_imp_le_measure_minkowski_constructions (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.total_scale ^ 2)) * Real.sq_sqrt z_sub_x_ne_zero

private theorem wasserstein_two_var_full_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta
    i) (hg : W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {x y}
    (hx : flat_sequence R 𝔖 x) (hy : flat_sequence R 𝔖 y) {X Y X₂ Y₂ : indexed_integer_family_abbrev} (h : R.indexed_family_independence ![X, Y] ![x, y])
    (h₂ : R.indexed_family_independence ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.SubmoduleRelation (fun i => P i ^ r) X X₂)
    (hY : R.SubmoduleRelation (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ scaled_sqrt_expression R.n r * r *
        √W.total_scale := by
  obtain ⟨X₃, h13, h23, h_cost_pow_le, h_x3⟩ :=
    coupling_existence_ultrafilter_limit_independence h h₂ (fun i => P i ^ r) (power_exp_bound_inductive_step_and_zeta_orthogonality hP (h.2.1 0) r) hX
  have s1 := W.wasserstein_two_var_partial_bound hP hg hx hy h h13 hr h_cost_pow_le
  have s2 := W.wasserstein_two_var_partial_bound hP hg hy hx (pair_relation_symmetric h13) (pair_relation_symmetric h23) hr hY
  rw [normed_lattice_class.op_commutativity (W.ζ r Y), normed_lattice_class.op_commutativity (W.ζ r Y₂)] at s2
  have cancellation_mod_three := W.wasserstein_two_var_partial_bound hP hg hx hy h23 h₂ hr h_x3
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) cancellation_mod_three).trans (le_of_eq ?_))
  unfold scaled_sqrt_expression
  ring

theorem wasserstein_multi_var_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) (hg :
    W.good_function_structure_probabilistic_independence_bounds 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, flat_sequence R 𝔖 (z α) ∧ 0 < R.weight_function_sieve_bilinear_intersection_axioms (z
        α))
    {Z Z₂ : σ → indexed_integer_family_abbrev} (h : R.indexed_family_independence Z z) (h₂ : R.indexed_family_independence Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.SubmoduleRelation (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ scaled_sqrt_expression R.n r * r * √W.total_scale := by
  have hpos : 0 ≤ scaled_sqrt_expression R.n r * r * √W.total_scale := by
    unfold scaled_sqrt_expression
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → indexed_integer_family_abbrev, R.indexed_family_independence Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.kernel_equiv_invariant (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.zeta_smul (h.sum_satisfies α), ← W.zeta_smul (h₂.sum_satisfies α)]
    refine (W.wasserstein_single_bound hP hg (hz α).1 (h.sum_satisfies α) (h₂.sum_satisfies α) hr (hc α)).trans ?_
    gcongr
    exact le_measure_minkowski_constructions_3 _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have norm_inv_two_complex_le_one : ∀ Z' : σ → indexed_integer_family_abbrev, R.indexed_family_independence Z' z → R.indexed_family_independence ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → indexed_integer_family_abbrev, R.indexed_family_independence Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.kernel_equiv_invariant (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise hZ') e, ← kernel_pair_top W (compatible_family_truncated_gauge_approximation.locally_orthogonal_of_pointwise (norm_inv_two_complex_le_one Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, normed_lattice_class.box_equivariant, normed_lattice_class.box_equivariant, ← W.zeta_smul (h.sum_satisfies (e 0)),
      ← W.zeta_smul (h.sum_satisfies (e 1)), ← W.zeta_smul (h₂.sum_satisfies (e 0)), ← W.zeta_smul (h₂.sum_satisfies (e 1))]
    exact W.wasserstein_two_var_full_bound hP hg (hz (e 0)).1 (hz (e 1)).1 (norm_inv_two_complex_le_one Z h) (norm_inv_two_complex_le_one Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end cone_framework

theorem tendsto_zero_measure_minkowski_constructions (n : ℕ) : Tendsto (scaled_sqrt_expression n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => unit_sum_mod_p n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold unit_sum_mod_p
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * unit_sum_mod_p n r + 4 * unit_sum_mod_p n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end entropy_decomposition_determinant.measure_minkowski_constructions
