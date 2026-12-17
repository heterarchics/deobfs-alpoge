module

public import Proofs.asymptotic_low_rank_witness
public import Proofs.vandermonde_determinant_bound
import Proofs.asymptotic_big_o_bounds
import Proofs.bounded_step_function_props

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
open asymptotic_bounds_and_scaling
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {k : ℕ}

structure admissible_sequence_structure (E : ℕ → matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  parameterized_level_map : ∀ i v, (E i).parameterized_level_map v = negated_fin_embedding (N v)
  adm : ∀ v, S.good_sequence_properties fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).is_real_vector : ℝ) ≤ c * S.lam i
  H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 : ∀ i, (E i).H = H

theorem val_le_p_mul_val (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lam_ge_one_parameter_bounds_inequalities S] with i one
  have := Nat.ceil_lt_add_one (mul_nonneg a.2 (Nat.cast_nonneg (S.lam i)))
  calc ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ a * S.lam i + 1 := this.le
    _ ≤ a * S.lam i + S.lam i := by linarith
    _ = _ := by ring

theorem lam_is_big_o_of_J : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound 1 ?_
  filter_upwards [R.hU S.lambda_bounded_by_D, j_at_least_one R] with i le one
  rw [one_mul, Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
  exact le.trans (Real.rpow_le_self_of_one_le one (by norm_num))

theorem lam_cubed_J_is_small_o_J_fourth :
    (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq_is_o_pow_four : (fun i => R.J i ^ 2) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 :=
    (isLittleO_pow_pow_atTop_of_lt (by norm_num : 2 < 4)).comp_tendsto R.tendsto_R_J_atTop
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) sq_is_o_pow_four
  filter_upwards [R.hU S.lambda_bounded_by_D, j_at_least_one R] with i le one
  have uniform_ball : (S.lam i : ℝ) ^ 3 ≤ R.J i := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 3).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le one (by norm_num)
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

theorem ht_is_big_o_of_J {s₁ s₂ : integer_sequences} (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, b₁⟩ := h₁
  obtain ⟨C₂, b₂⟩ := h₂
  refine .of_bound (|C₁| + |C₂|) ?_
  filter_upwards [b₁, b₂, j_at_least_one R] with i e₁ e₂ one
  have grow_function : ∀ C, |C| ≤ |C₁| + |C₂| → Real.exp (C * R.J i) ≤ Real.exp ((|C₁| + |C₂|) * R.J i) :=
    fun C hC => Real.exp_le_exp.2 (by nlinarith [le_abs_self C])
  simp only [ht]
  rw [Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg (by linarith)]
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with m0 | m0
  · rw [m0, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 m0), Nat.cast_max]
    simp only [Nat.cast_natAbs, Int.cast_abs]
    exact max_le (e₁.trans (grow_function _ (by simp))) (e₂.trans (grow_function _ (by simp)))

variable {S} {E : ℕ → matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : integer_sequences}

namespace admissible_sequence_structure

theorem E_degree_is_big_o_lam (h : admissible_sequence_structure S E N H c) :
    (fun i => ((E i).is_real_vector : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine .of_bound c ?_
  filter_upwards [h.range] with i le
  simpa only [Real.norm_natCast] using le

theorem derivative_big_O_squared (h : admissible_sequence_structure S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).is_real_vector ^ 2 * Real.log (2 * (E i).H * (E i).is_real_vector)) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).is_real_vector)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound 1 (.of_forall fun i => ?_))
      ((h.E_degree_is_big_o_lam.trans (lam_is_big_o_of_J S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * (H : ℝ) * (E i).is_real_vector) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).is_real_vector)
    rw [one_mul, h.H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3, Real.norm_of_nonneg nonneg, Real.norm_of_nonneg (by positivity)]
    exact Real.log_le_self (by positivity)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add
    (((h.E_degree_is_big_o_lam.pow 2).const_mul_left C).mul log)

theorem identity_lift_in_equivalence_class (h : admissible_sequence_structure S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).bounded_prime_predicate (imag_det_def (s₁ i, s₂ i)) := by
  refine ⟨fun e => h₂ ?_, fun v => ?_⟩
  · simpa [imag_det_def] using congrArg Prod.snd e
  · have hg : (E i).g v = matrix_map_int_to_ring ℚ (negated_fin_embedding (N v)) := by rw [(E i).cast v, h.parameterized_level_map i v]
    show (E i).linear_combination_of_evaluations v ((s₁ i : ℚ), (s₂ i : ℚ)) ≠ 0
    rw [determinant_expansion_single_entry (E i).tomatrix_step_function_data_structure hg]
    exact_mod_cast sub_ne_zero.2 (h₁ v)

theorem endo_factors_through_coeff (h : admissible_sequence_structure S E N H c) (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.structure_lt_m y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).box_sum_over_finite_set (imag_det_def (s₁ i, s₂ i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (E i).is_real_vector := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).bounded_prime_predicate (imag_det_def (s₁ i, s₂ i)) := by
    filter_upwards [hs] with i hi
    exact h.identity_lift_in_equivalence_class hi.1 hi.2.2
  have fin : ∀ i, S.A.finite_step_range_condition ((E i).box_sum_over_finite_set (imag_det_def (s₁ i, s₂ i))) := fun i =>
    matroid_structure_entropy_decomposition_determinant_3.field_element_property (E i).tomatrix_step_function_data_structure (E i).fin _
  have mean : (fun i => ((E i).box_sum_over_finite_set (imag_det_def (s₁ i, s₂ i))).step_mean) =o[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) := by
    refine (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr' ?_
      .rfl
    filter_upwards [off] with i hi
    rw [← (E i).step_id_on_valid hi, (E i).equals_sum hi.1]
  have height : (fun i => S.d.D ((E i).box_sum_over_finite_set (imag_det_def (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound 1 ?_)
      ((h.derivative_big_O_squared S.c₀).add ((h.E_degree_is_big_o_lam.pow 2).mul (ht_is_big_o_of_J h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    have le := S.hA.elliptic_height (E i) (s₁ i, s₂ i) hi.2.1 hoff
    rw [one_mul, Real.norm_of_nonneg (S.d.D_nonneg_witness_weighted_valuation (fin i))]
    refine le_trans ?_ (Real.le_norm_self _)
    linarith
  obtain ⟨y, adm, scaled_ker_projection, joint_condition_transfer⟩ := mirror_pair_structure.modification_to_admissible _ (fun i => (E i).is_real_vector)
    (off.mono fun i hi => ⟨fin i, (E i).step_id_on_valid hi ▸ (E i).tomatrix_step_function_data_structure.bound_at_infinity hi.1⟩)
    (h.E_degree_is_big_o_lam.trans (lam_big_o_J_pow_one_tenth S)) mean height
  obtain ⟨x, rep⟩ := adm.tov_nonempty ⟨c, by
    filter_upwards [h.range] with i hi
    exact ((scaled_ker_projection i).scaled_component_has.ball_bounds (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.specialized_witness_weighted_valuation_3 c := ⟨y, rep, by
    filter_upwards [h.range] with i hi
    exact (scaled_ker_projection i).Le_antitone (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  refine ⟨⟨x, mirror_pair_structure.specialized_witness_weighted_valuation_3.to_witness bdd⟩, y, rep, ?_⟩
  filter_upwards [joint_condition_transfer] with i hi
  exact ⟨hi, scaled_ker_projection i⟩

end admissible_sequence_structure

abbrev sc_bound_coefficient (s₁ s₂ : integer_sequences) (p : ℕ × Nat.Primes) : ZMod p.2 :=
  (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev eval_mod_p_with_shift (N : Fin k → ℤ) (u : Fin k → S.bounded_lattice_approximation) (s₁ s₂ : integer_sequences) : S.bounded_lattice_approximation := fun p =>
  mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p.2)) (fun v => u v p)
    (embed_zmod_to_algebraic_closure (sc_bound_coefficient s₁ s₂ p))

theorem nonvanishing_mod_p_eventually {u : integer_sequences} (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter_primes, (u p.1 : ZMod p.2) ≠ 0 := by
  filter_upwards [R.nondivisibility_prime_subtype u hu h0] with p hp e
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem function_injective (R : ultrafilter_growth_data) (hN : Function.Injective N) :
    ∀ᶠ p in R.density_zero_filter_primes, Function.Injective fun v => (N v : ZMod p.2) := by
  have all : ∀ v w, ∀ᶠ p in R.density_zero_filter_primes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    rcases eq_or_ne v w with rfl | valuation_power_set_bound
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [nonvanishing_mod_p_eventually (ultrafilter_growth_data.constant_is_subexponential _)
        (.of_forall fun _ => sub_ne_zero.2 (hN.ne valuation_power_set_bound))] with p hp _ using hp
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (all v)] with p hp v w e
  by_contra valuation_power_set_bound
  exact hp v w valuation_power_set_bound (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem admissible_sequence_structure.truncated_composition_in_kernel (h : admissible_sequence_structure S E N H c) (hN : Function.Injective N) (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁)
    (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂) (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y}
    (rep : S.structure_lt_m y x.1) (joint_condition_transfer : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).box_sum_over_finite_set (imag_det_def (s₁ i, s₂ i))) :
    S.approximable_by_witness x (eval_mod_p_with_shift N (fun v p => S.A.field_map p.2 ((E p.1).z v)) s₁ s₂) := by
  choose energy_minus_max_def invariant_nonneg h_coefficient_bound h_good_reduction using fun i => S.hA.goodReduction (E i)
  have total := ((h.E_degree_is_big_o_lam.const_mul_left 2).mul (h.derivative_big_O_squared S.c₀)).trans_isLittleO
    (lam_cubed_J_is_small_o_J_fourth S)
  have small := R.prime_weighted_sum_bound_ultrafilter_limit_independence energy_minus_max_def (.of_forall invariant_nonneg) (by
    filter_upwards [total.bound one_pos] with i hi t
    refine (h_coefficient_bound i t).trans ((Real.le_norm_self _).trans (hi.trans ?_))
    rw [one_mul, Real.norm_of_nonneg (by positivity)])
  have unit : ∀ v, ∀ᶠ p in R.density_zero_filter_primes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    nonvanishing_mod_p_eventually (by convert h₁.add ((ultrafilter_growth_data.constant_is_subexponential (N v)).mul h₂).neg_2 using 1; ext; simp
      [sub_eq_add_neg]) (hs.mono fun i hi => sub_ne_zero.2 (hi.2 v))
  have four : (fun i => 4 * ((E i).is_real_vector : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 := by
    refine (h.E_degree_is_big_o_lam.const_mul_left 4).trans_isLittleO ?_
    simpa only [Function.comp_def, pow_one] using
      (isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (lam_tendsto_atTop_asymptotic_bounds_and_scaling S)
  refine (mirror_pair_structure.implies_witness_weighted_valuation rep).congr (IsLittleO.of_pow (n := 2) ?_ two_ne_zero)
  refine IsBigO.trans_isLittleO (.of_bound 1 ?_) (four.comp_tendsto R.fst_tendsto_ultrafilter_limit_independence_3)
  filter_upwards [small, eventually_all.2 unit, function_injective R hN,
    nonvanishing_mod_p_eventually h₂ (hs.mono fun _ hi => hi.1), R.fst_tendsto_ultrafilter_limit_independence_3.eventually joint_condition_transfer,
    R.fst_tendsto_ultrafilter_limit_independence_3.eventually (j_at_least_one R)] with p h_j_bound_2 hunit hinj hs₂ h_c_prime_2 one
  have Z_satisfies_relation := distance_bound_vandermonde (E p.1) (h.parameterized_level_map p.1) p.2
    (fun E' h_k_exists_3 => (h_good_reduction p.1 p.2 E' h_k_exists_3).2 (s₁ p.1, s₂ p.1)) hinj hs₂ hunit
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), one_mul, h_c_prime_2]
  exact Z_satisfies_relation.trans ((mul_le_of_le_one_right (by positivity) (h_j_bound_2.trans
    ((div_le_one (by positivity)).2 (one_le_pow₀ one)))).trans (Real.le_norm_self _))

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
