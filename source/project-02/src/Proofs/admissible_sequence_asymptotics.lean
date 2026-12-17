module

public import Proofs.asymptotic_closeness_valuation
public import Proofs.shear_matrix_discriminant
import Proofs.ultrafilter_asymptotic_scaling
import Proofs.step_function_boundedness

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
open asymptotic_bounds_and_scaling
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R) {k : ℕ}

structure admissible_sequence_structure (E : ℕ → adelic_structure.bounded_matrix_family S.A k) (N : Fin k → ℤ) (H : ℕ) (c : ℝ≥0) : Prop where
  degree_shifted_map : ∀ i v, (E i).degree_shifted_map v = pair_index_to_nat (N v)
  adm : ∀ v, S.ext_is_good fun i => (E i).z v
  range : ∀ᶠ i in (R.U : Filter ℕ), ((E i).total_rank_sum : ℝ) ≤ c * S.lam i
  H_eq_via_subtype : ∀ i, (E i).H = H

theorem ceil_lam_upper_bound (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [lam_ge_one_parameter_bounds_inequalities S] with i hl
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)]

theorem lambda_is_big_o_of_J : (fun i => (S.lam i : ℝ)) =O[(R.U : Filter ℕ)] R.J := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lam_bound_exp, j_at_least_one R] with i hi left_kernel_of_one_minus_eps
  rw [Real.norm_natCast]
  exact hi.trans ((Real.rpow_le_self_of_one_le left_kernel_of_one_minus_eps (by norm_num)).trans (le_abs_self _))

theorem lambda_cubed_J_is_small_o_of_J_fourth : (fun i => S.lam i * ((S.lam i : ℝ) ^ 2 * R.J i)) =o[(R.U : Filter ℕ)] fun i => R.J i ^ 4 := by
  have sq : (fun i => (S.lam i : ℝ) ^ 2) =O[(R.U : Filter ℕ)] R.J := by
    refine .of_bound' ?_
    filter_upwards [R.hU S.lam_bound_exp, j_at_least_one R] with i hi left_kernel_of_one_minus_eps
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_trans ?_ (le_abs_self _))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_self_of_one_le left_kernel_of_one_minus_eps (by norm_num)
  have box_set := (isLittleO_pow_pow_atTop_of_lt (by norm_num : 3 < 4)).comp_tendsto (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop (R := R))
  exact ((lambda_is_big_o_of_J S).mul (sq.mul (isBigO_refl R.J _))).trans_isLittleO
    (box_set.congr_left fun i => by simp only [Function.comp]; ring)

theorem height_of_pair_is_big_o_of_J {s₁ s₂ : integer_sequences} (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂) :
    (fun i => ht (s₁ i, s₂ i)) =O[(R.U : Filter ℕ)] R.J := by
  obtain ⟨C₁, h₁⟩ := h₁
  obtain ⟨C₂, h₂⟩ := h₂
  refine .of_bound (max (max C₁ C₂) 0) ?_
  filter_upwards [h₁, h₂, j_at_least_one R] with i h₁ h₂ left_kernel_of_one_minus_eps
  have pos : 0 ≤ R.J i := by linarith
  rw [ht, Real.norm_of_nonneg (Real.log_natCast_nonneg _), Real.norm_of_nonneg pos]
  have exp : ∀ {x : ℤ} {C : ℝ}, (|x| : ℝ) ≤ Real.exp (C * R.J i) → C ≤ max C₁ C₂ →
      (x.natAbs : ℝ) ≤ Real.exp (max (max C₁ C₂) 0 * R.J i) := fun hx hC => by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact hx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) pos))
  rcases Nat.eq_zero_or_pos (max (s₁ i).natAbs (s₂ i).natAbs) with zero | positive
  · rw [zero, Nat.cast_zero, Real.log_zero]
    positivity
  · rw [Real.log_le_iff_le_exp (Nat.cast_pos.2 positive), Nat.cast_max]
    exact max_le (exp h₁ (le_max_left _ _)) (exp h₂ (le_max_right _ _))

variable {S} {E : ℕ → adelic_structure.bounded_matrix_family S.A k} {N : Fin k → ℤ} {H : ℕ} {c : ℝ≥0} {s₁ s₂ : integer_sequences}

namespace admissible_sequence_structure

theorem is_big_o_of_lambda (h : admissible_sequence_structure S E N H c) :
    (fun i => ((E i).total_rank_sum : ℝ)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  .of_bound c (h.range.mono fun i hi => by rwa [Real.norm_natCast, Real.norm_natCast])

theorem distance_big_o_J_squared (h : admissible_sequence_structure S E N H c) (C : ℝ) : (fun i => ∑ v, S.d.D ((E i).z v) +
    C * (E i).total_rank_sum ^ 2 * Real.log (2 * (E i).H * (E i).total_rank_sum)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  have log : (fun i => Real.log (2 * (E i).H * (E i).total_rank_sum)) =O[(R.U : Filter ℕ)] R.J := by
    refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_))
      ((h.is_big_o_of_lambda.trans (lambda_is_big_o_of_J S)).const_mul_left (2 * H))
    have nonneg : 0 ≤ Real.log (2 * H * (E i).total_rank_sum) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (E i).total_rank_sum)
    rw [h.H_eq_via_subtype, Real.norm_of_nonneg nonneg]
    exact (Real.log_le_self (by positivity)).trans (le_abs_self _)
  exact (IsBigO.fun_sum fun v _ => (h.adm v).height).add (((h.is_big_o_of_lambda.pow 2).const_mul_left C).mul log)

theorem sqrt_2 (h : admissible_sequence_structure S E N H c) {i : ℕ} (h₂ : s₂ i ≠ 0) (h₁ : ∀ v, s₁ i ≠ N v * s₂ i) :
    (E i).twisted_all_steps_in_complement (int_pair_to_rat_pair (s₁ i, s₂ i)) :=
  ⟨fun e => Int.cast_ne_zero.2 h₂ (congrArg Prod.snd e), fun v =>
    (shear_matrix_action _ (h.degree_shifted_map i v ▸ (E i).cast v) _ _).trans_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 (h₁ v)))⟩

theorem admissible_sequence_has_limit (h : admissible_sequence_structure S E N H c) (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ IsCoprime (s₁ i) (s₂ i) ∧ ∀ v, s₁ i ≠ N v * s₂ i) :
    ∃ (x : S.X) (y : ℕ → S.A.M.F), S.homogeneous_eval_membership_relation y x.1 ∧
      ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).ef (int_pair_to_rat_pair (s₁ i, s₂ i)) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (E i).total_rank_sum := by
  have off : ∀ᶠ i in (R.U : Filter ℕ), (E i).twisted_all_steps_in_complement (int_pair_to_rat_pair (s₁ i, s₂ i)) := hs.mono fun i hi => h.sqrt_2 hi.1 hi.2.2
  have fin := fun i => adelic_structure.periodic_function_property (E i).tomatrix_step_function_data_structure (E i).fin (int_pair_to_rat_pair (s₁ i, s₂ i))
  have mean : (fun i => ((E i).ef (int_pair_to_rat_pair (s₁ i, s₂ i))).step_mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
    (IsLittleO.fun_sum (s := Finset.univ) fun v _ => (h.adm v).mean).congr'
      (off.mono fun i hi => by simp only [← (E i).step_identity_on_valid_points hi, (E i).euclidean_sequence_length_sum hi.1]) .rfl
  have height : (fun i => S.d.D ((E i).ef (int_pair_to_rat_pair (s₁ i, s₂ i)))) =O[(R.U : Filter ℕ)]
      fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine IsBigO.trans (.of_bound' ?_)
      ((h.distance_big_o_J_squared S.c₀).add ((h.is_big_o_of_lambda.pow 2).mul (height_of_pair_is_big_o_of_J h₁ h₂)))
    filter_upwards [hs, off] with i hi hoff
    rw [Real.norm_of_nonneg (S.d.depth_nonnegative (fin i))]
    exact ((S.hA.elliptic_height (E i) _ hi.2.1 hoff).trans_eq (add_right_comm _ _ _)).trans (le_abs_self _)
  obtain ⟨y, adm, approximation_step_frobenius_approximation_convergence, T_r_determine_point⟩ := ramification_data_hahn_series_order_ramification.modification_preserving_limit_class _ (fun i => (E i).total_rank_sum)
    (off.mono fun i hi => ⟨fin i, (E i).step_identity_on_valid_points hi ▸ (E i).ratio_bound_at_origin hi.1⟩)
    (h.is_big_o_of_lambda.trans (lam_is_O_j_pow_one_tenth S)) mean height
  obtain ⟨x, rep⟩ := adm.adjoin_root_element_decomposition
    ⟨c, h.range.mono fun i hi => ((approximation_step_frobenius_approximation_convergence i).exists_bounded.bounded_z_le_R (Nat.cast_nonneg _) S.A.mass.le).trans hi⟩
  have bdd : x ∈ S.specialized_witness_weighted_valuation_3 c :=
    ⟨y, rep, h.range.mono fun i hi => (approximation_step_frobenius_approximation_convergence i).mono (Nat.cast_le.1 (hi.trans (Nat.le_ceil _)))⟩
  exact ⟨⟨x, ramification_data_hahn_series_order_ramification.specialized_witness_weighted_valuation_3.chain_from_atTop_convergence bdd⟩, y, rep, T_r_determine_point.mono fun i hi => ⟨hi, approximation_step_frobenius_approximation_convergence i⟩⟩
end admissible_sequence_structure

abbrev ratio_mod_p (s₁ s₂ : integer_sequences) (p : ℕ × Nat.Primes) : ZMod p.2 := (s₁ p.1 : ZMod p.2) / (s₂ p.1 : ZMod p.2)

abbrev optimality_variance_bound (N : Fin k → ℤ) (u : Fin k → S.bounded_lattice_approximation) (s₁ s₂ : integer_sequences) : S.bounded_lattice_approximation := fun p =>
  mackey_prime_characteristic (K := AlgebraicClosure (ZMod p.2)) p.2 (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p.2)) (fun v => u v p) (embed_zmod_to_algebraic_closure (ratio_mod_p s₁ s₂ p))

theorem nonzero_mod_p_eventually {u : integer_sequences} (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter_primes, (u p.1 : ZMod p.2) ≠ 0 :=
  (R.nondivisibility_prime_subtype u hu h0).mono fun _ hp e => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)

theorem neg_indices_injective_mod_p (R : ultrafilter_growth_data) (hN : Function.Injective N) :
    ∀ᶠ p in R.density_zero_filter_primes, Function.Injective fun v => (N v : ZMod p.2) := by
  have union_translated_tiles : ∀ v w, ∀ᶠ p in R.density_zero_filter_primes, v ≠ w → ((N v - N w : ℤ) : ZMod p.2) ≠ 0 := fun v w => by
    by_cases e : v = w
    · exact .of_forall fun _ h => absurd e h
    · exact (nonzero_mod_p_eventually (ultrafilter_growth_data.const_ultrafilter_limit_independence _) (.of_forall fun _ => sub_ne_zero.2 (hN.ne e))).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (union_translated_tiles v)] with p hp v w e
  by_contra kernel_nonzero
  exact hp v w kernel_nonzero (by rw [Int.cast_sub, sub_eq_zero]; exact e)

theorem admissible_sequence_structure.subgroup_map (h : admissible_sequence_structure S E N H c) (hN : Function.Injective N) (h₁ : R.subexponential_growth_ultrafilter_limit_independence s₁) (h₂ : R.subexponential_growth_ultrafilter_limit_independence s₂)
    (hs : ∀ᶠ i in (R.U : Filter ℕ), s₂ i ≠ 0 ∧ ∀ v, s₁ i ≠ N v * s₂ i) {x : S.X} {y} (rep : S.homogeneous_eval_membership_relation y x.1)
    (T_r_determine_point : ∀ᶠ i in (R.U : Filter ℕ), y i = (E i).ef (int_pair_to_rat_pair (s₁ i, s₂ i))) :
    S.valuation_compatibility_lattice_reduction_main x (optimality_variance_bound N (fun v p => S.A.fiber_map_x p.2 ((E p.1).z v)) s₁ s₂) := by
  choose total_coefficient_gap nonneg sum distance_p1X_2L using fun i => S.hA.goodReduction (E i)
  have total := ((h.is_big_o_of_lambda.const_mul_left 2).mul (h.distance_big_o_J_squared S.c₀)).trans_isLittleO (lambda_cubed_J_is_small_o_of_J_fourth S)
  have small := R.log_sum_bound_prime_subtype total_coefficient_gap (.of_forall nonneg) (total.eventuallyLE.mono fun i hi s =>
    (sum i s).trans ((le_abs_self _).trans (hi.trans_eq (Real.norm_of_nonneg (by positivity)))))
  have off : ∀ v, ∀ᶠ p in R.density_zero_filter_primes, ((s₁ p.1 - N v * s₂ p.1 : ℤ) : ZMod p.2) ≠ 0 := fun v =>
    (nonzero_mod_p_eventually (h₁.add ((ultrafilter_growth_data.const_ultrafilter_limit_independence (N v)).mul h₂).neg_mem_2)
      (hs.mono fun i hi => by simpa [← sub_eq_add_neg, sub_eq_zero] using hi.2 v)).mono
      fun p hp => by simpa [sub_eq_add_neg] using hp
  have linear : (fun i => 4 * ((E i).total_rank_sum : ℝ)) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 :=
    (h.is_big_o_of_lambda.const_mul_left 4).trans_isLittleO
      ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto (lam_tendsto_at_top_asymptotic_bounds_and_scaling S) |>.congr_left fun i => pow_one _)
  refine (ramification_data_hahn_series_order_ramification.homogeneous_poly_eval_approximation rep).congr (IsLittleO.of_pow (n := 2) (IsBigO.trans_isLittleO (.of_bound' ?_)
    (linear.comp_tendsto R.fst_tendsto_ultrafilter_nat)) two_ne_zero)
  filter_upwards [small, eventually_all.2 off, neg_indices_injective_mod_p R hN, nonzero_mod_p_eventually h₂ (hs.mono fun _ hi => hi.1),
    R.fst_tendsto_ultrafilter_nat.eventually T_r_determine_point, R.fst_tendsto_ultrafilter_nat.eventually (j_at_least_one R)] with p small off inj unit T_r_determine_point left_kernel_of_one_minus_eps
  have of_target := dist_bound_via_algebraic_closure (E p.1) (h.degree_shifted_map p.1) p.2 (fun E' red => (distance_p1X_2L p.1 p.2 E' red).2 (s₁ p.1, s₂ p.1)) inj unit off
  have le_one : total_coefficient_gap p.1 p.2 ≤ 1 := small.trans ((div_le_one (by positivity)).2 (one_le_pow₀ left_kernel_of_one_minus_eps))
  rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), T_r_determine_point]
  exact of_target.trans ((mul_le_of_le_one_right (by positivity) le_one).trans (le_abs_self _))

end entropy_decomposition_determinant.measure_minkowski_constructions.shear_update_and_product_bounds
