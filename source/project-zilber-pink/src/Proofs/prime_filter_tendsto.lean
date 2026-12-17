module
public import Proofs.ultrafilter_limit_independence_2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
variable {R : ultrafilter_growth_data}

theorem exists_prime_factor_with_small_place {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.density_zero_filter_primes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra kernel_nonzero
  obtain ⟨p, hp, hq⟩ :=
    ((R.fst_tendsto_ultrafilter_limit_independence_3.eventually (Ultrafilter.eventually_not.2 kernel_nonzero)).and h).exists
  exact hp ⟨p.2, hq⟩

theorem decidable_eq_independence_zeta_function_truncation_3 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → indexed_integer_family_abbrev} {E}
    (h : @ultrafilter_growth_data.zmod_equidistribution_main R σ _ d Z E) : @ultrafilter_growth_data.zmod_equidistribution_main R σ _ d' Z E := by
  obtain rfl := Subsingleton.elim d d'
  exact h

theorem log_pow_tendsto_atTop :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.density_zero_filter_primes (𝓝 0) := by
  have left_kernel_of_one_minus_eps := ultrafilter_growth_data.tendsto_R_J_atTop (R := R)
  have h_ball_bound_2 : Tendsto (fun i => R.n * (Real.log (2 * R.J i ^ 10) / R.J i))
      (R.U : Filter ℕ) (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp left_kernel_of_one_minus_eps
    have h2 : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop left_kernel_of_one_minus_eps
    refine Tendsto.congr' ?_ (by simpa using (h2.add (hl.const_mul 10)).const_mul (R.n : ℝ))
    filter_upwards [left_kernel_of_one_minus_eps.eventually_gt_atTop 0] with i hi
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    push_cast
    ring
  have hmem : ∀ᶠ p in R.density_zero_filter_primes, (p.2 : ℕ) ∈ R.holds_for_small_eta p.1 :=
    R.filter_prod_equiv.2 (R.second_component_in_ultrafilter_limit_independence.mono fun _ hp _ => hp)
  refine squeeze_zero' ?_ ?_ (h_ball_bound_2.comp R.fst_tendsto_ultrafilter_limit_independence_3)
  · filter_upwards [R.fst_tendsto_ultrafilter_limit_independence_3.eventually (left_kernel_of_one_minus_eps.eventually_gt_atTop 0)] with p hp
    exact div_nonneg (Real.log_natCast_nonneg _) hp.le
  · filter_upwards [hmem, R.fst_tendsto_ultrafilter_limit_independence_3.eventually (left_kernel_of_one_minus_eps.eventually_ge_atTop 1)] with p hp h1
    have hP := (R.shifted_submodule_membership hp h1).2.2.1
    have hpos : (0 : ℝ) < (p.2 : ℕ) := by exact_mod_cast p.2.2.pos
    simp only [Function.comp_apply]
    rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.log_le_log hpos hP) (by linarith)) (Nat.cast_nonneg _)

theorem bounded_nonvanishing_tendsto_zero {D : ∀ p : ℕ × Nat.Primes, saturation_set → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.density_zero_filter_primes, Loc (D p))
    (h : (fun p => probability_x fun ω => D p ω ≠ 0) =O[R.density_zero_filter_primes] fun p => 1 / R.J p.1) :
    Tendsto (fun p => probabilistic_independence_bounds.H (D p)) R.density_zero_filter_primes (𝓝 0) := by
  have j_squared_eq_neg_one : Tendsto (fun p : ℕ × Nat.Primes => 1 / R.J p.1) R.density_zero_filter_primes (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp ((ultrafilter_growth_data.tendsto_R_J_atTop (R := R)).comp R.fst_tendsto_ultrafilter_limit_independence_3)
  have hε : Tendsto (fun p => probability_x fun ω => D p ω ≠ 0) R.density_zero_filter_primes (𝓝 0) := h.trans_tendsto j_squared_eq_neg_one
  have nonvanishing_log_representation : Tendsto (fun p => (probability_x fun ω => D p ω ≠ 0) * Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ))
      R.density_zero_filter_primes (𝓝 0) := by
    refine (h.mul (isBigO_refl
      (fun p : ℕ × Nat.Primes => Real.log (((p.2 : ℕ) ^ R.n : ℕ) : ℝ)) _)).trans_tendsto ?_
    exact (log_pow_tendsto_atTop (R := R)).congr fun p => by ring
  have hsum := ((Real.binEntropy_continuous.tendsto 0).comp hε).add nonvanishing_log_representation
  rw [Real.binEntropy_zero, zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun p => probabilistic_independence_bounds.entropy_nonneg_of_random_variable _) ?_ hsum
  filter_upwards [l] with p hp
  have hF := probabilistic_independence_bounds.entropy_bound_by_cardinality hp 0
  rw [ZMod.card] at hF
  exact hF

theorem difference_of_solutions_tendsto_zero {Z : Unit → indexed_integer_family_abbrev} {E E'} (h : R.zmod_equidistribution_main Z E) (h' : R.zmod_equidistribution_main Z E') :
    Tendsto (fun p => probabilistic_independence_bounds.H fun ω => E p () ω - E' p () ω) R.density_zero_filter_primes (𝓝 0) := by
  refine bounded_nonvanishing_tendsto_zero ?_ ?_
  · filter_upwards [h.1, h'.1] with p hp hp'
    exact (hp.1.pair_height_add hp'.1).comp fun x => x.1 () - x.2 ()
  refine (isBigO_of_le _ fun p => ?_).trans (h.2.add h'.2)
  have hle : (probability_x fun ω => E p () ω - E' p () ω ≠ 0) ≤
      (probability_x fun ω => ∃ α, E p α ω ≠ (Z α p.1 ω : ZMod _)) +
        probability_x fun ω => ∃ α, E' p α ω ≠ (Z α p.1 ω : ZMod _) := by
    refine (measureReal_mono fun ω (hω : E p () ω - E' p () ω ≠ 0) => ?_).trans
      (measureReal_union_le _ _)
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
    exact hω (by rw [hn.1 (), hn.2 (), sub_self])
  have h0 : ∀ A : saturation_set → Prop, 0 ≤ probability_x A := fun _ => measureReal_nonneg
  rw [Real.norm_of_nonneg (h0 _), Real.norm_of_nonneg (add_nonneg (h0 _) (h0 _))]
  exact hle

end entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
