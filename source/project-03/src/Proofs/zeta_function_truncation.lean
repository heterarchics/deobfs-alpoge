module

public import Proofs.perturbation_independence

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
variable {R : ultrafilter_growth_data}

theorem filter_lift_exists_prime_zeta_function_truncation_2 {q : ℕ × Nat.Primes → Prop} (h : ∀ᶠ p in R.density_zero_filter_primes, q p) :
    ∀ᶠ i in (R.U : Filter ℕ), ∃ P, q (i, P) := by
  by_contra none
  obtain ⟨p, hp, hp'⟩ := (h.and (R.fst_tendsto_ultrafilter_nat.eventually (Ultrafilter.eventually_not.2 none))).exists
  exact hp' ⟨p.2, hp⟩

theorem decidable_eq_independence_zeta_function_truncation_2 {σ : Type} [Fintype σ] (d d' : DecidableEq σ) {Z : σ → indexed_integer_family_abbrev} {E}
    (h : @ultrafilter_growth_data.zmod_equidistribution_main R σ _ d Z E) : @ultrafilter_growth_data.zmod_equidistribution_main R σ _ d' Z E :=
  Subsingleton.elim d d' ▸ h

theorem log_pow_tendsto_atTop :
    Tendsto (fun p : ℕ × Nat.Primes => Real.log ((p.2 : ℕ) ^ R.n : ℕ) / R.J p.1) R.density_zero_filter_primes (𝓝 0) := by
  have left_kernel_of_one_minus_eps := ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.comp R.fst_tendsto_ultrafilter_nat
  have sq := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp left_kernel_of_one_minus_eps
  refine squeeze_zero' ?_ ?_ sq
  · filter_upwards [left_kernel_of_one_minus_eps.eventually_ge_atTop 0] with p hp using div_nonneg (Real.log_natCast_nonneg _) hp
  · filter_upwards [left_kernel_of_one_minus_eps.eventually_ge_atTop 1, entropy_asymptotic_bounds.eventually_J_times_prime_power_le_exp (R := R)] with p hp hle
    have pos : (0 : ℝ) < ((p.2 : ℕ) ^ R.n : ℕ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    refine div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp pos).2 (le_trans ?_ hle)) (zero_le_one.trans hp)
    exact le_mul_of_one_le_left pos.le hp

theorem entropy_tendsto_uniform {D : ∀ p : ℕ × Nat.Primes, product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)} (l : ∀ᶠ p in R.density_zero_filter_primes, Loc (D p))
    (h : (fun p => probability_x fun ω => D p ω ≠ 0) =O[R.density_zero_filter_primes] fun p => 1 / R.J p.1) :
    Tendsto (fun p => probabilistic_independence_bounds.H (D p)) R.density_zero_filter_primes (𝓝 0) := by
  have small : Tendsto (fun p => probability_x fun ω => D p ω ≠ 0) R.density_zero_filter_primes (𝓝 0) :=
    h.trans_tendsto (tendsto_const_nhds.div_atTop (ultrafilter_growth_data.ultrafilter_J_tendsto_atTop.comp R.fst_tendsto_ultrafilter_nat))
  have binary := (Real.binEntropy_continuous.tendsto' 0 0 Real.binEntropy_zero).comp small
  have count : Tendsto (fun p => (probability_x fun ω => D p ω ≠ 0) * Real.log ((p.2 : ℕ) ^ R.n : ℕ)) R.density_zero_filter_primes (𝓝 0) :=
    (h.mul (isBigO_refl _ _)).trans_tendsto (log_pow_tendsto_atTop.congr fun p => (one_div_mul_eq_div _ _).symm)
  refine squeeze_zero' (.of_forall fun p => probabilistic_independence_bounds.entropy_nonnegativity_finite_probability_entropy _) (l.mono fun p hp => ?_) (by simpa using binary.add count)
  simpa [ZMod.card] using probabilistic_independence_bounds.entropy_bound_by_disagreement hp 0

theorem difference_of_two_solutions_tends_zero {Z : Unit → indexed_integer_family_abbrev} {E E'} (h : R.zmod_equidistribution_main Z E) (h' : R.zmod_equidistribution_main Z E') :
    Tendsto (fun p => probabilistic_independence_bounds.H fun ω => E p () ω - E' p () ω) R.density_zero_filter_primes (𝓝 0) := by
  refine entropy_tendsto_uniform ((h.1.and h'.1).mono fun p hp => (hp.1.1.computable_pair_computable_function_closure_5_2 hp.2.1).comp fun c => c.1 () - c.2 ()) ?_
  refine entropy_asymptotic_bounds.bigO_transitivity_via_nonneg (h.2.add h'.2) (fun _ => entropy_asymptotic_bounds.density_nonneg_equidistribution_zeta_properties_2 _) (.of_forall fun p => ?_)
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_contra agree
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_not] at agree
  exact hω (by rw [agree.1, agree.2, sub_self])

end entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
