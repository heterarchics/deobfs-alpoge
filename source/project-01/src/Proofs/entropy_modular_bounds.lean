module

public import Proofs.entropy_data_processing
public import Proofs.ultrafilter_prime_limit

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
open ultrafilter_growth_data

section Index
variable {σ : Type} [Fintype σ]

theorem prob_mono_modular_update_probability {A B : product_finite_type → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := measureReal_mono fun ω => h ω

theorem density_nonneg_equidistribution_zeta_properties_2 (A : product_finite_type → Prop) : 0 ≤ probability_x A := measureReal_nonneg

theorem entropy_modular_decomposition {Z : σ → product_finite_type → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω % Q α) (Measure.pi fun α => uniform_on_integer_interval (Q α)) ≤
      commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω) p + commute_with_ring_hom (p.map fun x α => x α % Q α) (Measure.pi fun α => uniform_on_integer_interval (Q α)) := by
  have := fun α => uniform_on_integer_interval_is_probability (hQ α)
  exact (total_variation_triangle _ _ _).trans (add_le_add (data_processing_inequality_discrete (probabilistic_independence_bounds.Loc.Sub_prod l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem zmod_val_measure_pi {E : product_finite_type → σ → ZMod q} (h : proper_analytic_action_data E) :
    homogeneous_prime_annihilator.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => uniform_on_integer_interval q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := uniform_on_integer_interval_is_probability (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniform_on_singleton_measure_measure_minkowski_constructions_2 (Set.finite_Ico _ _), hc]
  by_cases opaque_X_property_from_group_data : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (opaque_X_property_from_group_data α).1 (opaque_X_property_from_group_data α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [opaque_X_property_from_group_data]
  · obtain ⟨α, hα⟩ := not_forall.1 opaque_X_property_from_group_data
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem prob_mod_mismatch_upper_bound {Z : σ → product_finite_type → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → product_finite_type → ZMod q} (h : proper_analytic_action_data fun ω α => E α ω) :
    commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q) ≤
      probability_x fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← zmod_val_measure_pi h]
  refine (map_dist_le_real_disagreement_set ((probabilistic_independence_bounds.Loc.Sub_prod l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun kernel_nonzero => hcon ⟨α, kernel_nonzero⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem exists_mod_mismatch_lower_bound {Z : σ → product_finite_type → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → product_finite_type → ZMod q,
    (proper_analytic_action_data fun ω α => E α ω) ∧ (probability_x fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q) := by
  obtain ⟨E₀, -, -, h_disjoint_surj_2, -⟩ := probabilistic_independence_bounds.exists_disjoint_surjective_is (σ → ZMod q) ∅
  have zmod_q_independence : Loc fun ω α => (Z α ω : ZMod q) := (probabilistic_independence_bounds.Loc.Sub_prod l).comp fun x α => (x α : ZMod q)
  have left_right_mul : Loc fun ω α => Z α ω % (q : ℤ) := (probabilistic_independence_bounds.Loc.Sub_prod l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_disjoint_surj_2.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := h_disjoint_surj_2.1
  obtain ⟨I', hI'⟩ := zmod_q_independence
  obtain ⟨g, -, hg⟩ := probabilistic_independence_bounds.approximate_renaming (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => uniform_on_integer_interval q)) fun A => by
      rw [← zmod_val_measure_pi h_disjoint_surj_2, total_variation_symm]
      have h := (abs_sub_le_iff.1 (total_variation_bounds_set_diff (homogeneous_prime_annihilator.map fun ω α => ((E₀ ω α).val : ℤ))
        (homogeneous_prime_annihilator.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (loc_implies_measurable_measure_minkowski_constructions_2 left_right_mul) MeasurableSet.of_discrete] at h
      simpa [probability_x] using h
  exact ⟨fun α ω => loc_rename g E₀ ω α, h_disjoint_surj_2.loc_rename g, (prob_mono_modular_update_probability fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def eval_succ_ring_hom [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem update_hom_surjective [DecidableEq σ] {α γ : σ} (kernel_nonzero : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (eval_succ_ring_hom α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [eval_succ_ring_hom, hδ, kernel_nonzero.symm, ← mul_assoc, hb']
  · simp [eval_succ_ring_hom, hδ]

end Hom

variable {R : ultrafilter_growth_data} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem eventually_prime_second_component : ∀ᶠ p in R.density_zero_filter, p.2.Prime := by
  filter_upwards [R.eventually_snd_in_set, R.fst_tendsto_U.eventually (ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1)] with p h left_kernel_of_one_minus_eps
  exact (R.shifted_submodule_membership h left_kernel_of_one_minus_eps).1

theorem big_o_filter_restriction {f g : ℕ × ℕ → ℝ} :
    f =O[R.density_zero_filter] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.density_zero_filter_primes] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.filter_equiv_sigma_reindex]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, eventually_prime_second_component] with p hp hP using hp hP

theorem condition_big_o_characterization {Z : σ → indexed_integer_family_abbrev} : R.modular_asymptotic_boundedness Z ↔
    (fun p : ℕ × Nat.Primes => commute_with_ring_hom (homogeneous_prime_annihilator.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => uniform_on_integer_interval (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.density_zero_filter_primes] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact big_o_filter_restriction

theorem eventually_J_times_prime_power_le_exp : ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.log_J_squared p.1) := by
  rw [R.filter_equiv_sigma_reindex]
  have nonvanishing_log_representation := (Real.tendsto_log_atTop.comp (ultrafilter_J_tendsto_atTop (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.eventually_snd_in_set, R.fst_tendsto_U.eventually (ultrafilter_J_tendsto_atTop.eventually_ge_atTop 2), R.fst_tendsto_U.eventually nonvanishing_log_representation]
    with p h left_kernel_of_one_minus_eps hl _
  have hP := (R.shifted_submodule_membership h (by linarith)).2.2.1
  have j_squared_eq_neg_one : 0 < R.J p.1 := by linarith
  have hd_one_one : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have h_last_bound_2 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log j_squared_eq_neg_one]
        ring
    _ ≤ Real.exp (R.log_J_squared p.1) := by
        rw [log_J_squared, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl h_last_bound_2)

theorem J_times_Q_le_exp_eventually {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.subexponential_growth_ultrafilter_limit_independence (const_nat_is_pred Q))
    (h : R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (Q i)) < R.weight_function_sieve_bilinear_intersection_axioms z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have nonvanishing_log_representation : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ultrafilter_J_tendsto_atTop
  have h₁ := nonvanishing_log_representation.add hQ.tendsto_log_approximation.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.density_is_limit h, J_eventually_positive] with i hi left_kernel_of_one_minus_eps
  have h_log_height_nonneg_2 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right left_kernel_of_one_minus_eps, ← Real.log_mul left_kernel_of_one_minus_eps.ne' h_log_height_nonneg_2.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos left_kernel_of_one_minus_eps h_log_height_nonneg_2)).1 hi).le

theorem unit_mod_prime_power_eventually {u : integer_sequences} (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter_primes, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.nondivisibility_prime_subtype u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem transfer_relation_via_surjective_hom [DecidableEq σ] [DecidableEq τ] {Z : σ → indexed_integer_family_abbrev} {E} (h : R.zmod_equidistribution_main Z E) {Z' : τ → indexed_integer_family_abbrev}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.density_zero_filter_primes, Function.Surjective (Φ p))
    (morphism_evaluation_at_points : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.zmod_equidistribution_main Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, bigO_transitivity_via_nonneg h.2 (fun _ => density_nonneg_equidistribution_zeta_properties_2 _) (Eventually.of_forall fun p => prob_mono_modular_update_probability fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (probabilistic_independence_bounds.surj_hom_preserves_independence _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun kernel_nonzero => hcon ⟨α, kernel_nonzero⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (morphism_evaluation_at_points p ω)) β)

end entropy_decomposition_determinant.measure_minkowski_constructions.entropy_asymptotic_bounds
