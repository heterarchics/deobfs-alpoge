module

public import Proofs.measure_total_variation
import Proofs.ultrafilter_limit_diagonalization
import Proofs.central_binom_prime_bounds
import Proofs.prime_log_partition_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)

theorem j_i_pow_nine_over_hundred_le_card : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.shift_join i).card := by
  filter_upwards [R.left_kernel_of_one_minus_eps.eventually_ge_atTop (361 ^ 2)] with i hi
  have left_kernel_of_one_minus_eps : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ left_kernel_of_one_minus_eps
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : probabilistic_independence_bounds.ultrafilter_limit_structure_reduction_valuation_roth.primes_in_interval_prime_counting_binomial_bounds ⌊R.J i ^ 10⌋₊ ⊆ R.shift_join i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.shift_join i).card :=
    (probabilistic_independence_bounds.ultrafilter_limit_structure_reduction_valuation_roth.prime_count_lower_bound_prime_counting_binomial_bounds hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) left_kernel_of_one_minus_eps]

private theorem j_i_pos_and_card_bound : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.shift_join i).card :=
  (ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1).and (R.j_i_pow_nine_over_hundred_le_card.filter_mono R.hU)

private theorem card_pos_ultrafilter_limit_independence : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.shift_join i).card := by
  filter_upwards [R.j_i_pos_and_card_bound] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem mem_implies_prime {i P : ℕ} (h : P ∈ R.shift_join i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem mem_iff_tendsto {A : Set (ℕ × ℕ)} : A ∈ R.density_zero_filter ↔ Tendsto (R.weight_nnratio A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def def_ultrafilter_limit_independence (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.shift_join i).filter fun P => (i, P) ∉ A

private theorem mem_iff_ultrafilter_limit_independence {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.def_ultrafilter_limit_independence A i ↔ P ∈ R.shift_join i ∧ (i, P) ∉ A := by
  simp [def_ultrafilter_limit_independence]

private theorem eq_ratio (A : Set (ℕ × ℕ)) (i : ℕ) : R.weight_nnratio A i = ((R.def_ultrafilter_limit_independence A i).card : ℝ) / (R.shift_join i).card := by
  rw [weight_nnratio, ← Set.ncard_coe_finset (R.def_ultrafilter_limit_independence A i)]
  simp only [← R.mem_iff_ultrafilter_limit_independence, Finset.setOfPred_mem]

private theorem inverse_power_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.weight_nnratio A i := by
  unfold weight_nnratio
  positivity

private theorem eventually_in_A_implies_mem {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.shift_join i, (i, P) ∈ A) :
    A ∈ R.density_zero_filter := by
  refine R.mem_iff_tendsto.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have h_ultrafilter_empty : R.def_ultrafilter_limit_independence A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.mem_iff_ultrafilter_limit_independence.1 hP).2 (hi P (R.mem_iff_ultrafilter_limit_independence.1 hP).1)
  simp [eq_ratio, h_ultrafilter_empty]

instance : R.density_zero_filter.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.weight_nnratio ∅) (R.U : Filter ℕ) (𝓝 0) := R.mem_iff_tendsto.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.weight_nnratio ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.card_pos_ultrafilter_limit_independence.mono fun i hi => ?_)
    have h_ultrafilter_empty : R.def_ultrafilter_limit_independence ∅ i = R.shift_join i := Finset.ext fun P => by simp [mem_iff_ultrafilter_limit_independence]
    rw [eq_ratio, h_ultrafilter_empty, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.density_zero_filter_primes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.density_zero_filter :=
    R.eventually_in_A_implies_mem (Eventually.of_forall fun _ _ hP => R.mem_implies_prime hP)
  obtain ⟨p, h_34, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), h_34⟩

theorem fst_tendsto_U : Tendsto Prod.fst R.density_zero_filter (R.U : Filter ℕ) := fun _ hS =>
  R.eventually_in_A_implies_mem (mem_of_superset hS fun _ hi _ _ => hi)

theorem fst_tendsto_ultrafilter_nat : Tendsto Prod.fst R.density_zero_filter_primes (R.U : Filter ℕ) := R.fst_tendsto_U.comp tendsto_comap

theorem eventually_snd_in_set : ∀ᶠ p in R.density_zero_filter, p.2 ∈ R.shift_join p.1 := R.eventually_in_A_implies_mem (Eventually.of_forall fun _ _ hP => hP)

theorem shifted_submodule_membership {i P : ℕ} (h : P ∈ R.shift_join i) (left_kernel_of_one_minus_eps : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have homogeneous_poly_norm_bound_variety_ideal_tools : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.mem_implies_prime h, Nat.ceil_le.1 h1, homogeneous_poly_norm_bound_variety_ideal_tools, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := homogeneous_poly_norm_bound_variety_ideal_tools.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem filter_equiv_sigma_reindex {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.density_zero_filter_primes, q p) ↔ ∀ᶠ p in R.density_zero_filter, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [density_zero_filter_primes, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem small_set_avoidance_ultrafilter_limit_independence_2 (option_condition : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((option_condition i).card : ℝ) ≤ δ i * (R.shift_join i).card) :
    ∀ᶠ p in R.density_zero_filter, p.2 ∉ option_condition p.1 := by
  refine R.mem_iff_tendsto.2 (squeeze_zero' (Eventually.of_forall (R.inverse_power_nonneg _)) ?_ hδ)
  filter_upwards [h, R.card_pos_ultrafilter_limit_independence] with i hi hpos
  rw [eq_ratio, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_iff_ultrafilter_limit_independence.1 hP).2

private theorem bounded_card_avoidance (option_condition : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((option_condition i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.density_zero_filter, p.2 ∉ option_condition p.1 := by
  refine R.small_set_avoidance_ultrafilter_limit_independence_2 option_condition (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop ultrafilter_J_tendsto_atTop) ?_
  filter_upwards [h, R.j_i_pos_and_card_bound] with i hi h_ball_bound
  have left_kernel_of_one_minus_eps : 0 < R.J i := zero_lt_one.trans_le h_ball_bound.1
  calc ((option_condition i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.shift_join i).card := mul_le_mul_of_nonneg_left h_ball_bound.2 (by positivity)

theorem measurable_selection_2 (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.density_zero_filter) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.shift_join i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.density_zero_filter := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, h_log_cubed_eq_3⟩ := height_equality_existence R.U R.hU (fun n i => R.weight_nnratio (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.mem_iff_tendsto.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.shift_join i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.mem_iff_tendsto.2 (squeeze_zero' (Eventually.of_forall (R.inverse_power_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [h_log_cubed_eq_3] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [eq_ratio, eq_ratio]
    congr 3
    ext P
    simp +contextual [mem_iff_ultrafilter_limit_independence]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem log_sum_bound_pointwise (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.shift_join i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.density_zero_filter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have h_card_avoidance := R.bounded_card_avoidance (fun i => (R.shift_join i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.j_i_pos_and_card_bound] with i hi h_ball_bound
    have left_kernel_of_one_minus_eps : 0 < R.J i := zero_lt_one.trans_le h_ball_bound.1
    refine (prime_log_partition_bounds.prime_log_weighted_large_value_bound _ (fun _ => R.mem_implies_prime) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [h_ball_bound.1, by norm_num])
  filter_upwards [h_card_avoidance, R.eventually_snd_in_set] with p hp h_ball_bound
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨h_ball_bound, hlt⟩)

theorem nondivisibility_pairs (u : integer_sequences) (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_card_avoidance := R.bounded_card_avoidance (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.j_i_pos_and_card_bound] with i hi kernel_nonzero h_ball_bound
    refine (prime_log_partition_bounds.prime_factors_card_le_log kernel_nonzero hi).trans ?_
    have left_kernel_of_one_minus_eps : R.J i ≤ R.J i ^ 8 := le_self_pow₀ h_ball_bound.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) left_kernel_of_one_minus_eps (zero_le_one.trans h_ball_bound.1) (abs_nonneg C)])
  filter_upwards [h_card_avoidance, R.eventually_snd_in_set, R.fst_tendsto_U.eventually h0] with p hp h_ball_bound kernel_nonzero hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.mem_implies_prime h_ball_bound, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 kernel_nonzero⟩)

theorem log_sum_bound_prime_subtype (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.density_zero_filter_primes, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.shift_join i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i kernel_preservation_bounded_height_polynomials_and_eigenform_exi hi
    refine le_trans (le_of_eq ?_) (hi ((R.shift_join i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.mem_implies_prime]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (kernel_preservation_bounded_height_polynomials_and_eigenform_exi P)]
  refine R.filter_equiv_sigma_reindex.2 ((R.log_sum_bound_pointwise g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem nondivisibility_prime_subtype (u : integer_sequences) (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter_primes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.filter_equiv_sigma_reindex.2 ((R.nondivisibility_pairs u hu h0).mono fun _ hp _ => hp)

private theorem measurable_set_card_lower_bound (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.density_zero_filter) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [(R.mem_iff_tendsto.1 hS).eventually_le_const one_half_pos, R.card_pos_ultrafilter_limit_independence, R.j_i_pos_and_card_bound]
    with i hi hpos h_ball_bound
  rw [eq_ratio, div_le_iff₀ hpos] at hi
  set T := R.def_ultrafilter_limit_independence {p : ℕ × ℕ | p.2 ∈ S p.1} i
  have hsub : R.shift_join i ⊆ S i ∪ T := fun P hP =>
    Finset.mem_union.2 ((em (P ∈ S i)).imp_right fun hn => R.mem_iff_ultrafilter_limit_independence.2 ⟨hP, hn⟩)
  have hcard : ((R.shift_join i).card : ℝ) ≤ (S i).card + T.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith [h_ball_bound.2]

private theorem log_over_J_tendsto_zero : Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have nonvanishing_log_representation : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ultrafilter_J_tendsto_atTop
  have hconst : Tendsto (fun i => Real.log 2 / R.J i) (R.U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop ultrafilter_J_tendsto_atTop
  refine Tendsto.congr' ?_ (by simpa using hconst.add (nonvanishing_log_representation.const_mul 10))
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_gt_atTop 0] with i hi
  rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
  push_cast
  ring

private theorem linear_bound_by_J_pow_nine (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1, ultrafilter_J_tendsto_atTop.eventually_ge_atTop (200 * (m * (2 * w + 1)))]
    with i h1 h2
  calc (m : ℝ) * (2 * (w * R.J i) + 1) ≤ m * (2 * (w * R.J i) + R.J i) := by gcongr
    _ = 200 * (m * (2 * w + 1)) * R.J i / 200 := by ring
    _ ≤ R.J i * R.J i / 200 := by gcongr
    _ = R.J i ^ 2 / 200 := by ring
    _ ≤ R.J i ^ 9 / 200 := by gcongr; norm_num

theorem disjoint_multiplicative_decomposition (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.shift_join i) (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter)
    (N : ℕ → ℕ) (hN : R.subexponential_growth_ultrafilter_limit_independence (const_nat_is_pred N)) (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧ (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧ ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i)
        (R.U : Filter ℕ) (𝓝 w) := by
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.density_zero_filter := by
    filter_upwards [hm, R.nondivisibility_pairs (const_nat_is_pred N) hN (Eventually.of_forall fun i => by exact_mod_cast (h0 i).ne')]
      with p hp hdvd
    exact Finset.mem_filter.2 ⟨hp, fun h => hdvd (Int.natCast_dvd_natCast.2 h)⟩
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧ (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i → m * (2 * (w * R.J i) + 1) ≤ (S i).card → ∀ b,
        w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ) ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hi : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_ball_bound : ∀ P ∈ S i, P ∈ R.shift_join i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by linarith [one_le_pow₀ (n := 10) hi.1])
      have nonvanishing_log_representation : ∀ P ∈ S i, Real.log P ≤ L i := fun P hP =>
        Real.log_le_log (by exact_mod_cast (R.mem_implies_prime (h_ball_bound P hP)).pos) (R.shifted_submodule_membership (h_ball_bound P hP) hi.1).2.2.1
      obtain ⟨B, hBS, hdisj, top_val_eq⟩ := prime_log_partition_bounds.prime_disjoint_product_log_bound (S i) (fun P hP => R.mem_implies_prime (h_ball_bound P hP))
        (mul_nonneg hw.le (zero_le_one.trans hi.1)) hL nonvanishing_log_representation m hi.2
      exact ⟨B, hBS, hdisj, fun _ _ => top_val_eq⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose B hBS hdisj top_val_eq using house_one_le_one_house_function_and_theta_polynomials
  refine ⟨fun b i => B i b, fun b i => (hBS i b).trans (Finset.filter_subset _ _), hdisj,
    fun b i P hP => (Finset.mem_filter.1 (hBS i b hP)).2, fun b => ?_⟩
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ i in (R.U : Filter ℕ), w - L i / R.J i ≤ Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ∧
      Real.log (∏ P ∈ B i b, P : ℕ) / R.J i ≤ w := by
    filter_upwards [R.j_i_pos_and_card_bound, R.linear_bound_by_J_pow_nine m w, R.measurable_set_card_lower_bound S hS] with i left_kernel_of_one_minus_eps sieve_card_bound hcard
    have hpos : 0 < R.J i := zero_lt_one.trans_le left_kernel_of_one_minus_eps.1
    obtain ⟨h1, h2⟩ := top_val_eq i left_kernel_of_one_minus_eps.1 (sieve_card_bound.trans hcard) b
    refine ⟨?_, (div_le_iff₀ hpos).2 h2⟩
    rwa [le_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using R.log_over_J_tendsto_zero.const_sub w)
    tendsto_const_nhds (aeval_homogeneous_scaling_independence_valuation.mono fun _ h => h.1) (aeval_homogeneous_scaling_independence_valuation.mono fun _ h => h.2)

end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
