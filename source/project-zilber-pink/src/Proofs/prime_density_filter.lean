module

public import Proofs.measure_divergence_invariance
import Proofs.ultrafilter_limit_selection
import Proofs.central_binom_prime_bounds
import Proofs.prime_log_partition_bounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions

namespace ultrafilter_growth_data
variable (R : ultrafilter_growth_data)

theorem j_i_ninth_power_card_bound : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.holds_for_small_eta i).card := by
  filter_upwards [R.left_kernel_of_one_minus_eps.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ1 : (1 : ℝ) ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  set n := ⌊R.J i ^ 10⌋₊
  have hn1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.2 hJ1
  have hlt : R.J i ^ 10 < n + 1 := Nat.lt_floor_add_one _
  have hle : (n : ℝ) ≤ R.J i ^ 10 := Nat.floor_le (by linarith)
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hsub : probabilistic_independence_bounds.sieve_parameter_context.primes_in_interval_prime_counting_binomial_bounds n ⊆ R.holds_for_small_eta i := by
    intro P hP
    simp only [probabilistic_independence_bounds.sieve_parameter_context.primes_in_interval_prime_counting_binomial_bounds, Finset.mem_filter, Finset.mem_Ioc] at hP
    have h1 : (n : ℝ) + 1 ≤ P := by exact_mod_cast hP.1.1
    have h2 : (P : ℝ) ≤ 2 * n := by exact_mod_cast hP.1.2
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩, hP.2⟩
    exact Nat.le_floor (by linarith)
  have h_sub_ne_zero := probabilistic_independence_bounds.sieve_parameter_context.card_lower_bound_from_power (n := n) hi (by linarith)
  have hc : ((probabilistic_independence_bounds.sieve_parameter_context.primes_in_interval_prime_counting_binomial_bounds n).card : ℝ) ≤ (R.holds_for_small_eta i).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h0 : 0 ≤ R.J i ^ 9 := pow_nonneg (by linarith) _
  linarith

private theorem j_i_positive_and_card_bound :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.holds_for_small_eta i).card :=
  Filter.Eventually.and (R.hU (R.left_kernel_of_one_minus_eps.eventually_ge_atTop 1)) (R.hU R.j_i_ninth_power_card_bound)

private theorem nonempty_ultrafilter_limit_independence : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.holds_for_small_eta i).card :=
  R.j_i_positive_and_card_bound.mono fun i hi => lt_of_lt_of_le (by have := hi.1; positivity) hi.2

private theorem elements_prime {i P : ℕ} (h : P ∈ R.holds_for_small_eta i) : P.Prime :=
  (Finset.mem_filter.1 h).2

private theorem iff_density_zero {A : Set (ℕ × ℕ)} :
    A ∈ R.density_zero_filter ↔ Tendsto (R.weight_nnratio A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def complement_primes_in (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ :=
  (R.holds_for_small_eta i).filter fun P => (i, P) ∉ A

private theorem mem_complement_primes_iff {A : Set (ℕ × ℕ)} {i P : ℕ} :
    P ∈ R.complement_primes_in A i ↔ P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A := by
  classical
  simp [complement_primes_in]

private theorem density_formula (A : Set (ℕ × ℕ)) (i : ℕ) :
    R.weight_nnratio A i = ((R.complement_primes_in A i).card : ℝ) / (R.holds_for_small_eta i).card := by
  have e : ({P | P ∈ R.holds_for_small_eta i ∧ (i, P) ∉ A} : Set ℕ) = ↑(R.complement_primes_in A i) := by
    ext P
    simp [mem_complement_primes_iff]
  rw [weight_nnratio, e, Set.ncard_coe_finset]

private theorem inverse_j_fifth_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.weight_nnratio A i := by
  unfold weight_nnratio
  positivity

private theorem full_measure_set_in_filter {A : Set (ℕ × ℕ)}
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.holds_for_small_eta i, (i, P) ∈ A) : A ∈ R.density_zero_filter := by
  refine R.iff_density_zero.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  rw [density_formula, Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun P hP =>
    (R.mem_complement_primes_iff.1 hP).2 (hi P (R.mem_complement_primes_iff.1 hP).1))]
  simp

instance : R.density_zero_filter.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.weight_nnratio ∅) (R.U : Filter ℕ) (𝓝 0) := R.iff_density_zero.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.weight_nnratio ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.nonempty_ultrafilter_limit_independence.mono fun i hi => ?_)
    have h_ultrafilter_empty : R.complement_primes_in ∅ i = R.holds_for_small_eta i := Finset.ext fun P => by simp [mem_complement_primes_iff]
    rw [density_formula, h_ultrafilter_empty, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.density_zero_filter_primes.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.density_zero_filter :=
    R.full_measure_set_in_filter (Eventually.of_forall fun _ _ hP => R.elements_prime hP)
  obtain ⟨p, h_37, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), h_37⟩

theorem fst_tendsto_ultrafilter_limit_independence_2 : Tendsto Prod.fst R.density_zero_filter (R.U : Filter ℕ) :=
  fun _ hS => R.full_measure_set_in_filter (Eventually.mono hS fun _ hi _ _ => hi)

theorem fst_tendsto_ultrafilter_limit_independence_3 : Tendsto Prod.fst R.density_zero_filter_primes (R.U : Filter ℕ) :=
  R.fst_tendsto_ultrafilter_limit_independence_2.comp tendsto_comap

theorem second_component_in_ultrafilter_limit_independence : ∀ᶠ p in R.density_zero_filter, p.2 ∈ R.holds_for_small_eta p.1 :=
  R.full_measure_set_in_filter (Eventually.of_forall fun _ _ hP => hP)

theorem shifted_submodule_membership {i P : ℕ} (h : P ∈ R.holds_for_small_eta i) (left_kernel_of_one_minus_eps : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨hI, hP⟩ := Finset.mem_filter.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hI
  have hhi : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨hP, Nat.ceil_le.1 h1, hhi, ?_⟩
  have := Nat.le_ceil (R.J i ^ 10)
  exact_mod_cast (hhi.trans (by simp [P₀]; linarith) : (P : ℝ) ≤ 2 * (R.P₀ i : ℝ))

theorem filter_prod_equiv {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.density_zero_filter_primes, q p) ↔ ∀ᶠ p in R.density_zero_filter, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  refine eventually_comap.trans (eventually_congr (Eventually.of_forall fun b => ?_))
  refine ⟨fun H h => H _ rfl, ?_⟩
  rintro H ⟨i, P, hP⟩ rfl
  exact H hP

theorem small_set_avoidance_ultrafilter_limit_independence_3 (option_condition : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((option_condition i).card : ℝ) ≤ δ i * (R.holds_for_small_eta i).card) :
    ∀ᶠ p in R.density_zero_filter, p.2 ∉ option_condition p.1 := by
  refine squeeze_zero' (Eventually.of_forall (R.inverse_j_fifth_nonneg _)) ?_ hδ
  filter_upwards [h, R.nonempty_ultrafilter_limit_independence] with i hi hpos
  rw [density_formula, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_complement_primes_iff.1 hP).2

private theorem bounded_set_avoidance (option_condition : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((option_condition i).card : ℝ) ≤ C * R.J i ^ 8) :
    ∀ᶠ p in R.density_zero_filter, p.2 ∉ option_condition p.1 := by
  refine R.small_set_avoidance_ultrafilter_limit_independence_3 option_condition (fun i => 100 * C / R.J i)
    (tendsto_const_nhds.div_atTop (R.left_kernel_of_one_minus_eps.mono_left R.hU)) ?_
  filter_upwards [h, R.j_i_positive_and_card_bound] with i hi ⟨left_kernel_of_one_minus_eps, hc⟩
  have j_squared_eq_neg_one : 0 < R.J i := by linarith
  calc ((option_condition i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

theorem diagonal_family_construction (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.density_zero_filter) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.holds_for_small_eta i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => {p | ∀ k ≤ n, p ∈ A k}
  have hB : ∀ n, B n ∈ R.density_zero_filter := fun n =>
    (eventually_all_finite (Set.finite_le_nat n)).2 fun k _ => hA k
  obtain ⟨m, hm, hdiag⟩ := decomposition_below_low R.U R.hU (fun n i => R.weight_nnratio (B n) i ≤ 1 / (n + 1))
    fun n => (R.iff_density_zero.1 (hB n)).eventually (ge_mem_nhds (by positivity))
  refine ⟨fun i => (R.holds_for_small_eta i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _,
    R.iff_density_zero.2 ?_, fun k => ?_⟩
  · refine squeeze_zero' (Eventually.of_forall (R.inverse_j_fifth_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
    refine hdiag.mono fun i hi => le_of_eq_of_le ?_ (hi (m i) le_rfl)
    unfold weight_nnratio
    congr 3
    ext P
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, not_and]
    tauto
  · filter_upwards [hm.eventually_ge_atTop k] with i hi P hP
    exact (Finset.mem_filter.1 hP).2 k hi

theorem weighted_log_sum_bound_ultrafilter_limit_independence (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.holds_for_small_eta i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.density_zero_filter, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let option_condition : ℕ → Finset ℕ := fun i => (R.holds_for_small_eta i).filter fun P => 1 / R.J i ^ 2 < f i P
  have h_card_avoidance := R.bounded_set_avoidance option_condition (C := 2) (by norm_num) ?_
  · filter_upwards [h_card_avoidance, R.second_component_in_ultrafilter_limit_independence] with p h1 h2
    exact not_lt.1 fun hlt => h1 (Finset.mem_filter.2 ⟨h2, hlt⟩)
  filter_upwards [h, R.j_i_positive_and_card_bound] with i hi ⟨left_kernel_of_one_minus_eps, _⟩
  have j_squared_eq_neg_one : 0 < R.J i := by linarith
  have hc := small_primes_log_sum_bound.weighted_log_sum_cardinality_bound (R.holds_for_small_eta i) (fun P hP => R.elements_prime hP) (f i)
    (fun P _ => h0 i P) (by positivity : (0 : ℝ) < 1 / R.J i ^ 2) hi
  have e : 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
  rw [e] at hc
  nlinarith [pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num : 6 ≤ 8)]

theorem coprimality_eventually_sieve_approximation_bounds_2_3 (u : integer_sequences) (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have h_card_avoidance := R.bounded_set_avoidance (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|)
    (by positivity) ?_
  · filter_upwards [h_card_avoidance, R.second_component_in_ultrafilter_limit_independence, R.fst_tendsto_ultrafilter_limit_independence_2.eventually h0] with p h1 h2 h3 hd
    exact h1 (Nat.mem_primeFactors.2 ⟨R.elements_prime h2, Int.natCast_dvd.1 hd,
      Int.natAbs_ne_zero.2 h3⟩)
  filter_upwards [hC, h0, R.j_i_positive_and_card_bound] with i hi hu0 ⟨left_kernel_of_one_minus_eps, _⟩
  have hc := small_primes_log_sum_bound.prime_factors_card_bound_prime_log_partition_bounds hu0 hi
  have z_sub_x_ne_zero : R.J i ≤ R.J i ^ 8 := le_self_pow₀ left_kernel_of_one_minus_eps (by norm_num)
  nlinarith [le_abs_self C, abs_nonneg C]

theorem prime_weighted_sum_bound_ultrafilter_limit_independence (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes,
      ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.density_zero_filter_primes, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  classical
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg := R.weighted_log_sum_bound_ultrafilter_limit_independence g (fun i P => by unfold g; split_ifs <;> simp) ?_
  · refine R.filter_prod_equiv.2 (hg.mono fun p hp hP => ?_)
    rw [show g p.1 p.2 = max (f p.1 ⟨p.2, hP⟩) 0 by simp [g, hP]] at hp
    exact (le_max_left _ _).trans hp
  filter_upwards [h0, h] with i kernel_preservation_bounded_height_polynomials_and_eigenform_existence hi
  refine le_of_eq_of_le ?_ (hi ((R.holds_for_small_eta i).subtype Nat.Prime))
  rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) (p := Nat.Prime)
    fun P hP => R.elements_prime hP]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp only [g, P.2, ↓reduceDIte]
  congr 1
  exact max_eq_left (kernel_preservation_bounded_height_polynomials_and_eigenform_existence _)

theorem nondivisibility_prime_subtype (u : integer_sequences) (hu : R.subexponential_growth_ultrafilter_limit_independence u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.density_zero_filter_primes, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.filter_prod_equiv.2 ((R.coprimality_eventually_sieve_approximation_bounds_2_3 u hu h0).mono fun _ hp _ => hp)

private theorem density_set_lower_bound (S : ℕ → Finset ℕ) (hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.density_zero_filter) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i ^ 9 / 200 ≤ (S i).card := by
  filter_upwards [R.iff_density_zero.1 hS |>.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    R.j_i_positive_and_card_bound, R.nonempty_ultrafilter_limit_independence] with i hi ⟨_, hc⟩ hpos
  rw [density_formula, div_le_iff₀ hpos] at hi
  have hsub : R.holds_for_small_eta i ⊆ S i ∪ R.complement_primes_in {p | p.2 ∈ S p.1} i := fun P hP => by
    by_cases hS : P ∈ S i
    · exact Finset.mem_union_left _ hS
    · exact Finset.mem_union_right _ (R.mem_complement_primes_iff.2 ⟨hP, hS⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h' : ((R.holds_for_small_eta i).card : ℝ) ≤ (S i).card + (R.complement_primes_in {p | p.2 ∈ S p.1} i).card := by
    exact_mod_cast this
  linarith

private theorem log_over_J_tends_zero :
    Tendsto (fun i => Real.log (2 * R.J i ^ 10) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have left_kernel_of_one_minus_eps := R.left_kernel_of_one_minus_eps.mono_left R.hU
  have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp left_kernel_of_one_minus_eps
  have h2 := (tendsto_const_nhds (x := Real.log 2)).div_atTop left_kernel_of_one_minus_eps
  have := h2.add (h1.const_mul 10)
  rw [mul_zero, add_zero] at this
  refine this.congr' ((left_kernel_of_one_minus_eps.eventually_gt_atTop 0).mono fun i hi => ?_)
  simp only [Function.comp, id]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp
  push_cast
  ring

private theorem linear_bound_by_J9 (m : ℕ) (w : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), m * (2 * (w * R.J i) + 1) ≤ R.J i ^ 9 / 200 := by
  filter_upwards [(R.left_kernel_of_one_minus_eps.mono_left R.hU).eventually_ge_atTop (max 1 (200 * m * (2 * |w| + 1)))]
    with i hi
  have hJ1 : 1 ≤ R.J i := (le_max_left _ _).trans hi
  have e2 : 200 * (m * (2 * |w| + 1)) ≤ R.J i ^ 8 := by
    linarith [le_max_right 1 (200 * m * (2 * |w| + 1)), le_self_pow₀ hJ1 (by norm_num : 8 ≠ 0)]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have j_squared_eq_neg_one : 0 ≤ R.J i := by linarith
  linarith [mul_le_mul_of_nonneg_left e2 j_squared_eq_neg_one, mul_le_mul_of_nonneg_left hJ1 hm,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self w) j_squared_eq_neg_one) hm]

theorem monotone_partition_existence (𝒢 : ℕ → Finset ℕ) (h𝒢 : ∀ i, 𝒢 i ⊆ R.holds_for_small_eta i)
    (hm : {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.density_zero_filter) (N : ℕ → ℕ) (hN : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements N))
    (h0 : ∀ i, 0 < N i) (m : ℕ) {w : ℝ} (hw : 0 < w) :
    ∃ Ps : Fin m → ℕ → Finset ℕ, (∀ b i, Ps b i ⊆ 𝒢 i) ∧
      (∀ i, Pairwise fun b b' => Disjoint (Ps b i) (Ps b' i)) ∧
      (∀ b i, ∀ P ∈ Ps b i, ¬ P ∣ N i) ∧
      ∀ b, Tendsto (fun i => Real.log (∏ P ∈ Ps b i, P : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
  classical
  let S : ℕ → Finset ℕ := fun i => (𝒢 i).filter fun P => ¬ P ∣ N i
  let L : ℕ → ℝ := fun i => Real.log (2 * R.J i ^ 10)
  have hS : {p : ℕ × ℕ | p.2 ∈ S p.1} ∈ R.density_zero_filter := by
    have valuation_bound_submodule_2 : ∀ᶠ i in (R.U : Filter ℕ), ring_hom_agreement_on_vanishing_elements N i ≠ 0 :=
      Eventually.of_forall fun i => Int.natCast_ne_zero.2 (h0 i).ne'
    filter_upwards [hm, R.coprimality_eventually_sieve_approximation_bounds_2_3 (ring_hom_agreement_on_vanishing_elements N) hN valuation_bound_submodule_2] with p h1 h2
    exact Finset.mem_filter.2 ⟨h1, fun hd => h2 (Int.natCast_dvd_natCast.2 hd)⟩
  have key : ∀ i, ∃ B : Fin m → Finset ℕ, (∀ b, B b ⊆ S i) ∧
      (Pairwise fun b b' => Disjoint (B b) (B b')) ∧
      (1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card →
        ∀ b, w * R.J i - L i ≤ Real.log (∏ P ∈ B b, P : ℕ)
          ∧ Real.log (∏ P ∈ B b, P : ℕ) ≤ w * R.J i) := by
    intro i
    by_cases hc : 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card
    · have h_ball_bound_2 : ∀ P ∈ S i, P ∈ R.holds_for_small_eta i := fun P hP => h𝒢 i (Finset.mem_filter.1 hP).1
      have hL : 0 ≤ L i := Real.log_nonneg (by nlinarith [one_le_pow₀ (n := 10) hc.1])
      obtain ⟨B, hB1, etale_lifting_3, p_adic_instances⟩ := small_primes_log_sum_bound.prime_subset_log_product_bound (S i)
        (fun P hP => R.elements_prime (h_ball_bound_2 P hP)) (by nlinarith [hc.1]) hL
        (fun P hP => Real.log_le_log (by exact_mod_cast (R.elements_prime (h_ball_bound_2 P hP)).pos)
          (R.shifted_submodule_membership (h_ball_bound_2 P hP) hc.1).2.2.1) m hc.2
      exact ⟨B, hB1, etale_lifting_3, fun _ => p_adic_instances⟩
    · exact ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _,
        fun h => (hc h).elim⟩
  choose B hB1 etale_lifting_3 p_adic_instances using key
  refine ⟨fun b i => B i b, fun b i => (hB1 i b).trans (Finset.filter_subset _ _), etale_lifting_3,
    fun b i P hP => (Finset.mem_filter.1 (hB1 i b hP)).2, fun b => ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ m * (2 * (w * R.J i) + 1) ≤ (S i).card := by
    filter_upwards [R.j_i_positive_and_card_bound, R.density_set_lower_bound S hS, R.linear_bound_by_J9 m w] with i h1 h2 h3
    exact ⟨h1.1, h3.trans h2⟩
  have hlo : Tendsto (fun i => w - L i / R.J i) (R.U : Filter ℕ) (𝓝 w) := by
    simpa using (tendsto_const_nhds (x := w)).sub R.log_over_J_tends_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with i hi
    have j_squared_eq_neg_one : 0 < R.J i := by linarith [hi.1]
    rw [le_div_iff₀ j_squared_eq_neg_one, sub_mul, div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
    linarith [(p_adic_instances i hi b).1]
  · filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with i hi
    exact (div_le_iff₀ (by linarith [hi.1])).2 (p_adic_instances i hi b).2

end ultrafilter_growth_data

end entropy_decomposition_determinant.measure_minkowski_constructions
