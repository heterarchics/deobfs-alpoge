module

public import Proofs.log_power_growth_bounds
public import Proofs.separation_quotient_norm
public import Proofs.quadratic_form_correction

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open ultrafilter_growth_data

variable {A : adelic_structure} {d : entropy_structure A} {R : ultrafilter_growth_data} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) R.n} {κ : ℝ}

theorem edge_point {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) := ultrafilter_J_tendsto_atTop.eventually h

theorem J_power_sandwich :
    ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  rw [R.filter_equiv_sigma_reindex]
  filter_upwards [R.eventually_snd_in_set, R.fst_tendsto_U.eventually (edge_point (eventually_ge_atTop 1))] with p h left_kernel_of_one_minus_eps _
  exact ⟨(R.shifted_submodule_membership h left_kernel_of_one_minus_eps).2.1, (R.shifted_submodule_membership h left_kernel_of_one_minus_eps).2.2.1⟩

theorem J_lower_bound_eventually : ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [J_power_sandwich, R.fst_tendsto_ultrafilter_nat.eventually (edge_point (eventually_ge_atTop 1))] with p h left_kernel_of_one_minus_eps
  exact (le_self_pow₀ left_kernel_of_one_minus_eps (by norm_num)).trans h.1

theorem eventually_holds_growth_sequence_moments (hT : ∀ᶠ J in atTop, good_set_existence d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.density_zero_filter_primes,
    minkowski_functional_axioms (ζ (R.J p.1) p.2) (sum_lo_sq_times (R.J p.1) (Λ (R.J p.1))) (sum_lo_times (R.J p.1) (Λ (R.J p.1))) (nat_ceil_pow b (R.J p.1)) := by
  filter_upwards [J_power_sandwich, R.fst_tendsto_ultrafilter_nat.eventually (edge_point hT)] with p shift_join h
  obtain ⟨𝒥, hζ, -⟩ := h.construct_jacket_instance
  have := quadratic_form_bound_measure_minkowski_constructions (𝒥 p.2 shift_join.1 shift_join.2) (nat_ceil_pow b (R.J p.1)) (inv_sq_bounds h.cubic_growth_dominance)
    fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans le_nat_ceil_pow⟩
  rwa [← (hζ p.2 shift_join.1 shift_join.2).2] at this

theorem eventually_epsilon_bound (hT : ∀ᶠ J in atTop, good_set_existence d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => sum_lo_sq_times J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → inv_sq J * (R.n * sum_lo_sq_times J (Λ J)) + c * ((Λ J).card + 1) ^ 2 * (nat_ceil_pow b J : ℝ) ^ 2 / P ≤
      ε * (nat_ceil_pow b J : ℝ) ^ 2 := by
  have small := (valuation_ring_derivation_tendsto_zero.mul (hκ.const_mul (R.n : ℝ))).add ((log_pow_div_id_tendsto_zero_growth_sequence_moments_2 6).const_mul |c|)
  rw [zero_mul, mul_zero, add_zero] at small
  filter_upwards [hT, small.eventually_le_const hε, eventually_gt_atTop 0] with J h le left_kernel_of_one_minus_eps P hP
  have lam := log_pow_ceil_ge_one (b := b) h.cubic_growth_dominance
  have ht := h.cubic_growth_dominance
  have card : ((Λ J).card + 1 : ℝ) ≤ Real.log J ^ 3 := by nlinarith [h.card]
  have second : c * ((Λ J).card + 1) ^ 2 / P ≤ |c| * (Real.log J ^ 6 / J) := by
    rw [mul_div_assoc, show 6 = 3 * 2 from rfl, pow_mul]
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (div_nonneg (sq_nonneg _) (left_kernel_of_one_minus_eps.le.trans hP))).trans ?_
    gcongr
  rw [← div_le_iff₀ (by positivity), add_div, mul_div_assoc, mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ (by positivity)]
  linarith

theorem eventually_bounded_coefficient (hT : ∀ᶠ J in atTop, good_set_existence d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => sum_lo_sq_times J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ} (kernel_nonzero : α ≠ γ)
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.density_zero_filter_primes,
      explicit_root_height_bound (ζ (R.J p.1) p.2) (sum_lo_sq_times (R.J p.1) (Λ (R.J p.1))) α γ a k (ε * (nat_ceil_pow b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := existence_of_correction_constant kernel_nonzero a ha k
  filter_upwards [J_power_sandwich, J_lower_bound_eventually, R.fst_tendsto_ultrafilter_nat.eventually (edge_point (hT.and ((eventually_epsilon_bound hT hκ c hε).and
    (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ)))))] with p shift_join hP ⟨h, err, hk⟩
  obtain ⟨𝒥, hζ, -⟩ := h.construct_jacket_instance
  have main := hc p.2 _ _ _ (𝒥 p.2 shift_join.1 shift_join.2) (nat_ceil_pow b (R.J p.1)) (hζ _ _ _).1 (inv_sq_bounds h.cubic_growth_dominance).1
    (inv_sq_bounds h.cubic_growth_dominance).2 (fun x hx => ⟨(h.mem x hx).1, (h.mem x hx).2.trans le_nat_ceil_pow⟩) (Nat.cast_le.1 (hk.trans hP))
  rw [← (hζ p.2 shift_join.1 shift_join.2).2] at main
  intro E N β χ s hE hN hβ hs
  exact le_trans (sub_le_sub_left (err _ hP) _) (main E N β χ s hE hN hβ hs)

theorem exists_approximate_modular_function {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, proper_analytic_action_data fun ω α => E p α ω) ∧
      ∀ᶠ p in R.density_zero_filter_primes, (probability_x fun ω => ∃ α, E p α ω ≠ (probabilistic_independence_bounds.shifted_exp_index (z p.1) 0 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4 := by
  choose E bool_generator hE using fun p : ℕ × Nat.Primes => exists_zmod_family_bound (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, bool_generator, ?_⟩
  have power : ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 * (((p.2 : ℕ) ^ (R.n + 1) : ℕ) : ℝ) ≤ Real.exp (R.log_J_squared p.1) :=
    entropy_asymptotic_bounds.eventually_J_times_prime_power_le_exp (R := { R with n := R.n + 1 })
  filter_upwards [power, J_power_sandwich, R.fst_tendsto_ultrafilter_nat.eventually (hz.1.and (hz.nonneg_s.and
    (edge_point (eventually_ge_atTop 2))))] with p hp shift_join ⟨low, h₀, left_kernel_of_one_minus_eps⟩
  refine (hE p h₀).trans ?_
  have four : R.J p.1 ^ 4 ≤ (p.2 : ℕ) := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans shift_join.1
  rw [inv_pow, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (hp.trans (Real.exp_le_exp.2 low))
  push_cast
  rw [pow_succ _ R.n, mul_assoc]
  gcongr

theorem little_o_log_power_bound {ι : Type} {l : Filter ι} {J f : ι → ℝ} (left_kernel_of_one_minus_eps : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (nat_ceil_pow b (J x) : ℝ) := by
  refine .of_bound fun ε hε => ?_
  have small := (inv_log_tendsto_zero_growth_sequence_moments_2.comp left_kernel_of_one_minus_eps).const_mul 10
  rw [mul_zero] at small
  filter_upwards [h, small.eventually_le_const hε, left_kernel_of_one_minus_eps.eventually_ge_atTop 1] with x hx le one
  rw [Real.norm_natCast]
  exact hx.trans (mul_le_mul le le_nat_ceil_pow (pow_nonneg (Real.log_nonneg one) b) hε.le)

theorem t_squared_le_t_inv_t_pow_b {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  rw [← div_eq_inv_mul, le_div_iff₀ (by linarith), ← pow_succ]
  exact pow_le_pow_right₀ (by linarith) hb

theorem polynomial_error_bound {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have t₀ : 0 < t := by linarith
  have root : t ^ 2 * √e ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 he) (sq_nonneg t)
  have inv : t ^ 2 * t⁻¹ ^ 5 ≤ t⁻¹ := by
    rw [show t ^ 2 * t⁻¹ ^ 5 = t⁻¹ ^ 3 by field_simp]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  linarith [t_squared_le_t_inv_t_pow_b ht hb, mul_le_mul_of_nonneg_right inv (pow_pos t₀ b).le]

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : indexed_integer_family_abbrev} {y : ℕ → A.M.F} {option_condition : ℕ → Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem computable_choice {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (case_split_apply_on_indexed_sum : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  have all : ∀ i, ∃ x, p i x ∧ ((∃ x, p i x ∧ q i x) → q i x) := fun i => by
    by_cases good : ∃ x, p i x ∧ q i x
    · exact good.imp fun _ hx => ⟨hx.1, fun _ => hx.2⟩
    · exact (case_split_apply_on_indexed_sum i).imp fun _ hx => ⟨hx, fun h => absurd h good⟩
  choose f hp hq using all
  exact ⟨f, hp, h.mono hq⟩

theorem exists_sieve_data (hA : d.good_curve_structure c) (hT : ∀ᶠ J in atTop, good_set_existence d b C J (Λ J) (ζ J)) (hz : R.sequence_growth_bounds z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (option_condition : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ∀ᶠ i in (R.U : Filter ℕ),
        height_reduction_structure d c b C (R.J i) (sum_lo_sq_times (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (probabilistic_independence_bounds.shifted_exp_index (z i) 0) (y i) (option_condition i)
          (err i) := by
  obtain ⟨c', hc', high⟩ := hz.2
  obtain ⟨f, hf⟩ := computable_choice (l := (R.U : Filter ℕ))
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.finite_step_range_condition x.1 ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (q := fun i x => height_reduction_structure d c b C (R.J i) (sum_lo_sq_times (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (probabilistic_independence_bounds.shifted_exp_index (z i) 0)
      x.1 x.2.1 x.2.2) (fun _ => ⟨(0, ∅, 0), .zero_2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.zero_2.Le_antitone (Nat.zero_le _)⟩) (by
    filter_upwards [edge_point hT, hz.1, high, hz.nonneg_s, edge_point (eventually_ge_atTop 0),
      edge_point (Real.tendsto_log_atTop.eventually_ge_atTop C)] with i h low high h₀ left_kernel_of_one_minus_eps hC
    have above : C * Real.log (R.J i) ≤ z i := by
      rw [log_J_squared, sq] at low
      exact (mul_le_mul_of_nonneg_right hC (by linarith [h.cubic_growth_dominance])).trans low
    obtain ⟨y, option_condition, err, hy⟩ := h.construct_height_reduction hA j above
      (high.trans (mul_le_mul_of_nonneg_right hc'.le left_kernel_of_one_minus_eps)) (probabilistic_independence_bounds.satisfies_probabilistic_independence_bounds_5 left_kernel_of_one_minus_eps h₀ 0)
    exact ⟨(y, option_condition, err), hy⟩)
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hf⟩

theorem admissible_D_bound (hc : 0 ≤ c) (hκ : Tendsto (fun J => sum_lo_sq_times J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.sequence_growth_bounds z) (h : ∀ᶠ i in (R.U : Filter ℕ), height_reduction_structure d c b C (R.J i) (sum_lo_sq_times (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (option_condition i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have factor : Tendsto (fun J : ℝ => 1 + 3 / √(Real.log J)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).const_add 1
  have main := (((factor.mul_const ((j : ℕ) + 1 : ℝ)).mul hκ).comp R.ultrafilter_J_tendsto_atTop).mul hz.density_is_limit
  have aux_bound_g_n := (((log_pow_div_id_tendsto_zero_growth_sequence_moments_2 (2 + b + C)).const_mul 2).add
    ((log_pow_div_id_tendsto_zero_growth_sequence_moments_2 (2 + (b + 5) * 2)).const_mul (4 * c))).comp R.ultrafilter_J_tendsto_atTop
  have both := main.add aux_bound_g_n
  simp only [add_zero, mul_zero, one_mul] at both
  refine ⟨_, both, ?_⟩
  filter_upwards [h, edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 3), edge_point (eventually_gt_atTop 0)]
    with i hi ht left_kernel_of_one_minus_eps T
  refine (hi.height T).trans ?_
  have lam := log_pow_ceil_ge_one (b := b) ht
  simp only [Function.comp]
  set t := Real.log (R.J i)
  set l : ℝ := (nat_ceil_pow b (R.J i) : ℝ)
  have epsilon_index : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2) * l ^ 2 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ lam)
  refine (add_le_add le_rfl epsilon_index).trans_eq ?_
  field_simp
  ring

theorem distance_is_little_o (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ), height_reduction_structure d c b C (R.J i) (sum_lo_sq_times (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (option_condition i) (err i))
    (codimension_irreducible_component_dimension_3 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)} (bool_generator : ∀ p, proper_analytic_action_data fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.density_zero_filter_primes, (probability_x fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.fiber_map_x p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes]
      fun p => (nat_ceil_pow b (R.J p.1) : ℝ) := by
  have share : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [zero_pow three_ne_zero, mul_zero, Function.comp] using
      ((inv_log_tendsto_zero_growth_sequence_moments_2.comp R.ultrafilter_J_tendsto_atTop).pow 3).const_mul 2
  have good : ∀ᶠ p in R.density_zero_filter_primes, (p.2 : ℕ) ∉ option_condition p.1 :=
    R.filter_equiv_sigma_reindex.2 ((R.small_set_avoidance_ultrafilter_limit_independence_2 option_condition _ share (h.mono fun i hi => hi.card_bound_3)).mono fun _ hp _ => hp)
  refine little_o_log_power_bound (R.ultrafilter_J_tendsto_atTop.comp R.fst_tendsto_ultrafilter_nat) ?_
  filter_upwards [good, hat, J_power_sandwich, R.log_sum_bound_prime_subtype err (h.mono fun i hi => hi.sc9_nonneg) codimension_irreducible_component_dimension_3,
    R.fst_tendsto_ultrafilter_nat.eventually (h.and (edge_point ((Real.tendsto_log_atTop.eventually_ge_atTop 3).and
      ((log_pow_le_rpow_eventually_growth_sequence_moments_2 (b + 5) one_pos).and (eventually_ge_atTop 8)))))]
    with p good hat shift_join small ⟨sum, ht, range, left_kernel_of_one_minus_eps⟩
  rw [abs_of_nonneg dist_nonneg]
  refine (sum.red p.2 shift_join.1 shift_join.2 good _ (bool_generator p) hat).trans (polynomial_error_bound ht hb ?_)
  rw [Real.rpow_one] at range
  calc 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
        have := sum.sc9_nonneg p.2
        gcongr
    _ = 1 := by field_simp

theorem gen_sub_iterate (hA : d.good_curve_structure c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop, good_set_existence d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => sum_lo_sq_times J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.sequence_growth_bounds z) (j : Fin R.n) :
    ∃ (L : indexed_integer_family_abbrev) (y : ℕ → A.M.F) (E : _), R.distribution_approximation L z ∧ good_sequence_properties d R (fun i => nat_ceil_pow b (R.J i)) y ∧
      ultrafilter_limit_ennreal R.U (fun i => d.D (y i) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z ∧
      R.zmod_equidistribution_main (fun _ : Unit => L) E ∧
      (fun p => dist (A.fiber_map_x p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes]
        fun p => (nat_ceil_pow b (R.J p.1) : ℝ) := by
  have cubic_growth_dominance := edge_point (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  obtain ⟨y, option_condition, err, fin, sum⟩ := exists_sieve_data hA hT hz j
  obtain ⟨g, lim, bound⟩ := admissible_D_bound hA.nonneg hκ hz sum
  set K := (j + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z + 1
  have hK := lim.eventually_le_const (lt_add_one _)
  have pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i := by
    filter_upwards [cubic_growth_dominance, edge_point (eventually_gt_atTop 0)] with i ht left_kernel_of_one_minus_eps
    exact mul_pos (pow_pos (one_pos.trans_le (log_pow_ceil_ge_one ht)) 2) left_kernel_of_one_minus_eps
  have height : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) ≤ g i := by
    filter_upwards [bound, pos] with i hi h₀
    simpa only [div_le_iff₀ h₀, Finset.sum_empty, add_zero] using hi ∅
  have eventually_bound : ∀ᶠ i in (R.U : Filter ℕ), |d.D (y i) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i)| ≤ K := by
    filter_upwards [height, hK, pos] with i hi le h₀
    exact (abs_of_nonneg (div_nonneg (d.depth_nonnegative (fin i).1) h₀.le)).trans_le (hi.trans le)
  have codimension_irreducible_component_dimension_3 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [bound, hK, pos, cubic_growth_dominance, edge_point (eventually_ge_atTop K), edge_point (eventually_ge_atTop 1),
      edge_point (log_pow_le_rpow_eventually_growth_sequence_moments_2 ((b + 1) * 2) one_pos)] with i hi le h₀ ht h₁ left_kernel_of_one_minus_eps lam T
    rw [Real.rpow_one, pow_mul] at lam
    have sq : (nat_ceil_pow b (R.J i) : ℝ) ^ 2 ≤ R.J i := (pow_le_pow_left₀ (Nat.cast_nonneg _) (log_power_upper_bound ht) 2).trans lam
    calc ∑ P ∈ T, err i P * Real.log P ≤ g i * ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) := by
          linarith [hi T, d.depth_nonnegative (fin i).1]
      _ ≤ R.J i * (R.J i * R.J i) := by
          gcongr
          exact le.trans h₁
      _ = R.J i ^ 3 := by ring
      _ ≤ R.J i ^ 4 := pow_le_pow_right₀ left_kernel_of_one_minus_eps (by norm_num)
  obtain ⟨E, bool_generator, hat⟩ := exists_approximate_modular_function hz
  refine ⟨fun i => probabilistic_independence_bounds.shifted_exp_index (z i) 0, y, E, ?_, ⟨fun i => (fin i).1, ⟨_, fun i => (fin i).2, ?_⟩, ?_, ?_⟩,
    le_of_tendsto_of_tendsto (ultrafilter_limit_tendsto_ultrafilter_limit_completeness R.U eventually_bound) lim height, ⟨.of_forall bool_generator, ?_⟩,
    distance_is_little_o hb sum codimension_irreducible_component_dimension_3 bool_generator hat⟩
  · exact equal_in_distribution_implies (fun i => is_local_probabilistic_independence_bounds_2 _) hz
      (zero_ultrafilter_limit_independence.mono' (.of_forall fun _ => total_variation_nonneg _ _) (hz.nonneg_s.mono fun _ => normalized_eval_nonpositive_for_nonneg_z))
  · refine .of_bound' ?_
    filter_upwards [cubic_growth_dominance, edge_point (log_pow_le_rpow_eventually_growth_sequence_moments_2 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10))] with i ht le
    rw [Real.norm_natCast]
    exact (Nat.floor_le (by positivity)).trans (le.trans (le_abs_self _))
  · refine little_o_log_power_bound R.ultrafilter_J_tendsto_atTop ?_
    filter_upwards [sum, cubic_growth_dominance] with i hi ht
    linarith [hi.mean, t_squared_le_t_inv_t_pow_b ht hb, sq_nonneg (Real.log (R.J i))]
  · refine .of_bound K ?_
    filter_upwards [eventually_bound, pos] with i hi h₀
    rwa [abs_div, div_le_iff₀ (abs_pos.2 h₀.ne')] at hi
  · refine entropy_asymptotic_bounds.bigO_transitivity_via_nonneg (isBigO_refl _ _) (fun _ => entropy_asymptotic_bounds.density_nonneg_equidistribution_zeta_properties_2 _) ?_
    filter_upwards [hat, R.fst_tendsto_ultrafilter_nat.eventually (edge_point (eventually_ge_atTop 1))] with p hp left_kernel_of_one_minus_eps
    rw [one_div]
    exact hp.trans (pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps) (by norm_num))
end Lift

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
