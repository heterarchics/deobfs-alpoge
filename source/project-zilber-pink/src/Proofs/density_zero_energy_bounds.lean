module
public import Proofs.log_power_asymptotics
public import Proofs.separation_quotient_norm
public import Proofs.minkowski_variance_bounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
open ultrafilter_growth_data

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {R : ultrafilter_growth_data} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) R.n} {κ : ℝ}

theorem edge_point {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) :=
    R.hU (R.left_kernel_of_one_minus_eps.eventually h)

private theorem eventually_atTop_implies_eventually_along_R_filter {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ p in R.density_zero_filter_primes, q (R.J p.1) :=
  R.fst_tendsto_ultrafilter_limit_independence_3.eventually (edge_point h)

theorem p2_bounded_between_powers_of_J :
    ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  filter_upwards [eventually_atTop_implies_eventually_along_R_filter (R := R) (eventually_ge_atTop 1), (R.filter_prod_equiv (q :=
      fun p => (p.2 : ℕ) ∈ R.holds_for_small_eta p.1)).2 (R.second_component_in_ultrafilter_limit_independence.mono fun _ hp _ => hp)]
    with p h1 hw
  exact ⟨(R.shifted_submodule_membership hw h1).2.1, (R.shifted_submodule_membership hw h1).2.2.1⟩

theorem J_leq_p2_eventually : ∀ᶠ p in R.density_zero_filter_primes, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_atTop_implies_eventually_along_R_filter (R := R) (eventually_ge_atTop 1), p2_bounded_between_powers_of_J] with p h1 hw
  exact (le_self_pow₀ h1 (by norm_num)).trans hw.1

theorem holds_eventually_along_R_filter (hT : ∀ᶠ J in atTop, sieve_data_structure_growth_sequence_moments d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.density_zero_filter_primes,
    minkowski_functional_axioms (ζ (R.J p.1) p.2) (entropy_bound_function (R.J p.1) (Λ (R.J p.1))) (sum_lo_times (R.J p.1) (Λ (R.J p.1))) (nat_ceil_pow b
        (R.J p.1)) := by
  filter_upwards [eventually_atTop_implies_eventually_along_R_filter hT, p2_bounded_between_powers_of_J] with p hT hw
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  rw [(hζ p.2 hw.1 hw.2).2]
  refine weighted_sum_bound_measure_minkowski_constructions _ _ (inv_sq_bounds ht) fun x hx => ⟨(mem x hx).1, (mem x hx).2.trans ?_⟩
  simpa using le_nat_ceil_pow

theorem energy_bound_eventually (hT : ∀ᶠ J in atTop, sieve_data_structure_growth_sequence_moments d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => entropy_bound_function J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0
        < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → inv_sq J * (R.n * entropy_bound_function J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (nat_ceil_pow b J : ℝ) ^ 2 / P ≤
      ε * (nat_ceil_pow b J : ℝ) ^ 2 := by
  have first : Tendsto (fun J => inv_sq J * R.n * (entropy_bound_function J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2)) atTop (𝓝 0) :=
      by
    simpa using (intertwining_eta_tendsto_zero.mul_const (R.n : ℝ)).mul hκ
  have second : Tendsto (fun J : ℝ => 9 * |c| * (Real.log J ^ 4 / J)) atTop (𝓝 0) := by
    simpa using (log_pow_div_id_tendsto_zero_growth_sequence_moments_3 4).const_mul (9 * |c|)
  filter_upwards [hT, first.eventually_lt_const (half_pos hε),
      second.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with J hT h1 h2 left_kernel_of_one_minus_eps P hP
  have ht := hT.cubic_growth_bound
  have linear_le_tower : (0 : ℝ) < (nat_ceil_pow b J : ℝ) ^ 2 := by
    have := nat_ceil_pow_ge_one_when_log_ge_three (b := b) ht
    positivity
  have h3 : ((Λ J).card + 1 : ℝ) ≤ 3 * Real.log J ^ 2 := by nlinarith [hT.card]
  have card : ((Λ J).card + 1 : ℝ) ^ 2 ≤ 9 * Real.log J ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  have A : inv_sq J * (R.n * entropy_bound_function J (Λ J)) ≤ ε / 2 * (nat_ceil_pow b J : ℝ) ^ 2 := by
    have e : inv_sq J * (R.n * entropy_bound_function J (Λ J)) = inv_sq J * R.n * (entropy_bound_function J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) *
        (nat_ceil_pow b J : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1.le linear_le_tower.le
  have B : c * ((Λ J).card + 1) ^ 2 * (nat_ceil_pow b J : ℝ) ^ 2 / P ≤ ε / 2 * (nat_ceil_pow b J : ℝ) ^ 2 := by
    calc c * ((Λ J).card + 1) ^ 2 * (nat_ceil_pow b J : ℝ) ^ 2 / P
        ≤ |c| * (9 * Real.log J ^ 4) * (nat_ceil_pow b J : ℝ) ^ 2 / J := by
          refine div_le_div₀ (by positivity) ?_ left_kernel_of_one_minus_eps hP
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self c) card (by positivity)
              (abs_nonneg c)) linear_le_tower.le
      _ = 9 * |c| * (Real.log J ^ 4 / J) * (nat_ceil_pow b J : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 * (nat_ceil_pow b J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2.le linear_le_tower.le
  linarith

theorem holds_eventually (hT : ∀ᶠ J in atTop, sieve_data_structure_growth_sequence_moments d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => entropy_bound_function J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n →
        ℝ≥0} (k : ℕ) {ε : ℝ} (kernel_nonzero : α ≠ γ)
    (ha : interleave_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.density_zero_filter_primes,
      minkowski_lower_bound_condition (ζ (R.J p.1) p.2) (entropy_bound_function (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (nat_ceil_pow b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := prime_modulus_variance_bound kernel_nonzero a ha k
  filter_upwards [eventually_atTop_implies_eventually_along_R_filter hT, p2_bounded_between_powers_of_J, J_leq_p2_eventually, eventually_atTop_implies_eventually_along_R_filter (energy_bound_eventually hT hκ c hε),
    eventually_atTop_implies_eventually_along_R_filter (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ))] with p hT hw hJP h_sum_bound_4 hk
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  have hP : 2 * k + 8 ≤ (p.2 : ℕ) := by exact_mod_cast hk.trans hJP
  have main := hc p.2 (A.res p.2) (inv_sq (R.J p.1)) (Λ (R.J p.1)) (𝒥 p.2 hw.1 hw.2) (nat_ceil_pow b (R.J
      p.1))
    (hζ p.2 hw.1 hw.2).1 (inv_sq_bounds ht).1 (inv_sq_bounds ht).2 (fun x hx => ⟨(mem x hx).1,
        (mem x hx).2.trans le_nat_ceil_pow⟩) hP
  rw [(hζ p.2 hw.1 hw.2).2]
  intro E N β χ s hE hN hβ hs
  linarith [main E N β χ s hE hN hβ hs, h_sum_bound_4 _ hJP]

theorem exists_E_with_small_error_bound {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → saturation_set → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, proper_analytic_action_data fun ω α => E p α ω) ∧
      ∀ᶠ p in R.density_zero_filter_primes, (probability_x fun ω => ∃ α, E p α ω ≠ (probabilistic_independence_bounds.shifted_index_map (z p.1) 0 ω : ZMod _)) ≤
          (R.J p.1)⁻¹ ^ 4 := by
  choose E hE hle using fun p : ℕ × Nat.Primes => exists_small_disagreement_set (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, hE, ?_⟩
  set K := Real.log (2 ^ (R.n + 1))
  have hK : 0 ≤ K := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have tower_one_lower_bound : ∀ᶠ J in atTop, ∀ P y : ℝ, 0 ≤ P → P ≤ 2 * J ^ 10 → Real.log J ^ 2 ≤ y →
      2 * P ^ R.n / Real.exp y ≤ J⁻¹ ^ 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10 * R.n + 5 + K),
        eventually_gt_atTop 0]
      with J ht left_kernel_of_one_minus_eps P y hP0 hP hy
    have h_wronskian_commute : Real.exp (Real.log J) = J := Real.exp_log left_kernel_of_one_minus_eps
    have product_upper_set : K + (10 * R.n + 4) * Real.log J ≤ Real.log J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 10 * R.n + 5 + K)]
    rw [div_le_iff₀ (Real.exp_pos y)]
    calc 2 * P ^ R.n ≤ 2 * (2 * J ^ 10) ^ R.n := by gcongr
      _ = J⁻¹ ^ 4 * (2 ^ (R.n + 1) * J ^ (10 * R.n + 4)) := by
        field_simp
        ring
      _ = J⁻¹ ^ 4 * Real.exp (K + ((10 * R.n + 4 : ℕ) : ℝ) * Real.log J) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, h_wronskian_commute]
      _ ≤ J⁻¹ ^ 4 * Real.exp y := by
          gcongr
          push_cast
          linarith
  filter_upwards [eventually_atTop_implies_eventually_along_R_filter tower_one_lower_bound, p2_bounded_between_powers_of_J, R.fst_tendsto_ultrafilter_limit_independence_3.eventually hz.1] with p hb hw hm
  have norm_nonneg_z : 0 ≤ z p.1 := (by unfold ultrafilter_growth_data.log_J_squared; positivity : 0 ≤ R.log_J_squared p.1).trans hm
  refine (hle p norm_nonneg_z).trans ?_
  push_cast
  exact hb _ _ (by positivity) hw.2 hm

theorem little_o_log_bound {ι : Type} {l : Filter ι} {J f : ι → ℝ} (left_kernel_of_one_minus_eps : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (nat_ceil_pow b (J x) : ℝ) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have nonvanishing_log_representation := Real.tendsto_log_atTop.comp left_kernel_of_one_minus_eps
  filter_upwards [h, nonvanishing_log_representation.eventually_gt_atTop 0, nonvanishing_log_representation.eventually_ge_atTop (10 / c)] with x hx h0 h1
  simp only [Function.comp] at h0 h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have small : 10 * (Real.log (J x))⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith [(div_le_iff₀ hc).1 h1]
  calc ‖f x‖ ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b := hx
    _ ≤ c * Real.log (J x) ^ b := by gcongr
    _ ≤ c * nat_ceil_pow b (J x) := by
      gcongr
      exact le_nat_ceil_pow

theorem t_sq_le_inv_t_pow_b {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  rw [pow_succ' t (k + 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem expanded_bound_leq_inv_t_pow_b {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have u := t_sq_le_inv_t_pow_b ht hb
  have s2 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have key : t ^ 2 * (t ^ b * (2 * t⁻¹ ^ 5)) = 2 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by
    field_simp
  have hu : 0 ≤ t⁻¹ * t ^ b := by positivity
  have property_embedding_monotone_in_R : √e ≤ 1 := Real.sqrt_le_one.2 he
  calc 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e)
      = 2 * t ^ 2 * (2 + √e) + 4 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by linear_combination 2 * key
    _ ≤ 2 * t ^ 2 * 3 + 4 * 1 * (t⁻¹ * t ^ b) := by
      gcongr
      linarith
    _ ≤ 10 * t⁻¹ * t ^ b := by nlinarith

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : indexed_integer_family_abbrev} {y : ℕ → A.M.F} {option_condition : ℕ →
    Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem choice_with_eventually {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (case_split_apply_on_indexed_sum : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ x, p i x ∧ q i x then hi.choose else (case_split_apply_on_indexed_sum i).choose, fun i => ?_,
    h.mono fun i hi => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hi.choose_spec.1, (case_split_apply_on_indexed_sum i).choose_spec]
  · dsimp only
    split_ifs
    exact hi.choose_spec.2

theorem exists_y_and_err_with_properties (hA : d.good_curve_structure c) (hT : ∀ᶠ J in atTop,
    sieve_data_structure_growth_sequence_moments d b C J (Λ J) (ζ J)) (hz : R.sequence_growth_bounds z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (option_condition : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.finite_step_range_condition (y i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧
          ∀ᶠ i in (R.U : Filter ℕ),
        height_reduction_structure d c b C (R.J i) (entropy_bound_function (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (probabilistic_independence_bounds.shifted_index_map (z
            i) 0) (y i) (option_condition i)
          (err i) := by
  obtain ⟨exists_orthogonal_nilpotent_element, c', hc', hmax⟩ := hz
  have good : ∀ᶠ i in (R.U : Filter ℕ), ∃ x : A.M.F × Finset ℕ × (Nat.Primes → ℝ),
      (A.finite_step_range_condition x.1 ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ height_reduction_structure d c b C (R.J i)
        (entropy_bound_function (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (probabilistic_independence_bounds.shifted_index_map (z i) 0) x.1 x.2.1 x.2.2 :=
            by
    filter_upwards [edge_point hT, exists_orthogonal_nilpotent_element, hmax, edge_point (Real.tendsto_log_atTop.eventually_ge_atTop (C :
        ℝ)),
      edge_point (eventually_ge_atTop 0)] with i hT exists_orthogonal_nilpotent_element hmax hC left_kernel_of_one_minus_eps
    have ht := hT.cubic_growth_bound
    unfold ultrafilter_growth_data.log_J_squared at exists_orthogonal_nilpotent_element
    have norm_nonneg_z : 0 ≤ z i := (by positivity : (0 : ℝ) ≤ Real.log (R.J i) ^ 2).trans exists_orthogonal_nilpotent_element
    have lo : C * Real.log (R.J i) ≤ z i := by nlinarith
    have hi : z i ≤ 2 * R.J i := by nlinarith
    obtain ⟨y, option_condition, err, h1, h2⟩ := hT.exists_refined_good_vector hA j lo hi (probabilistic_independence_bounds.satisfies_approximation left_kernel_of_one_minus_eps norm_nonneg_z
        0)
    exact ⟨(y, option_condition, err), h1, h2⟩
  obtain ⟨f, hp, hq⟩ := choice_with_eventually
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.finite_step_range_condition x.1 ∧
        matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (fun _ => ⟨(0, ∅, 0), matroid_structure_entropy_decomposition_determinant_3.finite_step_range_condition.integrable_zero_2, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.integrable_zero_2.Le_antitone (Nat.zero_le _)⟩) good
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hp, hq⟩

theorem log_bound_by_G_seventh (hc : 0 ≤ c) (hκ : Tendsto (fun J => entropy_bound_function J (Λ J) /
    (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.sequence_growth_bounds z) (h : ∀ᶠ i in (R.U : Filter ℕ),
        height_reduction_structure d c b C (R.J i) (entropy_bound_function (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (option_condition i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have transpose_J_fromRows_identity : Tendsto R.J (R.U : Filter ℕ) atTop := R.left_kernel_of_one_minus_eps.mono_left R.hU
  have tendsto_log_comp := Real.tendsto_log_atTop.comp transpose_J_fromRows_identity
  have t1 : Tendsto (fun i => 1 + 3 / √(Real.log (R.J i))) (R.U : Filter ℕ) (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_log_comp)).const_mul
        3).const_add 1
    simpa [div_eq_mul_inv] using this
  have poly_size_bound : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.weight_function_sieve_bilinear_intersection_axioms z)) := by
    obtain ⟨exists_orthogonal_nilpotent_element, c', hc', hmax⟩ := hz
    have box : ∀ᶠ i in (R.U : Filter ℕ), z i / R.J i ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [exists_orthogonal_nilpotent_element, hmax, edge_point (eventually_gt_atTop 0)] with i h1 h2 left_kernel_of_one_minus_eps
      unfold ultrafilter_growth_data.log_J_squared at h1
      exact ⟨div_nonneg ((sq_nonneg _).trans h1) left_kernel_of_one_minus_eps.le, (div_le_iff₀ left_kernel_of_one_minus_eps).2 (by nlinarith)⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => z i / R.J i)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have h_tendsto_log_sq : Tendsto (fun i => 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b *
      Real.log (R.J i) ^ C +
      2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 *
          R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    have up : Tendsto (fun J : ℝ => 2 * (Real.log J ^ (b + C + 2) / J) + 4 * c * (Real.log J ^ (2 *
        b + 12) / J))
        atTop (𝓝 0) := by
      simpa using ((log_pow_div_id_tendsto_zero_growth_sequence_moments_3 _).const_mul 2).add ((log_pow_div_id_tendsto_zero_growth_sequence_moments_3 _).const_mul (4 *
          c))
    refine squeeze_zero' ?_ ?_ (up.comp transpose_J_fromRows_identity)
    · filter_upwards [edge_point (eventually_gt_atTop 0),
        edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 0)]
        with i left_kernel_of_one_minus_eps ht
      positivity
    · filter_upwards [edge_point (eventually_gt_atTop 0),
        edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
        with i left_kernel_of_one_minus_eps ht
      have hl : (1 : ℝ) ≤ (nat_ceil_pow b (R.J i) : ℝ) ^ 2 := one_le_pow₀ (nat_ceil_pow_ge_one_when_log_ge_three ht)
      calc _ ≤ 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b * Real.log (R.J i) ^ C +
            2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / R.J i :=
            div_le_div_of_nonneg_left (by positivity) left_kernel_of_one_minus_eps (le_mul_of_one_le_left left_kernel_of_one_minus_eps.le hl)
        _ = _ := by
          simp only [Function.comp]
          ring
  have lim := (((t1.mul_const ((j : ℝ) + 1)).mul (hκ.comp transpose_J_fromRows_identity)).mul poly_size_bound).add h_tendsto_log_sq
  rw [one_mul, add_zero] at lim
  refine ⟨_, lim, ?_⟩
  filter_upwards [h, edge_point (eventually_gt_atTop 0),
      edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
    with i hs left_kernel_of_one_minus_eps ht T
  have hl : (0 : ℝ) < (nat_ceil_pow b (R.J i) : ℝ) := zero_lt_one.trans_le (nat_ceil_pow_ge_one_when_log_ge_three ht)
  refine (hs.height T).trans (le_of_eq ?_)
  simp only [Function.comp]
  field_simp

theorem dist_is_little_o_of (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ),
    height_reduction_structure d c b C (R.J i) (entropy_bound_function (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (option_condition i) (err i))
    (codimension_irreducible_component_dimension_3 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
        R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → saturation_set → ZMod ((p.2 : ℕ) ^ R.n)} (equiv_extension_preserves_injectivity : ∀ p,
        proper_analytic_action_data fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.density_zero_filter_primes, (probability_x fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.field_map p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes]
      fun p => (nat_ceil_pow b (R.J p.1) : ℝ) := by
  have transpose_J_fromRows_identity : Tendsto R.J (R.U : Filter ℕ) atTop := R.left_kernel_of_one_minus_eps.mono_left R.hU
  have h_eventually_not_in : ∀ᶠ p in R.density_zero_filter_primes, (p.2 : ℕ) ∉ option_condition p.1 := by
    have hδ : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
      simpa using ((inv_log_tendsto_zero_growth_sequence_moments_3.comp transpose_J_fromRows_identity).pow 3).const_mul 2
    have := R.small_set_avoidance_ultrafilter_limit_independence_3 option_condition _ hδ (h.mono fun i hi => hi.card_bound_3)
    exact (R.filter_prod_equiv (q := fun p => (p.2 : ℕ) ∉ option_condition p.1)).2 (this.mono fun _ hp _ => hp)
  have small : ∀ᶠ p in R.density_zero_filter_primes, err p.1 p.2 ≤ 1 / R.J p.1 ^ 2 :=
    R.prime_weighted_sum_bound_ultrafilter_limit_independence err (h.mono fun i hi => hi.sc9_nonneg) codimension_irreducible_component_dimension_3
  refine little_o_log_bound (transpose_J_fromRows_identity.comp R.fst_tendsto_ultrafilter_limit_independence_3) ?_
  filter_upwards [R.fst_tendsto_ultrafilter_limit_independence_3.eventually h, p2_bounded_between_powers_of_J, h_eventually_not_in, small, hat,
    eventually_atTop_implies_eventually_along_R_filter (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3),
    eventually_atTop_implies_eventually_along_R_filter (R := R) (log_pow_le_rpow_eventually_growth_sequence_moments_3 (b + 5) one_pos), eventually_atTop_implies_eventually_along_R_filter (R :=
        R) (eventually_ge_atTop 8)]
    with p hs hw ht_result h_sum_bound_4 hp ht house_pow_le_pow_house z_sub_x_ne_zero
  have left_kernel_of_one_minus_eps : 0 < R.J p.1 := by linarith
  rw [Real.rpow_one] at house_pow_le_pow_house
  have he : 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ 1 := by
    have e0 := hs.sc9_nonneg p.2
    calc _ ≤ 8 * R.J p.1 * (1 / R.J p.1 ^ 2) := by gcongr
      _ = 8 / R.J p.1 := by field_simp
      _ ≤ 1 := (div_le_one left_kernel_of_one_minus_eps).2 z_sub_x_ne_zero
  rw [abs_of_nonneg dist_nonneg]
  exact (hs.red p.2 hw.1 hw.2 ht_result (E p) (equiv_extension_preserves_injectivity p) hp).trans (expanded_bound_leq_inv_t_pow_b ht hb he)

theorem zmod_lift_decomposition (hA : d.good_curve_structure c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop,
    sieve_data_structure_growth_sequence_moments d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => entropy_bound_function J (Λ J) / (nat_ceil_pow b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.sequence_growth_bounds z) (j :
        Fin R.n) :
    ∃ (L : indexed_integer_family_abbrev) (y : ℕ → A.M.F) (E : _), R.equidistribution_bound_probabilistic_independence_bounds L z ∧ good_sequence_properties d R (fun i => nat_ceil_pow b (R.J i)) y ∧
      ultrafilter_limit_ennreal R.U (fun i => d.D (y i) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z ∧
      R.zmod_equidistribution_main (fun _ : Unit => L) E ∧
      (fun p => dist (A.field_map p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.density_zero_filter_primes]
        fun p => (nat_ceil_pow b (R.J p.1) : ℝ) := by
  obtain ⟨y, option_condition, err, hy, hs⟩ := exists_y_and_err_with_properties hA hT hz j
  obtain ⟨g, hg, hle⟩ := log_bound_by_G_seventh hA.nonneg hκ hz hs
  obtain ⟨E, equiv_extension_preserves_injectivity, hat⟩ := exists_E_with_small_error_bound hz
  have transpose_J_fromRows_identity : Tendsto R.J (R.U : Filter ℕ) atTop := R.left_kernel_of_one_minus_eps.mono_left R.hU
  set M := |((j : ℝ) + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have gb : ∀ᶠ i in (R.U : Filter ℕ), g i ≤ M :=
    hg.eventually_le_const (by simp only [M]; linarith [le_abs_self (((j : ℝ) + 1) * κ * R.weight_function_sieve_bilinear_intersection_axioms z)])
  have h_degree_nonneg : ∀ i, 0 ≤ d.D (y i) := fun i => d.D_nonneg_witness_weighted_valuation (hy i).1
  have base : ∀ᶠ i in (R.U : Filter ℕ), 0 < (nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i ∧
      d.D (y i) ≤ M * ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) ∧ ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ M * ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hle, gb, edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        edge_point (eventually_gt_atTop 0)]
      with i hi hg hl left_kernel_of_one_minus_eps
    have pos : 0 < (nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i := by
      have := nat_ceil_pow_ge_one_when_log_ge_three (b := b) hl
      positivity
    have all T := (hi T).trans (mul_le_mul_of_nonneg_right hg pos.le)
    exact ⟨pos, by simpa using all ∅, all⟩
  have codimension_irreducible_component_dimension_3 : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
      R.J i ^ 4 := by
    filter_upwards [base, edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        edge_point (eventually_ge_atTop M),
      edge_point (log_pow_le_rpow_eventually_growth_sequence_moments_3 (2 * b + 2) one_pos)] with i hb hl left_kernel_of_one_minus_eps house_pow_le_pow_house T
    rw [Real.rpow_one] at house_pow_le_pow_house
    have hJ1 : 1 ≤ R.J i := hM.trans left_kernel_of_one_minus_eps
    have choice_q_H_pi_bound : (nat_ceil_pow b (R.J i) : ℝ) ^ 2 ≤ R.J i :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (aux_bound_le_log_pow_succ hl) 2).trans
        (by rw [← pow_mul]; convert house_pow_le_pow_house using 2; ring)
    calc _ ≤ M * ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i) := by linarith [hb.2.2 T, h_degree_nonneg i]
      _ ≤ R.J i * (R.J i * R.J i) := by gcongr
      _ ≤ R.J i ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤
          R.J i * (R.J i * R.J i))]
  refine ⟨fun i => probabilistic_independence_bounds.shifted_index_map (z i) 0, y, E, ⟨fun _ i => is_local_probabilistic_independence_bounds_2 (z i), fun _ => hz, ?_⟩,
    ⟨fun i => (hy i).1, ⟨fun i => ⌊Real.log (R.J i) ^ (b + 5)⌋₊, fun i => (hy i).2, ?_⟩, ?_, ?_⟩,
        ?_,
    ⟨.of_forall equiv_extension_preserves_injectivity, ?_⟩, dist_is_little_o_of hb hs codimension_irreducible_component_dimension_3 equiv_extension_preserves_injectivity hat⟩
  ·
    refine (isBigO_zero (fun i => 1 / R.J i) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz.1] with i hi
    unfold ultrafilter_growth_data.log_J_squared at hi
    rw [entropy_asymptotic_bounds.divergence_pi_reduction (is_local_probabilistic_independence_bounds_2 (z i))]
    exact (le_antisymm (map_bound_nonpositive ((sq_nonneg _).trans hi)) (Real.iSup_nonneg fun _ => abs_nonneg
        _)).symm
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [edge_point (log_pow_le_rpow_eventually_growth_sequence_moments_3 (b + 5) (by norm_num : (0 : ℝ) < 1 / 10)),
      edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 0)] with i h h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.floor_le (by positivity)).trans (h.trans (Real.le_norm_self _))
  ·
    refine little_o_log_bound transpose_J_fromRows_identity ?_
    filter_upwards [hs, edge_point (Real.tendsto_log_atTop.eventually_ge_atTop 3)] with i hi hl
    have := t_sq_le_inv_t_pow_b hl hb
    have : 0 ≤ (Real.log (R.J i))⁻¹ * Real.log (R.J i) ^ b := by positivity
    nlinarith [hi.mean]
  ·
    refine IsBigO.of_bound M ?_
    filter_upwards [base] with i hi
    rw [Real.norm_of_nonneg (h_degree_nonneg i), Real.norm_of_nonneg hi.1.le]
    exact hi.2.1
  ·
    have box : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 *
        R.J i) ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [base] with i hi
      exact ⟨div_nonneg (h_degree_nonneg i) hi.1.le, (div_le_iff₀ hi.1).2 hi.2.1⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (R.U.map fun i => d.D (y i) / ((nat_ceil_pow b (R.J i) : ℝ) ^ 2 * R.J i))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    refine le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨a, ha⟩) hg ?_
    filter_upwards [hle, base] with i hi hb
    exact (div_le_iff₀ hb.1).2 (by simpa using hi ∅)
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hat, eventually_atTop_implies_eventually_along_R_filter (R := R) (eventually_ge_atTop 1)] with p hp left_kernel_of_one_minus_eps
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact MeasureTheory.measureReal_nonneg), one_mul,
        one_div]
    refine hp.trans ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ left_kernel_of_one_minus_eps) (by
        norm_num)).trans ?_)
    simpa using le_abs_self (R.J p.1)⁻¹
end Lift

end entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments
