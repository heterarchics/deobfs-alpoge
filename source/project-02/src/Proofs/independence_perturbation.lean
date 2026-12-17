module

public import Proofs.tail_sum_weight

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality
open ultrafilter_growth_data

variable {R : ultrafilter_growth_data} {τ : Type} [Fintype τ]

theorem decay_preserved_under_scalar_mult {Y : indexed_integer_family_abbrev} {N N' : ℕ → ℝ} (h : R.equiv_structure Y N) {u : integer_sequences}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.equiv_structure (u • Y) N' := by
  refine negligible_vs_inverse_J.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem ratio_expression_property {Z : indexed_integer_family_abbrev} {V : τ → indexed_integer_family_abbrev} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.joint_independence Z V)
    (β : τ) : R.negligible_vs_inverse_J fun i => total_variation_distance (pair_type_of_A_F.map fun ω => (Z i ω, V β i ω)) ((pair_type_of_A_F.map (Z i)).prod (pair_type_of_A_F.map (V β i))) := by
  refine negligible_vs_inverse_J.mono h (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (pair_type_of_A_F.map fun ω => (Z i ω, fun α => V α i ω)) ((pair_type_of_A_F.map (Z i)).prod (pair_type_of_A_F.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_2 (l i)).prodMk (measurable_locally_constant_family (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_locally_constant_family (l' · i))] at this

theorem perturbation_preserves_independence {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.distribution_approximation Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_independence Z V) (u : integer_sequences) (β : τ) (hb : R.equiv_structure (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.distribution_approximation (Z + u • V β) z ∧ R.joint_independence (Z + u • V β) V :=
  perturbation_preserves_regularity h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem equivalence_preserves_independence {Z Z' : indexed_integer_family_abbrev} {z} (h : R.distribution_approximation Z z) (l : ∀ i, Loc (Z' i)) (e : R.disagreement_measure_negligible Z Z') :
    R.distribution_approximation Z' z :=
  indexed_family_independence.relation_preserved_under_equivalence h (fun _ => l) (locally_equal_implies_equal_in_law h.1 (fun _ => l) fun _ => e)

theorem addition_preserves_equivalence (V : indexed_integer_family_abbrev) {Z Z' : indexed_integer_family_abbrev} (e : R.disagreement_measure_negligible Z Z') : R.disagreement_measure_negligible (V + Z) (V + Z') :=
  negligible_vs_inverse_J.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem pair_independence_symmetry {X Y : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) : R.indexed_family_independence ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem joint_independence_from_marginals {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.distribution_approximation Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_independence Z V) (β : τ) {v} (frame_derivative_formula : R.distribution_approximation (V β) v) : R.indexed_family_independence ![Z, V β] ![z, v] :=
  entropy_asymptotic_bounds.pair_entropy_from_individual h frame_derivative_formula (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem iterated_exponential_decay_bound {u : integer_sequences} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1]
      with i h₁ h₂ left_kernel_of_one_minus_eps
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) left_kernel_of_one_minus_eps
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem weight_nonneg_row_update_decay (𝔭 : place_type_measure_minkowski_constructions) (i : ℕ) : 0 ≤ 𝔭.summand_weight i := by
  cases 𝔭 <;> simp [place_type_measure_minkowski_constructions.summand_weight]

noncomputable abbrev index_split_def (R : ultrafilter_growth_data) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem P_zero_lower_bound {i : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)

theorem two_J_sq_P_zero_ge_one {i : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (P_zero_lower_bound left_kernel_of_one_minus_eps)

theorem exp_log_two_J_sq_P_zero {i : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ R.J i) : Real.exp (index_split_def R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (two_J_sq_P_zero_ge_one left_kernel_of_one_minus_eps))

theorem log_J_ratio_tends_zero : Tendsto (fun i => index_split_def R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have nonvanishing_log_representation : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (ultrafilter_J_tendsto_atTop (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ nonvanishing_log_representation
  · filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i left_kernel_of_one_minus_eps
    exact div_nonneg (Real.log_nonneg (two_J_sq_P_zero_ge_one left_kernel_of_one_minus_eps)) (zero_le_one.trans left_kernel_of_one_minus_eps)
  · filter_upwards [ultrafilter_J_tendsto_atTop.eventually_ge_atTop 2] with i left_kernel_of_one_minus_eps
    have hJ1 : 1 ≤ R.J i := one_le_two.trans left_kernel_of_one_minus_eps
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (two_J_sq_P_zero_ge_one hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem add_log_shift_preserves_property {z : ℕ → ℝ} (h : R.sequence_growth_bounds z) (k : ℕ) : R.sequence_growth_bounds fun i => z i + k * index_split_def R i := by
  refine (characterize_by_limit ?_ h.limit_in_zero_two.2 ?_).1
  · filter_upwards [h.1, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (two_J_sq_P_zero_ge_one left_kernel_of_one_minus_eps))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.density_is_limit.add (log_J_ratio_tends_zero.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem finite_partition_membership (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) : (place_type_measure_minkowski_constructions.fin P).valid_encoding_structure_conditional_midpoint_protocol R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 1] with i hi left_kernel_of_one_minus_eps using (R.shifted_submodule_membership hi left_kernel_of_one_minus_eps).1.two_le
  · filter_upwards [hP, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 2] with i hi left_kernel_of_one_minus_eps
    have exp_nilpotent_intertiner : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((card_le_pow_self (place_type_measure_minkowski_constructions.fin P).u i : ℤ) : ℝ)| = P i := by simp [place_type_measure_minkowski_constructions.u]
      _ ≤ 2 * R.J i ^ 10 := (R.shifted_submodule_membership hi (one_le_two.trans     left_kernel_of_one_minus_eps)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact left_kernel_of_one_minus_eps.trans exp_nilpotent_intertiner
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem eventually_pow_le_exp_bound (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.shift_join i) {z : ℕ → ℝ} (hz : R.sequence_growth_bounds z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, ultrafilter_J_tendsto_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ultrafilter_J_tendsto_atTop).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz left_kernel_of_one_minus_eps nonvanishing_log_representation
  obtain ⟨hprime, -, bound_monotone_exponent, -⟩ := R.shifted_submodule_membership hi (one_le_two.trans left_kernel_of_one_minus_eps)
  have hpos : 0 < R.J i := two_pos.trans_le left_kernel_of_one_minus_eps
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact bound_monotone_exponent.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right nonvanishing_log_representation (Real.log_nonneg (one_le_two.trans left_kernel_of_one_minus_eps)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def derivation_quotient_rule_derivation_quotient_extension (Q : ℕ → ℕ) (X X₂ : indexed_integer_family_abbrev) : indexed_integer_family_abbrev := fun i ω => (X₂ i ω - X i ω) / Q i

theorem scaled_difference_is_loc (Q : ℕ → ℕ) {X X₂ : indexed_integer_family_abbrev} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (derivation_quotient_rule_derivation_quotient_extension Q X X₂ i) :=
  ((l i).prod_mk_2 (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem add_scaled_difference_relation {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.sub_module_monotone_structure Q X X₂) : R.disagreement_measure_negligible X₂ (X + card_le_pow_self Q • derivation_quotient_rule_derivation_quotient_extension Q X X₂) := by
  refine negligible_vs_inverse_J.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem scaled_difference_dominated_by_N (Q : ℕ → ℕ) {X X₂ : indexed_integer_family_abbrev} {z} (h : R.distribution_approximation X z) (h₂ : R.distribution_approximation X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.equiv_structure (derivation_quotient_rule_derivation_quotient_extension Q X X₂) N := by
  refine negligible_vs_inverse_J.mono' (negligible_vs_inverse_J.add h.restrict_2 h₂.restrict_2) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(derivation_quotient_rule_derivation_quotient_extension Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(derivation_quotient_rule_derivation_quotient_extension Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality
