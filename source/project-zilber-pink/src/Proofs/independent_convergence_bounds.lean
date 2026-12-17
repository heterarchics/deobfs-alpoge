module

public import Proofs.tail_sum_minkowski

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality
open ultrafilter_growth_data

variable {R : ultrafilter_growth_data} {τ : Type} [Fintype τ]

theorem bounded_scalar_preserves_relation {Y : indexed_integer_family_abbrev} {N N' : ℕ → ℝ} (h : R.morphism_structure Y N) {u : integer_sequences}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.morphism_structure (u • Y) N' := by
  refine negligible_vs_inverse_J.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω (hω : N' i < _) => ?_
  simp only [smul_apply_pointwise, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

theorem joint_locality_from_independent {Z : indexed_integer_family_abbrev} {V : τ → indexed_integer_family_abbrev} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i))
    (h : R.joint_independence Z V) (β : τ) :
    R.negligible_vs_inverse_J fun i =>
      trace_sequence (e7_structure.map fun ω => (Z i ω, V β i ω)) ((e7_structure.map (Z i)).prod (e7_structure.map (V β i))) := by
  refine negligible_vs_inverse_J.mono h (fun _ => divergence_nonneg_measure_minkowski_constructions _ _) fun i => ?_
  have hV := measurable_indexed_local_process (l' · i)
  have key := total_variation_map_leq (e7_structure.map fun ω => (Z i ω, fun α => V α i ω))
    ((e7_structure.map (Z i)).prod (e7_structure.map fun ω α => V α i ω)) (Prod.map id fun x : τ → ℤ => x β)
  rw [Measure.map_map Measurable.of_discrete ((loc_implies_measurable_measure_minkowski_constructions_3 (l i)).prodMk hV),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete hV] at key
  exact key

theorem perturbation_preserves_convergence_and_independence {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_independence Z V) (u : integer_sequences) (β : τ)
    (hb : R.morphism_structure (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.equidistribution_bound_probabilistic_independence_bounds (Z + u • V β) z ∧ R.joint_independence (Z + u • V β) V :=
  add_function_preserves_regularity h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem equivalence_preserves_convergence {Z Z' : indexed_integer_family_abbrev} {z} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) (l : ∀ i, Loc (Z' i))
    (e : R.disagreement_measure_negligible Z Z') : R.equidistribution_bound_probabilistic_independence_bounds Z' z :=
  indexed_family_independence.transfer_ultrafilter_limit_independence h (fun _ => l) (of_ultrafilter_limit_independence h.1 (fun _ => l) fun _ => e)

theorem add_preserves_equivalence (V : indexed_integer_family_abbrev) {Z Z' : indexed_integer_family_abbrev} (e : R.disagreement_measure_negligible Z Z') : R.disagreement_measure_negligible (V + Z) (V + Z') := by
  simpa only [disagreement_measure_negligible, Pi.add_apply, ne_eq, add_right_inj] using e

theorem pair_relation_symmetric {X Y : indexed_integer_family_abbrev} {x y} (h : R.indexed_family_independence ![X, Y] ![x, y]) :
    R.indexed_family_independence ![Y, X] ![y, x] := by
  convert h.comp (Equiv.swap (0 : Fin 2) 1).toEmbedding using 1 <;>
    funext j <;> fin_cases j <;> rfl

theorem joint_convergence_of_independent {Z : indexed_integer_family_abbrev} {z} {V : τ → indexed_integer_family_abbrev} (h : R.equidistribution_bound_probabilistic_independence_bounds Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.joint_independence Z V) (β : τ) {v} (boolean_component_weight : R.equidistribution_bound_probabilistic_independence_bounds (V β) v) : R.indexed_family_independence ![Z, V β] ![z, v] := by
  have ho := indexed_family_independence.option boolean_component_weight h (hi.comp (h.1 ()) l fun (_ : Unit) _ x => x β)
  let e : Fin 2 ↪ Option Unit :=
    ⟨![none, some ()], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert ho.comp e using 1 <;> funext j <;> fin_cases j <;> rfl

theorem poly_times_exp_bounded {u : integer_sequences} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  have step : ∀ k ≤ r, ∀ᶠ i in (R.U : Filter ℕ),
      (u i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
    intro k
    induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => by simp
    | succ k ih =>
      intro hk
      filter_upwards [ih (by omega), h k (by omega), tendsto_R_J_atTop.eventually_ge_atTop 1]
        with i a b left_kernel_of_one_minus_eps
      have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
      have hx : (u i : ℝ) * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) :=
        (le_mul_of_one_le_left (by positivity) left_kernel_of_one_minus_eps).trans (by simpa only [mul_assoc] using b)
      calc (u i : ℝ) ^ (k + 1) * Real.exp (z (k + 1) i)
          = (u i : ℝ) ^ k * ((u i : ℝ) * Real.exp (z (k + 1) i)) := by ring
        _ ≤ (u i : ℝ) ^ k * Real.exp (z k i) := by gcongr
        _ ≤ _ := a
  filter_upwards [step r le_rfl] with i hi
  have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
  simpa [Pi.pow_apply, abs_pow, abs_of_nonneg hu'] using hi

theorem sequence_nonneg_row_update_decay (𝔭 : transcendental_witness) (i : ℕ) : 0 ≤ 𝔭.summand_weight i := by
  cases 𝔭 <;> simp [transcendental_witness.summand_weight, ring_hom_agreement_on_vanishing_elements]

noncomputable abbrev enumerate_inl_index (R : ultrafilter_growth_data) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem P0_lower_bound {i : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i :=
  (one_le_pow₀ left_kernel_of_one_minus_eps).trans (Nat.le_ceil _)

theorem two_J_sq_P0_lower_bound {i : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i := by
  have h₁ := P0_lower_bound left_kernel_of_one_minus_eps
  have h₂ : 1 ≤ R.J i ^ 2 := one_le_pow₀ left_kernel_of_one_minus_eps
  nlinarith

theorem exp_of_identity {i : ℕ} (left_kernel_of_one_minus_eps : 1 ≤ R.J i) : Real.exp (enumerate_inl_index R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (by linarith [two_J_sq_P0_lower_bound left_kernel_of_one_minus_eps])

theorem over_J_tends_zero : Tendsto (fun i => enumerate_inl_index R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have nonvanishing_log_representation := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_R_J_atTop (R := R))).const_mul 13
  rw [mul_zero] at nonvanishing_log_representation
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nonvanishing_log_representation ?_ ?_ <;>
    filter_upwards [tendsto_R_J_atTop.eventually_ge_atTop 4] with i left_kernel_of_one_minus_eps
  · exact div_nonneg (Real.log_nonneg (two_J_sq_P0_lower_bound (by linarith))) (by linarith)
  have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R.J i ^ 10 by positivity)
    have := one_le_pow₀ (n := 10) (show 1 ≤ R.J i by linarith)
    unfold ultrafilter_growth_data.P₀
    linarith
  have hle : enumerate_inl_index R i ≤ Real.log (R.J i ^ 13) := Real.log_le_log
    (by linarith [two_J_sq_P0_lower_bound (R := R) (i := i) (by linarith)])
    (by nlinarith [pow_pos (show 0 < R.J i by linarith) 12])
  rw [Real.log_pow] at hle
  simp only [Function.comp_apply, id, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

theorem add_multiple_of {z : ℕ → ℝ} (h : R.sequence_growth_bounds z) (k : ℕ) :
    R.sequence_growth_bounds fun i => z i + k * enumerate_inl_index R i := by
  obtain ⟨h0, c, hc, h1⟩ := h
  have ht := (over_J_tends_zero (R := R)).const_mul (k : ℝ)
  rw [mul_zero] at ht
  refine ⟨?_, (c + 2) / 2, by linarith, ?_⟩ <;>
    filter_upwards [h0, h1, tendsto_R_J_atTop.eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 - c) / 2 by linarith))] with i a b left_kernel_of_one_minus_eps d
  · have := Real.log_nonneg (two_J_sq_P0_lower_bound left_kernel_of_one_minus_eps)
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at d
  nlinarith

variable {P : ℕ → ℕ}

private theorem prime_power_bound_inductive_step_and_zeta_orthogonality {i p : ℕ} (hp : p ∈ R.holds_for_small_eta i) (left_kernel_of_one_minus_eps : 2 ≤ R.J i) :
    (p : ℝ) ≤ R.J i ^ 11 := by
  nlinarith [(R.shifted_submodule_membership hp (by linarith)).2.2.1, pow_pos (show 0 < R.J i by linarith) 10]

theorem fin_seq_membership (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) : (transcendental_witness.fin P).base_change_data R := by
  refine ⟨hP.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h => by cases h⟩
  filter_upwards [hP, tendsto_R_J_atTop.eventually_ge_atTop 2] with i hi left_kernel_of_one_minus_eps
  rw [show (11 : ℝ) * R.J i = ((11 : ℕ) : ℝ) * R.J i by norm_num, Real.exp_nat_mul]
  simp only [ring_hom_agreement_on_vanishing_elements, transcendental_witness.u, Int.cast_natCast, Nat.abs_cast]
  exact (prime_power_bound_inductive_step_and_zeta_orthogonality hi left_kernel_of_one_minus_eps).trans (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (R.J i)]) 11)

theorem power_exp_bound_inductive_step_and_zeta_orthogonality (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.holds_for_small_eta i) {z : ℕ → ℝ}
    (hz : R.sequence_growth_bounds z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_R_J_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_R_J_atTop).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)]
    with i hi exists_orthogonal_nilpotent_element left_kernel_of_one_minus_eps (hL : _ ≤ Real.log (R.J i))
  refine ⟨Nat.one_le_pow _ _ (Finset.mem_filter.1 hi).2.pos, ?_⟩
  calc R.J i * ((P i ^ r : ℕ) : ℝ) ≤ R.J i * (R.J i ^ 11) ^ r := by
        push_cast; gcongr; exact prime_power_bound_inductive_step_and_zeta_orthogonality hi left_kernel_of_one_minus_eps
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 (by
        nlinarith [show R.log_J_squared i = Real.log (R.J i) ^ 2 from rfl,
          Real.log_nonneg (by linarith : (1 : ℝ) ≤ R.J i)])

def ratio_in_torus (Q : ℕ → ℕ) (X X₂ : indexed_integer_family_abbrev) : indexed_integer_family_abbrev := fun i ω => (X₂ i ω - X i ω) / Q i

theorem locality_of_difference_construction (Q : ℕ → ℕ) {X X₂ : indexed_integer_family_abbrev} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (ratio_in_torus Q X X₂ i) :=
  ((l₂ i).pair_height_add (l i)).comp fun p => (p.1 - p.2) / (Q i : ℤ)

theorem shift_relation_preservation {Q : ℕ → ℕ} {X X₂ : indexed_integer_family_abbrev} (h : R.SubmoduleRelation Q X X₂) :
    R.disagreement_measure_negligible X₂ (X + ring_hom_agreement_on_vanishing_elements Q • ratio_in_torus Q X X₂) := by
  refine negligible_vs_inverse_J.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  simp only [Pi.add_apply, smul_apply_pointwise, ratio_in_torus, ring_hom_agreement_on_vanishing_elements, Int.mul_ediv_cancel' hc.dvd]
  ring

theorem difference_norm_bound (Q : ℕ → ℕ) {X X₂ : indexed_integer_family_abbrev} {z} (h : R.equidistribution_bound_probabilistic_independence_bounds X z) (h₂ : R.equidistribution_bound_probabilistic_independence_bounds X₂ z)
    {N : ℕ → ℝ} (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) :
    R.morphism_structure (ratio_in_torus Q X X₂) N := by
  refine negligible_vs_inverse_J.mono' (h.congr_ae_exp.add h₂.congr_ae_exp) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
  have hq : |ratio_in_torus Q X X₂ i ω| ≤ |X₂ i ω| + |X i ω| :=
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  have hq' : |(ratio_in_torus Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ)| + |(X i ω : ℝ)| := by exact_mod_cast hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

end entropy_decomposition_determinant.measure_minkowski_constructions.inductive_step_and_zeta_orthogonality
