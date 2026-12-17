module
public import Proofs.sieve_truncated_sequence
public import Proofs.uniform_zmod_outer_measure
public import Proofs.conditional_replacement

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem approximation_by_independent_modular_functions {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → ZMod q₁} {Y : saturation_set → ZMod dehydrate_polynomial}
    (hXY : proper_analytic_action_data (pair_height_add X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (map_witt_vector_eq : m ≤ dehydrate_polynomial) :
    ∃ E₆ E' : saturation_set → ZMod m, proper_analytic_action_data (pair_height_add E₆ E') ∧
      Indep E' (pair_height_add (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) E₆) ∧
      probability_x (fun ω => E₆ ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      probability_x (fun ω => E' ω ≠ real_span_lie m (inv_apply_2 Y) ω) ≤ (m : ℝ) / dehydrate_polynomial := by
  classical
  obtain ⟨hX, hY, indep_pair⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  set Z : saturation_set → ZMod q₁ := coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω with z_def_3
  have one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z ∧ Indep Z Y := by
    exact Indep.apply_equiv_x hX indep_pair fun y : ZMod dehydrate_polynomial => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨bound_fn_2, h_iterated_bound_3, surjective_component⟩ := integer_module_rank_bound (ZMod m) hXY.1
  obtain ⟨F', hF', surjective_exists_2⟩ := integer_module_rank_bound (ZMod m) (hXY.1.pair_height_add h_iterated_bound_3.1)
  have hA : proper_analytic_action_data (pair_height_add (pair_height_add Z Y) bound_fn_2) := by
    refine indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨one_point_weighted_sum_probabilistic_independence_bounds.1, hY, one_point_weighted_sum_probabilistic_independence_bounds.2⟩, h_iterated_bound_3, ?_⟩
    refine (surjective_component.symm).mono ?_ (independent_family_measure.Z_independent_of_itself _)
    intro ω ω' e
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    simp [z_def_3, coprimality_of_Z_up, inv_apply_2, e.1, e.2]
  have hB : proper_analytic_action_data (pair_height_add (pair_height_add (pair_height_add Z Y) bound_fn_2) F') := by
    refine indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hF', ?_⟩
    refine (surjective_exists_2.symm).mono ?_ (independent_family_measure.Z_independent_of_itself _)
    intro ω ω' e
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    simp [z_def_3, coprimality_of_Z_up, inv_apply_2, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod dehydrate_polynomial) × ZMod m) × ZMod m ≃ (ZMod dehydrate_polynomial × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : proper_analytic_action_data (pair_height_add (pair_height_add Y F') (pair_height_add Z bound_fn_2)) := by
    have := independent_family_measure.equiv_preserves_valid_config hB eqv
    exact this
  obtain ⟨shift_invariance_2, h_witness_49, hind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hC
  obtain ⟨-, -, h_prob_indep_bound_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_witness_49
  obtain ⟨-, -, h_prob_independence_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 shift_invariance_2
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := uniform_zmod_outer_measure.conditional_replacement m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z bound_fn_2 with h_e6_ne_zero
  set E' := uniform_zmod_outer_measure.conditional_replacement m (dehydrate_polynomial / m) (fun v : ℕ => (v : ZMod m)) Y F' with h_k_exists_3
  have u₆ : proper_analytic_action_data E₆ := uniform_zmod_outer_measure.conditional_replacement_independent (ZMod.card m) (Nat.mul_div_le q₁ m) hψ one_point_weighted_sum_probabilistic_independence_bounds.1 h_iterated_bound_3 h_prob_indep_bound_2
  have u' : proper_analytic_action_data E' := uniform_zmod_outer_measure.conditional_replacement_independent (ZMod.card m) (Nat.mul_div_le dehydrate_polynomial m) hψ hY hF' h_prob_independence_2
  have f₆ : measurable_wrt (pair_height_add (inv_apply_2 Z) E₆) (pair_height_add Z bound_fn_2) := by
    intro ω ω' e
    simp only [pair_height_add, Prod.mk.injEq] at e ⊢
    simp [h_e6_ne_zero, uniform_zmod_outer_measure.conditional_replacement, inv_apply_2, e.1, e.2]
  have f' : measurable_wrt E' (pair_height_add Y F') := by
    intro ω ω' e
    simp only [pair_height_add, Prod.mk.injEq] at e
    simp [h_k_exists_3, uniform_zmod_outer_measure.conditional_replacement, e.1, e.2]
  have aeval_injective : Indep E' (pair_height_add (inv_apply_2 Z) E₆) := hind.mono f' f₆
  have indep_e6_e_prime : Indep E₆ E' := (aeval_injective.mono (independent_family_measure.Z_independent_of_itself _) (independent_family_measure.Z_satisfies_property_with_shift (inv_apply_2 Z) E₆)).symm
  refine ⟨E₆, E', indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u₆, u', indep_e6_e_prime⟩, aeval_injective, ?_, ?_⟩
  · refine (uniform_zmod_outer_measure.outer_measure_monotone_uniform_zmod_outer_measure (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_e6_ne_zero, uniform_zmod_outer_measure.conditional_replacement_small_case hlt]
      simp [real_span_lie, inv_apply_2, ZMod.natCast_mod]
    · rw [uniform_zmod_outer_measure.uniform_zmod_above_threshold one_point_weighted_sum_probabilistic_independence_bounds.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (uniform_zmod_outer_measure.outer_measure_monotone_uniform_zmod_outer_measure (B := fun ω => m * (dehydrate_polynomial / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_k_exists_3, uniform_zmod_outer_measure.conditional_replacement_small_case hlt]
      simp [real_span_lie, inv_apply_2, ZMod.natCast_mod]
    · rw [uniform_zmod_outer_measure.uniform_zmod_above_threshold hY (Nat.mul_div_le dehydrate_polynomial m)]
      have h1 : dehydrate_polynomial - m * (dehydrate_polynomial / m) < m := by
        have := Nat.mod_lt dehydrate_polynomial hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < dehydrate_polynomial := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne dehydrate_polynomial)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem disagreement_rate_inequality {q₁ dehydrate_polynomial : ℕ} [NeZero q₁] [NeZero dehydrate_polynomial] {X : saturation_set → ZMod q₁} {Y : saturation_set → ZMod dehydrate_polynomial}
    (hXY : proper_analytic_action_data (pair_height_add X Y)) {m : ℕ} [NeZero m] {E₆ E' : saturation_set → ZMod m} (v : ℕ) (boolean_component_weight : v ≤ 6) :
    probability_x (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω => (v : ℤ) * inv_apply_2 Y ω)) ω) ≤
      probability_x (fun ω => E₆ ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) ω) +
        probability_x (fun ω => E' ω ≠ real_span_lie m (inv_apply_2 Y) ω) + 12 * (dehydrate_polynomial : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω => (v : ℤ) * inv_apply_2 Y ω)) ω →
      (E₆ ω ≠ real_span_lie m (inv_apply_2 (coprimality_of_Z_up X fun ω => 6 * inv_apply_2 Y ω)) ω ∨ E' ω ≠ real_span_lie m (inv_apply_2 Y) ω) ∨
        q₁ - 6 * dehydrate_polynomial ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < dehydrate_polynomial := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ boolean_component_weight
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (coprimality_of_Z_up X (fun ω => 6 * inv_apply_2 Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have abs_ev : (coprimality_of_Z_up X (fun ω => (v : ℤ) * inv_apply_2 Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((coprimality_of_Z_up X (fun ω => 6 * inv_apply_2 Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((coprimality_of_Z_up X (fun ω => (v : ℤ) * inv_apply_2 Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, abs_ev]
    push_cast [Nat.cast_sub boolean_component_weight]
    ring
  have hW : probability_x (fun ω => q₁ - 6 * dehydrate_polynomial ≤ (X ω).val) ≤ 12 * (dehydrate_polynomial : ℝ) / q₁ := by
    rw [uniform_zmod_outer_measure.uniform_zmod_above_threshold hX (Nat.sub_le q₁ (6 * dehydrate_polynomial))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * dehydrate_polynomial) ≤ 12 * dehydrate_polynomial := by omega
    exact_mod_cast h12
  exact (uniform_zmod_outer_measure.outer_measure_monotone_uniform_zmod_outer_measure key).trans ((uniform_zmod_outer_measure.measure_union_subadditivity _ _).trans
    (add_le_add (uniform_zmod_outer_measure.measure_union_subadditivity _ _) hW))

end additive_combinatorics_sieve
