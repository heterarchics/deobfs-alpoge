module
public import Proofs.mollifier_step_functions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure

variable {m : ℕ} [NeZero m]

theorem exceptional_set_density_prop.mono {τ τ' : ℝ} {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : exceptional_set_density_prop τ E V) (hτ : τ ≤ τ') : exceptional_set_density_prop τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem exceptional_set_density_prop.unit_interval_measure {τ : ℝ} {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : exceptional_set_density_prop τ E V) : uniform_random_variable E :=
  h.1

theorem exceptional_set_density_prop.disagreement_bound_field_sieve_construction {τ τ' : ℝ} {E E' : product_finite_type → ZMod m} {V : product_finite_type → ℤ} (h : exceptional_set_density_prop τ E V) (h' : exceptional_set_density_prop τ' E' V) :
    probability_x (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ slice_by_fixed_q m V ω} ∪ {ω | E' ω ≠ slice_by_fixed_q m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc probability_x (fun ω => E ω ≠ E' ω) = well_typed_assignment.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ well_typed_assignment.real ({ω | E ω ≠ slice_by_fixed_q m V ω} ∪ {ω | E' ω ≠ slice_by_fixed_q m V ω}) := measureReal_mono hsub
    _ ≤ well_typed_assignment.real {ω | E ω ≠ slice_by_fixed_q m V ω} + well_typed_assignment.real {ω | E' ω ≠ slice_by_fixed_q m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem v_mod_p_reduction {q : ℕ} [NeZero q] {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    ∃ E : product_finite_type → ZMod m, exceptional_set_density_prop ((m : ℝ) / q) E (lift_vec_to_O X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, h_subset_4⟩ := exists_independent_rename (ZMod m) hX.1
  have hXZ : Indep X Z := h_subset_4.symm
  set k := q / m with hk
  have final_assembly_result : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : product_finite_type → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have card_lt_bound : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have h_factorization_6 : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 final_assembly_result
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have prob_mismatch_bound_2 : probability_x (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [probability_of_preimage hX B, gl_index_type.probability_x, ZMod.card]
    congr 2
    convert card_lt_bound
  have h_twisted_map_bound : ∀ c : ZMod m, probability_x (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [probability_of_preimage hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), gl_index_type.probability_x, ZMod.card]
    congr 2
    convert h_factorization_6 c
  have hloc : Loc E := (hX.1.shifted_pair one_point_weighted_sum_probabilistic_independence_bounds.1).pair_relation_base fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      loc_event_measurable (hX.1.pair_relation_base (loc_composed_measurable X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := indep_prob_mul hXZ B (fun z => z = c)
    have hZc := one_point_weighted_sum_probabilistic_independence_bounds.2 c
    calc probability_x (fun ω => E ω = c) = well_typed_assignment.real {ω | E ω = c} := rfl
      _ = well_typed_assignment.real {ω | B (X ω) ∧ Z ω = c} + well_typed_assignment.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = probability_x (fun ω => B (X ω)) * probability_x (fun ω => Z ω = c) +
          probability_x (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [prob_mismatch_bound_2, hZc, h_twisted_map_bound c, ZMod.card, Nat.cast_sub final_assembly_result, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', slice_by_fixed_q, lift_vec_to_O, Int.cast_natCast]
    calc probability_x (fun ω => E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω) = well_typed_assignment.real {ω | E ω ≠ slice_by_fixed_q m (lift_vec_to_O X) ω} := rfl
      _ ≤ well_typed_assignment.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := prob_mismatch_bound_2
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end additive_combinatorics_sieve
