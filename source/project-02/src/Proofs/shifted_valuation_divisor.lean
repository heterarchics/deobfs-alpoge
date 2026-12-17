import Proofs.shifted_valuation_identities

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.shifted_valuation_divisor
open valuation_derivation_degree.V IntermediateField Module

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [transcendence_cone_data k F]

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem positive_part_of_divisor (D : valuation_finsupp_type k F) (P : place_type_measure_minkowski_constructions k F) : D⁺ P = max (D P) 0 := by
  show (D ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem negative_part_of_divisor (D : valuation_finsupp_type k F) (P : place_type_measure_minkowski_constructions k F) : D⁻ P = max (-D P) 0 := by
  show ((-D) ⊔ 0) P = _
  rw [Finsupp.sup_apply]
  rfl

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem valuation_invariant_under_constant_shift_shifted_valuation_divisor {x : F} {P : place_type_measure_minkowski_constructions k F} (h : 1 < P.1 x) (a : k) : P.to_fin_conversion (x - algebraMap k F a) = P.to_fin_conversion x := by
  have c : P.1 (-algebraMap k F a) < P.1 x := by rw [Valuation.map_neg]; exact (valuation_unit_bound_valuation_derivation_degree P a).trans_lt h
  simp only [place_type_measure_minkowski_constructions.to_fin_conversion, sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ c]

omit [CharZero k] in
theorem eval_vanishes_at_shifted_root {x : F} {P : place_type_measure_minkowski_constructions k F} (h : P.1 x ≤ 1) {a : k} (ha : P.ev x ≠ a) :
    P.to_fin_conversion (x - algebraMap k F a) = 0 := by
  have e : x - algebraMap k F a = (x - algebraMap k F (P.ev x)) + algebraMap k F (P.ev x - a) := by
    rw [map_sub]; ring
  have one : P.1 (algebraMap k F (P.ev x - a)) = 1 := P.2.2 _ (sub_ne_zero.2 ha)
  have lt : P.1 (x - algebraMap k F (P.ev x)) < P.1 (algebraMap k F (P.ev x - a)) := by rw [one]; exact P.valuation_sub_algebra_map_lt_one h
  rw [place_type_measure_minkowski_constructions.to_fin_conversion, e, Valuation.map_add_eq_of_lt_right _ lt, one]
  simp

omit [CharZero k] in
theorem positive_for_transcendental {x : F} (tr : Transcendental k x) {P : place_type_measure_minkowski_constructions k F} (h : P.1 x ≤ 1) : 0 < shifted_valuation_shifted_valuation_divisor x P := by
  have residual_vector : x - algebraMap k F (P.ev x) ≠ 0 := fun e =>
    tr (by rw [sub_eq_zero] at e; rw [e]; exact isAlgebraic_algebraMap _)
  exact (P.valuation_of_over_prime_positive residual_vector).2 (P.valuation_sub_algebra_map_lt_one h)

omit [CharZero k] in
theorem decomposition_formula_shifted_valuation_divisor {x : F} (tr : Transcendental k x) (T : Finset k) (P : place_type_measure_minkowski_constructions k F) (hP : 1 < P.1 x ∨ P.ev x ∈ T) :
    shifted_valuation_shifted_valuation_divisor x P = ∑ a ∈ T, (monomial_weight k (x - algebraMap k F a))⁺ P - (monomial_weight k x)⁻ P := by
  simp only [positive_part_of_divisor, negative_part_of_divisor, valuation_of_element]
  rcases le_or_gt (P.1 x) 1 with h | h
  · have hT : P.ev x ∈ T := hP.resolve_left (not_lt.2 h)
    rw [Finset.sum_eq_single (P.ev x) (fun b _ hb => by rw [eval_vanishes_at_shifted_root h (Ne.symm hb)]; simp)
      (fun h' => absurd hT h')]
    have h1 : 0 ≤ P.to_fin_conversion x := (P.valuation_le_one_implies_int_val_nonneg x).2 h
    have h2 := positive_for_transcendental tr h
    rw [shifted_valuation_shifted_valuation_divisor] at h2 ⊢
    rw [max_eq_left h2.le, max_eq_right (by omega)]
    ring
  · have h1 : P.to_fin_conversion x < 0 := lt_of_not_ge fun c => (not_le.2 h) ((P.valuation_le_one_implies_int_val_nonneg x).1 c)
    rw [Finset.sum_eq_zero (fun b _ => by rw [valuation_invariant_under_constant_shift_shifted_valuation_divisor h]; exact max_eq_right h1.le), shifted_valuation_shifted_valuation_divisor, P.ev_eq_zero_of_val_gt_one h,
      map_zero, sub_zero, max_eq_left (by omega)]
    ring

omit [CharZero k] in
theorem shifted_polynomial_support_subset {x : F} (T : Finset k) (A : Finset (place_type_measure_minkowski_constructions k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T)
    {a : k} (ha : a ∈ T) : (monomial_weight k (x - algebraMap k F a))⁺.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, positive_part_of_divisor, valuation_of_element, eval_vanishes_at_shifted_root c.1 (fun e => c.2 (e ▸ ha))] at hP
  simp at hP

omit [CharZero k] in
theorem base_polynomial_support_subset {x : F} (T : Finset k) (A : Finset (place_type_measure_minkowski_constructions k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    (monomial_weight k x)⁻.support ⊆ A := fun P hP => by
  by_contra c
  rw [hA, not_or, not_lt] at c
  rw [Finsupp.mem_support_iff, negative_part_of_divisor, valuation_of_element, max_eq_right (by linarith [(P.valuation_le_one_implies_int_val_nonneg x).2 c.1])] at hP
  exact hP rfl

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem degree_as_sum_over_support_shifted_valuation_divisor {D : valuation_finsupp_type k F} {A : Finset (place_type_measure_minkowski_constructions k F)} (h : D.support ⊆ A) : D.degree = ∑ P ∈ A, D P :=
  (Finsupp.degree_apply D).trans (Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.1 hP)

omit [IsAlgClosed k] [CharZero k] [transcendence_cone_data k F] in
theorem adjoin_shift_invariance (x : F) (a : k) : k⟮x - algebraMap k F a⟯ = k⟮x⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
  · rw [adjoin_simple_le_iff]
    have := add_mem (mem_adjoin_simple_self k (x - algebraMap k F a))
      (IntermediateField.algebraMap_mem k⟮x - algebraMap k F a⟯ a)
    rwa [sub_add_cancel] at this

theorem derivation_degree_sum_formula {x : F} (tr : Transcendental k x) {d : Derivation k F F} (hd : d ≠ 0) (hx : d x = 1) {C : valuation_finsupp_type k F}
    (hC : derivation_valuation_condition_valuation_derivation_degree d C) (T : Finset k) (A : Finset (place_type_measure_minkowski_constructions k F)) (hA : ∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) :
    ∑ P ∈ A, C P = finrank k⟮x⟯ F * ((T.card : ℤ) - 1) - A.card := by
  have r_component : ∀ a : k, Transcendental k (x - algebraMap k F a) := fun a c =>
    tr (by simpa using c.add (isAlgebraic_algebraMap (R := k) (A := F) a))
  have e1 : ∑ P ∈ A, C P = ∑ P ∈ A, (shifted_valuation_shifted_valuation_divisor x P - 1) := Finset.sum_congr rfl fun P _ => transcendental_valuation_identity hd hx tr hC P
  have e2 : ∑ P ∈ A, shifted_valuation_shifted_valuation_divisor x P = ∑ P ∈ A, (∑ a ∈ T, (monomial_weight k (x - algebraMap k F a))⁺ P - (monomial_weight k x)⁻ P) :=
    Finset.sum_congr rfl fun P hP => decomposition_formula_shifted_valuation_divisor tr T P ((hA P).1 hP)
  have eval_one_neg_three_sum_twelve : ∀ a ∈ T, ∑ P ∈ A, (monomial_weight k (x - algebraMap k F a))⁺ P = finrank k⟮x⟯ F := fun a ha => by
    rw [← degree_as_sum_over_support_shifted_valuation_divisor (shifted_polynomial_support_subset T A hA ha), transcendental_positive_degree (r_component a), adjoin_shift_invariance]
  have eval_one_plus_three_sum_twelve : ∑ P ∈ A, (monomial_weight k x)⁻ P = finrank k⟮x⟯ F := by rw [← degree_as_sum_over_support_shifted_valuation_divisor (base_polynomial_support_subset T A hA), transcendental_negative_degree tr]
  rw [e1, Finset.sum_sub_distrib, e2, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_congr rfl eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve]
  simp
  ring

end bounded_height_framework.filter_structure_shift_lift_convexity.shifted_valuation_divisor
