module

public import Proofs.measurable_weight_convexity
public import Proofs.scaled_power_increment_density

@[expose] public section

open scoped ENNReal

noncomputable section

namespace entropy_decomposition_determinant.translated_relation_scaled_measure
open ring_like_structure_on_relation scaled_increment_density

variable {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {S S' B : T.Sub ι} {φ : ℝ}

theorem scaled_rel_finite (ho : S ≤ T.o.pow ι) (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel S (T.holds_for_small_eta φ X) ≠ ∞ :=
  ne_top_of_le_ne_top (rel_finite_for_pow_element ho hφ) (T.rel_antitone_right_submodule_relation_properties S le_sup_right)

theorem rel_triangle_inequality_translated_relation_scaled_measure_3 (φ : ℝ) (X Y Z : T.Sub ι) :
    T.rel X (T.holds_for_small_eta φ Z) ≤ T.rel X (T.holds_for_small_eta φ Y) + T.rel Y (T.holds_for_small_eta φ Z) :=
  (T.rel_triangle_ineq X (T.holds_for_small_eta φ Y) _).trans_eq <| by
    rw [show T.holds_for_small_eta φ Y = _ ⊔ Y from sup_comm Y _, T.rel_sup_of_le_right (C := T.holds_for_small_eta φ Z) le_sup_right]

theorem rel_subadditivity_bound (B S S' X : T.Sub ι) :
    T.rel B X ≤ T.rel S X + T.rel S' X + T.rel B (S ⊔ S') :=
  ((T.rel_triangle_ineq B (S ⊔ S') X).trans (add_le_add le_rfl
    (le_self_add.trans (T.rel_sup_add_inf_le_add S S' X)))).trans_eq (add_comm _ _)

private theorem rel_subadditive_meet (X Y Y' : T.Sub ι) :
    T.rel X (Y ⊓ Y') ≤ T.rel X Y + T.rel X Y' :=
  (T.rel_triangle_ineq X (X ⊓ Y) _).trans
    (add_le_add (T.rel_inf_eq_rel X Y).le (inf_comm Y Y' ▸ T.rel_meet_contract X Y' Y))

private theorem rel_of_scaled_power (h : T.is_admissible_sub S) (hφ : 0 ≤ φ) :
    T.rel S (T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι)) = ENNReal.ofReal (φ * T.rank_in_subset S) :=
  (rel_invariance_under_scaling_scaled_increment_density_3 h hφ).trans (rel_scaling_formula h hφ)

private theorem scaled_measure_nonneg (hφ : 0 ≤ φ) (S : T.Sub ι) : 0 ≤ φ * T.rank_in_subset S :=
  mul_nonneg hφ ENNReal.toReal_nonneg

private theorem rel_meet_scaled_bound (h : T.is_admissible_sub S) (h' : T.is_admissible_sub S') (hB : T.is_admissible_sub B)
    (rk : T.rank_in_subset B + T.rank_in_subset (S ⊓ S') = T.rank_in_subset S + T.rank_in_subset S') (hφ : 0 ≤ φ) :
    T.rel (T.holds_for_small_eta φ S ⊓ T.holds_for_small_eta φ S') (T.holds_for_small_eta φ (S ⊓ S')) ≤ T.rel B (S ⊔ S') := by
  unfold ring_like_structure_on_relation.holds_for_small_eta
  have hW := T.rel_add (le_sup_right : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ≤ S ⊓ S' ⊔ _)
    (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have hm := T.rel_modular_identity_submodule_relation_properties (le_sup_right : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ≤ S ⊔ _)
    (le_sup_right : T.nat_poly_bound_growth_bound_predicates φ (T.o.pow ι) ≤ S' ⊔ _)
  rw [T.rel_sup_right_eq_submodule_relation_properties, T.rel_sup_right_eq_submodule_relation_properties, sup_idem, inf_idem, ← sup_sup_distrib_right,
    T.rel_sup_right_eq_submodule_relation_properties, hW, T.rel_sup_right_eq_submodule_relation_properties] at hm
  refine (ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2
    ⟨rel_finite_for_pow_element (sup_le h.2.1 h'.2.1) hφ, rel_finite_for_pow_element (h.good_map_inter h').2.1 hφ⟩)).1 ?_
  rw [add_left_comm, ← hm, rel_of_scaled_power h hφ, rel_of_scaled_power h' hφ,
    ← ENNReal.ofReal_add (scaled_measure_nonneg hφ _) (scaled_measure_nonneg hφ _), ← mul_add, ← rk, mul_add,
    ENNReal.ofReal_add (scaled_measure_nonneg hφ _) (scaled_measure_nonneg hφ _), ← rel_of_scaled_power hB hφ,
    ← rel_of_scaled_power (h.good_map_inter h') hφ]
  exact (add_le_add (T.rel_triangle_ineq B (S ⊔ S') _) le_rfl).trans_eq (add_assoc _ _ _)

theorem rel_scaled_meet_subadditive_translated_relation_scaled_measure_3 (h : T.is_admissible_sub S) (h' : T.is_admissible_sub S') (hB : T.is_admissible_sub B)
    (rk : T.rank_in_subset B + T.rank_in_subset (S ⊓ S') = T.rank_in_subset S + T.rank_in_subset S') (hφ : 0 ≤ φ) (X : T.Sub ι) :
    T.rel X (T.holds_for_small_eta φ (S ⊓ S')) ≤
      T.rel X (T.holds_for_small_eta φ S) + T.rel X (T.holds_for_small_eta φ S') + T.rel B (S ⊔ S') :=
  (T.rel_triangle_ineq X (T.holds_for_small_eta φ S ⊓ T.holds_for_small_eta φ S') _).trans
    (add_le_add (rel_subadditive_meet _ _ _) (rel_meet_scaled_bound h h' hB rk hφ))

theorem rel_scaled_lower_bound (h' : T.is_admissible_sub S') (hB : T.is_admissible_sub B) (le : S' ≤ B) (hφ : 0 ≤ φ) (S : T.Sub ι) :
    ENNReal.ofReal (φ * (T.rank_in_subset B - T.rank_in_subset S')) ≤ T.rel S (T.holds_for_small_eta φ S') + T.rel B (S ⊔ S') := by
  have e := rel_split_le le φ
  rw [rel_of_scaled_power hB hφ, rel_of_scaled_power h' hφ] at e
  rw [mul_sub, ENNReal.ofReal_sub _ (scaled_measure_nonneg hφ _), tsub_le_iff_right, e]
  refine add_le_add ((T.rel_triangle_ineq B (S ⊔ S') _).trans_eq ?_) le_rfl
  rw [sup_comm S S', T.rel_sup_of_le_right (C := T.holds_for_small_eta φ S') le_sup_left, add_comm]

end entropy_decomposition_determinant.translated_relation_scaled_measure
