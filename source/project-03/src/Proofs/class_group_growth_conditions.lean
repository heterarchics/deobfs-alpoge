import Proofs.ackermann_triple
import Proofs.constructible_set_curve_property

namespace bounded_height_framework.smooth_proper_integral_curve
open valuation_height_bounds_3.heights_valuations_kahler Module NumberField Polynomial

theorem class_group_and_unit_rank_properties {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) : transcendental_extension_with_trivial_residues_heights_valuations_kahler F C.field ∧
    C.genus_2 = valuation_height_bounds_3.heights_valuations_kahler.genus_2 F C.field ∧ ENat.card C.pointed_stalk_hom = (morphism_group F C.field).encard := by
  obtain ⟨h, triple_from_pair, -, e, -⟩ := feasible_set_def F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) triple_from_pair, ENat.card_congr e⟩

theorem growth_condition_implies_growth_condition2 {G : ℕ → ℕ} (h : fiber_count_bound_heights_valuations_kahler G) : bounded_sections_by_function G := fun F _ _ C two => by
  obtain ⟨to_multilinear_map, gen, card⟩ := class_group_and_unit_rank_properties C
  rw [gen] at two ⊢
  exact card ▸ h F _ to_multilinear_map two

theorem ackermann_shifted_growth : bounded_sections_by_function fun b => ack 11 (b + 5) := growth_condition_implies_growth_condition2 ackermann_triple_growth_bounds.ack11_shift_degree

end bounded_height_framework.smooth_proper_integral_curve
