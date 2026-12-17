module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [CharZero F]

abbrev j_invariant_adjoin_field (W : WeierstrassCurve F) : IntermediateField ℚ F :=
  IntermediateField.adjoin ℚ {j_invariant_variant W}

noncomputable def curve_over_j_field (W : WeierstrassCurve F) : WeierstrassCurve (j_invariant_adjoin_field W) :=
  WeierstrassCurve.ofJNe0Or1728 ⟨j_invariant_variant W, IntermediateField.mem_adjoin_simple_self ℚ (j_invariant_variant W)⟩

private noncomputable abbrev j_invariant_element (W : WeierstrassCurve F) : j_invariant_adjoin_field W :=
  ⟨j_invariant_variant W, IntermediateField.mem_adjoin_simple_self ℚ (j_invariant_variant W)⟩

private lemma j_invariant_nonzero_in_adjoin {W : WeierstrassCurve F} (sieve_bound : j_invariant_variant W ≠ 0) : j_invariant_element W ≠ 0 := by
  intro h
  exact sieve_bound (congrArg Subtype.val h)

private lemma j_invariant_ne_1728_in_adjoin {W : WeierstrassCurve F} (hj₁ : j_invariant_variant W ≠ 1728) :
    j_invariant_element W - 1728 ≠ 0 := by
  intro h
  apply hj₁
  have h' := congrArg (algebraMap (j_invariant_adjoin_field W) F) h
  rwa [map_sub, map_ofNat, map_zero, sub_eq_zero] at h'

private lemma j_invariant_of_base_changed_curve {W : WeierstrassCurve F} (sieve_bound : j_invariant_variant W ≠ 0) (hj₁ : j_invariant_variant W ≠ 1728) :
    j_invariant_variant (curve_over_j_field W) = j_invariant_element W := by
  have h₀ := j_invariant_nonzero_in_adjoin sieve_bound
  have h₁ := j_invariant_ne_1728_in_adjoin hj₁
  rw [j_invariant_variant, curve_over_j_field, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
  field_simp

theorem base_changed_curve_nonsingular {W : WeierstrassCurve F} (sieve_bound : j_invariant_variant W ≠ 0) (hj₁ : j_invariant_variant W ≠ 1728) :
    (curve_over_j_field W).Δ ≠ 0 := by
  rw [curve_over_j_field, WeierstrassCurve.ofJNe0Or1728_Δ]
  exact mul_ne_zero (pow_ne_zero _ (j_invariant_nonzero_in_adjoin sieve_bound)) (pow_ne_zero _ (j_invariant_ne_1728_in_adjoin hj₁))

theorem j_invariant_maps_back {W : WeierstrassCurve F} (sieve_bound : j_invariant_variant W ≠ 0) (hj₁ : j_invariant_variant W ≠ 1728) :
    algebraMap (j_invariant_adjoin_field W) F (j_invariant_variant (curve_over_j_field W)) = j_invariant_variant W := by
  rw [j_invariant_of_base_changed_curve sieve_bound hj₁]
  rfl

theorem j_invariant_generates_adjoin {W : WeierstrassCurve F} (sieve_bound : j_invariant_variant W ≠ 0) (hj₁ : j_invariant_variant W ≠ 1728) :
    IntermediateField.adjoin ℚ {j_invariant_variant (curve_over_j_field W)} = (⊤ : IntermediateField ℚ (j_invariant_adjoin_field W)) := by
  apply IntermediateField.map_injective (j_invariant_adjoin_field W).val
  rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
    IntermediateField.fieldRange_val]
  have h : (j_invariant_adjoin_field W).val (j_invariant_variant (curve_over_j_field W)) = j_invariant_variant W := j_invariant_maps_back sieve_bound hj₁
  rw [h]

theorem j_field_finite_rank_bound [NumberField F] (W : WeierstrassCurve F) :
    finrank ℚ (j_invariant_adjoin_field W) ≤ finrank ℚ F :=
  Submodule.finrank_le (j_invariant_adjoin_field W).toSubalgebra.toSubmodule

end valuation_height_bounds_4.entropy_structure
