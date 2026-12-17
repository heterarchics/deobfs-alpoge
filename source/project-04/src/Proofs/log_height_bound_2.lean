module
public import Proofs.weierstrass_torsion_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open diophantine_approximation_height_bounds Real Module NumberField

namespace field_embedding_height_bound

noncomputable def affine_point_map_to_complex (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem intermediate_field_embedding_coercion_commutes (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) (x : L) :
    affine_point_map_to_complex L x = ((x : hypothesis_bundle_discriminant_height_main) : ℂ) := rfl

theorem poslog_bounded_by_log_height {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end field_embedding_height_bound

open field_embedding_height_bound in
theorem log_height_bound_conjecture_weierstrass_torsion_height_bounds_3 : field_embedding_height_bound := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have h_approx_bound_12 : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [h_approx_bound_12, ← posLog_eq_log_max_one (norm_nonneg _), ← intermediate_field_embedding_coercion_commutes,
    ← InfinitePlace.apply (affine_point_map_to_complex L) x]
  exact poslog_bounded_by_log_height _ x

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
