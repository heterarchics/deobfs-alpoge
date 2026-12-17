module
public import Proofs.minpoly_height_transfer
public import Proofs.coefficient_height_bounds
public import Proofs.monic_splits_linear_factors
public import Proofs.infinite_place_embedding_sum
public import Proofs.finite_place_log_sup_sum
public import Proofs.log_height_scaling
public import Proofs.height_scaling_result

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds NumberField Height Polynomial Module

private theorem height_preserved_under_ring_hom_height_bounds_transfer {F₀ F : Type} [Field F₀] [NumberField F₀] [Field F] [NumberField F] (f : F₀ →+* F)
    (x : F₀) : ht (f x) = ht x := by
  let := f.toAlgebra
  have hmul : finrank ℚ F₀ * finrank F₀ F = finrank ℚ F := Module.finrank_mul_finrank ℚ F₀ F
  have h := bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.frame_height_fundamental.logHeight_scales_by_finite_rank
    (bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.log_height_scaling_main_implication_frame_height_scaling_2 bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.infinite_place_sum_scaling_holds
      bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.finite_place_log_sup_sum_equals_frank_multiple) F₀ F x
  have h0 : (0 : ℝ) < finrank F₀ F := by exact_mod_cast Module.finrank_pos
  have h1 : (0 : ℝ) < finrank ℚ F₀ := by exact_mod_cast Module.finrank_pos
  unfold ht
  change logHeight₁ (algebraMap F₀ F x) / _ = _
  rw [h, ← hmul]
  push_cast
  field_simp

private theorem height_preserved_under_conjugate_root {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (x : F) {r : L} (hr : aeval r (minpoly ℚ x) = 0) : ht r = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hmem : r ∈ (minpoly ℚ x).aroots L := mem_aroots.mpr ⟨minpoly.ne_zero hx, hr⟩
  set φ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hx).symm ⟨r, hmem⟩
  have hφ : φ (IntermediateField.AdjoinSimple.gen ℚ x) = r :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hx ⟨r, hmem⟩
  have h1 := height_preserved_under_ring_hom_height_bounds_transfer φ.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  have h2 := height_preserved_under_ring_hom_height_bounds_transfer (IntermediateField.adjoin ℚ ({x} : Set F)).val.toRingHom (IntermediateField.AdjoinSimple.gen ℚ x)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ] at h1
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val,
    IntermediateField.AdjoinSimple.coe_gen] at h2
  rw [h1, h2]

theorem minpoly_coefficient_height_bound_height_bounds_transfer : minpoly_coeff_height_bound_height_bounds_transfer := by
  intro F _ _ x k
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  set p := minpoly ℚ x with hp
  obtain ⟨L, _, _, hA, e, -, is_unit_preserved_under_ring_map⟩ :=
    bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.frame_instance_frame_height_scaling ℚ p (minpoly.monic hx) (Algebra.IsSeparable.isSeparable ℚ x)
  obtain rfl : hA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have bounded_integral_power_and_root : ∀ j, ht (e j) = ht x := fun j => by
    refine height_preserved_under_conjugate_root x ?_
    rw [aeval_def, eval₂_eq_eval_map, ← hp, is_unit_preserved_under_ring_map, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hcoeff : algebraMap ℚ L (p.coeff k) = (∏ j, (X - C (e j))).coeff k := by
    rw [← is_unit_preserved_under_ring_map, coeff_map]
  have hL : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hL' : (finrank ℚ L : ℝ) ≠ 0 := hL.ne'
  have nonvanishing_log_representation : ∀ y : L, logHeight₁ y = finrank ℚ L * ht y := fun y => by
    unfold ht; field_simp
  have hbound := bounded_height_framework.height_bound_conjectures.Frame.measure_minkowski_constructions.coefficient_height_bound_frame_height_scaling_3 L e k
  rw [← hcoeff, nonvanishing_log_representation] at hbound
  simp only [nonvanishing_log_representation, bounded_integral_power_and_root, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hbound
  have h_approx_bound_10 : ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := by
    rw [← height_preserved_under_ring_hom_height_bounds_transfer (algebraMap ℚ L)]
    have hmul : (finrank ℚ L : ℝ) * ht (algebraMap ℚ L (p.coeff k)) ≤
        finrank ℚ L * (p.natDegree * (ht x + Real.log 2)) :=
      hbound.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hL
  have hd : (p.natDegree : ℝ) ≤ finrank ℚ F := by exact_mod_cast minpoly.natDegree_le x
  have hx0 : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  calc ht (p.coeff k) ≤ p.natDegree * (ht x + Real.log 2) := h_approx_bound_10
    _ ≤ finrank ℚ F * (ht x + 1) := by
      gcongr

end bounded_height_framework.V.height_bound_framework_2.weighted_family
