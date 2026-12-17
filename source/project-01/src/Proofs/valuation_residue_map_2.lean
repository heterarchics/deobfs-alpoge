module
public import Proofs.algebraic_independence_transfer_4

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_and_algebraic_transfer
open residue_map_valuation_subring
open scoped NNReal

variable {Ω : Type} [Field Ω]

private theorem residue_map_eq_residue_class (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    residue_map_dual_number_valuation w x = IsLocalRing.residue w.valuationSubring ⟨x, (w.mem_valuationSubring_iff x).2 hx⟩ :=
  dif_pos hx

private theorem valuation_trunc_eq_zero_iff_strict_lt (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    residue_map_dual_number_valuation w x = 0 ↔ w x < 1 := by
  rw [residue_map_eq_residue_class w hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]

private theorem valuation_residue_zero (w : Valuation Ω ℝ≥0) : residue_map_dual_number_valuation w 0 = 0 :=
  (valuation_trunc_eq_zero_iff_strict_lt w (by simp)).2 (by simp)

private theorem valuation_residue_one (w : Valuation Ω ℝ≥0) : residue_map_dual_number_valuation w 1 = 1 := by
  rw [residue_map_eq_residue_class w (by simp)]
  exact map_one _

private theorem extend_val_additive (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w (x + y) = residue_map_dual_number_valuation w x + residue_map_dual_number_valuation w y := by
  rw [residue_map_eq_residue_class w ((w.map_add x y).trans (max_le hx hy)), residue_map_eq_residue_class w hx, residue_map_eq_residue_class w hy,
    ← map_add (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem residue_mul_residue_subalgebra (w : Valuation Ω ℝ≥0) {x y : Ω} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residue_map_dual_number_valuation w (x * y) = residue_map_dual_number_valuation w x * residue_map_dual_number_valuation w y := by
  rw [residue_map_eq_residue_class w ((map_mul w x y).trans_le (mul_le_one' hx hy)), residue_map_eq_residue_class w hx, residue_map_eq_residue_class w hy,
    ← map_mul (IsLocalRing.residue w.valuationSubring)]
  rfl

private theorem valuation_neg_map_eq_neg (w : Valuation Ω ℝ≥0) {x : Ω} (hx : w x ≤ 1) :
    residue_map_dual_number_valuation w (-x) = -residue_map_dual_number_valuation w x := by
  rw [residue_map_eq_residue_class w ((Valuation.map_neg w x).trans_le hx), residue_map_eq_residue_class w hx,
    ← map_neg (IsLocalRing.residue w.valuationSubring)]
  rfl

private def valuation_ring_subfield_pullback {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) : Subring Φ where
  carrier := {y | w (l y) ≤ 1 ∧ residue_map_dual_number_valuation w (l y) ∈ K}
  mul_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_mul, map_mul]; exact mul_le_one' hy hz, ?_⟩
    rw [map_mul, residue_mul_residue_subalgebra w hy hz]
    exact K.mul_mem hy' hz'
  one_mem' := ⟨by simp, by rw [map_one, valuation_residue_one]; exact K.one_mem⟩
  add_mem' := by
    rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
    refine ⟨by rw [map_add]; exact (w.map_add _ _).trans (max_le hy hz), ?_⟩
    rw [map_add, extend_val_additive w hy hz]
    exact K.add_mem hy' hz'
  zero_mem' := ⟨by simp, by rw [map_zero, valuation_residue_zero]; exact K.zero_mem⟩
  neg_mem' := by
    rintro y ⟨hy, hy'⟩
    refine ⟨by rw [map_neg, Valuation.map_neg]; exact hy, ?_⟩
    rw [map_neg, valuation_neg_map_eq_neg w hy]
    exact K.neg_mem hy'

private theorem valuation_ring_subfield_mem_iff {Φ : Type} [Field Φ] (l : Φ →+* Ω) (w : Valuation Ω ℝ≥0)
    (K : Subfield (IsLocalRing.ResidueField w.valuationSubring)) {y : Φ} :
    y ∈ valuation_ring_subfield_pullback l w K ↔ w (l y) ≤ 1 ∧ residue_map_dual_number_valuation w (l y) ∈ K :=
  Iff.rfl

theorem valuation_integral_closure_property_residue_map_and_algebraic_transfer_2 : valuation_integral_closure_property_residue_map_and_algebraic_transfer_3 := by
  intro Φ Ω _ _ _ l w S hS hF x hx
  set K := Subfield.closure (residue_map_dual_number_valuation w '' (l '' S)) with hK
  have hsub : Subring.closure S ≤ valuation_ring_subfield_pullback l w K :=
    Subring.closure_le.2 fun y hy => (valuation_ring_subfield_mem_iff l w K).2
      ⟨hS y hy, Subfield.subset_closure ⟨l y, ⟨y, hy, rfl⟩, rfl⟩⟩
  obtain ⟨a, ha, b, hb, hb1, hxb⟩ := hF x (Set.mem_univ x) (by rwa [Valuation.comap_apply])
  rw [Valuation.comap_apply] at hb1
  have haK := ((valuation_ring_subfield_mem_iff l w K).1 (hsub ha)).2
  have h_derivative_bound_2 := ((valuation_ring_subfield_mem_iff l w K).1 (hsub hb)).2
  have hmul : residue_map_dual_number_valuation w (l x) * residue_map_dual_number_valuation w (l b) = residue_map_dual_number_valuation w (l a) := by
    rw [← residue_mul_residue_subalgebra w hx hb1.le, ← map_mul, hxb]
  have kernel_nonzero : residue_map_dual_number_valuation w (l b) ≠ 0 := fun h => by
    have h' := (valuation_trunc_eq_zero_iff_strict_lt w hb1.le).1 h
    rw [hb1] at h'
    exact lt_irrefl _ h'
  have hx' : residue_map_dual_number_valuation w (l x) = residue_map_dual_number_valuation w (l a) * (residue_map_dual_number_valuation w (l b))⁻¹ := by
    rw [← hmul, mul_inv_cancel_right₀ kernel_nonzero]
  rw [hx']
  exact K.mul_mem haK (K.inv_mem h_derivative_bound_2)

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.residue_map_and_algebraic_transfer
