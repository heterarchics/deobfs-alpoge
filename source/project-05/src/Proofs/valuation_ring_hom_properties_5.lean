module
public import Proofs.valuation_height_framework_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
open diophantine_approximation_height_bounds NumberField MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2

section Val
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem valuation_agrees_with_phi {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hf]

theorem val_of_not_mem_integral_subring {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hf]

theorem valuation_zero_maps_zero : z.val 0 = 0 := by
  rw [valuation_agrees_with_phi z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem valuation_preserves_one_algebraic_independence_derivations_2 : z.val 1 = 1 := by
  rw [valuation_agrees_with_phi z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem val_additive_on_A_height_and_valuation_bounds {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [valuation_agrees_with_phi z (z.A.add_mem hf hg), valuation_agrees_with_phi z hf, valuation_agrees_with_phi z hg, ← map_add]; rfl

theorem valuation_preserves_multiplication_algebraic_independence_derivations_2 {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [valuation_agrees_with_phi z (z.A.mul_mem hf hg), valuation_agrees_with_phi z hf, valuation_agrees_with_phi z hg, ← map_mul]; rfl

theorem val_neg_on_A {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [valuation_agrees_with_phi z (z.A.neg_mem hf), valuation_agrees_with_phi z hf, ← map_neg]; rfl

theorem poly_val_sub {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [valuation_agrees_with_phi z (z.A.sub_mem hf hg), valuation_agrees_with_phi z hf, valuation_agrees_with_phi z hg, ← map_sub]; rfl

theorem val_int (n : ℤ) : z.val (n : K) = n := by
  rw [valuation_agrees_with_phi z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem valuation_preserves_power {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [valuation_agrees_with_phi z (z.A.pow_mem hf n), valuation_agrees_with_phi z hf, ← map_pow]; rfl

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_zero_maps_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      val_additive_on_A_height_and_valuation_bounds z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem val_mul_prod_mem {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valuation_preserves_one_algebraic_independence_derivations_2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      valuation_preserves_multiplication_algebraic_independence_derivations_2 z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem det_in_valuation_ring {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem val_map_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [valuation_agrees_with_phi z (det_in_valuation_ring z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, det_in_valuation_ring z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, bounded_height_framework.V.pointed_stalk_hom.val, dif_pos (hM i j)]; rfl

theorem val_inverse_on_A (hz : is_closed_under_inverse z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; exact h0 (valuation_zero_maps_zero z)
  rw [← valuation_preserves_multiplication_algebraic_independence_derivations_2 z hi hf, inv_mul_cancel₀ rational_in_zmultiples_implies_zero, valuation_preserves_one_algebraic_independence_derivations_2]

theorem valuation_map_respects_division (hz : is_closed_under_inverse z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, boolean_component_weight⟩ := val_inverse_on_A z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [valuation_preserves_multiplication_algebraic_independence_derivations_2 z hf hi, boolean_component_weight]⟩

end Val
end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
