module
public import Proofs.valuation_height_framework_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
open diophantine_approximation_height_bounds NumberField MvPolynomial Module Matrix bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_framework_2

section Val
variable {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F)

theorem alg_hom_coeval_eq {f : K} (hf : f ∈ z.A) : z.val f = z.φ ⟨f, hf⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hf]

theorem phi_val_off_mem {f : K} (hf : f ∉ z.A) : z.val f = 0 := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hf]

theorem val_zero_valuation_derivation_defect : z.val 0 = 0 := by
  rw [alg_hom_coeval_eq z z.A.zero_mem]; exact (congrArg z.φ rfl).trans (map_zero z.φ)

theorem alg_hom_val_one : z.val 1 = 1 := by
  rw [alg_hom_coeval_eq z z.A.one_mem]; exact (congrArg z.φ rfl).trans (map_one z.φ)

theorem valuation_additive_height_bound_algebraic_independence {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f + g) = z.val f + z.val g := by
  rw [alg_hom_coeval_eq z (z.A.add_mem hf hg), alg_hom_coeval_eq z hf, alg_hom_coeval_eq z hg, ← map_add]; rfl

theorem valuation_val_mul {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f * g) = z.val f * z.val g := by
  rw [alg_hom_coeval_eq z (z.A.mul_mem hf hg), alg_hom_coeval_eq z hf, alg_hom_coeval_eq z hg, ← map_mul]; rfl

theorem val_neg_on_sub {f : K} (hf : f ∈ z.A) : z.val (-f) = -z.val f := by
  rw [alg_hom_coeval_eq z (z.A.neg_mem hf), alg_hom_coeval_eq z hf, ← map_neg]; rfl

theorem val_subtraction {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) : z.val (f - g) = z.val f - z.val g := by
  rw [alg_hom_coeval_eq z (z.A.sub_mem hf hg), alg_hom_coeval_eq z hf, alg_hom_coeval_eq z hg, ← map_sub]; rfl

theorem val_int (n : ℤ) : z.val (n : K) = n := by
  rw [alg_hom_coeval_eq z (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem alg_hom_val_pow {f : K} (hf : f ∈ z.A) (n : ℕ) : z.val (f ^ n) = z.val f ^ n := by
  rw [alg_hom_coeval_eq z (z.A.pow_mem hf n), alg_hom_coeval_eq z hf, ← map_pow]; rfl

theorem val_sum_on_A {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero_valuation_derivation_defect]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      valuation_additive_height_bound_algebraic_independence z (hf a (Finset.mem_insert_self a s)) (z.A.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem val_finite_product {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alg_hom_val_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      valuation_val_mul z (hf a (Finset.mem_insert_self a s)) (z.A.prod_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A := by
  rw [Matrix.det_apply]
  refine z.A.sum_mem fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact z.A.mul_mem (intCast_mem z.A _) (z.A.prod_mem fun i _ => hM _ _)

theorem val_map_det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  rw [alg_hom_coeval_eq z (det_mem_valuation_subring_intermediate_field_integral_subalgebra z M hM)]
  let M' : Matrix n n z.A := fun i j => ⟨M i j, hM i j⟩
  have h1 : (⟨M.det, det_mem_valuation_subring_intermediate_field_integral_subalgebra z M hM⟩ : z.A) = M'.det := by
    apply Subtype.ext
    change M.det = z.A.subtype M'.det
    rw [RingHom.map_det]; rfl
  rw [h1, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, bounded_height_framework.V.pointed_stalk_hom.val, dif_pos (hM i j)]; rfl

theorem val_inv_of_unit (hz : is_closed_under_inverse z) {f : K} (hf : f ∈ z.A) (h0 : z.val f ≠ 0) :
    f⁻¹ ∈ z.A ∧ z.val f⁻¹ = (z.val f)⁻¹ := by
  have hi := hz f hf h0
  refine ⟨hi, eq_inv_of_mul_eq_one_left ?_⟩
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; exact h0 (val_zero_valuation_derivation_defect z)
  rw [← valuation_val_mul z hi hf, inv_mul_cancel₀ rational_in_zmultiples_implies_zero, alg_hom_val_one]

theorem valuation_map_respects_division (hz : is_closed_under_inverse z) {f g : K} (hf : f ∈ z.A) (hg : g ∈ z.A) (h0 : z.val g ≠ 0) :
    f / g ∈ z.A ∧ z.val (f / g) = z.val f / z.val g := by
  obtain ⟨hi, fatou_component⟩ := val_inv_of_unit z hz hg h0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨z.A.mul_mem hf hi, by rw [valuation_val_mul z hf hi, fatou_component]⟩

end Val
end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity
