import Proofs.valuation_ring_extension_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.polynomial_subring_tensor
open TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev alg_ox_to_adjoin_simple (R : Subring K) : Algebra R L := ((algebraMap K L).comp R.subtype).toAlgebra

section
variable (R R' : Subring K) [Algebra R R'] (hR : ∀ a : R, (algebraMap R R' a : K) = a)
include hR

theorem subring_ordering_le : R ≤ R' := fun a ha => by
  have := (algebraMap R R' ⟨a, ha⟩).2; rwa [hR] at this

def tensor_product_map_to_L (s : Set L) : R' ⊗[R] gen R s →+* L :=
  letI := alg_ox_to_adjoin_simple (L := L) R
  (Algebra.TensorProduct.productMap
    (⟨(algebraMap K L).comp R'.subtype, fun a => by
      show algebraMap K L (algebraMap R R' a : K) = algebraMap K L a; rw [hR]⟩ : R' →ₐ[R] L)
    (⟨(gen R s).subtype, fun _ => rfl⟩ : gen R s →ₐ[R] L)).toRingHom

theorem tensor_map_on_pure_tensor (s : Set L) (a : R') (y : gen R s) : tensor_product_map_to_L R R' hR s (a ⊗ₜ y) = algebraMap K L a * y := rfl

def tensor_map_injective_polynomial_subring_tensor (s : Set L) : Prop := Function.Injective (tensor_product_map_to_L R R' hR s)

theorem tensor_map_image_in_gen_R_prime (s : Set L) (x : R' ⊗[R] gen R s) : tensor_product_map_to_L R R' hR s x ∈ gen R' s := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a y =>
    rw [tensor_map_on_pure_tensor]
    exact Subring.mul_mem _ (algebra_map_mem_gen a.2) (gen_mono_x (subring_ordering_le R R' hR) le_rfl y.2)
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

theorem point_in_open_range_via_stalk (s : Set L) {y : L} (hy : y ∈ gen R' s) : ∃ x, tensor_product_map_to_L R R' hR s x = y := by
  have : gen R' s ≤ (tensor_product_map_to_L R R' hR s).range := gen_le_iff.2 ⟨fun a ha => ⟨⟨a, ha⟩ ⊗ₜ 1, by simp [tensor_map_on_pure_tensor]⟩,
    fun x hx => ⟨1 ⊗ₜ ⟨x, mem_gen_of_mem_set hx⟩, by simp [tensor_map_on_pure_tensor]⟩⟩
  exact this hy

theorem tensor_product_ring_equiv_gen_R_prime (s : Set L) (h : tensor_map_injective_polynomial_subring_tensor R R' hR s) :
    ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y := by
  let f : R' ⊗[R] gen R s →+* gen R' s := (tensor_product_map_to_L R R' hR s).codRestrict _ (tensor_map_image_in_gen_R_prime R R' hR s)
  have bij : Function.Bijective f := ⟨fun x y e => h (congrArg Subtype.val e), fun y => by
    obtain ⟨x, hx⟩ := point_in_open_range_via_stalk R R' hR s y.2; exact ⟨x, Subtype.ext hx⟩⟩
  exact ⟨RingEquiv.ofBijective f bij, fun a y => rfl⟩

theorem tensor_map_injective_under_linear_independence (s : Set L) {ι : Type} (v : ι → L) (frame_derivative_formula : ∀ i, v i ∈ gen R s)
    (span : ∀ y ∈ gen R s, ∃ (F : Finset ι) (c : ι → R), y = ∑ i ∈ F, algebraMap K L (c i) * v i)
    (li : LinearIndependent K v) : tensor_map_injective_polynomial_subring_tensor R R' hR s := by
  classical
  have rep : ∀ x : R' ⊗[R] gen R s, ∃ a : ι →₀ R', x = a.sum fun i r => r ⊗ₜ ⟨v i, frame_derivative_formula i⟩ := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a y =>
      obtain ⟨F, c, hc⟩ := span y y.2
      refine ⟨∑ i ∈ F, Finsupp.single i (algebraMap R R' (c i) * a), ?_⟩
      rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [TensorProduct.add_tmul])]
      simp only [Finsupp.sum_single_index, TensorProduct.zero_tmul]
      have : y = ∑ i ∈ F, c i • (⟨v i, frame_derivative_formula i⟩ : gen R s) := by
        apply Subtype.ext; rw [hc, AddSubmonoidClass.coe_finsetSum]; rfl
      rw [this, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.add_tmul])]⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := rep x
  have h0 : a.mapRange (fun r : R' => (r : K)) (by simp) = 0 := by
    apply linearIndependent_iff.1 li
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    rw [map_finsuppSum] at hx
    simpa [tensor_map_on_pure_tensor, Algebra.smul_def] using hx
  have : a = 0 := by
    ext i; have := congrArg (fun f => f i) h0; simpa using this
  simp [this]

end
end bounded_height_framework.filter_structure_shift_lift_convexity.polynomial_subring_tensor
