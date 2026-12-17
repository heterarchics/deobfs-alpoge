module
public import Proofs.dual_basis_filtration_transfer

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.heights_valuations_kahler

open bounded_height_framework.V

namespace valuation_ring_hom_basic

variable {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, h]

private theorem add_preserves_val {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_neg_on_sub {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem, ← map_one z.φ]
  rfl

end valuation_ring_hom_basic

open valuation_ring_hom_basic in
theorem construct_ring_homomorphism : valuation_ring_hom_basic := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [valuation_maps_one_to_one_valuation_ring_hom_and_derivations]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [val_neg_on_sub z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [add_preserves_val z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end valuation_height_bounds_4.heights_valuations_kahler
