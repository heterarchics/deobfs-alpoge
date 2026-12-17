module
public import Proofs.rational_polynomial_clearing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace special_inverse_set
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem algebraic_relation_preserved_across_fields {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : structure_equivalence_under_substitution w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := polynomial_coefficients_clear_denominators q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem algebraic_equiv_extends_to_ring_hom {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : structure_equivalence_under_substitution c W) (h₂ : structure_equivalence_under_substitution W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let lattice_relation_polynomial_family : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let h_finitely_generated : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := lattice_relation_polynomial_family.range
  let f : MvPolynomial γ ℚ →+* T := lattice_relation_polynomial_family.rangeRestrict.toRingHom
  have hf : Function.Surjective f := lattice_relation_polynomial_family.rangeRestrict_surjective
  have existence_of_differentiable_determinant_function : RingHom.ker f ≤ RingHom.ker h_finitely_generated.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact algebraic_relation_preserved_across_fields h₁ q (congrArg Subtype.val hq)
  let h_iso_2 : T →+* L := f.liftOfSurjective hf ⟨h_finitely_generated.toRingHom, existence_of_differentiable_determinant_function⟩
  have h_partition_cover : ∀ q, h_iso_2 (f q) = h_finitely_generated q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective h_iso_2 := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [h_partition_cover] at ht
    exact Subtype.ext (algebraic_relation_preserved_across_fields h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, lattice_relation_polynomial_family]
  rw [hj, IsFractionRing.lift_algebraMap, h_partition_cover]
  simp [h_finitely_generated]

end special_inverse_set
end valuation_height_bounds_4.derivation_height_main
