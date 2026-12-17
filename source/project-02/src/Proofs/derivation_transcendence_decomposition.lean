module
public import Proofs.derivation_extension_kernel

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.twisted_derivations

private theorem sum_derivations_apply_pointwise_growth_derivations_and_transcendence {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type}
    (t : Finset ι) (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

theorem derivation_decomposition_transcendence_basis {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K]
    [Algebra C K] [IsScalarTower E C K] [CharZero E] {m : ℕ} {y : Fin m → C} (hy : IsTranscendenceBasis E y)
    (D : Derivation E K K) :
    ∃ (Dc : Fin m → Derivation E C C) (approximation_admissibility : Fin m → Derivation E K K) (v : Derivation C K K),
      (∀ i f, approximation_admissibility i (algebraMap C K f) = algebraMap C K (Dc i f)) ∧
        ∀ x, D x = ∑ i, D (algebraMap C K (y i)) * approximation_admissibility i x + v x := by
  classical
  choose Dc hdc_2 using fun i : Fin m => derivation_extension_and_kernel_structure.derivation_extends_on_alg_indep (K := C) hy.1
    fun j => if i = j then (1 : C) else 0
  choose approximation_admissibility h_diff_det using fun i => derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) (Dc i)
  set norm_quotient_bound : Derivation E K K := D - ∑ i, D (algebraMap C K (y i)) • approximation_admissibility i with hD0
  have comp_alg_map_zero : ∀ j, norm_quotient_bound.compAlgebraMap C (y j) = 0 := by
    intro j
    simp [hD0, Derivation.compAlgebraMap_apply, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, h_diff_det, hdc_2]
  have h_norm_quotient_zero : ∀ f, norm_quotient_bound (algebraMap C K f) = 0 := fun f => by
    have := derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (norm_quotient_bound.compAlgebraMap C) (S := Set.range y)
      (by rintro _ ⟨j, rfl⟩; exact comp_alg_map_zero j) (hy.isAlgebraic_field.isAlgebraic f)
    simpa [Derivation.compAlgebraMap_apply] using this
  obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime norm_quotient_bound h_norm_quotient_zero
  refine ⟨Dc, approximation_admissibility, v, h_diff_det, fun x => ?_⟩
  rw [frame_derivative_formula, hD0]
  simp [Derivation.coe_sub, sum_derivations_apply_pointwise_growth_derivations_and_transcendence, smul_eq_mul]

end valuation_height_bounds_3.derivation_height_main.twisted_derivations
