module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open derivation_logarithmic_matrix

private lemma derivation_span_by_transcendence_basis_lemma (ext : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) : derivation_span_by_transcendence_basis := by
  intro K _ _ κ s T D hT hD E hE
  have h := ext K κ K (Fin s) T hT (E - ∑ j, E (T j) • D j)
    (fun x hx => by simp [hE x hx, hD.1 _ x hx])
    (fun i => by simp [hD.2, Finset.sum_ite_eq'])
  exact sub_eq_zero.mp h

private lemma derivation_compatibility_under_embedding_lemma (ext : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) : derivation_compatibility_under_embedding_ultrafilter_height_main_assembly := by
  intro K₀ K _ _ _ _ j infinite_place_coefficient_data κ s T₀ D₀ D hT hj h_eventually_2 hD a x
  let _ : Algebra K₀ K := j.toAlgebra
  let d : Derivation ℚ K₀ K :=
    (D a).compAlgebraMap K₀ - (Algebra.linearMap K₀ K).compDer (D₀ a)
  have hd : ∀ y, d y = D a (j y) - j (D₀ a y) := fun y => rfl
  have h := ext K₀ infinite_place_coefficient_data K (Fin s) T₀ hT d
    (fun y hy => by rw [hd, hD.1 a _ (hj y hy), h_eventually_2.1 a y hy, map_zero, sub_zero])
    (fun i => by
      have h1 := hD.2 a i
      simp only [Function.comp_apply] at h1
      rw [hd, h1, h_eventually_2.2 a i]
      split_ifs <;> simp)
  have hx := congrArg (fun e : Derivation ℚ K₀ K => e x) h
  simp only [hd, Derivation.zero_apply] at hx
  exact (sub_eq_zero.mp hx).symm

theorem lift_preserves_property_f_theorem : derivation_extension_implies_span_and_compatibility := fun ext => ⟨derivation_span_by_transcendence_basis_lemma ext, derivation_compatibility_under_embedding_lemma ext⟩

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
