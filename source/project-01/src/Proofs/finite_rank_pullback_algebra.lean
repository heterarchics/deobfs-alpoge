import Proofs.empty_module_3
import Proofs.morphism_factorization
import Proofs.finite_set_fixes_point
import Proofs.spectrum_map_comp

namespace axiom_bundle

open NumberField galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : field_structure_def}

theorem identity_map_is_finite_rank (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : hodge_structure_props (AddMonoidHom.id (main_structure_unitary_approximation_setup A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem hodge_structure_props.comp {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {C : proper_integral_group_object_galois_stabilizer_arithmetic M} {ψ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup C}
    {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (hψ : hodge_structure_props ψ) (hφ : hodge_structure_props φ) : hodge_structure_props (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem hodge_structure_props.add {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ ψ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (hφ : hodge_structure_props φ)
    (hψ : hodge_structure_props ψ) : hodge_structure_props (φ + ψ) := by
  rw [zero_sum_existence.morphism_characterization_via_factorization] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem hodge_structure_props.int_neg_primrec {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (hφ : hodge_structure_props φ) :
    hodge_structure_props (-φ) := by
  rw [zero_sum_existence.morphism_characterization_via_factorization] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end axiom_bundle
