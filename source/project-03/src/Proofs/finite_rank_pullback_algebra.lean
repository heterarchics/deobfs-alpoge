import Proofs.empty_module_3
import Proofs.morphism_factorization
import Proofs.finite_set_fixes_point
import Proofs.spectrum_map_comp

namespace kz_exponential_property

open NumberField galois_stabilizer_arithmetic CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F M : intermediate_field_Q_galois_stabilizer_arithmetic}

theorem identity_map_is_finite_rank (A : proper_integral_group_object_galois_stabilizer_arithmetic K) : alg_pullback_condition (AddMonoidHom.id (main_structure_unitary_approximation_setup A)) :=
  ⟨pullback.fst _ _, pullback.condition, fun _ _ h _ => h.symm⟩

theorem alg_pullback_condition.comp {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {C : proper_integral_group_object_galois_stabilizer_arithmetic M} {ψ : main_structure_unitary_approximation_setup B →+ main_structure_unitary_approximation_setup C}
    {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (hψ : alg_pullback_condition ψ) (hφ : alg_pullback_condition φ) : alg_pullback_condition (ψ.comp φ) := by
  obtain ⟨f, hf, hφ⟩ := hφ
  obtain ⟨f', hf', hψ⟩ := hψ
  refine ⟨pullback.lift f (pullback.snd _ _) hf ≫ f', ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf', pullback.lift_snd_assoc]
  · rw [← Category.assoc]
    refine hψ (φ P) _ ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hφ P s h₁ h₂]
    · rw [Category.assoc, pullback.lift_snd, h₂]

theorem alg_pullback_condition.add {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ ψ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (hφ : alg_pullback_condition φ)
    (hψ : alg_pullback_condition ψ) : alg_pullback_condition (φ + ψ) := by
  rw [spectrum_map_composition.morphism_characterization_via_factorization] at hφ hψ ⊢
  obtain ⟨f, hf⟩ := hφ
  obtain ⟨f', hf'⟩ := hψ
  refine ⟨f * f', fun P s h₁ h₂ => ?_⟩
  rw [MonObj.comp_mul, ← hf P s h₁ h₂, ← hf' P s h₁ h₂]
  rfl

theorem alg_pullback_condition.int_neg_primrec {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {φ : main_structure_unitary_approximation_setup A →+ main_structure_unitary_approximation_setup B} (hφ : alg_pullback_condition φ) :
    alg_pullback_condition (-φ) := by
  rw [spectrum_map_composition.morphism_characterization_via_factorization] at hφ ⊢
  obtain ⟨f, hf⟩ := hφ
  refine ⟨f⁻¹, fun P s h₁ h₂ => ?_⟩
  rw [GrpObj.comp_inv, ← hf P s h₁ h₂]
  rfl

end kz_exponential_property
