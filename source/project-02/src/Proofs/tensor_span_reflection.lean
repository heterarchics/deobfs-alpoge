import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem tensor_span_reflection_alias : prop_alias_tensor_span_reflection := by
  intro k F _ _ _ _ X _ Q A e he
  let _ : Algebra F Q.Φ := Q.i.toRingHom.toAlgebra
  have : IsScalarTower k F Q.Φ := IsScalarTower.of_algebraMap_eq fun c => (Q.i.commutes c).symm
  obtain ⟨π, hπ⟩ := (Algebra.linearMap F Q.Φ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap F Q.Φ).injective)
  have h_valuation_lt_one : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  let Ψ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let up := Q.i.toLinearMap.rTensor F
  let eval_composed_with_w_nonzero := (π.restrictScalars k).rTensor F
  have h1 : ∀ a, Ψ (up a) = Q.ι a ∧ ∀ c : Q.Φ, eval_composed_with_w_nonzero (c • up a) = π c • a := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a a' h h' => simp only [map_add, smul_add, h, h', implies_true, and_self]
    | tmul u q =>
      refine ⟨by simp [Ψ, up, extension_frame_data.ι], fun c => ?_⟩
      have : π (c * Q.i u) = π c * u := by rw [mul_comm, mul_comm (π c)]; exact π.map_smul u c
      simp [eval_composed_with_w_nonzero, up, smul_tmul', this]
  have h2 : ∀ (c : Q.Φ) t, Ψ (c • t) = c • Ψ t := fun c t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a a' h h' => simp only [map_add, smul_add, h, h']
    | tmul u q => rw [smul_tmul']; simp [Ψ, Algebra.smul_def, mul_assoc]
  obtain ⟨t, t1, t2⟩ := Submodule.span_induction
    (p := fun y _ => ∃ t, Ψ t = y ∧ ∀ c : Q.Φ, eval_composed_with_w_nonzero (c • t) ∈ Submodule.span F A)
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨up a, (h1 a).1, fun c => (h1 a).2 c ▸ Submodule.smul_mem _ _ (Submodule.subset_span ha)⟩)
    ⟨0, by simp, by simp⟩
    (by
      rintro _ _ _ _ ⟨t, rfl, h⟩ ⟨t', rfl, h'⟩
      exact ⟨t + t', map_add _ _ _, fun c => by rw [smul_add, map_add]; exact add_mem (h c) (h' c)⟩)
    (by
      rintro c _ _ ⟨t, rfl, h⟩
      exact ⟨c • t, h2 c t, fun c' => by rw [smul_smul]; exact h _⟩) he
  have := t2 1
  rwa [Q.inj (t1.trans (h1 e).1.symm), (h1 e).2, h_valuation_lt_one, one_smul] at this

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
