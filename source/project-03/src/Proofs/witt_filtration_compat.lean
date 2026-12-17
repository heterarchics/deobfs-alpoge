module
public import Proofs.galois_descent_chain

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations

open KaehlerDifferential

private theorem differential_map_isomorphism_compat {g : ℕ} {L₁ E₁ L₂ E₂ : Type} [Field L₁] [Field E₁]
    [Algebra L₁ E₁] [Field L₂] [Field E₂] [Algebra L₂ E₂] (γ : L₁ ≃+* L₂) (Γ : E₁ ≃+* E₂)
    (hΓ : ∀ a, Γ (algebraMap L₁ E₁ a) = algebraMap L₂ E₂ (γ a)) :
    ∃ f : ⋀[E₁]^g Ω[E₁⁄L₁] → ⋀[E₂]^g Ω[E₂⁄L₂],
      (∀ (a : E₁) x, f (a • x) = Γ a • f x) ∧
      ∀ u : Fin g → E₁, f (exteriorPower.ιMulti E₁ g fun j => D L₁ E₁ (u j)) =
        exteriorPower.ιMulti E₂ g fun j => D L₂ E₂ (Γ (u j)) := by
  let _ : Module E₁ Ω[E₂⁄L₂] := Module.compHom _ (Γ : E₁ →+* E₂)
  let _ : Module L₁ Ω[E₂⁄L₂] := Module.compHom _ ((Γ : E₁ →+* E₂).comp (algebraMap L₁ E₁))
  have : IsScalarTower L₁ E₁ Ω[E₂⁄L₂] := ⟨fun c a ω => by
    change Γ (c • a) • ω = Γ (algebraMap L₁ E₁ c) • Γ a • ω
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  let d : Derivation L₁ E₁ Ω[E₂⁄L₂] := Derivation.mk'
    { toFun := fun x => D L₂ E₂ (Γ x)
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun c x => by
        change D L₂ E₂ (Γ (c • x)) = Γ (algebraMap L₁ E₁ c) • D L₂ E₂ (Γ x)
        rw [Algebra.smul_def, map_mul, hΓ, ← Algebra.smul_def, Derivation.map_smul,
          algebraMap_smul] }
    (fun a b => by
      change D L₂ E₂ (Γ (a * b)) = Γ a • D L₂ E₂ (Γ b) + Γ b • D L₂ E₂ (Γ a)
      rw [map_mul, Derivation.leibniz])
  let T := d.liftKaehlerDifferential
  have hT : ∀ x, T (D L₁ E₁ x) = D L₂ E₂ (Γ x) := fun x =>
    d.liftKaehlerDifferential_comp_D x
  let _ : Module E₁ (⋀[E₂]^g Ω[E₂⁄L₂]) := Module.compHom _ (Γ : E₁ →+* E₂)
  have hu : ∀ [DecidableEq (Fin g)] (v : Fin g → Ω[E₁⁄L₁]) (i : Fin g) (x : Ω[E₁⁄L₁]),
      (fun j => T (Function.update v i x j)) = Function.update (fun j => T (v j)) i (T x) :=
    fun v i x => funext fun j => Function.apply_update (fun _ => T) v i x j
  let A : Ω[E₁⁄L₁] [⋀^Fin g]→ₗ[E₁] ⋀[E₂]^g Ω[E₂⁄L₂] :=
    { toFun := fun v => exteriorPower.ιMulti E₂ g fun j => T (v j)
      map_update_add' := fun v i x y => by
        rw [hu, hu, hu, map_add, AlternatingMap.map_update_add]
      map_update_smul' := fun v i c x => by
        rw [hu, hu, LinearMap.map_smul]
        exact (exteriorPower.ιMulti E₂ g).map_update_smul _ i (Γ c) _
      map_eq_zero_of_eq' := fun v i j boolean_component_weight hij =>
        (exteriorPower.ιMulti E₂ g).map_eq_zero_of_eq _ (congrArg T boolean_component_weight) hij }
  refine ⟨fun x => exteriorPower.alternatingMapLinearEquiv A x, fun a x => ?_, fun u => ?_⟩
  · exact LinearMap.map_smul _ a x
  · simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    change (exteriorPower.ιMulti E₂ g fun j => T (D L₁ E₁ (u j))) = _
    simp only [hT]

theorem scalar_relation_preservation_main_result : scalar_relation_preservation := by
  intro g L E' _ _ _ γ Γ hΓ m m' n n' e hn hnc hn' nonunit_shift_result hm
  obtain ⟨f, aeval_scaling_homogeneous_norm_and_integral_dependence, hι⟩ := differential_map_isomorphism_compat (g := g) γ Γ hΓ
  have key : ∀ p q : transcendence_basis_data_gaussian_theta_transformations L E' g, (∀ j, (q.coord j : E') = Γ (p.coord j)) →
      (q.coeff : E') = Γ p.coeff → f p.eval_2 = q.eval_2 := by
    intro p q hc hf
    rw [transcendence_basis_data_gaussian_theta_transformations.eval_2, transcendence_basis_data_gaussian_theta_transformations.eval_2, aeval_scaling_homogeneous_norm_and_integral_dependence, hι, hf]
    simp only [hc]
  calc n.eval_2 = f m.eval_2 := (key m n hn hnc).symm
    _ = f (e • m'.eval_2) := by rw [hm]
    _ = Γ e • n'.eval_2 := by rw [aeval_scaling_homogeneous_norm_and_integral_dependence, key m' n' hn' nonunit_shift_result]

end bounded_height_framework.gaussian_theta_transformations
