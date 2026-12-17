import Proofs.spectral_sl2_analytic_2
import Proofs.exterior_clifford_structure

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open Module Complex
open scoped ComplexConjugate

theorem ideal_dimension_formula.nonempty_quantum_structure {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
    [FiniteDimensional ℂ (E n →L[ℝ] ℂ)] (bound_card_product_function_space : ∀ q : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, ∃ Q : V →L⋆[ℂ] V →L[ℂ] ℂ, ∀ u v, Q u v = q v u)
    {e : (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {c : Dual ℂ (E n →L[ℝ] ℂ) →ₗ[ℂ] End ℂ V} {o : V} (p : ideal_dimension_formula.exterior_clifford_module_structure e c o) : Nonempty (clifford_module_structure n V) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : (E n →L[ℝ] ℂ) →ₗ⋆[ℂ] (E n →L[ℝ] ℂ), ∀ ξ, κ ξ = conjugate_clm ξ :=
    ⟨{ toFun := conjugate_clm
       map_add' := fun x y => ContinuousLinearMap.ext fun z => map_add (starRingEnd ℂ) (x z) (y z)
       map_smul' := fun a x => ContinuousLinearMap.ext fun z => map_mul (starRingEnd ℂ) a (x z) }, fun _ => rfl⟩
  have a1_2 : ∀ ξ y, κ ξ y = conj (ξ y) := fun ξ y => by
    rw [hκ]
    rfl
  have ceil_t_pow : ∀ ξ, κ (κ ξ) = ξ := fun ξ => ContinuousLinearMap.ext fun y => by rw [a1_2, a1_2, conj_conj]
  have evaluate_over_D : ∀ (j : Fin n) (y : E n), eval_composed_with_w_is_zero j y = y j := fun _ _ => rfl
  obtain ⟨ev, aeval_homogeneous_scaling_independence_valuation⟩ : ∃ ev : E n → Dual ℂ (E n →L[ℝ] ℂ), ∀ X ξ, ev X ξ = ξ X :=
    ⟨fun X => { toFun := fun ξ => ξ X, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ _ => rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, α j ξ = 1 / 2 * (ξ (Pi.single j 1) - I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) - I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, smul_eq_mul, smul_eq_mul]⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → Dual ℂ (E n →L[ℝ] ℂ), ∀ j ξ, β j ξ = 1 / 2 * (ξ (Pi.single j 1) + I * ξ (Pi.single j I)) :=
    ⟨fun j => (1 / 2 : ℂ) • (ev (Pi.single j 1) + I • ev (Pi.single j I)), fun j ξ => by
      rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, smul_eq_mul, smul_eq_mul]⟩
  have h1 : ∀ j k, α j (eval_composed_with_w_is_zero k) = if k = j then 1 else 0 := fun j k => by
    rw [hα, evaluate_over_D, evaluate_over_D, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have h2 : ∀ j k, β j (κ (eval_composed_with_w_is_zero k)) = if k = j then 1 else 0 := fun j k => by
    rw [hβ, a1_2, a1_2, evaluate_over_D, evaluate_over_D, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [map_one, conj_I, mul_neg, I_mul_I]
      ring
    · rw [map_zero]
      ring
  have h3 : ∀ j k, β j (eval_composed_with_w_is_zero k) = 0 := fun j k => by
    rw [hβ, evaluate_over_D, evaluate_over_D, Pi.single_apply, Pi.single_apply]
    split_ifs
    · rw [I_mul_I]
      ring
    · ring
  have dec : ∀ ξ : E n →L[ℝ] ℂ, ξ = ∑ j, (α j ξ • eval_composed_with_w_is_zero j + β j ξ • κ (eval_composed_with_w_is_zero j)) := fun ξ => ContinuousLinearMap.ext fun y => by
    rw [ideal_dimension_formula.split ξ y, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, hα, hβ, a1_2, evaluate_over_D, smul_eq_mul, smul_eq_mul]
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity, existence_of_z_v_t_pi⟩ := p.extend_derivations_to_adjoin κ ceil_t_pow eval_composed_with_w_is_zero α β h1 h2 h3 dec
  obtain ⟨Q, hQ⟩ := bound_card_product_function_space q
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : End ℂ V →ₐ[ℂ] (V →L[ℂ] V), ∀ X u, Ψ X u = X u := ⟨(End.toContinuousLinearMap V).toAlgHom, fun _ _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e' : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V, ∀ ξ, e' ξ = Ψ (e ξ) :=
    ⟨LinearMap.toContinuousLinearMap (Ψ.toLinearMap ∘ₗ e), fun _ => rfl⟩
  have eventually_adjoin_containment : ∀ X Y, ev (X + Y) = ev X + ev Y := fun X Y => LinearMap.ext fun ξ => by rw [LinearMap.add_apply, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, map_add]
  have lie_tangent_space : ∀ (r : ℝ) X, ev (r • X) = (r : ℂ) • ev X := fun r X => LinearMap.ext fun ξ => by
    rw [LinearMap.smul_apply, aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, map_smul, real_smul, smul_eq_mul]
  have sum_is_type_fn : ∀ (r : ℝ) (Y : V →L[ℂ] V), (r : ℂ) • Y = r • Y := fun r Y => ContinuousLinearMap.ext fun u => Complex.coe_smul r (Y u)
  obtain ⟨i', hi⟩ : ∃ i' : E n →L[ℝ] V →L[ℂ] V, ∀ X, i' X = Ψ (c (ev X)) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => Ψ (c (ev X))
        map_add' := fun X Y => by rw [eventually_adjoin_containment, map_add, map_add]
        map_smul' := fun r X => by rw [lie_tangent_space, map_smul, map_smul, sum_is_type_fn, RingHom.id_apply] }, fun _ => rfl⟩
  have g : ∀ A : E n →L[ℝ] E n, ∃ F : End ℂ V, F o = o ∧ ∀ ξ u, F (e ξ u) = e (ξ ∘L A) (F u) := fun A =>
    p.univ V (e ∘ₗ { toFun := fun ξ => ξ ∘L A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }) (fun ξ => p.e_anticommutation (ξ ∘L A)) o
  choose Γ g1 g2 using g
  have prod_type_decidable : (List.ofFn fun j => e' (eval_composed_with_w_is_zero j)).prod o = ((List.ofFn eval_composed_with_w_is_zero).map e).prod o := by
    rw [← hΨ, map_list_prod, List.map_ofFn, List.map_ofFn]
    exact congrArg (fun f : Fin n → V →L[ℂ] V => (List.ofFn f).prod o) (funext fun j => he (eval_composed_with_w_is_zero j))
  refine ⟨⟨e', i', o, fun A => Ψ (Γ A), Q, fun ξ ζ => ?_, fun X Y => ?_, fun ξ X => ?_, fun X => ?_, fun S a b => ?_, fun A => ?_,
    fun A ξ => ?_, fun ξ u v => ?_, fun X u v => ?_, fun u v => ?_, ?_⟩⟩
  · rw [he, he, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, ideal_dimension_formula.swap p.e_anticommutation, map_zero]
  · rw [hi, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, ideal_dimension_formula.swap p.cc, map_zero]
  · have k : e ξ * c (ev X) + c (ev X) * e ξ = ξ X • 1 := LinearMap.ext fun u => by
      rw [LinearMap.add_apply, End.mul_apply, End.mul_apply, p.aeval_tower_composition_algebra_tower_analytic_eval, aeval_homogeneous_scaling_independence_valuation, add_sub_cancel]
      rfl
    rw [he, hi, ← map_mul Ψ, ← map_mul Ψ, ← map_add Ψ, k, map_smul, map_one]
  · rw [hi, hΨ, p.co]
  · exact p.cyc S a fun ξ u m => by
      have := b ξ u m
      rwa [he, hΨ] at this
  · rw [hΨ, g1]
  · have k : Γ A * e ξ = e (ξ ∘L A) * Γ A := LinearMap.ext (g2 A ξ)
    rw [he, he, ← map_mul Ψ, ← map_mul Ψ, k]
  · rw [hQ, hQ, he, he, hΨ, hΨ, field_extension_valuation_closure, ← hκ, ceil_t_pow]
  · rw [hQ, hQ, hi, hΨ, hΨ, existence_of_t_and_pi (ev X) (ev X) fun ξ => by rw [aeval_homogeneous_scaling_independence_valuation, aeval_homogeneous_scaling_independence_valuation, a1_2, conj_conj]]
  · rw [hQ, hQ, ev_negation_identity]
  · rw [hQ, prod_type_decidable, existence_of_z_v_t_pi]

theorem clifford_module_structure_existence : structure_exists := fun n => by
  have : FiniteDimensional ℂ (E n →L[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  obtain ⟨m, e, c, o, p⟩ := ideal_dimension_formula.make_instance (E n →L[ℝ] ℂ)
  exact ⟨m, ideal_dimension_formula.nonempty_quantum_structure ideal_dimension_formula.matrix_content p⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
