module

public import Proofs.regular_representation_galois
public import Proofs.trace_decomposition
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace spectral_character_approximation.galois_trace_artin

namespace trace_invariance

theorem trace_conjugacy_invariance {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₗ[ℂ] N) (g : M →ₗ[ℂ] M) (h : N →ₗ[ℂ] N) (he : ∀ x, e (g x) = h (e x)) :
    LinearMap.trace ℂ M g = LinearMap.trace ℂ N h := by
  have hc : h = e.conj g := by
    ext y
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  rw [hc, LinearMap.trace_conj']

theorem trace_of_invariant_submodule_eq_restricted_trace {X : Type*} [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] X)
    (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    restricted_trace U f = LinearMap.trace ℂ U (f.restrict hU) := by
  unfold restricted_trace
  rw [dif_pos hU]

end trace_invariance

open trace_invariance in
theorem trace_dim_formula_sup_inf {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f : X →ₗ[ℂ] X) (U V : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) (hV : ∀ x ∈ V, f x ∈ V) :
    restricted_trace (U ⊔ V) f + restricted_trace (U ⊓ V) f = restricted_trace U f + restricted_trace V f := by
  rw [sup_comm U V, inf_comm U V]
  have hW : ∀ x ∈ V ⊔ U, f x ∈ V ⊔ U := by
    intro x hx
    obtain ⟨v, boolean_component_weight, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hV v boolean_component_weight) (hU u hu)
  have hI : ∀ x ∈ V ⊓ U, f x ∈ V ⊓ U := fun x hx =>
    Submodule.mem_inf.2 ⟨hV x (Submodule.mem_inf.1 hx).1, hU x (Submodule.mem_inf.1 hx).2⟩
  have hU₁ : ∀ x ∈ Submodule.comap (V ⊔ U).subtype U,
      f.restrict hW x ∈ Submodule.comap (V ⊔ U).subtype U := fun x hx => hU x.1 hx
  have left_kernel_of_one_minus_eps : ∀ x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U,
      f.restrict hV x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U :=
    fun x hx => Submodule.mem_inf.2
      ⟨hV x.1 (Submodule.mem_inf.1 hx).1, hU x.1 (Submodule.mem_inf.1 hx).2⟩
  have q_bracket_bound := trace_decomposition_galois_trace_artin (f.restrict hW) _ hU₁
  have pm_identity := trace_decomposition_galois_trace_artin (f.restrict hV) _ left_kernel_of_one_minus_eps
  have t1 := trace_conjugacy_invariance (Submodule.comapSubtypeEquivOfLe (le_sup_right : U ≤ V ⊔ U))
    ((f.restrict hW).restrict hU₁) (f.restrict hU) (fun x => Subtype.ext rfl)
  have t2 := trace_conjugacy_invariance
    ((LinearEquiv.ofEq (Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U)
      (Submodule.comap V.subtype (V ⊓ U)) (Submodule.comap_inf V U V.subtype).symm).trans
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ U ≤ V)))
    ((f.restrict hV).restrict left_kernel_of_one_minus_eps) (f.restrict hI) (fun x => Subtype.ext rfl)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := trace_conjugacy_invariance (LinearMap.quotientInfEquivSupQuotient V U)
    ((Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U).mapQ _ (f.restrict hV) left_kernel_of_one_minus_eps)
    ((Submodule.comap (V ⊔ U).subtype U).mapQ _ (f.restrict hW) hU₁) (by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl)
  rw [trace_of_invariant_submodule_eq_restricted_trace f _ hW, trace_of_invariant_submodule_eq_restricted_trace f _ hI, trace_of_invariant_submodule_eq_restricted_trace f _ hU, trace_of_invariant_submodule_eq_restricted_trace f _ hV]
  linear_combination q_bracket_bound - pm_identity + t1 - t2 - bound_on_bind_one_pow_lie_lattice_entry_bounds

end spectral_character_approximation.galois_trace_artin
