import Proofs.lattice_height_reduction
import Proofs.labeled_polynomial_conjectures
import Proofs.schanuel_height_property

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum)
open Fintype (card)

def statement_of_solutions_existence : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, tale_point_data 𝓛 c₀ x V A →
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map (image_of_e_as_finset 𝓛)) (fun i => subst c₀ (rho_def 𝓛 i)) x

def extended_main_conjecture : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : system_data σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : structure_submodule_embedding_data γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → tale_point_data 𝓛 c₀ x V A →
  𝒮.analytic_extension_into_cone c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coeff_in_W_of_sum_mem c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), poly_eval_via_split_hom (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (poly_eval_via_split_hom (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => poly_eval_via_split_hom (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (poly_eval_via_split_hom (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, ring_hom_from_pq (algebraMap F S ∘ c) y (rename (Sum.map j id) (rho_def 𝓛 i)) = 0 ∨ i ∈ Set.range (image_of_e_as_finset 𝓛)) ∧
      ∀ i, y (image_of_e_as_finset 𝓛 i) = t i) →
  ∀ i l, 𝒮.partial_derivative_log_ratio c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def existence_implies_formula : Prop := statement_of_solutions_existence → extended_main_conjecture
end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
