module
public import Proofs.modified_derivative_jacobian
public import Proofs.polynomial_split_coefficients

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence)
open Fintype (card)

namespace main_conjecture_statements

def build_covering_data {σ : Type} {r : ℕ} (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def image_of_e_as_finset {σ : Type} {r : ℕ} (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def main_conjecture_statement_main_conjecture_statements : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.solution_point_data x V A → jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map (image_of_e_as_finset 𝓛)) (fun i => subst 𝓛.c (build_covering_data 𝓛 i)) x

def extended_main_conjecture : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : structure_submodule_embedding_data γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.solution_point_data x V A → 𝒮.analytic_extension_into_cone c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.mv_polynomial_var_image c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), poly_eval_via_split_hom (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (poly_eval_via_split_hom (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => poly_eval_via_split_hom (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (poly_eval_via_split_hom (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, ring_hom_from_pq (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (build_covering_data 𝓛 i)) = 0 ∨ i ∈ Set.range (image_of_e_as_finset 𝓛)) ∧
      ∀ i, y (image_of_e_as_finset 𝓛 i) = t i) →
  ∀ i l, 𝒮.mv_polynomial_log_derivative c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def height_bound_conjecture_main_conjecture_statements : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), matrix_reduction_step a G G' → height_bound_from_witness G → resultant_height_bounds_2 G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (threshold_val : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.has_nat_size ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T threshold_val 𝒮.W = 0 →
    bounded_height_framework.V.integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) T threshold_val 𝒮.W → 𝒮.analytic_extension_into_cone c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (h_total_degree_bound_4 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.analytic_extension_into_cone (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 →
      𝒮.basis_decomposition_data (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_4 (fun b k => (z b k : E)) →
        height_bound_exists_diophantine_approximation_framework_2 (G' g) (G' g * (H + |h|)) t ∨ 𝒮.basis_decomposition_data c t ϑ fun b k => (z b k : ℚ)

end main_conjecture_statements
end bounded_height_framework.V.four_distinct_indices
