module
public import Proofs.modified_derivative_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def schinzel_main_property : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → bounded_univariate_poly_of_mv g W → bounded_univariate_poly_of_mv g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ W = 0 → integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) T Θ W →
  poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → poly_eval_via_split_hom c t ϑ W = 0 →
    height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * H) t ∨ poly_eval_via_split_hom c t ϑ f ≠ 0

def wronskian_degree_bounds : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.size_bound_class ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.analytic_extension_into_cone c t ϑ → AlgebraicIndependent ℚ T → poly_eval_via_split_hom (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  integral_over_ideal.separable_polynomial_condition (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (h_total_degree_bound_6 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.analytic_extension_into_cone (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_6 →
    𝒮.bounded_basis_structure (algebraMap ℚ E ∘ c) t₀ h_total_degree_bound_6 (fun b k => (z b k : E)) →
      height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (H + |h|)) t ∨ 𝒮.bounded_basis_structure c t ϑ fun b k => (z b k : ℚ)

def main_hypothesis_with_iterated_bound : Prop := ∀ a G, dominates_tower a G → resultant_height_bounds_3 G → height_bound_from_witness G → schinzel_main_property G^[3]
def sextuple_iterate_extended_schinzel : Prop := ∀ a G, dominates_tower a G → schinzel_main_property G^[3] → wronskian_degree_bounds a G^[6]

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive
