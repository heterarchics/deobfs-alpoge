import Proofs.schanuel_height_property

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum)
open Fintype (card)

def generic_specialization_condition {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def bounded_height_specialization_property (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : structure_submodule_embedding_data γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.size_bound_class ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.analytic_extension_into_cone c t ϑ → AlgebraicIndependent F T →
  poly_eval_via_split_hom (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → generic_specialization_condition c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (h_total_degree_bound_6 : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.analytic_extension_into_cone (algebraMap F E ∘ c) t₀ h_total_degree_bound_6 →
    𝒮.bounded_basis_structure (algebraMap F E ∘ c) t₀ h_total_degree_bound_6 (fun b k => algebraMap F E (z b k)) →
      height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * (H + |h|)) t ∨ 𝒮.bounded_basis_structure c t ϑ z

def inductive_hypothesis_wrapper_schanuel_height_main : Prop := poly_eval_specialization → ∀ a G, dominates_tower a G → schinzel_main_property G^[3] →
  bounded_height_specialization_property a G^[4]
end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
