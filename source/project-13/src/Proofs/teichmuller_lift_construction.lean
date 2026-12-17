import Proofs.height_bound_construction
import Proofs.witt_vector_valuation_filtration
import Proofs.witt_vector_height_bounds_2

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization bounded_height_framework.V.height_bound_assembly
  bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_structure_system_frame witt_vector_truncation_agreement_core_diophantine_approximation)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial derivation_height_bounds)
open bounded_height_framework.height_bound_implications.subalgebra_extension_existence (standard_basis_data)
open Fintype (card)
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def axiom_polynomial_existence : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, main_estimates_and_descent (G (N + E)) τ ∧
    power_sum_identity_witt_vector_valuation_filtration_2 E τ

def existence_of_reduced_system : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (M g : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g → is_good_parameter g 𝒜 → main_estimates_and_descent g τ →
    ∃ ℬ, is_good_parameter (G g) ℬ ∧ hasse_deriv_condition 𝒜 M τ ℬ

def transfer_ideal_property_teichmuller_lift_construction : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : auxiliary_decomposition_data_height_bound_specialization γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.nondegenerate_derivative_condition I → power_sum_identity_witt_vector_valuation_filtration_2 E τ → hasse_deriv_condition 𝒜 M τ ℬ →
    auxiliary_prop_for_main_result ℬ I d e δ C r ρ → auxiliary_prop_for_main_result 𝒜 I d e δ C r ρ
end Covers

open MvPolynomial

def lifting_with_witt_vectors_teichmuller_lift_construction : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ)
    (𝓜 : auxiliary_structure_system_frame γ s Φ B)
  (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), root_inversion_property 𝓜 I → theta_difference_representation 𝓜 I → bounded_model_condition g 𝓜 →
      ∃ N ≤ G g,
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → ideal_vanishes_at_point_diophantine_approximation_framework_2_3 I c → ∃ ρ :
        tree_lift_data p Φ (computable_with_exp_bound (witt_mv_polynomial K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J,
          ((ρ f).coeff j).coeff J ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N * degree_2 p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : tree_lift_data p (Fin s) A) (Θ : WittVector p A)
          (v : tree_lift_data p Φ A),
        unit_solution_condition 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : grid_index_type fun _ : Fin s => n, t ≤ degree_2 p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (tiling_type : WittVector p A) (v' : tree_lift_data p Φ A),
          unit_solution_condition 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) tiling_type v' ∧ ∀ f,
              witt_vector_truncation_agreement_core_diophantine_approximation n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x =>
                (ε x.1.1).coeff x.1.2) (ρ f)))

end bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
