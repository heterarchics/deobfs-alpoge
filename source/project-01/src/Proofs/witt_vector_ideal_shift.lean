import Proofs.monomial_elimination_data

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

def ideal_membership_propagation : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → filtration_existence_witt_vector_valuation_filtration_3 𝒪 𝓡 𝓕 len

def weighted_bound_monotonicity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → polynomial_membership_product_condition p m ρ θ k Q → polynomial_membership_product_condition p m ρ θ' k' Q

def shift_equals_coeff_one : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : valuation_ring_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι), edge_point p m x 1 Q = shift p m x Q

def finsupp_weight_graded_submodule : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, derivation_in_unit_ball p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : spanning_communicator_condition fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I i < d →
    (edge_point p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : spanning_communicator_condition fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I i < d →
    (edge_point p m x (ν * a) Q).coeff I ∈ 𝔅 * witt_filter_submodule p K (m + 1) w (c * θ : ℕ)

end bounded_height_framework_2.witt_vector_valuation_filtration
