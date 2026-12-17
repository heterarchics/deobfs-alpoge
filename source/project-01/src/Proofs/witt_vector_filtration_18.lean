import Proofs.witt_vector_filtration_13

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]

def substituted_polynomial_map (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S) :=
  Sum.elim (fun s => X (Sum.inl s)) fun i =>
    aeval (fun l => C (x l) + X l) (MvPolynomial.map (WittVector.map (algebraMap K S)) (ρ i)) -
      C (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i))

def polynomial_pair_degree_condition (K : Type) [Field K] [Algebra K S] {η : Type} (w : η → WittVector p S) (d T : ℕ)
    (h g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) : Prop :=
  ∀ l, (g l).coeff 0 = 0 ∧ (∀ a, derivation_in_unit_ball p K (m + 1) w (d * a.degree : ℕ) ((g l).coeff a)) ∧
    (∀ a ∈ (aeval g (h l) - X l).support, T < a.degree) ∧ ∀ a ∈ (aeval h (g l) - X l).support, T < a.degree

def evaluated_polynomial_coefficient (x : valuation_ring_structure p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1 :=
  ev K _ (fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) (g l)) Q
end Defs

def existence_of_degree_bounded_polynomials : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p] [Field S]
  [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S) (w : η → WittVector p S),
  card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) →
  witt_vector_is_unit p m K w c (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)) →
    ∃ g, polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g

def coefficient_membership_submodule_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) → polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
  main_arithmetic_geometry_results p m Γ θ x Q 𝔅 → index p m Γ I < θ * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I ∈ 𝔅 * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def coefficient_membership_ideal_product_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ t c k T : ℕ) (K S σ ν η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ → m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m →
  (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → polynomial_membership_product_condition p m ρ t k Q →
  (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) → witt_vector_is_unit p m K w c (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)) →
  polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g → index p m Γ I ≤ T →
  ∑ i, iterated_power_tower_bounded_height_finiteness p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def extended_coefficient_membership_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ t k c : ℕ) (K S σ ν κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S) (𝔅 : Submodule K S) (I : spanning_communicator_condition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → t ≤ k → (∀ i, (ρ i).totalDegree ≤ k) → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l) ∧ ∀ a, derivation_in_unit_ball p K (m + 1) w c (v l a)) →
  polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) ((θ + k + 1) * p ^ m) (substituted_polynomial_map p ρ x) g →
  (∀ I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1, index p m Γ I' < θ * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I' ∈ 𝔅 * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  (∀ I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1, index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    ∑ i, iterated_power_tower_bounded_height_finiteness p I' (Sum.inr i) + p ^ m ≤ t * p ^ m → (evaluated_polynomial_coefficient p m x g Q).coeff I' ∈
      eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k (fun i : ν => witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)) →
  index p m Γ I < (θ + 1) * p ^ m → ∑ a ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I a + 3 * p ^ m ≤ t * p ^ m → (edge_point p m x v Q).coeff I ∈
    (𝔅 ⊔ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k fun i : ν × Option A =>
      i.2.elim (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i.1)) fun a => ∑ l, witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i.1)) * v l a) *
      witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 10 : ℕ)

def vanishing_under_unit_condition_witt_vector_valuation_filtration_3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) S),
  k < t → polynomial_membership_product_condition p m ρ t k Q → IsUnit (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)) → Q = 0

def coeffs_in_valuation_subgroup : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → formal_inverse_function_exists → existence_of_degree_bounded_polynomials
def witt_filtration_weight_coefficient_bounds : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → coefficient_membership_submodule_witt_vector_valuation_filtration_3_2
def witt_vector_coeff_truncation_eval : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → coefficient_membership_ideal_product_witt_vector_valuation_filtration_3_2
def witt_filtration_axioms_witt_vector_valuation_filtration_3 : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → linear_map_laurent_valuation → extended_coefficient_membership_witt_vector_valuation_filtration_3_2

end bounded_height_framework_2.witt_vector_valuation_filtration
