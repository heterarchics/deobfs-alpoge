import Proofs.witt_vector_filtration_18

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {K S σ ν κ : Type} [Field K] [CommRing S] [Algebra K S]
  [Fintype σ] [Fintype ν] [Fintype κ]

def witt_vector_map_definition (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : valuation_ring_structure p (σ ⊕ ν) (computable_with_exp_bound S fun _ : κ => m + 1) :=
  fun l => ∑ a, WittVector.map C (v l a) * teichm_ller_lift p (fun _ : κ => m + 1) S a

def evaluate_polynomial_system_witt_vector_valuation_filtration_3 (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) : valuation_ring_structure p (σ ⊕ ν) (computable_with_exp_bound S fun _ : κ => m + 1) :=
  fun l => eval₂ (WittVector.map C) (witt_vector_map_definition p m v) (substituted_polynomial_map p ρ x l)

def jacobian_derivative_form (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) : valuation_ring_structure p (ν × A) S :=
  fun i => ∑ l, witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i.1)) * v l i.2

def bounded_submodule_from_evaluation (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
    (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (U : ℕ) : Submodule K S :=
  Submodule.map (ev K (fun _ : ν × A => m + 1) (jacobian_derivative_form p ρ x v A)).toLinearMap
    (weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m) ⊓
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν × A => m + 1) K 1 ((U : ℝ) / p ^ m))
end Defs

def coefficient_membership_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν))
  (x : valuation_ring_structure p (σ ⊕ ν) S) (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S))
  (w : η → WittVector p S) (I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) →
  polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
  index p m Γ I' ≤ (θ + k + 1) * p ^ m →
    (evaluated_polynomial_coefficient p m x g Q).coeff I' ∈ witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def coefficient_equality_via_evaluation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ k d : ℕ) (K S σ ν κ η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Fintype κ] [DecidableEq κ] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
  (Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (v : Matrix (σ ⊕ ν) κ (WittVector p S))
  (w : η → WittVector p S) (I : spanning_communicator_condition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → polynomial_pair_degree_condition p m K w d ((θ + k + 1) * p ^ m) (substituted_polynomial_map p ρ x) g →
  index p m Γ I < (θ + 1) * p ^ m →
    (edge_point p m x v Q).coeff I =
      (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v)
        (evaluated_polynomial_coefficient p m x g Q)).coeff I

def coefficient_in_supremum_submodule : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c k : ℕ)
  (K S σ ν κ η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (v : Matrix (σ ⊕ ν) κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (I' : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1) (I : spanning_communicator_condition fun _ : κ => m + 1),
  2 * m + 2 ≤ Γ → m + Γ + θ + card (σ ⊕ ν) ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l) ∧ ∀ a, derivation_in_unit_ball p K (m + 1) w c (v l a)) →
  index p m Γ I < (θ + 1) * p ^ m →
    (ev S (fun _ : σ ⊕ ν => m + 1) (evaluate_polynomial_system_witt_vector_valuation_filtration_3 p m ρ x v) (monomial I' 1)).coeff I ∈
      ⨆ (U : ℕ) (_ : index p m Γ I' + ∑ i, iterated_power_tower_bounded_height_finiteness p I' (Sum.inr i) ≤
          index p m Γ I + ∑ a ∈ Aᶜ, iterated_power_tower_bounded_height_finiteness p I a + U ∧ U ≤ ∑ a ∈ A, iterated_power_tower_bounded_height_finiteness p I a),
        bounded_submodule_from_evaluation p m ρ x v A U * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 4 : ℕ)

def main_result_part_one_witt_vector_valuation_filtration_3 : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → coefficient_membership_bound
def witt_vector_truncation_divisibility : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → coefficient_equality_via_evaluation
def main_result_part_three : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → coefficient_in_supremum_submodule
def main_result_combined_witt_vector_valuation_filtration_3_2 : Prop :=
  abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → coefficient_membership_bound → coefficient_equality_via_evaluation → coefficient_in_supremum_submodule →
    extended_coefficient_membership_witt_vector_valuation_filtration_3_2

end bounded_height_framework_2.witt_vector_valuation_filtration
