import Proofs.witt_vector_filtration_18

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms perturbed_point)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def lift_witt_vector_element {S σ ν : Type} [CommRing S] (x : valuation_ring_structure p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    valuation_ring_structure p (σ ⊕ ν) (computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def ideal_of_index_lt (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (computable_with_exp_bound S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def evaluation_difference_in_truncation_ideal : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : local_chart_data_theta_series_lie_algebra K (m + 1) ν), 2 * m + 2 ≤ Γ →
  polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
    ev K _ (fun i => witt_eval_hom_witt_vector_polynomial_idioms p K (lift_witt_vector_element p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (witt_eval_hom_witt_vector_polynomial_idioms p K x (ρ i)) +
          teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ ideal_of_index_lt p m Γ T (σ ⊕ ν) S

def coefficient_membership_from_multiplicity : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : local_chart_data_theta_series_lie_algebra K (m + 1) ν) (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1),
  M ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 t ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => m + 1) K 1 k →
  ∑ i, iterated_power_tower_bounded_height_finiteness p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + teichm_ller_lift p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ eigenform_submodule_witt_vector_valuation_filtration_3 p K (m + 1) k r

def evaluation_coefficient_bounded : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)) (I : spanning_communicator_condition fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) →
  polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g → B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (lift_witt_vector_element p m x g) B).coeff I ∈ witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def existence_of_inverting_element : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : valuation_ring_structure p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, derivation_in_unit_ball p K (m + 1) w c (x l)) → witt_vector_is_unit p m K w c (witt_eval_hom_witt_vector_polynomial_idioms p K x (det_ratio_def ρ)) →
  polynomial_pair_degree_condition p m K w ((c + k + 2) ^ 4) T (substituted_polynomial_map p ρ x) g →
    ∃ V : computable_with_exp_bound S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ witt_filter_submodule p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (witt_eval_hom_witt_vector_polynomial_idioms p K (lift_witt_vector_element p m x g) (det_ratio_def ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        ideal_of_index_lt p m Γ T (σ ⊕ ν) S

def witt_vector_bounded_coefficients : Prop := phase_map_structure_matrix_quadratic_forms_2 → evaluation_difference_in_truncation_ideal
def witt_valuation_submodule : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → evaluation_coefficient_bounded
def growth_submodule_polynomial_bounds : Prop :=
  abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → existence_of_inverting_element

end bounded_height_framework_2.witt_vector_valuation_filtration
