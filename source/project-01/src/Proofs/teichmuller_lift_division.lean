import Proofs.witt_vector_filtration_13

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def unit_correction_factor {A : Type} [CommRing A] (h : WittVector p A) (e : ℤ) (n : ℕ) : WittVector p A :=
  (1 + h) ^ e.toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ (-e).toNat

def teichmuller_lift_component (x : valuation_ring_structure p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) :
    valuation_ring_structure p ι (computable_with_exp_bound S fun _ : Option ι => m + 1) := fun l =>
  WittVector.map C (x l) *
    unit_correction_factor p ((δ : WittVector p _) * WittVector.map C u₁ *
      teichm_ller_lift p (fun _ : Option ι => m + 1) S none) (e l) n *
    (1 + teichm_ller_lift p (fun _ : Option ι => m + 1) S (some l))

def evaluated_lifted_polynomial {K : Type} [Field K] [Algebra K S] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (x : valuation_ring_structure p ι S)
    (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : computable_with_exp_bound S fun _ : Option ι => m + 1 :=
  ev K _ (teichmuller_lift_component p m x u₁ e δ n) Q

def hypothesis_bundle_witt_vector_valuation_filtration_3 {K κ η : Type} [Field K] [Algebra K S] [Fintype ι]
    (Γ θ D k c ε N δ : ℕ) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (e : ι → ℤ) (x u' t : valuation_ring_structure p ι S) (u : WittVector p S)
    (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S)) (w : η → WittVector p S) :
    Prop :=
  2 * m + 2 ≤ Γ ∧ m + θ + D + N + ε + card ι + ∑ l, (e l).natAbs ≤ k ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k ∧
    wit_teichmuller_approximation p m K Q D k e ε N ∧ (δ = 1 ∧ ε = 0 ∨ δ = 0 ∧ ∀ a, y (none, a) = 0) ∧
    (∀ l, t l * u' l = u ^ ε) ∧ (∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) ∧
    (∀ l a, u * v l a = x l * (u * y (some l, a) + e l * y (none, a))) ∧ witt_vector_is_unit p m K w c u ∧
    (∀ l, witt_vector_is_unit p m K w c (x l)) ∧ ∀ i, derivation_in_unit_ball p K (m + 1) w c (y i)
end Defs

def main_division_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (e : ι → ℤ) (x u' t : valuation_ring_structure p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S),
  hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  ∃ M : (spanning_communicator_condition fun _ : Option ι => m + 1) → (spanning_communicator_condition fun _ : κ => m + 1) → S,
    (∀ I, index p m Γ I < (θ + 1) * p ^ m → (edge_point p m x v Q).coeff I =
      ∑ J ∈ (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).support, (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) ∧
    (∀ J I, M J I ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧
    (∀ J I, ∀ a ≤ k + 1, u.coeff 0 ^ (a * p ^ m) * M J I ∈ witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) ∧
    ∀ J I, index p m Γ I < index p m Γ J + p ^ m → u.coeff 0 ^ (δ * p ^ m) * M J I ∈
      witt_filter_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ)

def submodule_membership_statement_witt_vector_valuation_filtration_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (e : ι → ℤ) (x u' t : valuation_ring_structure p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 → main_arithmetic_geometry_results p m Γ θ x Q 𝔅 →
    ∀ J, index p m Γ J < θ * p ^ m → (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def submodule_span_statement : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ θ D k c ε N δ : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] [Fintype ι] [Fintype κ] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (e : ι → ℤ) (x u' t : valuation_ring_structure p ι S)
  (u u₁ : WittVector p S) (y : Option ι × κ → WittVector p S) (v : Matrix ι κ (WittVector p S))
  (w : η → WittVector p S) (𝔅 : Submodule K S),
  hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w → u * u₁ = 1 →
  (∀ J, index p m Γ J < θ * p ^ m → (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈ 𝔅 * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)) →
    ∀ J, index p m Γ J < (θ + 1) * p ^ m → u.coeff 0 ^ (N * p ^ m) * (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J ∈
      Submodule.span K {(∏ l, (x l).coeff 0) ^ (D * p ^ m)} * witt_filter_submodule p K (m + 1) (Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y) ((k + 2) ^ 5 : ℕ) ⊔ 𝔅 * witt_filter_submodule p K (m + 1) w ((c + k + 2) ^ 6 : ℕ)

def main_theorem_conditional_witt_vector_valuation_filtration_3 : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → linear_map_laurent_valuation → main_division_statement
def submodule_theorem_conditional_witt_vector_valuation_filtration_3_2 : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → submodule_membership_statement_witt_vector_valuation_filtration_3
def span_theorem_conditional : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → submodule_span_statement

end bounded_height_framework_2.witt_vector_valuation_filtration
