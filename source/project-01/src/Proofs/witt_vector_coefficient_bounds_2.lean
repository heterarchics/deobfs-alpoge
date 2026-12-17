import Proofs.teichmuller_lift_division

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def witt_matrix_construction [DecidableEq ι] (x : valuation_ring_structure p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def witt_vector_polynomial_construction (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : valuation_ring_structure p (Option ι) (computable_with_exp_bound S fun _ : Option ι => m + 1) :=
  let Y := teichm_ller_lift p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * unit_correction_factor p h (-e l) n - 1
end Defs

def witt_coefficient_expansion_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (e : ι → ℤ) (x : valuation_ring_structure p ι S) (u₁ : WittVector p S)
  (I : spanning_communicator_condition fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (edge_point p m x (witt_matrix_construction p x u₁ e δ) Q).coeff I = ∑ J ∈ (evaluated_lifted_polynomial p m Q x u₁ e δ n).support,
      (evaluated_lifted_polynomial p m Q x u₁ e δ n).coeff J * (ev K _ (witt_vector_polynomial_construction p m u₁ e δ n) (monomial J 1)).coeff I

def witt_vector_unit_coefficient_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    witt_filter_submodule p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def witt_vector_monomial_coefficient_bound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : spanning_communicator_condition fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (witt_vector_polynomial_construction p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ witt_filter_submodule p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def implies_main_to_secondary : Prop := phase_map_structure_matrix_quadratic_forms_2 → witt_coefficient_expansion_prop
def implies_base_to_coefficient_bound : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → witt_vector_unit_coefficient_bound
def implies_coefficient_to_monomial_bound : Prop := abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → phase_map_structure_matrix_quadratic_forms_2 → witt_vector_unit_coefficient_bound → witt_vector_monomial_coefficient_bound
def implies_monomial_to_final : Prop :=
  abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → linear_map_laurent_valuation → witt_coefficient_expansion_prop → witt_vector_monomial_coefficient_bound → main_division_statement

end bounded_height_framework_2.witt_vector_valuation_filtration
