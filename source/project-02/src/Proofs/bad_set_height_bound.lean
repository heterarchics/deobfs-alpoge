module
public import Proofs.lifting_data_conclusions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)

def bad_set_cardinality_bound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (degree_bound_formula_height_bound_main_4 N s' W + 1)

def height_bound_expression_height_bound_main_4 (N g W D l' : ℕ) : ℕ :=
  100 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + 3) * (N + 1) ^ 2 * (aux_bound_ng N g + g + 2)

def tower_bound_expression_height_bound_main_4 (a g : ℕ) : ℕ := (a + g + 2) ^ (5 * a + 50)

def generating_finset {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := make_rational_matrix_data ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = build_triple z k) ∨ y = aeval x (wit_jacobian_determinant fun i => subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else ring_hom_from_pq 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : reduction_problem_data σ s 𝓛.s r, κ.analytic_extension_into_cone z W ∧ (y = κ.lift_to_extended_index z ∨ (∃ i, y = κ.indicator_polynomial z i) ∨
      y = (κ.modified_energy_functional z D W l').1 / (κ.modified_energy_functional z D W l').2.1 ∨ ∃ i, y = (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1))}

def extended_polynomial_rename {σ : Type} {r : ℕ} (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def main_bad_set_prop_height_bound_main_4 : Prop := polynomial_l1_norm_height → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.has_nat_size g → 𝓛.solution_point_data x V A → r' ≤ card σ →
  (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  let P := generating_finset 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ bad_set_cardinality_bound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def tower_specialization_property : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.has_nat_size g → 𝓛.solution_point_data x V A → (∀ i, bounded_height_number_field_structure g (extended_polynomial_rename 𝓛 γ' i)) ∧
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim 𝓛.c c') (extended_polynomial_rename 𝓛 γ' i)) x

def transfer_property_prop : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (valuation_ratio_of_bases : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), implicit_function_property 𝓜 I → q ∘ co = x →
  lifting_data_height_bound_main_4 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, bounded_height_number_field_structure e (num f) ∧ bounded_height_number_field_structure e (den f) ∧ ring_hom_from_pq (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    ring_hom_from_pq (Sum.elim 𝓛.c c') x (den f) * q (sym f) = ring_hom_from_pq (Sum.elim 𝓛.c c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), complex_algebraic_independence_condition I c → is_cone_point 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f)) ∧
      v (sym f) * ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f) = ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) (num f)) →
    (∀ h, bounded_height_number_field_structure (2 * (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      ring_hom_from_pq (Sum.elim 𝓛.c c') x h = 0 → ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) h = 0) →
    𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v

def bound_dominance_prop : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + bad_set_cardinality_bound N s' W ≤ tower_bound_expression_height_bound_main_4 a g ∧ height_bound_expression_height_bound_main_4 N g W D l' ≤ tower_bound_expression_height_bound_main_4 a g ∧
    2 * (combined_degree_bound_height_bound_main_4 N g W D l' + 1) * (bad_set_cardinality_bound N s' W * height_bound_expression_height_bound_main_4 N g W D l' + 1) ≤ tower_bound_expression_height_bound_main_4 a g ∧
    degree_bound_formula_height_bound_main_4 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ tower_bound_expression_height_bound_main_4 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ tower_bound_expression_height_bound_main_4 a g ∧
    tower_bound_expression_height_bound_main_4 a g ≤ tower_growth_function_number_field_approximation_and_witt_vectors a g

def height_and_degree_bounds : Prop := cubic_lower_bound → rational_function_split → kappa_map_commutes → polynomial_height_bound → problem_data_encoding →
  main_bad_set_prop_height_bound_main_4
def evaluation_consistency_2 : Prop := polynomial_l1_norm_height → denominator_clearing_height → degree_height_transfer → variable_type_substitution → ball_containment_aeval → kappa_map_commutes →
  transfer_property_prop
def implication_chain_three_prop : Prop := tower_specialization_property → main_bad_set_prop_height_bound_main_4 → matrix_sum_elim → problem_data_encoding → transfer_property_prop → bound_dominance_prop →
  theorem_chain_two_field_jacobian_criterion_main

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
