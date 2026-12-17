import Proofs.bounding_exponent_conditions
import Proofs.tale_point_data

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_polynomial_system_height_bound_transcendence
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data

def cubic_lower_bound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A →
  ∀ l, (∀ i, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim c₀ x) (A k l)

def matrix_sum_elim : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def main_theorem_implication_height_bound_main_4 : Prop := polynomial_l1_norm_height → cramer_rule_determinant → cubic_lower_bound

structure lifting_data_height_bound_main_4 {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : system_data σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.size_bound_class g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : tale_point_data 𝓛 c₀ x V A
  normal : ∀ b, tangent_direction_condition 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = build_normalized_data 𝒩.ε x V A ν
  named : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (wit_jacobian_determinant fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else ring_hom_from_pq c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((build_normalized_data 𝒩.ε x V A ν).A (.inl i))
    ((build_normalized_data 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  branch_shift : ∀ f, (𝒩.adjoin_subalgebra f).branch_shift_constraint W
  submatrix_determinant_matrix_quadratic_forms_2 : ∀ f, (∃ p, q (nm p) = (𝒩.adjoin_subalgebra f).lift_to_extended_index (build_normalized_data 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.adjoin_subalgebra f).reduction_leading_minor (build_normalized_data 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  polarization_condition_dual_rational_subgroup : ∀ f, modular_correspondence q (𝒩.adjoin_subalgebra f).real (some (𝒩.classes.β f))
      ((𝒩.adjoin_subalgebra f).power_param (build_normalized_data 𝒩.ε x V A ν) D W l') ∧
    ∀ i, modular_correspondence q (𝒩.adjoin_subalgebra f).real (𝒩.classes.z f i) ((𝒩.adjoin_subalgebra f).indicator_map (build_normalized_data 𝒩.ε x V A ν) i)

def degree_height_transfer : Prop := polynomial_l1_norm_height → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, ring_hom_from_pq c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (wit_jacobian_determinant fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, ring_hom_from_pq c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else ring_hom_from_pq c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def tangent_space_property : Prop := polynomial_l1_norm_height → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, ring_hom_from_pq c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, ring_hom_from_pq c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def real_solution_property : Prop := polynomial_l1_norm_height → kappa_map_commutes → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.adjoin_subalgebra f).place_good_condition z W ∧ modular_correspondence v (𝒩.adjoin_subalgebra f).real (some (𝒩.classes.β f)) ((𝒩.adjoin_subalgebra f).power_param z D W l') ∧
    ∀ i, modular_correspondence v (𝒩.adjoin_subalgebra f).real (𝒩.classes.z f i) ((𝒩.adjoin_subalgebra f).indicator_map z i)

def bad_set_definition_height_bound_main_4 {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : system_data σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := build_normalized_data ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = build_triple z k) ∨ y = aeval x (wit_jacobian_determinant fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else ring_hom_from_pq c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : reduction_problem_data σ s 𝓛.s r, κ.place_good_condition z W ∧ (y = κ.lift_to_extended_index z ∨ (∃ i, y = κ.reduction_leading_minor z i) ∨
      y = (κ.power_param z D W l').1 / (κ.power_param z D W l').2.1 ∨ ∃ i, y = (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1))}

def main_bad_set_prop_height_bound_main_4 : Prop := polynomial_l1_norm_height → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  let P := bad_set_definition_height_bound_main_4 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ bad_set_cardinality_bound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def no_common_zero_property : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.size_bound_class g → tale_point_data 𝓛 c₀ x V A → (∀ i, main_estimates_and_descent g (extended_polynomial_rename 𝓛 γ' i)) ∧
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (extended_polynomial_rename 𝓛 γ' i)) x

def transfer_property_prop : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : system_data σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (valuation_ratio_of_bases : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), implicit_function_property 𝓜 I → q ∘ co = x →
  lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) ∧ ring_hom_from_pq (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    ring_hom_from_pq (Sum.elim c₀ c') x (den f) * q (sym f) = ring_hom_from_pq (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → is_common_zero_point 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f)) ∧
      v (sym f) * ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f) = ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) (num f)) →
    (∀ h, main_estimates_and_descent (2 * (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      ring_hom_from_pq (Sum.elim c₀ c') x h = 0 → ring_hom_from_pq (c ∘ valuation_ratio_of_bases) (v ∘ co) h = 0) →
    𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v

def height_and_degree_bounds : Prop := cubic_lower_bound → rational_function_split → kappa_map_commutes → polynomial_height_bound → problem_data_encoding →
  main_bad_set_prop_height_bound_main_4

def evaluation_consistency : Prop := polynomial_l1_norm_height → denominator_clearing_height → degree_height_transfer → tangent_space_property → real_solution_property → kappa_map_commutes →
  transfer_property_prop

def main_implication : Prop := no_common_zero_property → main_bad_set_prop_height_bound_main_4 → matrix_sum_elim → problem_data_encoding → transfer_property_prop → power_bound_inequalities_4 →
  theorem_chain_two_field_jacobian_criterion_main

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_polynomial_system_height_bound_transcendence
