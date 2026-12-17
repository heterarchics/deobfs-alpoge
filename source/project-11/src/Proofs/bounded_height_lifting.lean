import Proofs.height_bound_constructions

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

structure solution_structure_bounded_height_main_theorem {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : system_data σ r)
    (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.size_parameter_class g
  degree : ∀ i, (height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.good_point_structure_auxiliary_data_good_points x V A
  normal : ∀ b, 𝓛.tangent_condition x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = data_structure_from_components 𝒩.ε x V A ν
  named : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (jacobian_matrix_outside_set fun i => height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((data_structure_from_components 𝒩.ε x V A ν).A (.inl i))
    ((data_structure_from_components 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  branch_shift : ∀ f, (𝒩.adjoin_subalgebra f).bounded_error_term W
  submatrix_determinant_matrix_quadratic_forms_2 : ∀ f, (∃ p, q (nm p) = (𝒩.adjoin_subalgebra f).sieve_main_bound (data_structure_from_components 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.adjoin_subalgebra f).reduction_leading_minor (data_structure_from_components 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  polarization_condition_dual_rational_subgroup : ∀ f, local_constraint_prop q (𝒩.adjoin_subalgebra f).real (some (𝒩.classes.β f))
      ((𝒩.adjoin_subalgebra f).power_param (data_structure_from_components 𝒩.ε x V A ν) D W l') ∧
    ∀ i, local_constraint_prop q (𝒩.adjoin_subalgebra f).real (𝒩.classes.z f i)
        ((𝒩.adjoin_subalgebra f).indicator_map (data_structure_from_components 𝒩.ε x V A ν) i)

def degree_height_transfer : Prop := polynomial_l1_norm_height →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c z.x (𝓛.ρ i) = 0 ∧ (height_bound_framework_3.recursive_height_bound_chain.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (jacobian_matrix_outside_set fun i => height_bound_framework_3.recursive_height_bound_chain.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def tangent_and_span_property : Prop := polynomial_l1_norm_height → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def ball_containment_aeval : Prop := polynomial_l1_norm_height → kappa_map_commutes →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : system_data σ r) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm →
  algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.adjoin_subalgebra f).place_good_condition z W ∧ local_constraint_prop v (𝒩.adjoin_subalgebra f).real (some (𝒩.classes.β f))
    ((𝒩.adjoin_subalgebra f).power_param z D W l') ∧ ∀ i, local_constraint_prop v (𝒩.adjoin_subalgebra f).real (𝒩.classes.z f i)
        ((𝒩.adjoin_subalgebra f).indicator_map z i)

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
