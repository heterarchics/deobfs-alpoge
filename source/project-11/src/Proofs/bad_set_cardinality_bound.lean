import Proofs.bounded_height_lifting

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

def bad_set_cardinality_bound (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (degree_bound_formula_height_bound_main_4 N s' W + 1)

def height_bound_expression_height_bound_main_4 (N g W D l' : ℕ) : ℕ :=
  100 * (aux_bound_nwdl N W D l' + aux_bound_ng N g + 3) * (N + 1) ^ 2 * (aux_bound_ng N g + g + 2)

def eval_sum_type_case {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : system_data σ r) (ε : Fin s ≃ σ)
    (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := data_structure_from_components ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = build_triple z k) ∨ y = aeval x (jacobian_matrix_outside_set
      fun i => height_bound_framework_3.recursive_height_bound_chain.subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : reduction_problem_data σ s 𝓛.s r, κ.place_good_condition z W ∧ (y = κ.sieve_main_bound z ∨ (∃ i, y = κ.reduction_leading_minor z i) ∨
      y = (κ.power_param z D W l').1 / (κ.power_param z D W l').2.1 ∨ ∃ i, y =
          (κ.indicator_map z i).1 / (κ.indicator_map z i).2.1))}

def extended_polynomial_rename {σ : Type} {r : ℕ} (𝓛 : system_data σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def absolute_value_and_determinant_bounds : Prop := polynomial_l1_norm_height → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : system_data σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.size_parameter_class g → 𝓛.good_point_structure_auxiliary_data_good_points x V A → r' ≤ card σ →
  (∀ b l, bounded_rational_expression g (Sum.elim c' x) (ν b l)) →
  let P := eval_sum_type_case 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ bad_set_cardinality_bound (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, bounded_rational_expression (height_bound_expression_height_bound_main_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def lattice_solution_property : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : system_data σ r)
    (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.size_parameter_class g → 𝓛.good_point_structure_auxiliary_data_good_points x V A → (∀ i, main_estimates_and_descent g (extended_polynomial_rename 𝓛 γ' i)) ∧
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => height_bound_framework_3.recursive_height_bound_chain.subst (Sum.elim 𝓛.c c') (extended_polynomial_rename 𝓛 γ' i)) x

def transfer_solution_prop : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : system_data σ r) (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (𝓜 : number_field_height_closure.recursive_system_structure γ
      𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (valuation_ratio_of_bases : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), root_system_properties_multivariate_polynomial_homogeneous 𝓜 I → q ∘ co = x →
  solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) ∧ mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim 𝓛.c c') x (den f) * q (sym f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim 𝓛.c c') x (num
        f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), ideal_vanishes_at_point_multivariate_polynomial_homogeneous I
      c →
    hensel_lifting_filtration.is_solution_def 𝓜 c T Θ v → (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f)) ∧
      v (sym f) * mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c ∘ valuation_ratio_of_bases) (v ∘ co) (den f) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c ∘ valuation_ratio_of_bases) (v ∘ co) (num
          f)) →
    (∀ h, main_estimates_and_descent (2 * (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (Sum.elim 𝓛.c c') x h = 0 → mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (c ∘ valuation_ratio_of_bases) (v ∘ co) h = 0) →
    𝒩.parameter_size_constraints_complexity_degree_bounds 𝓛 δ D W l' (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v

def height_and_degree_bounds : Prop := cubic_lower_bound → rational_function_split → kappa_map_commutes → polynomial_height_bound →
  problem_data_encoding → absolute_value_and_determinant_bounds
def evaluation_consistency : Prop := polynomial_l1_norm_height → denominator_clearing_height → degree_height_transfer → tangent_and_span_property → ball_containment_aeval →
  kappa_map_commutes → transfer_solution_prop

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
