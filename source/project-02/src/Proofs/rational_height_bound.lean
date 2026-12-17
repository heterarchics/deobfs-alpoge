module
public import Proofs.specialization_degree_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

def rational_function_split : Prop := polynomial_l1_norm_height → ∀ (g e : ℕ) (τ Ψ K : Type) [Fintype Ψ] [Field K] (w : τ → K)
  (q : Ψ → K) (P Q : MvPolynomial (τ ⊕ Ψ) ℤ), (∀ f, bounded_rational_expression e w (q f)) → bounded_height_number_field_structure g P → bounded_height_number_field_structure g Q →
  aeval (Sum.elim w q) Q ≠ 0 →
    bounded_rational_expression (2 * (g + 1) * (card Ψ * e + 1)) w (aeval (Sum.elim w q) P / aeval (Sum.elim w q) Q)

def denominator_clearing_height : Prop := polynomial_l1_norm_height → ∀ (g e : ℕ) (τ Ψ K S : Type) [Fintype Ψ] [Field K] [CommRing S]
  (y : τ → K) (w : τ → S) (num den : Ψ → MvPolynomial τ ℤ) (q : Ψ → K) (q' : Ψ → S),
  (∀ f, bounded_height_number_field_structure e (num f) ∧ bounded_height_number_field_structure e (den f)) → (∀ f, aeval y (den f) ≠ 0 ∧ aeval y (den f) * q f = aeval y (num f)) →
  (∀ f, IsUnit (aeval w (den f)) ∧ aeval w (den f) * q' f = aeval w (num f)) →
  algebraic_specialization_preservation (2 * (g + 1) * (card Ψ * e + 1)) y w → algebraic_specialization_preservation g (Sum.elim y q) (Sum.elim w q')

def cramer_rule_determinant : Prop := polynomial_l1_norm_height → ∀ (g : ℕ) (ι τ K : Type) [Fintype ι] [DecidableEq ι] [Field K] (w : τ → K)
  (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (y : ι → K), (∀ i j, bounded_height_number_field_structure g (M i j)) →
  (∀ i, bounded_height_number_field_structure g (b i)) → (∀ u : ι → K, (∀ i, ∑ j, aeval w (M i j) * u j = 0) → u = 0) →
  (∀ i, ∑ j, aeval w (M i j) * y j = aeval w (b i)) → ∀ j, bounded_rational_expression ((card ι + 1) * (g + card ι + 1)) w (y j)

def cubic_lower_bound : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.has_nat_size g → 𝓛.solution_point_data x V A →
  ∀ l, (∀ i, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim 𝓛.c x) (V i l)) ∧
    ∀ k, bounded_rational_expression (aux_bound_ng (card σ + r) g) (Sum.elim 𝓛.c x) (A k l)

def kappa_map_commutes : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ) (κ : reduction_problem_data σ s s' r)
  (S S' : Type) [CommRing S] [CommRing S'] (f : S →+* S') (z : matrix_data_bundle (σ ⊕ Fin r) s s' r' S),
  (∀ i, κ.indicator_polynomial (z.map f) i = f (κ.indicator_polynomial z i)) ∧ κ.lift_to_extended_index (z.map f) = f (κ.lift_to_extended_index z) ∧
    (∀ i, κ.indicator_map (z.map f) i = Prod.map f (Prod.map f id) (κ.indicator_map z i)) ∧
    κ.modified_energy_functional (z.map f) D W l' = Prod.map f (Prod.map f id) (κ.modified_energy_functional z D W l')

def polynomial_height_bound : Prop := polynomial_l1_norm_height → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r r' D W l' : ℕ)
  (κ : reduction_problem_data σ s s' r), s' ≤ card σ → κ.branch_shift_constraint W →
  let z := mv_polynomial_generators (σ ⊕ Fin r) s s' r'
  let b := aux_bound_nwdl (card σ + r) W D l'
  (∀ i, bounded_height_number_field_structure b (κ.indicator_polynomial z i)) ∧ bounded_height_number_field_structure b (κ.lift_to_extended_index z) ∧
    (∀ i, bounded_height_number_field_structure b (κ.indicator_map z i).1 ∧ bounded_height_number_field_structure b (κ.indicator_map z i).2.1) ∧
    bounded_height_number_field_structure b (κ.modified_energy_functional z D W l').1 ∧ bounded_height_number_field_structure b (κ.modified_energy_functional z D W l').2.1

def problem_data_encoding : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ),
  {κ : reduction_problem_data σ s s' r | κ.branch_shift_constraint W}.Finite ∧
    Set.ncard {κ : reduction_problem_data σ s s' r | κ.branch_shift_constraint W} ≤ degree_bound_formula_height_bound_main_4 (card σ + r) s' W

def matrix_sum_elim : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) (A : Matrix (Fin s') σ ℚ)
  (ν : Matrix (Fin r') σ ℚ), (∀ z : σ → ℚ, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def jacobian_degree_bound : Prop := polynomial_l1_norm_height → cramer_rule_determinant → cubic_lower_bound

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
