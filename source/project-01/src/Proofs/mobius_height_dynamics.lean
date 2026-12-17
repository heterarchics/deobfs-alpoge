import Proofs.coprime_pair_dynamical_height
import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.valuation_compatible_data
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def to_additive_character (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def mapped_sub (f : coprime_homogeneous_pair K de) (x : Option K) : Option K := to_additive_character (f.H_det_one (option_to_vector x))

def regular_add_scalar (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def ratio_le_sum_cross (f : coprime_homogeneous_pair K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n

def weight_function_sieve_bilinear_intersection_axioms (f : coprime_homogeneous_pair K de) : ℝ := finrank ℚ K + log_height_of_coefficients de ![f.F, f.G]

theorem map_eval_eq_eval_map (f : coprime_homogeneous_pair K de) (x : Option K) : dynamical_height f x = ratio_le_sum_cross f (option_to_vector x) := rfl

end Defs

def galois_analytic_division_framework : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : coprime_homogeneous_pair K de),
  (regular_add_scalar f.F).natDegree ≤ de ∧ (regular_add_scalar f.G).natDegree ≤ de ∧ IsCoprime (regular_add_scalar f.F) (regular_add_scalar f.G) ∧
  ((regular_add_scalar f.F).coeff de ≠ 0 ∨ (regular_add_scalar f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), coeff_matrix_extract de ![f.F, f.G] (0, k) = (regular_add_scalar f.F).coeff k ∧
    coeff_matrix_extract de ![f.F, f.G] (1, k) = (regular_add_scalar f.G).coeff k) ∧
  (∀ v i, f.H_det_one v i = ∑ k : Fin (de + 1), coeff_matrix_extract de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.H_det_one ![x, 1] = ![(regular_add_scalar f.F).eval x, (regular_add_scalar f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.H_det_one v ≠ 0) ∧ ∀ (c : K) v, f.H_det_one (c • v) = c ^ de • f.H_det_one v

def exp_half_product : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def int_2x2_matrix : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.H_det_one v) - de * logHeight v| ≤ C * weight_function_sieve_bilinear_intersection_axioms f

def limit_height_properties : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.H_det_one^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (ratio_le_sum_cross f v)) ∧
    0 ≤ ratio_le_sum_cross f v ∧ |ratio_le_sum_cross f v - logHeight v| ≤ C * weight_function_sieve_bilinear_intersection_axioms f ∧ ratio_le_sum_cross f (f.H_det_one v) = de * ratio_le_sum_cross f v ∧
    (∀ c : K, c ≠ 0 → ratio_le_sum_cross f (c • v) = ratio_le_sum_cross f v) ∧ ratio_le_sum_cross f (option_to_vector (to_additive_character v)) = ratio_le_sum_cross f v

def valuation_integral_closure_convergence : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K),
  ∃ g : coprime_homogeneous_pair K de, weight_function_sieve_bilinear_intersection_axioms g = finrank ℚ K + log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.H_det_one (u.1.mulVec v) = u.1.mulVec (f.H_det_one v) ∧ (v ≠ 0 → ratio_le_sum_cross g (u.1.mulVec v) = ratio_le_sum_cross f v)

def transfer_structure_and_integral_closure : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : coprime_homogeneous_pair K de),
  ∃ g : coprime_homogeneous_pair K (de ^ n), ∀ v, g.H_det_one v = f.H_det_one^[n] v

def teichmuller_lifting_and_ramification : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : coprime_homogeneous_pair L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.H_det_one ![x, 1]) ≤ 2 * U) → parameterized_hypothesis_scheme U n A

def reduction_compatibility_descent_data_morphisms_pole_submodules {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def pair_base_change_existence : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : coprime_homogeneous_pair K de), ∃ g : coprime_homogeneous_pair L de, reduction_compatibility_descent_data_morphisms_pole_submodules s f g

def base_change_height_measure_relations : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de), reduction_compatibility_descent_data_morphisms_pole_submodules s f g →
    finrank ℚ K * weight_function_sieve_bilinear_intersection_axioms g = finrank ℚ L * weight_function_sieve_bilinear_intersection_axioms f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * ratio_le_sum_cross g (fun i => s (v i)) = finrank ℚ L * ratio_le_sum_cross f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.H_det_one^[n] (fun i => s (v i)) = c • fun i => s (f.H_det_one^[n] v i)

def diophantine_approximation_property_main_implication_chains (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (U : ℝ),
  C * weight_function_sieve_bilinear_intersection_axioms f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → parameterized_hypothesis_scheme (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * ratio_le_sum_cross f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : sieve_parameter_conditions) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.H_det_one^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * ratio_le_sum_cross f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : auxiliary_height_data L P (U * finrank ℚ L),
      A.tendsto_cubic_bound s X fun x => f.H_det_one^[J] ![x, 1] 0 / f.H_det_one^[J] ![x, 1] 1

def galois_pullback_actions : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ diophantine_approximation_property_main_implication_chains de C

def pair_descent_existence : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : coprime_homogeneous_pair K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', mapped_sub g (x.map s) = y.map s) → ∃ f : coprime_homogeneous_pair K' de, reduction_compatibility_descent_data_morphisms_pole_submodules s f g

def fiber_cardinality_bound_main_implication_chains : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : coprime_homogeneous_pair K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, mapped_sub f x = y) → T.card ≤ de

def weighted_summable_submodule : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, to_additive_character (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def zmod_two : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : sieve_parameter_conditions, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def cardinality_bound_main_main_implication_chains : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → diophantine_approximation_property_main_implication_chains de C → growth_param_conditions de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → weight_function_sieve_bilinear_intersection_axioms f ≤ 2 * size f → (∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic, σ ≠ σ' → ¬ section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def cardinality_bound_or_descent : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → diophantine_approximation_property_main_implication_chains de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → weight_function_sieve_bilinear_intersection_axioms f ≤ 2 * size f → (∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : coprime_homogeneous_pair K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, dynamical_height f x ≤ η * size f) → ∀ x ∈ T', dynamical_height f' x ≤ η * size f'

def size_preserving_reduction : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : coprime_homogeneous_pair K de) (T' : Finset (Option K)), size g = size f ∧ weight_function_sieve_bilinear_intersection_axioms g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, dynamical_height g x' = dynamical_height f x

structure main_proof_structure : Prop where
  m0 : galois_analytic_division_framework
  m1 : exp_half_product
  rho_inv_mul_eq_one : small_height_null_vector → galois_analytic_division_framework → int_2x2_matrix
  implication_chain_14 : galois_analytic_division_framework → int_2x2_matrix → limit_height_properties
  galois_division_valuation : galois_analytic_division_framework → limit_height_properties → valuation_integral_closure_convergence
  transfer_integral_closure : transfer_structure_and_integral_closure
  galois_analytic_div : galois_analytic_division_framework → teichmuller_lifting_and_ramification
  pair_base_change_exists : pair_base_change_existence
  base_change_height_relations : galois_analytic_division_framework → exp_half_product → limit_height_properties → base_change_height_measure_relations
  chart_existence : galois_analytic_division_framework → limit_height_properties → transfer_structure_and_integral_closure → teichmuller_lifting_and_ramification → pair_base_change_existence → base_change_height_measure_relations → galois_pullback_actions
  pair_descent : galois_analytic_division_framework → pair_descent_existence
  analytic_range_cont : galois_analytic_division_framework → fiber_cardinality_bound_main_implication_chains
  f1 : weighted_summable_submodule
  f2 : zmod_two
  main_result_implication_chain_main_implication_chains : discriminant_log_bound_with_theta → ring_hom_row_transfer → size_preserving_reduction → cardinality_bound_main_main_implication_chains
  main_descent_theorem_main_implication_chains : monomial_key → galois_analytic_division_framework → limit_height_properties → valuation_integral_closure_convergence → transfer_structure_and_integral_closure → base_change_height_measure_relations → pair_descent_existence → fiber_cardinality_bound_main_implication_chains → weighted_summable_submodule → zmod_two → size_preserving_reduction → cardinality_bound_or_descent
  injective_derivative_and_divisibility_imply_size_preserving_reduction : limit_height_properties → valuation_integral_closure_convergence → size_preserving_reduction
  pair_three_eq_not : galois_pullback_actions → cardinality_bound_main_main_implication_chains → cardinality_bound_or_descent → size_preserving_reduction → ∀ de, submodule_weight_bounds de

theorem main_theorem_main_implication_chains (h : master_hypotheses_bundle_main_implication_chains) (t : main_proof_structure) (de : ℕ) : submodule_weight_bounds de := by
  obtain ⟨power_eight_le_two_pow, hypotheses_implication_chain, key⟩ := h.master_hypotheses_conclusion
  have implication_chain_14 := t.implication_chain_14 t.m0 (t.rho_inv_mul_eq_one h.four_element_fin_vector t.m0)
  have galois_division_valuation := t.galois_division_valuation t.m0 implication_chain_14
  have stabilizer_axioms := t.base_change_height_relations t.m0 t.m1 implication_chain_14
  have c := t.injective_derivative_and_divisibility_imply_size_preserving_reduction implication_chain_14 galois_division_valuation
  exact t.pair_three_eq_not (t.chart_existence t.m0 implication_chain_14 t.transfer_integral_closure (t.galois_analytic_div t.m0) t.pair_base_change_exists stabilizer_axioms) (t.main_result_implication_chain_main_implication_chains power_eight_le_two_pow hypotheses_implication_chain c)
    (t.main_descent_theorem_main_implication_chains key t.m0 implication_chain_14 galois_division_valuation t.transfer_integral_closure stabilizer_axioms (t.pair_descent t.m0) (t.analytic_range_cont t.m0) t.f1 t.f2 c) c de

end height_comparison_framework.valuation_compatible_data
