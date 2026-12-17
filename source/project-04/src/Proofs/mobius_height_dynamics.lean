import Proofs.coprime_pair_dynamical_height
import Proofs.number_field_root_counting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace height_comparison_framework.compatible_valuation_family_structure
open Polynomial NumberField Height Module Filter Topology
open scoped Classical

section Defs
variable {K : Type} [Field K] {de : ℕ}

def slope_from_pair (v : Fin 2 → K) : Option K := if v 1 = 0 then none else some (v 0 / v 1)

def mapped_sub (f : coprime_homogeneous_pair K de) (x : Option K) : Option K := slope_from_pair (f.base_tag_true (option_to_vector x))

def regular_add_scalar (F : MvPolynomial (Fin 2) K) : K[X] := MvPolynomial.aeval ![X, 1] F

variable [NumberField K]

def fatou_component (f : coprime_homogeneous_pair K de) (v : Fin 2 → K) : ℝ :=
  limUnder atTop fun n : ℕ => logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n

def S_bound (f : coprime_homogeneous_pair K de) : ℝ := finrank ℚ K + log_height_of_coefficients de ![f.F, f.G]

theorem map_eval_eq_eval_map (f : coprime_homogeneous_pair K de) (x : Option K) : dynamical_height f x = fatou_component f (option_to_vector x) := rfl

end Defs

def galois_analytic_division_framework : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : coprime_homogeneous_pair K de),
  (regular_add_scalar f.F).natDegree ≤ de ∧ (regular_add_scalar f.G).natDegree ≤ de ∧ IsCoprime (regular_add_scalar f.F) (regular_add_scalar f.G) ∧
  ((regular_add_scalar f.F).coeff de ≠ 0 ∨ (regular_add_scalar f.G).coeff de ≠ 0) ∧
  (∀ k : Fin (de + 1), coefficient_matrix_height_comparison_framework de ![f.F, f.G] (0, k) = (regular_add_scalar f.F).coeff k ∧
    coefficient_matrix_height_comparison_framework de ![f.F, f.G] (1, k) = (regular_add_scalar f.G).coeff k) ∧
  (∀ v i, f.base_tag_true v i = ∑ k : Fin (de + 1), coefficient_matrix_height_comparison_framework de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k))) ∧
  (∀ x, f.base_tag_true ![x, 1] = ![(regular_add_scalar f.F).eval x, (regular_add_scalar f.G).eval x]) ∧
  (∀ v, v ≠ 0 → f.base_tag_true v ≠ 0) ∧ ∀ (c : K) v, f.base_tag_true (c • v) = c ^ de • f.base_tag_true v

def exp_half_product : Prop := ∀ (K L ι : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Fintype ι] (s : K →+* L)
  (x : ι → K), finrank ℚ K * logHeight (fun i => s (x i)) = finrank ℚ L * logHeight x

def log_height_iteration_bound : Prop := ∀ de, 1 ≤ de → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (v : Fin 2 → K),
  v ≠ 0 → |logHeight (f.base_tag_true v) - de * logHeight v| ≤ C * S_bound f

def limit_height_properties : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.base_tag_true^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (fatou_component f v)) ∧
    0 ≤ fatou_component f v ∧ |fatou_component f v - logHeight v| ≤ C * S_bound f ∧ fatou_component f (f.base_tag_true v) = de * fatou_component f v ∧
    (∀ c : K, c ≠ 0 → fatou_component f (c • v) = fatou_component f v) ∧ fatou_component f (option_to_vector (slope_from_pair v)) = fatou_component f v

def valuation_integral_closure_convergence : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (u : GL (Fin 2) K),
  ∃ g : coprime_homogeneous_pair K de, S_bound g = finrank ℚ K + log_height_of_coefficients de (linear_substitution_of_pair u f.F f.G) ∧ size g = size f ∧
    ∀ v, g.base_tag_true (u.1.mulVec v) = u.1.mulVec (f.base_tag_true v) ∧ (v ≠ 0 → fatou_component g (u.1.mulVec v) = fatou_component f v)

def transfer_structure_and_integral_closure : Prop := ∀ (K : Type) [Field K] (de n : ℕ) (f : coprime_homogeneous_pair K de),
  ∃ g : coprime_homogeneous_pair K (de ^ n), ∀ v, g.base_tag_true v = f.base_tag_true^[n] v

def teichmuller_lifting_and_ramification : Prop := ∀ (L : Type) [Field L] [NumberField L] (n : ℕ) (g : coprime_homogeneous_pair L n) (U : ℝ) (A : Set L), 1 ≤ n →
  (∀ x ∈ A, logHeight₁ x + logHeight (g.base_tag_true ![x, 1]) ≤ 2 * U) → sigma_type_of_fin_pairs U n A

def kohnen_structure {K L : Type} [Field K] [Field L] {de : ℕ} (s : K →+* L) (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de) : Prop :=
  ∃ c : L, c ≠ 0 ∧ g.F = MvPolynomial.C c * f.F.map s ∧ g.G = MvPolynomial.C c * f.G.map s

def pair_base_change_existence : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (de : ℕ)
  (f : coprime_homogeneous_pair K de), ∃ g : coprime_homogeneous_pair L de, kohnen_structure s f g

def base_change_height_measure_relations : Prop := ∀ de, 2 ≤ de → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L)
  (f : coprime_homogeneous_pair K de) (g : coprime_homogeneous_pair L de), kohnen_structure s f g →
    finrank ℚ K * S_bound g = finrank ℚ L * S_bound f ∧ finrank ℚ K * size g ≤ finrank ℚ L * size f ∧
    ∀ v : Fin 2 → K, v ≠ 0 → finrank ℚ K * fatou_component g (fun i => s (v i)) = finrank ℚ L * fatou_component f v ∧
      ∀ n, ∃ c : L, c ≠ 0 ∧ g.base_tag_true^[n] (fun i => s (v i)) = c • fun i => s (f.base_tag_true^[n] v i)

def diophantine_approximation_property_main_implication_chains (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (U : ℝ),
  C * S_bound f ≤ U * finrank ℚ K →
  (∀ i : ℕ, 1 ≤ i → sigma_type_of_fin_pairs (U * finrank ℚ K) (de ^ i) {x : K | (de ^ i : ℕ) * fatou_component f ![x, 1] ≤ U * finrank ℚ K}) ∧
  ∀ (P : sieve_parameter_conditions) (i₀ i₁ J : ℕ) (X : Finset K), P.s₀ = de ^ i₀ → P.s₁ = de ^ i₁ → P.E = de ^ J →
    (∀ x ∈ X, f.base_tag_true^[J] ![x, 1] 1 ≠ 0 ∧ P.E * P.s₀ * fatou_component f ![x, 1] ≤ U * finrank ℚ K) →
    ∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : auxiliary_height_data L P (U * finrank ℚ L),
      A.tendsto_cubic_bound s X fun x => f.base_tag_true^[J] ![x, 1] 0 / f.base_tag_true^[J] ![x, 1] 1

def galois_pullback_actions : Prop := ∀ de, 2 ≤ de → ∃ C : ℝ, 1 ≤ C ∧ diophantine_approximation_property_main_implication_chains de C

def pair_descent_existence : Prop := ∀ (K' K : Type) [Field K'] [NumberField K'] [Field K] [NumberField K] (s : K' →+* K) (de : ℕ)
  (g : coprime_homogeneous_pair K de) (T : Finset (Option K')), 2 * de < T.card →
  (∀ x ∈ T, ∃ y : Option K', mapped_sub g (x.map s) = y.map s) → ∃ f : coprime_homogeneous_pair K' de, kohnen_structure s f g

def fiber_cardinality_bound_main_implication_chains : Prop := ∀ (K : Type) [Field K] (de : ℕ) (f : coprime_homogeneous_pair K de) (y : Option K) (T : Finset (Option K)), 1 ≤ de →
  (∀ x ∈ T, mapped_sub f x = y) → T.card ≤ de

def weighted_summable_submodule : Prop := ∀ (K L : Type) [Field K] [Field L] (σ σ' : K →+* L) (a b c e : L) (X : Finset K), 3 ≤ X.card →
  ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) → (∀ x ∈ X, a * σ x * σ' x + b * σ x + c * σ' x + e = 0) →
  ∃ u : GL (Fin 2) K, ∀ x ∈ X, ∀ t, slope_from_pair (u.1.mulVec ![x, 1]) = some t → σ t = σ' t

def zmod_two : Prop := ∀ W : ℕ, 1024 ≤ W → ∃ P : sieve_parameter_conditions, P.D = W ^ 2 ∧ P.Q = W ^ 5 ∧ P.s₀ = W ^ 9 ∧ P.s₁ = W ^ 247 ∧
  P.E = W ^ 413 ∧ P.p₀ = W ^ 513 ∧ 2 * P.m * P.N ≤ W ^ 670

def cardinality_bound_main_main_implication_chains : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → diophantine_approximation_property_main_implication_chains de C → growth_param_conditions de → ∃ c₀ : ℕ,
  ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)) (i W : ℕ), W = de ^ i →
    c₀ * finrank ℚ K ≤ W → S_bound f ≤ 2 * size f → (∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000) →
    (∀ σ σ' : K →+* algebraic_closure_Q_ideal_saturation_main_theorems, σ ≠ σ' → ¬ section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) → T.card ≤ W ^ 1041

def cardinality_bound_or_descent : Prop := ∀ (de : ℕ) (C : ℝ), 2 ≤ de → 1 ≤ C → diophantine_approximation_property_main_implication_chains de C →
  ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)) (i W : ℕ) (σ σ' : K →+* algebraic_closure_Q_ideal_saturation_main_theorems),
    W = de ^ i → 1024 * finrank ℚ K ≤ W → S_bound f ≤ 2 * size f → (∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000) →
    σ ≠ σ' → section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5) →
    T.card ≤ W ^ 673 ∨ ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (f' : coprime_homogeneous_pair K' de) (T' : Finset (Option K')),
      2 * finrank ℚ K' ≤ finrank ℚ K ∧ T.card ≤ T'.card + W ^ 672 ∧
      ∀ η : ℝ, 0 ≤ η → (∀ x ∈ T, dynamical_height f x ≤ η * size f) → ∀ x ∈ T', dynamical_height f' x ≤ η * size f'

def size_preserving_reduction : Prop := ∀ de, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
  (finrank ℚ K : ℝ) ≤ size f ∧ ∃ (g : coprime_homogeneous_pair K de) (T' : Finset (Option K)), size g = size f ∧ S_bound g ≤ 2 * size g ∧
    T'.card = T.card ∧ ∀ x' ∈ T', ∃ x ∈ T, dynamical_height g x' = dynamical_height f x

structure main_proof_structure : Prop where
  m0 : galois_analytic_division_framework
  m1 : exp_half_product
  double_poly_map : small_height_null_vector → galois_analytic_division_framework → log_height_iteration_bound
  implication_chain : galois_analytic_division_framework → log_height_iteration_bound → limit_height_properties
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
  parametric_hypotheses_imply_cardinality_bound : galois_pullback_actions → cardinality_bound_main_main_implication_chains → cardinality_bound_or_descent → size_preserving_reduction → ∀ de, submodule_weight_bounds de

theorem main_theorem_main_implication_chains (h : master_hypotheses_bundle_main_implication_chains) (t : main_proof_structure) (de : ℕ) : submodule_weight_bounds de := by
  obtain ⟨power_eight_le_two_pow, hypotheses_implication_chain, key⟩ := h.master_hypotheses_conclusion
  have implication_chain := t.implication_chain t.m0 (t.double_poly_map h.four_element_fin_vector t.m0)
  have galois_division_valuation := t.galois_division_valuation t.m0 implication_chain
  have stabilizer_axioms := t.base_change_height_relations t.m0 t.m1 implication_chain
  have c := t.injective_derivative_and_divisibility_imply_size_preserving_reduction implication_chain galois_division_valuation
  exact t.parametric_hypotheses_imply_cardinality_bound (t.chart_existence t.m0 implication_chain t.transfer_integral_closure (t.galois_analytic_div t.m0) t.pair_base_change_exists stabilizer_axioms) (t.main_result_implication_chain_main_implication_chains power_eight_le_two_pow hypotheses_implication_chain c)
    (t.main_descent_theorem_main_implication_chains key t.m0 implication_chain galois_division_valuation t.transfer_integral_closure stabilizer_axioms (t.pair_descent t.m0) (t.analytic_range_cont t.m0) t.f1 t.f2 c) c de

end height_comparison_framework.compatible_valuation_family_structure
