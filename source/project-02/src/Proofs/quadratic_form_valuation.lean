import Proofs.height_divisor_axioms

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def growth_param_conditions : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t _ B => ∀ P, 0 < B P P → 0 < B (ef K t) P → algebraic_independence_bounding L Ω P

def diophantine_approximation_main_3 : Prop := unconditional_property_lift fun _ _ K _ _ _ _ _ t _ B => ∀ D, B (ef K t) D = 0 → B D D ≤ 0

def linear_map_quadratic_form_transfer : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ (W W' : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] [AddCommGroup W'] [Module K W'] (G : Finset W) (A' : Submodule K W) (π : W →ₗ[K] W'),
  ∃ (G' : Finset W') (E : lattice_integral_closure K), (Submodule.span K (G : Set W) = ⊤ → Submodule.span K (G' : Set W') = A'.map π) ∧
    ∀ A, ∀ w ∈ A', ∀ M, A' ⊓ LinearMap.ker π ≤ A → A ≤ A' →
      (matrix_reduction_step L Ω G A w M ↔ matrix_reduction_step L Ω G' (A.map π) (π w) (M + E))

def analytic_function_algebra_2 : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w w' : W) (M₁ M₂ N₁ N₂ : lattice_integral_closure K), matrix_reduction_step L Ω G A w M₁ →
  matrix_reduction_step L Ω G (A ⊔ K ∙ w) w' M₂ → matrix_reduction_step L Ω G A w' N₁ → matrix_reduction_step L Ω G (A ⊔ K ∙ w') w N₂ →
    equivalent_characters L Ω (M₁ + M₂) (N₁ + N₂) ∧ B M₁ M₁ + B M₂ M₂ = B N₁ N₁ + B N₂ N₂

def existence_of_complement_data : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ _ _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (D : lattice_integral_closure K), Submodule.span K (G : Set W) = ⊤ → ∃ c ch, height_function_structure_valuation_module_main_theorems L Ω B G D c ch

def inductive_predicate_scheme_valuation_module_main_theorems (p : ∀ (L Ω K W : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W]
    [Module K W], Ω → K → (lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) → Finset W → lattice_integral_closure K → (Submodule K W → lattice_integral_closure K) →
    (Submodule K W → ℝ) → Prop) : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => ∀ (W : Type) [AddCommGroup W]
  [Module K W] [Module.Finite K W] (G : Finset W) D c ch, height_function_structure_valuation_module_main_theorems L Ω B G D c ch → p L Ω K W t x B G D c ch

def iterative_approximation_estimates : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun L Ω K W _ _ _ _ _ _ _ _ _ B _ _ c ch => ∀ A A' : Submodule K W, A ≤ A' →
  ∃ (r : ℕ) (G' : Finset (Fin r → K)) (D' : lattice_integral_closure K) (j : Submodule K (Fin r → K) → Submodule K W),
    height_function_structure_valuation_module_main_theorems L Ω B G' D' (fun C => c (j C) - c A) (fun C => ch (j C) - ch A) ∧ j ⊤ = A' ∧
    ∀ C, A ≤ j C ∧ j C ≤ A' ∧ finrank K (j C) = finrank K A + finrank K C

def basis_ordering_sum_formula_valuation_module_main_theorems_3 : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c ch => ∀ (ρ : ℕ) (o : monomial_order_type (Fin ρ))
  (e : Basis (Fin ρ) K W) M, (∀ i j, monomial_order_lt_single o i j ↔ i < j) → chain_of_boxes L Ω o G e M →
    linear_constraints L Ω (c ⊤) (∑ i, (M i - D)) ∧ ch ⊤ = ∑ i, B (M i - D) (M i - D)

def sieve_equidistribution : Prop := ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Submodule K W → W → Prop), (∀ A, A ≠ ⊤ → ∃ w, w ∉ A ∧ p A w) → ∀ ρ, finrank K W = ρ →
    ∃ e : Basis (Fin ρ) K W, ∀ i, p (.span K (e '' {j | j < i})) (e i)

def valuation_bilinear_form_formula : Prop := unconditional_property_lift fun _ Ω K _ _ _ _ _ t x B => ∀ (D : lattice_integral_closure K) (l : ring_hom_data Ω x → ℝ≥0),
  (∀ (p : ring_hom_data Ω x) u, p.1.valuationSubring.valuation u = weight_function_sieve_bilinear_intersection_axioms D p.1.valuationSubring → p.1 u = l p) →
    B (ef K t) D = -step_mean fun p => neg_log (l p)

def good_hypothesis : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun _ Ω K W _ _ _ _ _ _ _ t x B G D c _ => ∀ A : Submodule K W,
  B (ef K t) (c A) + finrank K A * B (ef K t) D = volume_of_submodule (fun p : ring_hom_data Ω x => norm_closure p.1 (G : Set W)) A

def MainHypothesis : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c _ => (∃ C : ℝ, ∀ A, B (ef K t) (c A) ≤ C) ∧
  ∀ A : Submodule K W, A ≠ ⊤ → ∀ ε : ℝ, 0 < ε → ∃ w, w ∉ A ∧
    B (ef K t) (c ⊤ - c A) ≤ rank_in_subset A ⊤ * (B (ef K t) (c (A ⊔ K ∙ w) - c A) + ε)

def main_theorem_1_valuation_module_main_theorems : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => predicate_implication_from_base L Ω K fun _ σ _ _ _ _ G e M => ∀ (μ : lattice_integral_closure K)
  (δ T : ℚ), ∑ i, M i = (Fintype.card σ : ℚ) • μ → (∀ i, 0 < B (ef K t) (M i - μ) + δ) → 0 ≤ δ → 0 ≤ T →
    2 * Fintype.card σ * (Fintype.card σ + 1) * δ * T < ∑ i, B (M i - μ) (M i - μ) → ∃ m : ℕ, 0 < m ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → invariant_point_nearby G e m ((m : ℚ) • (δ • norm_of_finset K ({1, x} : Finset K) - T • ef K t - μ)) V φ

def submodule_rank_bound_valuation_module_main_theorems : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun _ _ K W _ _ _ _ _ _ _ t _ B _ _ c ch => (∀ A : Submodule K W,
  finrank K W * B (ef K t) (c A) ≤ finrank K A * B (ef K t) (c ⊤)) → finrank K W * ch ⊤ ≤ B (c ⊤) (c ⊤)

def bounded_depth_valuation_condition : Prop := ∀ a b c u v C : ℝ, 0 < 3 * a + c → 0 < u → v < u → ∃ m k : ℕ, 0 < m ∧ k ≤ m ∧ ∃ s : ℝ,
  (s = 1 ∨ s = -1) ∧ (∀ j : ℕ, j ≤ k → C ≤ s * m * u + (2 * j - m) * v) ∧ C * (m + 1) * (k + 1) <
    ∑ j ∈ Finset.range (k + 1), (m ^ 2 * a + 2 * s * m * (2 * j - m) * b + (2 * j - m) ^ 2 * c)

def rank_two_polynomial_existence : Prop := unconditional_property_lift fun L Ω K _ _ _ _ _ t _ B => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : monomial_order_type (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, monomial_order_lt_single o 0 1 → chain_of_boxes L Ω o G e M → ∀ X,
  0 < B (ef K t) X → B (ef K t) (M 1 - M 0) < 2 * B (ef K t) X → 0 < 12 * B X X + B (M 1 - M 0) (M 1 - M 0) →
    ∃ m : ℕ, 0 < m ∧ ∃ X', (X' = X ∨ X' = -X) ∧ ∃ φ, φ ≠ 0 ∧
      ∀ V, Over L Ω V → invariant_point_nearby G e m ((m : ℚ) • (X' - (1 / 2 : ℚ) • (M 0 + M 1))) V φ

def rank_two_submodule_decomposition : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun L Ω K W _ _ _ _ _ _ _ t _ B _ _ c ch => ∀ X, finrank K W = 2 → 0 < B (ef K t) X →
  B (c ⊤) (c ⊤) - 2 * ch ⊤ < 12 * B X X → ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, finrank K (l i) = 1) ∧
    (algebraic_independence_bounding L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X)) ∨
      algebraic_independence_bounding L Ω (∑ i, c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ + X)))

def rank_one_nonpositive_bound : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun L Ω K W _ _ _ _ _ _ _ t x B G D c _ => thin_condition L t x G D → ∀ (l : Submodule K W) P,
  finrank K l = 1 → algebraic_independence_bounding L Ω (c l - P) → 0 < B (ef K t) P → B P P ≤ 0

def dominance_bound : Prop := inductive_predicate_scheme_valuation_module_main_theorems fun L Ω K W _ _ _ _ _ _ _ _ _ B G D c _ => ∀ (ρ : ℕ) (e : Basis (Fin ρ) K W) M H,
  weighted_homogeneous_support_condition L Ω G e M → (∀ i, 0 ≤ B H (M i - D)) → (∀ E, algebraic_independence_bounding L Ω E → 0 ≤ B H E) → ∀ A, B H (c A) ≤ B H (c ⊤)

def ordering_equivalence : Prop := universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W) (o : monomial_order_type (Fin ρ)) M, (∀ i j, monomial_order_lt_single o i j ↔ i < j) →
    (polynomial_conditions_structure L Ω G e M ↔ chain_of_boxes L Ω o G e M) ∧ (chain_of_boxes L Ω o G e M → Submodule.span K (G : Set W) = ⊤)

def weight_set_to_generic_point_implication : Prop := l_function_analytic → divisor_class_properties → growth_param_conditions
def wittrig_evaluation_to_diophantine_implication : Prop := quotient_etale_pderiv_vanishing → growth_param_conditions → diophantine_approximation_main_3
def submodule_to_quadratic_form_transfer_implication : Prop := Sub → linear_map_quadratic_form_transfer
def prop_pullback_linear_independence_chain : Prop := l_function_analytic → linear_map_quadratic_form_transfer → delta_function_structure → complex_witness_predicate → analytic_function_algebra_2
def unique_extension_to_complement_data_implication : Prop := unique_extension_property_valuation_module_main_theorems → analytic_function_algebra_2 → existence_of_complement_data
def nonarchimedean_place_extension_prop : Prop := linear_map_quadratic_form_transfer → iterative_approximation_estimates
def basis_ordering_sum_formula_holds : Prop := basis_ordering_sum_formula_valuation_module_main_theorems_3
def height_implication_chain_10 : Prop := sieve_equidistribution
def base_implies_bilinear_form_valuation_formula : Prop := Base → height_and_divisor_axioms → matrix_split_data → valuation_bilinear_form_formula
def prop_order_nonvanishing : Prop := Base → subadditive_monotone_functional → unique_extension_property_valuation_module_main_theorems → valuation_bilinear_form_formula → good_hypothesis
def chain_to_all_coeffs_val_lt_one : Prop := Base → subadditive_monotone_functional → good_hypothesis → MainHypothesis
def chain_to_main_theorem_one : Prop := quotient_etale_pderiv_vanishing → multiset_symmetric_sum_identity → divisor_class_properties → main_theorem_1_valuation_module_main_theorems
def long_chain_to_submodule_rank_bound_valuation_module_main_theorems_3 : Prop := quotient_etale_pderiv_vanishing → l_function_analytic → unique_extension_property_valuation_module_main_theorems → sieve_equidistribution → basis_ordering_sum_formula_valuation_module_main_theorems_3 → MainHypothesis → degree_bound_existence_valuation_module_main_theorems → main_theorem_1_valuation_module_main_theorems → submodule_rank_bound_valuation_module_main_theorems
def universal_sum_bound : Prop := bounded_depth_valuation_condition
def chain_to_rank_two_polynomial_existence : Prop := bounded_depth_valuation_condition → divisor_class_properties → rank_two_polynomial_existence
def long_chain_to_rank_two_submodule_decomposition : Prop := l_function_analytic → unique_extension_property_valuation_module_main_theorems → sieve_equidistribution → basis_ordering_sum_formula_valuation_module_main_theorems_3 → MainHypothesis → epi_spec_lifting_property → rank_two_polynomial_existence → rank_two_submodule_decomposition
def rank_one_nonpositive_bound_implication : Prop := unique_extension_property_valuation_module_main_theorems → growth_param_conditions → rank_one_nonpositive_bound
def dominance_bound_implication : Prop := unique_extension_property_valuation_module_main_theorems → dominance_bound
def ordering_equivalence_prop : Prop := ordering_equivalence
def existence_of_module_approximation_implication : Prop := l_function_analytic → unique_extension_property_valuation_module_main_theorems → ordering_equivalence → existence_of_module_approximation
def main_inequality_long_chain : Prop := height_inequality_statement_scheme_height_bounds → quotient_etale_pderiv_vanishing → diophantine_approximation_main_3 → l_function_analytic → unique_extension_property_valuation_module_main_theorems → ordering_equivalence → existence_of_complement_data → iterative_approximation_estimates → basis_ordering_sum_formula_valuation_module_main_theorems_3 → MainHypothesis →
  submodule_rank_bound_valuation_module_main_theorems → rank_two_submodule_decomposition → rank_one_nonpositive_bound → dominance_bound → main_inequality_scheme_height_bounds

end bounded_height_framework.scheme_height_bounds.integral_element_structure
