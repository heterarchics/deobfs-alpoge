module
public import Proofs.integral_covering_existence

@[expose] public section

namespace bounded_height_framework.height_bound_valuation_framework
def iterated_triple_composition_a : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[3] V.height_bound_framework_2.iterated_triple_composition_a
def iterated_triple_composition_b : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition^[3] V.height_bound_framework_2.iterated_ackermann_composition
end bounded_height_framework.height_bound_valuation_framework

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_bound_counting_lift

def valuation_ring_condition_height_bound_valuation_framework (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), is_special_valuation_subring ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.determinant_ratio u ≠ 0 ∧ f / (P.x b ^ k * P.determinant_ratio u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def approximation_teichmuller (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), good_index_and_degree_bound g P T m k f →
    (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → (∀ i, bounded_height_number_field_structure g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y →
      bounded_algebraic_dependence (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def height_bound_G_variant : Prop := approximation_teichmuller (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def height_bound_mL_over_d_variant : Prop := approximation_teichmuller (shifted_bound_function_algebraic_independence_bounding G) fun g m d L => m * (L / d) + G (g + d)
def counting_bound_product_form : Prop :=
  height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def counting_bound_ratio_form : Prop :=
  height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) G (shifted_bound_function_algebraic_independence_bounding G) fun g d L => G g * (L / d) + G (g + d)

def equal_sums_powers_main : Prop :=
  (Computable iterated_triple_composition_a ∧ height_bound_G_variant iterated_triple_composition_a ∧ counting_bound_product_form iterated_triple_composition_a ∧ extended_scheme_height_properties.counting_bound_zero_growth iterated_triple_composition_a) ∧
    Computable iterated_triple_composition_b ∧ height_bound_mL_over_d_variant iterated_triple_composition_b ∧ counting_bound_ratio_form iterated_triple_composition_b

end bounded_height_framework.height_bound_valuation_framework
