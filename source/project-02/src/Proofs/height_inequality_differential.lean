module
public import Proofs.kahler_height_bound_scheme
public import Proofs.iterated_growth_bound

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties
def error_bound_function_1 : ℕ → ℕ := algebraic_independence_bounding.iterated_99_composition derivation_valuation_main.iterated_growth_fn_2
def error_bound_function_2 : ℕ → ℕ := algebraic_independence_bounding.iterated_99_composition derivation_valuation_main.iterated_growth_fn_1
end bounded_height_framework.V.extended_scheme_height_properties

noncomputable section
namespace bounded_height_framework.V.extended_scheme_height_properties
open AlgebraicGeometry NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding V_structure

def differential_form_condition_kahler_differential_scheme_theory_2 {k : Type} [Field k] [NumberField k] {V : V_structure k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  pair_good_condition g d.to_pair (fun l => double_index_embedding (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, bounded_rational_expression g (V.evaluate_point d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def height_inequality_framework (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : V_structure k) (D : V.X.IdealSheafData)
    (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    is_regular_embedding D → (∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) → a ≤ g → differential_form_condition_kahler_differential_scheme_theory_2 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), projective_coordinate_condition P V.coord y → projective_coordinate_condition P ω z → y 0 ≠ 0 →
        (bounded_algebraic_dependence (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.normalized_height_sum D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def height_inequality_variant_1 : Prop := height_inequality_framework (shifted_bound_function_algebraic_independence_bounding G) fun g r L L₀ => L / r - L₀ + G (g + r)
def height_inequality_variant_2 : Prop := height_inequality_framework (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def lift_implies_height_bounds : Prop := derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → nonvanishing_polynomial_existence_kahler_differential_scheme_theory → evaluation_bound_from_divisor →
  ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → integral_element_bound_kahler_differential_scheme_theory G → height_inequality_with_homogeneous G →
    (derivation_valuation_main.bivariate_bound_specialization_2 G → height_inequality_variant_1 G') ∧ (derivation_valuation_main.bivariate_bound_specialization_1 G → height_inequality_variant_2 G')
def height_bound_implies_rothschild_kahler_differential_scheme_theory_2 : Prop := existence_of_covering_data_kahler_differential_scheme_theory → ∀ G, height_inequality_variant_1 G → height_bound_conjecture_kahler_differential_scheme_theory

def computable_height_bounds_3 : Prop := (Computable error_bound_function_1 ∧ height_inequality_variant_1 error_bound_function_1) ∧
  Computable error_bound_function_2 ∧ height_inequality_variant_2 error_bound_function_2

end bounded_height_framework.V.extended_scheme_height_properties
