module
public import Proofs.height_bound_valuation_framework
public import Proofs.iterated_power_growth_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework

def functor_natural_number_computation (g : ℕ) : ℕ := sub_fin_succ 8 (10 ^ 25 * (g + 1) ^ 2)

def func_g_fourth (g : ℕ) : ℕ := sub_fin_succ 8 (10 ^ 27 * (g + 1) ^ 4)

def error_bound_formula (B d : ℕ) (L : ℝ) : ℝ := B * (L / d + (1 + Real.log d) ^ B)

def main_error_bound_statement_transcendence_degree_height_bounds (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : projective_scheme_data k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.adjoin_y_gamma),
    let w := ratio_map V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, bounded_dependence_with_constant g t (w o)) →
      (∀ i, bounded_rational_expression g w (f i)) → tensor_valuation_condition k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.is_cone_point x → x b ≠ 0 →
        (bounded_algebraic_dependence (e g (finrank ℚ F)) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def error_bound_with_degree_bound_transcendence_degree_height_bounds_2 : Prop := approximation_teichmuller (fun g _ => functor_natural_number_computation g) fun g _ d L => error_bound_formula (functor_natural_number_computation g) d L
def error_bound_variant : Prop := height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) functor_natural_number_computation
  (fun g _ => functor_natural_number_computation g) fun g d L => error_bound_formula (functor_natural_number_computation g) d L
def error_bound_with_alternate_degree : Prop :=
  main_error_bound_statement_transcendence_degree_height_bounds (fun g _ => func_g_fourth g) fun g d L => error_bound_formula (func_g_fourth g) d L
def error_bound_conclusion_a_transcendence_degree_height_bounds_3 : Prop := height_bound_valuation_framework.height_bound_mL_over_d_variant functor_natural_number_computation
def error_bound_conclusion_b_transcendence_degree_height_bounds_3 : Prop := height_bound_valuation_framework.counting_bound_ratio_form functor_natural_number_computation
def error_bound_with_additive_error_transcendence_degree_height_bounds_3 : Prop :=
  main_error_bound_statement_transcendence_degree_height_bounds (shifted_bound_function_algebraic_independence_bounding func_g_fourth) fun g d L => func_g_fourth g * (L / d) + func_g_fourth (g + d)

end bounded_height_framework.transcendence_degree_height_bounds
