module
public import Proofs.transcendence_error_bounds_2
public import Proofs.height_inequality_differential

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_bound_valuation_framework bounded_height_framework.transcendence_degree_height_bounds

def transcendence_degree_bound_prop_holds : Prop := height_inequality_variant_1 func_g_fourth

def transcendence_complexity_bound_prop : Prop := height_inequality_framework (fun g _ => func_g_fourth g) fun g r L _ =>
  func_g_fourth g * (L / r + (1 + Real.log (g * r)) ^ func_g_fourth g)

def height_bound_algebraic_number_theory_minkowski_3 (g : ℕ) : ℕ := 2 ^ (3 * (g + 2) ^ 3)

def aeval_option_coeq_lemmas : Prop := ∀ (g : ℕ) (K τ : Type) [Field K] [CharZero K] (t : τ → K) (θ : K), AlgebraicIndependent ℚ t →
  IsAlgebraic ℚ θ → bounded_dependence_with_constant g t θ → has_small_degree_annihilator g fun _ : Unit => θ

def eval_rename_tower_bounds : Prop := ∀ (g : ℕ) (K F : Type) [Field K] [CharZero K] [Field F] (n s : ℕ) (x : Fin s → K)
  (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ) (y : Fin s → F), s ≤ g → gen x = ⊤ → AlgebraicIndependent ℚ (x ∘ T) →
  (∀ b, bounded_dependence_with_constant g (x ∘ T) (x b)) → main_estimates_and_descent g p → aeval x p ≠ 0 → zero_preserving_map x y → aeval y p = 0 →
    has_small_degree_annihilator (sub_fin_succ 2 (10 ^ 6 * (g + 1))) (y ∘ T)

def growth_bound_with_exponential_prop : Prop := integral_element_bound_kahler_differential_scheme_theory height_bound_algebraic_number_theory_minkowski_3
def multiplicative_growth_prop : Prop := ∀ G, integral_element_bound_kahler_differential_scheme_theory G → height_inequality_with_homogeneous fun g => g * G g
def quartic_growth_bounds : Prop := derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → nonvanishing_polynomial_existence_kahler_differential_scheme_theory → evaluation_bound_from_divisor →
  (∀ (P : Pair) (k : ℕ) (f : P.K), P.decomposition_property 1 k f → valuation_ring_condition_height_bound_valuation_framework P 1 k f) → aeval_option_coeq_lemmas → eval_rename_tower_bounds →
  growth_bound_with_exponential_prop → (height_inequality_with_homogeneous fun g => g * height_bound_algebraic_number_theory_minkowski_3 g) →
    (error_bound_conclusion_a_transcendence_degree_height_bounds_3 → transcendence_degree_bound_prop_holds) ∧ (bounded_error_with_linear_growth → transcendence_complexity_bound_prop)

end bounded_height_framework.transcendence_height_bound_framework
