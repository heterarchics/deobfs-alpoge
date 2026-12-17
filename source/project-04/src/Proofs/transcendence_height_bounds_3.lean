import Proofs.transcendence_height_bounds_4
import Proofs.cone_valuation_height_bounds
import Proofs.diophantine_approx_bound_3

noncomputable section

namespace bounded_height_framework.transcendence_height_bounds

open MvPolynomial NumberField Module Height diophantine_approximation_height_bounds V.extended_scheme_height_properties V.algebraic_independence_bounding

variable (G G' : ℕ → ℕ)

def main_height_bound_transcendence_height_bounds_2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, bounded_dependence_with_constant g (P.x ∘ T) (P.x b)) ∧ ∀ j, main_estimates_and_descent g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, bounded_rational_expression g P.x (f i / P.determinant_ratio (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), n_residue_valuation_subring ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.determinant_ratio u ≠ 0 ∧ f i / (P.x b ^ k * P.determinant_ratio u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, main_estimates_and_descent g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), val_in_adjoin P.x y →
      bounded_algebraic_dependence (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.defect_sum y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def injective_point_nonvanishing : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : height_bound_conjectures_2.reduction_axioms.transcendence_basis_structure d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.good_tuple_structure_truncated_gauge_approximation s X.y ∧ val_in_adjoin X.y y ∧ ¬ bounded_algebraic_dependence (G^[9] s) (y ∘ X.T)

def dual_extension_main_theorem : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.size_bound_class s ∧ val_in_adjoin X.x y ∧ ¬ bounded_algebraic_dependence (G^[9] s) (y ∘ X.T)

def height_bound_with_basis : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M) (q : X.K), bounded_degree_polynomial_system g B e p → X.size_bound_class g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → bounded_dependence_with_constant g (X.x ∘ X.T) q → (∀ i, X.bounded_degree_polynomial_family B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y →
    bounded_algebraic_dependence (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (fiber_card B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def power_lifting_existence : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : transcendence_data_transcendence_height_bounds_2 M) (q : X.K), bounded_degree_polynomial_system g B e p → X.size_bound_class g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.bounded_degree_polynomial_family B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ bounded_dependence_with_constant (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.bounded_degree_polynomial_family B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def nonvanishing_implies_normalized : Prop := ∀ G G', injective_point_nonvanishing G G' → dual_extension_main_theorem G G'
def height_bound_from_lift : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → size_bound_class.entropy_admissibility G → main_height_bound_transcendence_height_bounds_2 G₀ → height_bound_with_basis G'
def valuation_ring_intermediate_field : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_bound_conjectures_2.Cone.cone_key_existence_property G → power_lifting_existence G'
def combined_bounds_implies_final : Prop := ∀ G G', Lift G G' → height_bound_with_basis G → power_lifting_existence G → main_height_inequality_transcendence_height_bounds_2 G'
def final_target_from_all_transcendence_height_bounds_2_3 : Prop := ∀ G G₁ G', good_function_structure_probabilistic_independence_bounds G → Lift G₁ G' → size_bound_class.entropy_admissibility G → dual_extension_main_theorem G G₁ → main_height_inequality_transcendence_height_bounds_2 G →
  parametric_height_inequality G'

end bounded_height_framework.transcendence_height_bounds
