module
public import Proofs.lift_induction_assembly
public import Proofs.multivariable_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module

def height_bound_with_error_term_parametrized_height_bounds_2 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m 0 f),
    pair_good_condition g P T → construction_good_condition g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, bounded_rational_expression g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y → has_small_degree_annihilator (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.height_from_valuations y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_with_additive_error (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m 0 f),
    pair_good_condition g P T → construction_good_condition g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, bounded_rational_expression g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      structure_equivalence_under_substitution P.x y → has_small_degree_annihilator (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.height_from_valuations y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def log_height_bounds_2 : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), poly_of_mv_poly_bounded_bounded_model_framework g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def auxiliary_polynomial_construction_parametrized_height_bounds_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  pair_good_condition g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, bounded_rational_expression g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, main_estimates_and_descent (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y → has_small_degree_annihilator (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def log_height_coefficient : Prop := ∀ G G', Lift G G' → height_bound_from_witness G → log_height_bounds_2 G'
def valuation_homomorphism_properties : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → Field.field_nonvanishing_polynomial G → log_height_bounds_2 G →
  auxiliary_polynomial_construction_parametrized_height_bounds_2 G'
def lift_preserves_height_bound_error : Prop := ∀ G G', Lift G G' → auxiliary_polynomial_construction_parametrized_height_bounds_2 G → main_auxiliary_statement G (shifted_bound_function_algebraic_independence_bounding G) → height_bound_with_error_term_parametrized_height_bounds_2 G' (shifted_bound_function_algebraic_independence_bounding G')
def lift_preserves_height_bound_additive : Prop := ∀ G G', Lift G G' → auxiliary_polynomial_construction_parametrized_height_bounds_2 G → height_bound_framework_2.height_bound_pair_height_bound_framework_3 G G → height_bound_with_additive_error G' G'
def height_bound_implies_main_result : Prop := ∀ e C, height_bound_with_error_term_parametrized_height_bounds_2 e C → algebraic_independent_lower_bound

theorem iterated_growth_bound_parametrized_height_bounds_2 (size : triple_lift_preserves_all_properties) (height : log_height_bounds) (point : Field.valuation_growth_extension) (root : log_height_coefficient)
    (sections : valuation_homomorphism_properties) {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) : lift_chain_structure (iterated_99_composition (iterated_99_composition^[3] G)) auxiliary_polynomial_construction_parametrized_height_bounds_2 := by
  have la : lift_chain_structure (iterated_99_composition^[3] G) size_bound_class.entropy_admissibility := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.iterate_f_omega_is_fast_growing 3
  generalize iterated_99_composition^[3] G = H at la h₃
  replace la : lift_chain_structure H^[99 ^ 0] size_bound_class.entropy_admissibility := la
  have he := h₃.lift_induction_step 0 fun _ h' => height _ _ h'
  have proj_omega_action := h₃.lift_induction_step 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have first_coord_increases := h₃.lift_induction_step 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.lift_induction_step 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (proj_omega_action.at h₃ 2) (first_coord_increases.at h₃ 2)).next h₃

end bounded_height_framework.V.algebraic_independence_bounding.parametrized_height_bounds
