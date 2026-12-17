import Proofs.local_height_comparison

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open NumberField Module TopologicalSpace bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.distance_completeness smooth_proper_scheme_over_field

section
variable {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k}

structure atlas_data_structure (K D A : V.divisor_data) (g : ℕ) where
  q : ℕ
  s : ℕ
  atlas : V.covering_data_divisor_valuation_covering_data q s
  φ : V.K
  κ : Fin (q + 1) → V.K
  h : Fin (q + 1) → V.K
  a : Fin (q + 1) → V.K
  m : ℕ
  σ : Fin (V.dim + 1) → V.K
  nonempty : ∀ i, ∃ x, x ∈ (atlas.U i).1
  size : atlas.size_bound_class g
  form : K.good_kahler_form (φ • max_minors_matrix atlas.τ) ∧ bounded_dependence_with_constant g atlas.τ φ
  equations : ∀ i, atlas.divisor_condition_divisor_valuation_covering_data g K i (κ i) ∧ atlas.divisor_condition_divisor_valuation_covering_data g D i (h i) ∧ atlas.divisor_condition_divisor_valuation_covering_data g A i (a i)
  sections : A.auxiliary_sequence_condition m σ ∧ m ≤ g ∧ ∀ l, bounded_dependence_with_constant g atlas.τ (σ l)

variable {K D A : V.divisor_data} {g : ℕ}

def atlas_data_structure.exceptional_set_transcendence_height_bound_framework (Δ : atlas_data_structure K D A g) (e : ℕ) : Set V.X :=
  K.singular_locus ∪ D.singular_locus ∪ A.singular_locus ∪ ({x | ∃ i, x ∉ (Δ.atlas.U i).1} ∪ {x | ¬ regular_and_invertible x (Δ.σ 0)} ∪
    {x | ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧ main_estimates_and_descent e H ∧ ¬ regular_and_invertible x (MvPolynomial.aeval Δ.atlas.τ H)})

def atlas_data_structure.is_scaled_eisenstein_pair (Δ : atlas_data_structure K D A g) (e : ℕ) (ε : ℝ) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant) (N : ℕ+) : Prop :=
  local_height_comparison Δ.atlas K Δ.κ def_index_map (factorial_as_positive_nat_valuation_wronskian_derivation_main e) N ∧ local_height_comparison Δ.atlas D Δ.h discr_log_bound_height_bound_monomial_system (factorial_as_positive_nat_valuation_wronskian_derivation_main e) N ∧
    local_height_comparison Δ.atlas A Δ.a lambda_slope (factorial_as_positive_nat_valuation_wronskian_derivation_main e) N ∧
    (1 < ε → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Δ.exceptional_set_transcendence_height_bound_framework e →
      -Real.log (N : ℕ) ≤ lambda_slope.conductor_sum P / finrank ℚ k)

def height_comparison_inequality_transcendence_height_bound_framework (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant) (S : Finset (theory_with_continuous_lub k)) (ε : ℝ) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.pointed_stalk_hom F) (err : ℝ) : Prop :=
  def_index_map.conductor_sum P / finrank ℚ k + discr_log_bound_height_bound_monomial_system.conductor_sum P / finrank ℚ k ≤
    discr_log_bound_height_bound_monomial_system.normalized_height_sum P S / finrank ℚ k + ε * (lambda_slope.conductor_sum P / finrank ℚ k) + err

def error_budget_transcendence_height_bound_framework (S : Finset (theory_with_continuous_lub k)) (ε : ℝ) (N : ℕ+) : ℝ :=
  (8 + ε) * Real.log (N : ℕ) + 2 * (Real.log 2 + ∑ v ∈ S, v.local_height_weight)
end

def normalized_log_discriminant_transcendence_height_bound_framework (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def height_bound_theorem_statement (G : ℕ → ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K D A : V.divisor_data),
    K.exists_good_kahler_form → D.stalk_condition_at_closed_points → A.polynomial_growth_condition_kahler_form_growth_conditions → (∃ g, Nonempty (atlas_data_structure K D A g)) ∧ ∀ (g : ℕ) (Δ : atlas_data_structure K D A g),
  (∀ e, IsClosed (Δ.exceptional_set_transcendence_height_bound_framework e) ∧ Δ.exceptional_set_transcendence_height_bound_framework e ≠ Set.univ) ∧ ∀ ε > (0 : ℝ), ∀ def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant,
    (K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope → ∃ N, Δ.is_scaled_eisenstein_pair (G g) ε def_index_map discr_log_bound_height_bound_monomial_system lambda_slope N) ∧
  ∀ N, Δ.is_scaled_eisenstein_pair (G g) ε def_index_map discr_log_bound_height_bound_monomial_system lambda_slope N →
    ∀ (S : Finset (theory_with_continuous_lub k)) (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (B : ℕ),
      P.pt ∉ Δ.exceptional_set_transcendence_height_bound_framework (max (G g) B) →
      (∀ r, finrank k F ≤ r → B = T (g + r * finrank ℚ k) ⌊ε⁻¹⌋₊ →
        height_comparison_inequality_transcendence_height_bound_framework def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S ε P (normalized_log_discriminant_transcendence_height_bound_framework F + (B + error_budget_transcendence_height_bound_framework S ε N))) ∧
      (B = T g ⌊ε⁻¹⌋₊ → height_comparison_inequality_transcendence_height_bound_framework def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S ε P
        (2 ^ B * (B + error_budget_transcendence_height_bound_framework S ε N) * Real.log (2 * finrank ℚ F) ^ B * (1 + normalized_log_discriminant_transcendence_height_bound_framework F)))

def uniform_bounded_height_approximation_transcendence_height_bound_framework_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (K D A : V.divisor_data),
    K.exists_good_kahler_form → D.stalk_condition_at_closed_points → A.polynomial_growth_condition_kahler_form_growth_conditions → ∀ ε > (0 : ℝ),
  (∀ r : ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ K.singular_locus ∪ D.singular_locus ∪ A.singular_locus ⊆ Z ∧
    ∀ (S : Finset (theory_with_continuous_lub k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
      K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z →
      height_comparison_inequality_transcendence_height_bound_framework def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S ε P (normalized_log_discriminant_transcendence_height_bound_framework F + C)) ∧
  ∃ (Z : Closeds V.X) (B : ℕ), Z ≠ ⊤ ∧ K.singular_locus ∪ D.singular_locus ∪ A.singular_locus ⊆ Z ∧
    ∀ (S : Finset (theory_with_continuous_lub k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
      K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope → ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
      height_comparison_inequality_transcendence_height_bound_framework def_index_map discr_log_bound_height_bound_monomial_system lambda_slope S ε P (C * Real.log (2 * finrank ℚ F) ^ B * (1 + normalized_log_discriminant_transcendence_height_bound_framework F))

end bounded_height_framework.transcendence_height_bound_framework
