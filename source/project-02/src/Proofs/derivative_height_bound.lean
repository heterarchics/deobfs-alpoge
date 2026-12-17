module
public import Proofs.hilbert_nullstellensatz_extension
public import Proofs.height_bound_error_terms
public import Proofs.height_bound_conjecture_4
public import Proofs.noether_schwartz_fiber

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.constructible_set_conclusion_bundle bounded_height_framework.V.chart_data_matrix_quadratic_forms
open Fintype (card)

def height_bound_condition_number_field_approximation_and_witt_vectors (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : chart_data_matrix_quadratic_forms.abelian_data P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, bounded_height_number_field_structure g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, zero_preserving_map P.x y →
      bounded_algebraic_dependence (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.height_from_valuations y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def height_bound_instance : Prop :=
  height_bound_condition_number_field_approximation_and_witt_vectors (fun g => sub_fin_succ 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def derivative_vanishing_condition_number_field_approximation_and_witt_vectors : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → bounded_height_number_field_structure g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        bounded_height_number_field_structure (sub_fin_succ 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (sub_fin_succ 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def parametrization_bound_condition : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, bounded_height_number_field_structure (2 ^ 2 ^ g) (ρ i)) → (∀ k, bounded_height_number_field_structure g (p k) ∧ bounded_height_number_field_structure g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      trivial_square_zero_spec ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      bounded_algebraic_dependence (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, cauchy_determinant u v' (a w) ≠ 0) → (∀ w, cauchy_determinant u v' (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def simple_derivative_bound : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  bounded_height_number_field_structure g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ bounded_height_number_field_structure (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def all_polys_in_set (e : ℕ) (P : Pair) {F : Type} [Field F] (z : pointed_stalk_hom P.K F) : Prop :=
  ∀ f, bounded_rational_expression e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def evaluation_or_set_existence : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → pair_good_condition g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y → bounded_algebraic_dependence (G g) (y ∘ T) ∨
    ∃ z : pointed_stalk_hom P.K F, all_polys_in_set g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def nondeg_jacobian_and_lift : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), pair_good_condition g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, bounded_height_number_field_structure ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (pair_orthogonality_condition P T → (∀ u j, bounded_rational_expression g P.x u → bounded_rational_expression (G g) P.x (P.shift_deriv j u)) ∧
    ∀ u, (∀ i, bounded_rational_expression g P.x (u i)) → bounded_rational_expression (G g) P.x (P.determinant_ratio u))

def auxiliary_construction_bound_number_field_approximation_and_witt_vectors : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : chart_data_matrix_quadratic_forms.abelian_data P m k f), f ≠ 0 → pair_good_condition g P T → pair_orthogonality_condition P T → construction_good_condition g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, bounded_rational_expression (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, bounded_rational_expression g P.x (u a i)) ∧ (∀ a, P.determinant_ratio (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), all_polys_in_set (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.determinant_ratio (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (indicator_threshold_function : Fin m → InfinitePlace F → Fin n) (hb_result_3 : Fin m → FinitePlace F → Fin n),
        height_bound_property_height_bound_specialization k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.determinant_ratio (u a)))
          (fun a i => z.val (u a i)) (bad_finite_place_condition P fun b => z.val (P.x b)) indicator_threshold_function hb_result_3

def height_inequality_or_predicate : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), pair_good_condition g P T → pair_orthogonality_condition P T → card B ≤ g ^ 3 → (∀ β i, bounded_rational_expression g P.x (u β i)) →
  (∀ β, P.determinant_ratio (u β) ≠ 0) → ∀ z : pointed_stalk_hom P.K ℚ, all_polys_in_set (G g) P z →
    (bounded_algebraic_dependence (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def growth_condition_cubic : Prop := ∀ E, height_bound_property_number_field_approximation_and_witt_vectors E → parametrization_bound_condition fun g => E ((g + 1) ^ 3) + 1
def growth_condition_quadratic_plus_monotone : Prop := ∀ E G, Monotone G → system_height_bound_height_bound_implication_chain G → parametrization_bound_condition E →
  simple_derivative_bound fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def exponential_bound_holds_number_field_approximation_and_witt_vectors_2 : Prop := option_elimination_reduction.hilbert_nullstellensatz_statement → height_growth_inequalities fun g => 2 ^ (10 * (g + 2) ^ 3)
def main_implication_chain_number_field_approximation_and_witt_vectors_2 : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → induction_scheme_wrapper_number_field_approximation_and_witt_vectors system_height_bound_height_bound_implication_chain → growth_condition_cubic → growth_condition_quadratic_plus_monotone →
  (height_growth_inequalities fun g => 2 ^ (10 * (g + 2) ^ 3)) → height_bound_with_explicit_error → derivative_vanishing_condition_number_field_approximation_and_witt_vectors
def transfer_number_field_approximation_and_witt_vectors_3 : Prop := ∀ a G G', matrix_reduction_step a G G' → nondeg_jacobian_and_lift G → jacobian_determinant_valuation_bounds a G → evaluation_or_set_existence a G'
def transfer_number_field_approximation_and_witt_vectors_4 : Prop := ∀ a G G', matrix_reduction_step a G G' → nondeg_jacobian_and_lift G → auxiliary_construction_bound_number_field_approximation_and_witt_vectors G'
def transfer_number_field_approximation_and_witt_vectors_5 : Prop := ∀ E a G G', matrix_reduction_step a G G' → nondeg_jacobian_and_lift G → parametrization_bound_condition E →
  height_inequality_or_predicate (fun g => E (2 * (g + 1) ^ 4)) G'
def main_conclusion_number_field_approximation_and_witt_vectors : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → product_absolute_values → bad_place_height_formula → induction_scheme_wrapper_number_field_approximation_and_witt_vectors nondeg_jacobian_and_lift → induction_scheme_wrapper_number_field_approximation_and_witt_vectors growth_function_dominance →
  base_case_implication_number_field_approximation_and_witt_vectors → transfer_number_field_approximation_and_witt_vectors_3 → transfer_number_field_approximation_and_witt_vectors_4 → transfer_number_field_approximation_and_witt_vectors_5 → growth_condition_cubic → height_bound_with_explicit_error →
  height_bound_condition_number_field_approximation_and_witt_vectors (fun g => sub_fin_succ 3 (10 ^ 23 * (g + 1) ^ 60)) pair_orthogonality_condition
def universal_number_field_approximation_and_witt_vectors : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → ∀ E q, height_bound_condition_number_field_approximation_and_witt_vectors E pair_orthogonality_condition → height_bound_condition_number_field_approximation_and_witt_vectors E q

end bounded_height_framework.V.four_distinct_indices
