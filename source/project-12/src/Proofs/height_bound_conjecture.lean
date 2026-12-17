module
public import Proofs.field_extension_transfer
public import Proofs.system_height_dichotomy

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.height_bound_system bounded_height_framework.V.height_bound_specialization
open Fintype (card)
variable (G : ℕ → ℕ)

def main_height_bound_conjecture_height_bound_implication_chain : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, main_estimates_and_descent g (ρ i)) → (∀ k, main_estimates_and_descent g (p k) ∧ main_estimates_and_descent g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      trivial_square_zero_spec ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      has_small_degree_annihilator (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, cauchy_determinant u v' (a w) ≠ 0) → (∀ w, cauchy_determinant u v' (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def system_height_bound_height_bound_implication_chain : Prop := ∀ (S : System) (lead : S.B → S.σ), S.lead_is_section lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.derivation_valuation_structure_valuation_quadratic_form_bounds x v →
    S.is_normalized_x lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.frame_determinant_system_frame lead x v (a w) ≠ 0) ∧ (∀ w, S.frame_determinant_system_frame lead x v (b w) ≠ 0) ∧
      logHeight (S.cross_expansion v) ≤ height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x v) (S.frame_ratio lead x) a b +
        ∑ s, elimination_height_bounds.log_height_by_label S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def system_height_transfer : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.lead_is_section lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.is_normalized_x lead x →
    (has_small_degree_annihilator g fun t : S.independent_pair_structure lead => x (.inl t)) → S.has_small_degree_annihilator (G g) x

def filtered_polynomial_evaluation : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.lead_is_section lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, elimination_height_bounds.choice_admissibility S.β n (S.ρ i)) → S.growth_composition_bounds lead (1 / (n + 1)) (G n) fun d => G (n + d)

def system_uniform_bound : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.lead_is_section lead → S.growth_composition_bounds lead ε e C) → S.height_bounded_by ε e C

def coefficient_norm_nullstellensatz : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ main_estimates_and_descent g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ main_estimates_and_descent (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def height_growth_inequalities : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ main_estimates_and_descent g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def pair_orthogonality_condition (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.shift_deriv j (P.x (T i)) = if i = j then 1 else 0

def valuation_derivation_height_inequality : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), pair_good_condition g P T → pair_orthogonality_condition P T → card B ≤ g → (∀ β i, bounded_rational_expression g P.x (u β i)) →
  (∀ β, P.determinant_ratio (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, bounded_family_operations (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (has_small_degree_annihilator (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def auxiliary_nonvanishing_statement : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f), f ≠ 0 → pair_good_condition g P T → pair_orthogonality_condition P T → construction_good_condition g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ bounded_family_operations (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, bounded_rational_expression g P.x (u a i)) ∧ (∀ a, P.determinant_ratio (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.determinant_ratio (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (indicator_threshold_function : Fin m → InfinitePlace F → Fin n) (hb_result : Fin m → FinitePlace F → Fin n),
        height_bound_property_height_bound_specialization k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.determinant_ratio (u a)))
          (fun a i => z.val (u a i)) (bad_finite_place_condition P fun b => z.val (P.x b)) indicator_threshold_function hb_result

def degree_approximation_height_bounds : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), pair_orthogonality_condition P T → pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, main_estimates_and_descent g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y → has_small_degree_annihilator (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def implication_chain_step_1 : Prop := height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → ∀ G G', Lift G G' → height_bound_from_witness G → unique_witness_height_bound G → direct_vanishing_property G →
  auxiliary_height_bound_multivariable G' (shifted_bound_function_algebraic_independence_bounding G')
def implication_chain_step_2 : Prop := ∀ G G', Lift G G' → height_bound_from_witness G → auxiliary_height_bound_multivariable G (shifted_bound_function_algebraic_independence_bounding G) → main_height_bound_conjecture_height_bound_implication_chain G'
def implication_chain_step_3 : Prop := ∀ G G', Lift G G' → system_height_bound_height_bound_implication_chain G'
def implication_chain_step_4 : Prop := ∀ G G', Lift G G' → system_height_transfer G'
def lifted_growth_finrank : Prop := vanishing_on_nonbranch → ∀ G G', Lift G G' → main_height_bound_conjecture_height_bound_implication_chain G → system_height_bound_height_bound_implication_chain G →
  system_height_transfer G → filtered_polynomial_evaluation G'
def bounded_height_lift : Prop := system_uniform_bound → ∀ G G', Lift G G' → filtered_polynomial_evaluation G → elimination_height_bounds.growth_valuation_discriminant_bounds G' (shifted_bound_function_algebraic_independence_bounding G')
def implication_chain_step_7 : Prop := ∀ G G', Lift G G' → main_height_bound_conjecture_height_bound_implication_chain G → auxiliary_height_bound_single G' (shifted_bound_function_algebraic_independence_bounding G')
def implication_chain_step_8 : Prop := ∀ G G', Lift G G' → auxiliary_height_bound_single G (shifted_bound_function_algebraic_independence_bounding G) → auxiliary_integer_sum_zero_bound G' G'
def implication_chain_step_9 : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → coefficient_norm_nullstellensatz G'
def implication_chain_step_10_height_bound_implication_chain_2 : Prop := ∀ G G', Lift G G' → coefficient_norm_nullstellensatz G → height_growth_inequalities G'
def lift_valuation_inequality : Prop := ∀ G G', Lift G G' → height_growth_inequalities G → elimination_height_bounds.growth_valuation_discriminant_bounds G (shifted_bound_function_algebraic_independence_bounding G) →
  auxiliary_singularity_bound G' (shifted_bound_function_algebraic_independence_bounding G')
def lift_valuation_bound : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → field_height_bound_field_extension_transfer G → auxiliary_height_bound_multivariable G (shifted_bound_function_algebraic_independence_bounding G) →
  valuation_derivation_height_inequality G'
def implication_chain_step_13_height_bound_implication_chain_2 : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → auxiliary_nonvanishing_statement G'
def height_ratio_growth_bounds : Prop := product_absolute_values → bad_place_height_formula → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → field_nonvanishing_polynomial G →
  auxiliary_nonvanishing_statement G → valuation_derivation_height_inequality G → degree_approximation_height_bounds G'
def property_implies_bound : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → ∀ G, degree_approximation_height_bounds G → main_auxiliary_statement G (shifted_bound_function_algebraic_independence_bounding G)

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
