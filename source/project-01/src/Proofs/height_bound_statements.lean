import Proofs.height_reduction_transfer
import Proofs.height_bound_conjecture_2
import Proofs.parametrized_height_bounds
import Proofs.specialization_height_bounds

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open NumberField Height MvPolynomial Module bounded_height_framework_2.V
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework_2.V.primcodable_structure (good_basis_data iterated_99_composition Lift level_relation lift_chain_structure bounded_height_number_field_conditions has_small_degree_annihilator bounded_dependence_with_constant bounded_rational_expression zero_preserving_map trivial_square_zero_spec cauchy_determinant
  pair_good_condition construction_good_condition galois_descent_data_galois_descent_heights iterative_reduction_property height_bound_from_witness unique_witness_height_bound)
open bounded_height_framework_2.V.primcodable_structure.Field (conditions minimal_prime_property)
open bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain (pair_orthogonality_condition)
open bounded_height_framework_2.V.height_bound_system (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def field_diophantine_bound : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), conditions g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, bounded_dependence_with_constant g y (ξ β i)) → (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, minimal_prime_property (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : pointed_stalk_hom X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → auxiliary_bound_gaussian_theta_transformations (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          height_bound_exists_diophantine_approximation_framework_2 (G g₁) (r * J) fun i => z.val (X.T i)

def field_wronskian_bound : Prop := ∀ (g : ℕ) (X : transcendence_data_diophantine_approximation_framework_2) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), conditions g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, bounded_dependence_with_constant g y (ι (u a i))) → (∀ a, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a) ≠ 0 ∧ bounded_dependence_with_constant g y (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u a)))) →
    ∃ 𝒢 : Finset X.K, minimal_prime_property (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : pointed_stalk_hom X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        auxiliary_bound_gaussian_theta_transformations (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) (fun β i => z.val (ι (u β i))) a b →
          height_bound_exists_diophantine_approximation_framework_2 (G g) (r * J) fun i => z.val (X.T i)

def elimination_bound_property : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : galois_descent_data_galois_descent_heights σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_conditions g (ρ i)) → S.size_bound_class g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), trivial_square_zero_spec ρ x v → S.tale_point_data c (x ∘ .inl) → primcodable_structure.height_bound_condition_height_bound_generator_system g x v →
        auxiliary_bound_gaussian_theta_transformations (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        has_small_degree_annihilator (G g) (x ∘ .inl) ∨ has_small_degree_annihilator (G g) (S.image_of_e_as_finset c (x ∘ .inl)) ∨
          height_bound_exists_diophantine_approximation_framework_2 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def bounded_by_iterate_transcendence_lift_instances : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : galois_descent_data_galois_descent_heights σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_conditions g (ρ i)) → S.size_bound_class g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), trivial_square_zero_spec ρ x v → S.tale_point_data c (x ∘ .inl) → primcodable_structure.height_bound_condition_height_bound_generator_system g x v →
        auxiliary_bound_gaussian_theta_transformations (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        has_small_degree_annihilator (G g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G g) ∧ S'.tale_point_data c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def direct_vanishing_property : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, bounded_height_number_field_conditions g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), trivial_square_zero_spec ρ x v → primcodable_structure.height_bound_condition_height_bound_generator_system g x v →
      auxiliary_bound_gaussian_theta_transformations (G g) F ≤ ∑ l, ht (x l) → has_small_degree_annihilator (G g) (x ∘ .inl)

def ratio_bound_statement : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, bounded_height_number_field_conditions g (ρ i)) → (∀ k, bounded_height_number_field_conditions g (p k) ∧ bounded_height_number_field_conditions g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      trivial_square_zero_spec ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      has_small_degree_annihilator (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, cauchy_determinant u v' (a w) ≠ 0) → (∀ w, cauchy_determinant u v' (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G g) F

def valuation_derivation_height_inequality : Prop := ∀ (g : ℕ) (P : diophantine_approximation_height_bounds.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), pair_good_condition g P T → pair_orthogonality_condition P T → card B ≤ g → (∀ β i, bounded_rational_expression g P.x (u β i)) →
  (∀ β, P.determinant_ratio (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, minimal_prime_property (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (has_small_degree_annihilator (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G g) F

def cover_height_bound_statement : Prop :=
  ∀ (g : ℕ) (P : diophantine_approximation_height_bounds.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : affine_cover_data_matrix_quadratic_forms.abelian_variety_data P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), pair_orthogonality_condition P T → pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, bounded_height_number_field_conditions g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y → has_small_degree_annihilator (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + auxiliary_bound_gaussian_theta_transformations (G g) F

def filtered_polynomial_evaluation : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.lead_is_section lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, elimination_height_bounds.choice_admissibility S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.valid_induction_hypothesis x v → S.is_normalized_x lead x → S.has_small_degree_annihilator (G n) x ∨
      logHeight (S.tangent_determinant v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (G n) F
end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure

namespace bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
open bounded_height_framework_2.V
open bounded_height_framework_2.V.primcodable_structure (good_basis_data iterated_99_composition Lift level_relation iterative_reduction_property height_bound_from_witness unique_witness_height_bound)

def tower_base_function (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def tower_iterate (B : ℕ → ℕ) : ℕ → ℕ := iterated_99_composition^[7] (tower_base_function B)

def tower_bound_monotonicity : Prop := properties_algebraic_number_theory_minkowski → ∀ B, nonzero_reduction_uniform_bound B → good_basis_data (tower_base_function B) ∧ nonzero_reduction_uniform_bound (tower_base_function B)
def field_prop_lift_preserves_field_extension_transfer_7 : Prop := degree_function_properties → ∀ G G', Lift G G' → primcodable_structure.size_bound_class.entropy_admissibility G → primcodable_structure.Field.field_matrix_structure G →
  main_bounding_property G → field_diophantine_bound G'
def lift_preserves_field_properties_extended : Prop := properties_algebraic_number_theory_minkowski → height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence → ∀ G G', Lift G G' → primcodable_structure.size_bound_class.entropy_admissibility G →
  primcodable_structure.Field.field_height_bound_field_extension_transfer G → primcodable_structure.Field.field_derivative_bound G → field_diophantine_bound G → field_wronskian_bound G'
def lift_preserves_field_property_alt : Prop := properties_algebraic_number_theory_minkowski → primcodable_structure.Field.field_jacobian_criterion → ∀ G G', Lift G G' → primcodable_structure.size_bound_class.entropy_admissibility G → unique_witness_height_bound G →
  primcodable_structure.Field.field_specialization_transfer G → primcodable_structure.Field.field_nonvanishing_polynomial G → field_wronskian_bound G → elimination_bound_property G'
def graph_property_transfer_growth_bounds_diophantine : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', level_relation 1 G G' → iterative_reduction_property G → elimination_bound_property G → bounded_by_iterate_transcendence_lift_instances G'
def relation_one_preserves_parametrized_height_bounds_3_3 : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', level_relation 1 G G' → bounded_by_iterate_transcendence_lift_instances G → direct_vanishing_property G'
def size_growth_condition : Prop := properties_algebraic_number_theory_minkowski → height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → ∀ G G', Lift G G' → height_bound_from_witness G → unique_witness_height_bound G →
  direct_vanishing_property G → auxiliary_height_bound_multivariable G'
def implication_chain_step_2 : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', Lift G G' → height_bound_from_witness G → auxiliary_height_bound_multivariable G → ratio_bound_statement G'
def lifted_growth_finrank : Prop := properties_algebraic_number_theory_minkowski → height_bound_system.vanishing_on_nonbranch → ∀ G G', Lift G G' → ratio_bound_statement G →
  primcodable_structure.height_bound_implication_chain.system_height_bound_height_bound_implication_chain G → primcodable_structure.height_bound_implication_chain.system_height_transfer G → filtered_polynomial_evaluation G'
def bounded_height_lift : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', Lift G G' → filtered_polynomial_evaluation G → determinant_height_bound_statement G'
def implication_chain_step_7 : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', Lift G G' → ratio_bound_statement G → auxiliary_height_bound_single G'
def lift_valuation_inequality : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', Lift G G' → primcodable_structure.height_bound_implication_chain.height_growth_inequalities G → determinant_height_bound_statement G →
  auxiliary_singularity_bound G'
def lift_valuation_bound : Prop := properties_algebraic_number_theory_minkowski → ∀ G G', Lift G G' → primcodable_structure.size_bound_class.entropy_admissibility G → primcodable_structure.Field.field_height_bound_field_extension_transfer G →
  auxiliary_height_bound_multivariable G → valuation_derivation_height_inequality G'
def height_ratio_growth_bounds : Prop := properties_algebraic_number_theory_minkowski → affine_cover_data_matrix_quadratic_forms.product_absolute_values → affine_cover_data_matrix_quadratic_forms.bad_place_height_formula → ∀ G G', Lift G G' →
  primcodable_structure.size_bound_class.entropy_admissibility G → primcodable_structure.Field.field_nonvanishing_polynomial G → primcodable_structure.height_bound_implication_chain.auxiliary_nonvanishing_statement G → valuation_derivation_height_inequality G → cover_height_bound_statement G'
def property_implies_bound : Prop := dual_exists → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → ∀ G, cover_height_bound_statement G → main_auxiliary_statement G
def computable_sum_iterate : Prop := primcodable_structure.computability_preservation_algebraic_independence_bounding → ∀ B, Computable B → Computable (tower_iterate B)
def prop_forall_groups_implies_bound : Prop := ∀ G, main_auxiliary_statement G → bounded_error_with_log_growth_algebraic_number_theory_minkowski

end bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller.uniform_filtration_lift_structure
