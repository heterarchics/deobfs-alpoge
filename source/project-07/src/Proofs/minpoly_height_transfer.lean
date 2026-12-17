module
public import Proofs.commuting_derivations_height
public import Proofs.height_bound_conjecture_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.weighted_family
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module Matrix bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain
open Fintype (card)
variable (G : ℕ → ℕ)

def minpoly_coeff_height_bound_height_bounds_transfer : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def auxiliary_transfer_statement : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.size_bound_class g → (∀ l, main_estimates_and_descent g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s) (x' : μ → K₁)
      (z : valuation_data_diophantine_approximation_framework_2 K₁ F), type_extension_compatible X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, bounded_dependence_with_constant (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, has_small_degree_annihilator (G e) (X.z.val ∘ X.y) ∨ exponent_bound_membership e (algebraMap X.K K₁ ∘ X.y) z

def integral_dependence_transfer : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.size_bound_class g → type_extension_compatible X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β) ≠ 0 ∧ bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, bounded_dependence_with_constant (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K₁ F), exponent_bound_membership (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def padic_matrix_existence : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.existence_condition_embedding_conditions_and_enumeration G g J →
  bounded_family_operations g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    controlled_padic_approximation E (top_val E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def factorial_height_estimate : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → controlled_padic_approximation E Λ f m →
    (∀ β k, power_series_converges_to_power_series_convergence N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, height_sum_diophantine_approximation_framework_2_2 j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def hydra_growth_complexity_bounds : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (shift_deriv : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.existence_condition_embedding_conditions_and_enumeration G g J →
  type_extension_compatible X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β) ≠ 0 ∧ bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K₁ F), exponent_bound_membership (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (ι (wronskian_determinant_diophantine_approximation_framework_2_2 shift_deriv (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def multivariate_height_bound_height_bounds_transfer : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, main_estimates_and_descent g (ρ i)) → (∀ k, main_estimates_and_descent g (p k) ∧ main_estimates_and_descent g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      trivial_square_zero_spec ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      has_small_degree_annihilator (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, cauchy_determinant u v' (a w) ≠ 0) → (∀ w, cauchy_determinant u v' (b w) ≠ 0) →
        height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def pair_height_bound_height_bounds_transfer : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), pair_good_condition g P T → pair_orthogonality_condition P T → card B ≤ g → (∀ β i, bounded_rational_expression g P.x (u β i)) →
  (∀ β, P.determinant_ratio (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, bounded_family_operations (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (has_small_degree_annihilator (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (P.determinant_ratio (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def height_growth_bounds_3 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : height_bound_specialization.auxiliary_decomposition_data_height_bound_specialization P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), pair_orthogonality_condition P T → pair_good_condition g P T → construction_good_condition g 𝒞 →
    (∀ i, main_estimates_and_descent g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, val_in_adjoin P.x y →
      has_small_degree_annihilator (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.defect_sum y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def lift_implies_transfer : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → extension_field_existence → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G →
  polynomial_root_preservation G → auxiliary_transfer_statement G'
def lift_implies_derivation_bound : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → height_bound_algebraic_independence.height_comparison_inequality_height_bound_algebraic_independence → ∀ G G', Lift G G' →
  size_bound_class.entropy_admissibility G → height_bound_from_witness G → field_derivative_bound G → integral_dependence_transfer G'
def lift_implies_matrix_nonvanishing : Prop := bound_transfer_lemma → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → adelic_transcendence_setup.modular_forms_eisenstein_galois.product_formula_axiom → modular_forms_eisenstein_galois.finite_set_extension_to_large_set →
  ∀ G G₁ H G', lift_chain G G₁ H G' → size_bound_class.entropy_admissibility G → ultrafilter_limit_field_axioms G → (bounded_degree_inequality G fun _ => True) → rational_point_bound_property G₁ H →
    padic_matrix_existence G'
def lift_implies_property_a_height_bounds_transfer : Prop := finite_place_evaluation → nonarchimedean_bounds → ∀ G G', Lift G G' → factorial_height_estimate G'
def size_depth_complexity_upper_bounds : Prop := bound_transfer_lemma → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → ultrafilter_limit_field_axioms G → integral_dependence_transfer G →
  number_field_valuation_bound_approximation_derivation_extension G → padic_matrix_existence G → factorial_height_estimate G → hydra_growth_complexity_bounds G'
def lift_quadruple_property_transfer : Prop := bound_transfer_lemma → exists_good_structure → minpoly_coeff_height_bound_height_bounds_transfer → field_jacobian_criterion → ∀ G G₁ H G', lift_chain G G₁ H G' →
  size_bound_class.entropy_admissibility G → unique_witness_height_bound G → auxiliary_transfer_statement G → hydra_growth_complexity_bounds G → rational_point_bound_property G₁ H → valuation_conductor_and_jacobian G'
def lift_implies_binary_property : Prop := height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → ∀ G G', Lift G G' → height_bound_from_witness G → unique_witness_height_bound G → valuation_conductor_and_jacobian G →
  height_bound_multivariable G' G'
def lift_implies_property_b_height_bounds_transfer_3 : Prop := ∀ G G', Lift G G' → height_bound_from_witness G → height_bound_multivariable G G → multivariate_height_bound_height_bounds_transfer G'
def lift_implies_binary_property_b_height_bounds_transfer_2 : Prop := ∀ G G', Lift G G' → multivariate_height_bound_height_bounds_transfer G → height_bound_simplex G' G'
def lift_implies_property_c_height_bounds_transfer : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → field_height_bound_field_extension_transfer G → height_bound_multivariable G G →
  pair_height_bound_height_bounds_transfer G'
def lift_implies_property_d_height_bounds_transfer : Prop := height_bound_specialization.product_absolute_values → height_bound_specialization.bad_place_height_formula → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G →
  field_nonvanishing_polynomial G → auxiliary_nonvanishing_statement G → pair_height_bound_height_bounds_transfer G → height_growth_bounds_3 G'
def property_implies_binary_relation_height_bounds_transfer_2 : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → ∀ G, height_growth_bounds_3 G → height_bound_pair_height_bound_framework_3 G G

end bounded_height_framework.V.height_bound_framework_2.weighted_family
