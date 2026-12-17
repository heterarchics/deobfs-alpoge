module
public import Proofs.valuation_height_framework
public import Proofs.ultrafilter_discriminant_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open diophantine_approximation_height_bounds NumberField MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.main_implication_framework bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.weighted_family
open Fintype (card)
variable (G : ℕ → ℕ)

def finite_coefficients_bound : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ), card E.τ ≤ g →
  {f | bounded_dependence_with_constant g E.y f}.Finite ∧ {f | bounded_dependence_with_constant g E.y f}.ncard ≤ G g

def polynomial_root_preservation : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (P : Polynomial E.K) (x : E.K), card E.τ ≤ g → P ≠ 0 → P.natDegree ≤ g →
  (∀ k, bounded_dependence_with_constant g E.y (P.coeff k)) → P.eval x = 0 → bounded_dependence_with_constant (G g) E.y x

def approximability_minpoly : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (γ : Type) [Fintype γ] (c : γ → E.K) (x : E.K), E.good_tuple_structure_truncated_gauge_approximation g c →
  bounded_dependence_with_constant g E.y x → IsAlgebraic (gen c) x →
    (minpoly (gen c) x).natDegree ≤ G g ∧ ∀ k, bounded_dependence_with_constant (G g) E.y ((minpoly (gen c) x).coeff k : E.K)

def derivation_vanishes_on_set (E : alg_indep_data_algebraic_independence_bounding) (O : ValuationSubring E.K) (strict : Prop) (D : Derivation ℚ E.K E.K) (L : Set E.K) (g : ℕ) :
    Prop := ∀ f ∈ L, bounded_dependence_with_constant g E.y f → valuation_condition_on_derivation O strict D f

def derivation_extension_algebraic_approximation_derivation_extension : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.good_tuple_structure_truncated_gauge_approximation g c → ∀ strict D, derivation_vanishes_on_set E O strict D (gen c) (G g) →
    derivation_vanishes_on_set E O strict D {x | IsAlgebraic (gen c) x} g

def factorization_transcendental_element : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (g : ℕ) (γ : Type) [Fintype γ] (c : Option γ → E.K) (f : E.K),
  E.good_tuple_structure_truncated_gauge_approximation g c → f ∈ gen c → f ≠ 0 → bounded_dependence_with_constant g E.y f →
    ∃ (a : E.K) (R : Finset E.K) (n : E.K → ℤ), f = a * ∏ b ∈ R, (c none - b) ^ n b ∧ bounded_family_operations (G g) E.y R ∧
      bounded_dependence_with_constant (G g) E.y a ∧ IsAlgebraic (gen (c ∘ some)) a ∧
      ∀ b ∈ R, IsAlgebraic (gen (c ∘ some)) b ∧ (n b).natAbs ≤ G g

def approximation_ring_operations : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type)
  [Fintype γ] (c : Option γ → E.K), E.good_tuple_structure_truncated_gauge_approximation g c → Transcendental (gen (c ∘ some)) (c none) → ∀ strict D,
    derivation_vanishes_on_set E O strict D {x | IsAlgebraic (gen (c ∘ some)) x} (G g) →
      ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen (c ∘ some), D' x = D x) ∧ derivation_vanishes_on_set E O strict D' (gen c) g

def derivation_extension_universal : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ : Type) [Fintype γ]
  (c : γ → E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.good_tuple_structure_truncated_gauge_approximation g c → ∀ strict D, derivation_vanishes_on_set E O strict D (gen c) (G g) →
    ∃ D' : Derivation ℚ E.K E.K, (∀ x ∈ gen c, D' x = D x) ∧ derivation_vanishes_on_set E O strict D' Set.univ g

def valuation_lower_bound_approximation_derivation_extension : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g a → E.good_tuple_structure_truncated_gauge_approximation g b → (∀ O : ValuationSubring (AlgebraicClosure E.K), (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) →
    (∀ i, algebraMap E.K _ (a i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E.K _ (b k))) →
  ∀ (F : Type) [Field F] [CharZero F] (z : valuation_data_diophantine_approximation_framework_2 E.K F) (w : AbsoluteValue F ℝ), exponent_bound_membership (G g) E.y z →
    (∀ i, w (z.val (a i)) ≤ 1) → ∃ N ≤ G g, 0 < N ∧ ∃ k, w (N : F) ≤ defect_quantity w (G g) * w (z.val (b k))

def valuation_approximation : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g b : ℕ) (J : ℝ) (ξ : Fin X.s → X.K) (D : Fin X.s → Derivation ℚ X.K X.K)
  (t : Fin b → X.K), X.valuation_compatibility_state_machine_expansion g (G g) J → dual_derivations_property X.κ D ξ → X.vertical_independent g D → (∀ i, bounded_dependence_with_constant g X.y (ξ i)) →
  AlgebraicIndependent X.κ t → (∀ k, bounded_dependence_with_constant g X.y (t k)) → ∀ w, ∃ (τ : Fin b → X.K) (B : Fin b → Fin X.s),
    (∀ k, τ k ∈ adjoin_with_base X.κ t ∧ bounded_dependence_with_constant (G g) X.y (τ k)) ∧ 1 ≤ G g * weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) τ)) ∧
    ∀ q : Nat.Primes, w = some q → G g < q → 1 ≤ weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) τ)) ∧
      ((∀ i, weighted_norm_adelic_transcendence_setup w (X.z.val (ξ i)) = 1) →
        1 < weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) τ)) ∨ ∀ k, weighted_norm_adelic_transcendence_setup w (X.z.val (τ k)) = 1)

def type_extension_compatible (X : filtration_data_structure_submodule_filtration_floor_decomposition) {K₁ : Type} [Field K₁] [CharZero K₁] [Algebra X.K K₁] (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s) : Prop :=
  𝒯.κ = X.κ ∧ 𝒯.T = X.T

def number_field_valuation_bound_approximation_derivation_extension : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : tower_data_probabilistic_independence_bounds X.K K₁ X.s), X.bounded_complexity_framework g → type_extension_compatible X 𝒯 → ∃ (Φ : Finset X.K) (N : ℕ), 0 < N ∧ N ≤ G g ∧ bounded_family_operations (G g) X.y Φ ∧
    (∀ f ∈ Φ, f ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : valuation_data_diophantine_approximation_framework_2 K₁ F),
      exponent_bound_membership (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ x, bounded_dependence_with_constant g (algebraMap X.K K₁ ∘ X.y) x →
      place_bounded_decomposition N (z.val x) (fun a => z.val (𝒯.D a x / x)) (fun f : Φ => z.val (algebraMap X.K K₁ f))
        fun (f : Φ) a => z.val (𝒯.D a (algebraMap X.K K₁ f) / algebraMap X.K K₁ f)

def multivariate_valuation_optimization : Prop := ∀ (F Ξ : Type) [Field F] [Fintype Ξ] (w : AbsoluteValue F ℝ) (t : ℕ) (x : Ξ → F)
  (j : (Fin t → Ξ) → F), j ≠ 0 → ∃ τ : Fin t → Ξ, j τ ≠ 0 ∧ ∀ a f, w (j (Function.update τ a f)) ≤ w (j τ) ∧
    (w (x f) = 1 → w (x (τ a)) ≠ 1 → w (j (Function.update τ a f)) < w (j τ))

def lift_preserves_property_a_approximation_derivation_extension : Prop := ∀ G G', Lift G G' → finite_coefficients_bound G'
def finite_set_domain_bound_valuation : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → polynomial_root_preservation G'
def lift_preserves_property_c_approximation_derivation_extension : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → approximability_minpoly G'
def lift_preserves_property_d_approximation_derivation_extension : Prop := alg_hom_smoothness → polynomial_coefficient_valuation_bound → critical_point_valuation_existence_derivation_valuation_extension_2 → ∀ G G', level_relation 1 G G' → bounded_complexity_framework.entropy_admissibility G →
  polynomial_root_preservation G → approximability_minpoly G → derivation_extension_algebraic_approximation_derivation_extension G'
def lift_preserves_property_e_approximation_derivation_extension : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → polynomial_root_preservation G → factorization_transcendental_element G'
def lift_preserves_property_f_approximation_derivation_extension : Prop := derivation_logarithmic_matrix.existence_dual_derivations → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → finite_coefficients_bound G → polynomial_root_preservation G →
  factorization_transcendental_element G → approximation_ring_operations G'
def lift_preserves_property_g_approximation_derivation_extension : Prop := ∀ G G', level_relation 1 G G' → derivation_extension_algebraic_approximation_derivation_extension G → approximation_ring_operations G → derivation_extension_universal G'
def lift_preserves_property_h_approximation_derivation_extension : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → field_integral_bound G → valuation_lower_bound_approximation_derivation_extension G'
def lift_preserves_property_i_approximation_derivation_extension : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → multivariate_valuation_optimization →
  ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → finite_coefficients_bound G → derivation_extension_universal G → valuation_lower_bound_approximation_derivation_extension G → valuation_approximation G'
def lift_preserves_property_j_approximation_derivation_extension : Prop := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → derivation_extension_to_algebraic_closure_derivation_valuation_extension_2 → multivariate_valuation_optimization → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G →
  finite_coefficients_bound G → derivation_extension_algebraic_approximation_derivation_extension G → valuation_lower_bound_approximation_derivation_extension G → number_field_valuation_bound_approximation_derivation_extension G'

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
