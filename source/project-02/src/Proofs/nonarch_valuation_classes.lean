import Proofs.valuation_norm_height
import Proofs.minkowski_extension_data
import Proofs.valuation_main_theorems
import Proofs.field_height_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def uniformly_over_valuations (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def sigma_type_of_fin_pairs : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, top_determinant_sup v (g * A) ω = v g.det * top_determinant_sup v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ top_determinant_sup v A ω) ∧ 1 ≤ height_bound_valuation_norm_height_bounds v A ω ∧
    ((∃ σ : Fin r → J, top_determinant_sup v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ top_determinant_sup v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < top_determinant_sup v A ω)

def sup_norm_equivalence : Prop := uniformly_over_valuations fun k J _ _ r v A ω => (0 < top_determinant_sup v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ height_bound_valuation_norm_height_bounds v A ω * norm_from_origin v A ω a ∧ norm_from_origin v A ω a ≤ height_bound_valuation_norm_height_bounds v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, norm_from_origin v A ω a = ⨆ i, v (a i)) → top_determinant_sup v A ω = 1 ∧ height_bound_valuation_norm_height_bounds v A ω = 1)

def value_group_and_threshold_property : Prop := uniformly_over_valuations fun k J _ _ r v A ω => (∃ c, top_determinant_sup v A ω = v c) ∧ (0 < top_determinant_sup v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, norm_from_origin v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ column_update_ratio v A ω p ≤ t))

def Span : Prop := uniformly_over_valuations fun k J _ _ r v A _ => 0 < top_determinant_sup v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ top_determinant_sup v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure ring_valuation_class : Prop where
  congr : ∀ f g, polynomial_data_structure A f → (∀ᶠ τ in gen K, f τ = g τ) → polynomial_data_structure A g
  atom : ∀ a ∈ A, polynomial_data_structure A fun τ => τ.φ a
  nat : ∀ n : ℕ, polynomial_data_structure A fun _ => n
  add : ∀ f g, polynomial_data_structure A f → polynomial_data_structure A g → polynomial_data_structure A fun τ => f τ + g τ
  sub : ∀ f g, polynomial_data_structure A f → polynomial_data_structure A g → polynomial_data_structure A fun τ => f τ - g τ
  mul : ∀ f g, polynomial_data_structure A f → polynomial_data_structure A g → polynomial_data_structure A fun τ => f τ * g τ
  div : ∀ f g, polynomial_data_structure A f → polynomial_data_structure A g → polynomial_data_structure A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : valuation_data_valuation_norm_height_bounds K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, polynomial_data_structure A fun τ => M τ i j) →
    polynomial_data_structure A fun τ => (M τ).det

structure multiplicative_valuation_class : Prop where
  congr : ∀ f g, grid_index_type A f → (∀ᶠ τ in gen K, f τ = g τ) → grid_index_type A g
  atom : ∀ f, polynomial_data_structure A f → grid_index_type A fun τ => τ.v (f τ)
  zero : grid_index_type A fun _ => 0
  one : grid_index_type A fun _ => 1
  mul : ∀ f g, grid_index_type A f → grid_index_type A g → grid_index_type A fun τ => f τ * g τ
  inv : ∀ f, grid_index_type A f → grid_index_type A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), grid_index_type A f → grid_index_type A fun τ => f τ ^ n
  max : ∀ f g, grid_index_type A f → grid_index_type A g → grid_index_type A fun τ => max (f τ) (g τ)
  min : ∀ f g, grid_index_type A f → grid_index_type A g → grid_index_type A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ), (∀ i ∈ s, grid_index_type A (f i)) → grid_index_type A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ), (∀ i, grid_index_type A (f i)) → grid_index_type A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ), (∀ i, grid_index_type A (f i)) → grid_index_type A fun τ => ⨅ i, f i τ

structure log_valuation_class : Prop where
  congr : ∀ f g, is_log_ratio_of_suprema A f → (∀ᶠ τ in gen K, f τ = g τ) → is_log_ratio_of_suprema A g
  log : ∀ f, grid_index_type A f → is_log_ratio_of_suprema A fun τ => Real.log (f τ)
  zero : is_log_ratio_of_suprema A fun _ => 0
  add : ∀ f g, is_log_ratio_of_suprema A f → is_log_ratio_of_suprema A g → is_log_ratio_of_suprema A fun τ => f τ + g τ
  neg : ∀ f, is_log_ratio_of_suprema A f → is_log_ratio_of_suprema A fun τ => -f τ
  int : ∀ f (n : ℤ), is_log_ratio_of_suprema A f → is_log_ratio_of_suprema A fun τ => n * f τ
  max : ∀ f g, is_log_ratio_of_suprema A f → is_log_ratio_of_suprema A g → is_log_ratio_of_suprema A fun τ => max (f τ) (g τ)
  min : ∀ f g, is_log_ratio_of_suprema A f → is_log_ratio_of_suprema A g → is_log_ratio_of_suprema A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → valuation_data_valuation_norm_height_bounds K → ℝ), (∀ i, is_log_ratio_of_suprema A (f i)) → is_log_ratio_of_suprema A fun τ => ⨅ i, f i τ

end

def measurable_function_class : Prop := ∀ (K : Type) [Field K] (A : Subfield K), ring_valuation_class A

def finite_set_valuation_properties_valuation_norm_height_bounds_3 : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : valuation_data_valuation_norm_height_bounds K, 0 ≤ τ.sup_2 S ∧
  τ.sup_2 (S ∪ T) = max (τ.sup_2 S) (τ.sup_2 T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.sup_2 S) ∧ (∀ a, τ.sup_2 {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.sup_2 S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.sup_2 (S * T) = τ.sup_2 S * τ.sup_2 T ∧ (0 < τ.sup_2 S ↔ ∃ a ∈ S, a ≠ 0)

def ratio_suprema_closure : Prop := ∀ (K : Type) [Field K] (A : Subfield K), multiplicative_valuation_class A
def log_ratio_closure : Prop := ∀ (K : Type) [Field K] (A : Subfield K), log_valuation_class A

def matrix_weighted_sum_identity : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : valuation_data_valuation_norm_height_bounds K, Matrix (Fin r) J τ.k) (ω : valuation_data_valuation_norm_height_bounds K → J → ℝ), (∀ i j, polynomial_data_structure A fun τ => M τ i j) →
  (∀ j, grid_index_type A fun τ => ω τ j) → grid_index_type A (fun τ => top_determinant_sup τ.v (M τ) (ω τ)) ∧ grid_index_type A (fun τ => height_bound_valuation_norm_height_bounds τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : valuation_data_valuation_norm_height_bounds K, Fin r → τ.k, (∀ i, polynomial_data_structure A fun τ => p τ i) → grid_index_type A fun τ => column_update_ratio τ.v (M τ) (ω τ) (p τ)

def valuation_trivial_on_base_valuation_implication_chain_2 {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def val_subring_condition {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, valuation_trivial_on_base_valuation_implication_chain_2 β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def valuation_extension_property_valuation_norm_height_bounds : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def fraction_ring_valuation_separation_valuation_norm_height_bounds_2 : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, valuation_trivial_on_base_valuation_implication_chain_2 β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def height_bounded_by : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : valuation_data_valuation_norm_height_bounds K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def has_disjoint_union_axioms : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), val_subring_condition S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : valuation_data_valuation_norm_height_bounds K in gen K, τ.v M * τ.sup_2 S ≤ L * τ.sup_2 T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.sup_2 S ≤ τ.sup_2 T)

def hypothesis_bundle_discriminant_height_main : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ val_subring_condition ({f} * S) (H ^ n)

def has_transition {K : Type} (φ : K → dual_algebraic_closure_Q) (S : Finset K) : ℝ := log_height_with_one fun a : S => φ a

def generic_limit_property_scheme (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → dual_algebraic_closure_Q) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → dual_algebraic_closure_Q) (κ : Type) [Finite κ] (a : κ → K), almost_everywhere_ring_hom_scheme_height_bounds U (B := fun _ => dual_algebraic_closure_Q) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def measure_minkowski_constructions : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ has_transition (φ i) S ∧ has_transition (φ i) (S * T) = has_transition (φ i) S + has_transition (φ i) T) ∧
    (val_subring_condition S T → ∃ C, ∀ᶠ i in U, has_transition (φ i) S ≤ has_transition (φ i) T + C)) ∧ (∀ f i, has_transition (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, has_transition (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def height_and_minimal_polynomial_bound : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def local_existence_statement : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ i : K →+* Ω, (∀ A f, is_log_ratio_of_suprema A f → finite_dg_structure fun b : ring_hom_data L t => f ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    finite_dg_structure (fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S)) ∧
      step_mean (fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S)) = definable_field_height_frame.ht L t i ({s⁻¹} * S)

def divisor_class_properties : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ i : K →+* Ω,
    step_mean (fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ T)) ≤
      step_mean fun b : ring_hom_data L t => Real.log (valuation_data_valuation_norm_height_bounds.sup_2 ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ val_subring_condition ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def sum_formula_property : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : valuation_data_valuation_norm_height_bounds K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.sup_2 S) - Real.log (τ.sup_2 T)) → ∀ᶠ i in U,
    main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, is_rational_over E (φ i c)) →
      (Function.support fun v => f ⟨dual_algebraic_closure_Q, φ i, T'.fin v⟩).Finite ∧
        T'.sum_phi (fun v => f ⟨dual_algebraic_closure_Q, φ i, v⟩) = finrank ℚ E * (has_transition (φ i) S - has_transition (φ i) T)

def transcendence_height_bounds : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => ∀ A f, is_log_ratio_of_suprema A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ i : K →+* Ω,
    0 ≤ step_mean fun b : ring_hom_data L t => f ⟨Ω, i, valuation_to_absolute_value_valuation_norm_height_bounds b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, main_approximation_theorem.universally_over_number_fields fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, is_rational_over E (φ i c)) →
    (Function.support fun v => f ⟨dual_algebraic_closure_Q, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.sum_phi fun v => f ⟨dual_algebraic_closure_Q, φ i, v⟩

def bounded_height_root_condition_valuation_norm_height_bounds : Prop := main_approximation_theorem.universally_over_number_fields fun F _ _ _ => ∀ (c : dual_algebraic_closure_Q) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → v M * v c ≤ 1

def nonarchimedean_log_bound : Prop := generic_limit_property_scheme fun I U K _ φ κ _ a => ∀ A f, grid_index_type A f → ∃ C : ℝ, ∀ᶠ i in U,
  main_approximation_theorem.universally_over_number_fields fun F _ _ _ => (∀ t, is_rational_over F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, IsNonarchimedean v → v M * f ⟨dual_algebraic_closure_Q, φ i, v⟩ ≤ 1

def statement_a_alias : Prop := sigma_type_of_fin_pairs
def statement_a_implies_b : Prop := sigma_type_of_fin_pairs → sup_norm_equivalence
def statement_a_implies_c : Prop := sigma_type_of_fin_pairs → value_group_and_threshold_property
def main_implication_10 : Prop := sigma_type_of_fin_pairs → Span
def statement_d_alias : Prop := measurable_function_class
def statement_e_alias : Prop := finite_set_valuation_properties_valuation_norm_height_bounds_3
def statement_e_implies_f : Prop := finite_set_valuation_properties_valuation_norm_height_bounds_3 → ratio_suprema_closure
def statement_e_implies_f_implies_g_valuation_norm_height_bounds : Prop := finite_set_valuation_properties_valuation_norm_height_bounds_3 → ratio_suprema_closure → log_ratio_closure
def matrix_norm_and_weighted_sum_from_valuations : Prop := measurable_function_class → ratio_suprema_closure → matrix_weighted_sum_identity
def statement_valuation_triple : Prop := counting_bound_axioms.algebraic_valuation_extension → Val.valuation_extension_and_algebraic_closure → Val.gauss_norm_exists → valuation_extension_property_valuation_norm_height_bounds
def statement_i_alias : Prop := fraction_ring_valuation_separation_valuation_norm_height_bounds_2
def statement_triple_implies_integral : Prop := valuation_extension_property_valuation_norm_height_bounds → fraction_ring_valuation_separation_valuation_norm_height_bounds_2 → Integral
def statement_j_alias : Prop := height_bounded_by
def statement_triple_implies_k : Prop := finite_set_valuation_properties_valuation_norm_height_bounds_3 → Integral → height_bounded_by → has_disjoint_union_axioms
def covering_implies_function_algebra : Prop := hypothesis_bundle_discriminant_height_main
def implication_chain_a_valuation_norm_height_bounds : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → finite_set_valuation_properties_valuation_norm_height_bounds_3 → has_disjoint_union_axioms → measure_minkowski_constructions
def implication_chain_b_valuation_norm_height_bounds : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → hypothesis_bundle_discriminant_height_main → measure_minkowski_constructions → height_and_minimal_polynomial_bound
def implication_pair : Prop := combined_axioms_bundle → finite_set_valuation_properties_valuation_norm_height_bounds_3 → local_existence_statement
def three_hypotheses_dual_height_result : Prop := combined_axioms_bundle → definable_field_height_frame.Dual → finite_set_valuation_properties_valuation_norm_height_bounds_3 → local_existence_statement → divisor_class_properties
def single_implication_a : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → sum_formula_property
def lift_preserves_property_d_prop : Prop := combined_axioms_bundle → measure_minkowski_constructions → local_existence_statement → divisor_class_properties → sum_formula_property → transcendence_height_bounds
def single_implication_b : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → bounded_height_root_condition_valuation_norm_height_bounds
def cone_lift_transfer_2 : Prop := main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem → finite_set_valuation_properties_valuation_norm_height_bounds_3 → height_and_minimal_polynomial_bound → bounded_height_root_condition_valuation_norm_height_bounds → nonarchimedean_log_bound

structure entropy_admissibility : Prop where
  row_at_label : sigma_type_of_fin_pairs
  negative_inner_sum : sup_norm_equivalence
  value_group_threshold_2 : value_group_and_threshold_property
  span : Span
  alg : measurable_function_class
  mon : ratio_suprema_closure
  trop : log_ratio_closure
  mat : matrix_weighted_sum_identity
  algebraic_height_simple : height_and_minimal_polynomial_bound
  local_existence_main : local_existence_statement
  totals : sum_formula_property
  transfer : transcendence_height_bounds
  clear : nonarchimedean_log_bound

end bounded_height_framework.scheme_height_bounds.binary_tree
