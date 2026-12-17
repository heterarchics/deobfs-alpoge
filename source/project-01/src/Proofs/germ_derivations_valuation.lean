module
public import Proofs.smallness_dual_lattice
public import Proofs.hilbert_nullstellensatz_extension
public import Proofs.dual_derivations_transcendence_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial Matrix Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.adelic_transcendence_setup
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility)
open bounded_height_framework_2.V.height_bound_framework_2 (local_chart_data_spectral_sl2_analytic)
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst extension_field_existence partial_derivative_substitution)
open Fintype (card)

def size (L : ℕ) : ℕ := 2 ^ 2 ^ L

def threshold_power (a k : ℕ) : ℕ := (1000 * (a + 1)) ^ k

def conditions (X L : ℕ) {σ K : Type} [CommRing K] (y : σ → K) (f : K) : Prop :=
  ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ choice_admissibility X (size L) P ∧ aeval (fun o : Option σ => o.elim f y) P = 0

structure Germ (F : Type) [Field F] : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis ℚ T
  D : Fin s → Derivation ℚ K K
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0
  z : pointed_stalk_hom K F
  isLocal : local_chart_data_spectral_sl2_analytic z
  lift_fraction_ring : Subfield.closure (z.A : Set K) = ⊤
  mem : ∀ i, T i ∈ z.A

attribute [instance] Germ.field Germ.charZero

namespace Germ
variable {F : Type} [Field F] (𝒢 : Germ F)

def is_regular_at_valuation_homogeneous_polynomials_3 (X L : ℕ) (f : 𝒢.K) : Prop := f ∈ 𝒢.z.A ∧ conditions X L 𝒢.T f

def independent_pair_structure (X L : ℕ) {κ : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) : Prop :=
  LinearIndependent 𝒢.K v ∧ ∀ a i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (v a (𝒢.T i))

def is_t_function_of_n (X L : ℕ) {κ β : Type} [Fintype κ] [Fintype β] (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) :
    Prop := 𝒢.independent_pair_structure X L (Sum.elim v u) ∧ card κ + card β = 𝒢.s

def row_at_label {κ ι : Type} (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (f : ι → 𝒢.K) : Matrix κ ι F :=
  Matrix.of fun a l => 𝒢.z.val (v a (f l))

def valuation_compatibility_state_machine_expansion (a X L k : ℕ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 2 ≤ X ∧
  ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → choice_admissibility X (size (L + threshold_power a k)) H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def fundamental_strip (a X L L' : ℕ) (J : ℝ) : Prop := 𝒢.s ≤ a ∧ a ≤ L ∧ 0 < L ∧ 2 ≤ X ∧
  ∃ m : ℕ, ((m + 2) ^ size L' : ℕ) * Real.log X ≤ J ∧
    ∀ H : MvPolynomial (Fin 𝒢.s) ℤ, H ≠ 0 → bounded_height_framework_2.height_bound_algebraic_independence (size L') m J H → aeval (𝒢.z.val ∘ 𝒢.T) H ≠ 0

def lifting_hypotheses (a X L : ℕ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  card ι ≤ a ∧ ∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (f l) ∧ 𝒢.z.val (f l) ≠ 0

def bounded_by_iterate_transcendence_lift_instances (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) {ι : Type} [Fintype ι] (f : ι → 𝒢.K) : Prop :=
  𝒢.lifting_hypotheses a X L f ∧ ∑ l, logHeight₁ (𝒢.z.val (f l)) ≤ a * J

structure structure_embedding {F' : Type} [Field F'] [Algebra F F'] (𝒢' : Germ F') where
  j : 𝒢.K →+* 𝒢'.K
  e : Fin 𝒢.s ↪ Fin 𝒢'.s
  coord : ∀ i, 𝒢'.T (e i) = j (𝒢.T i)
  val : ∀ x ∈ 𝒢.z.A, j x ∈ 𝒢'.z.A ∧ 𝒢'.z.val (j x) = algebraMap F F' (𝒢.z.val x)
  deriv : ∀ x, (∀ i, 𝒢'.D (e i) (j x) = j (𝒢.D i x)) ∧ ∀ k ∉ Set.range e, 𝒢'.D k (j x) = 0
end Germ

def germ_height_propagation : Prop := ∀ (a X L : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (h : MvPolynomial ι ℤ) (x : ι → K), card ι ≤ 2 ^ (a + 2) → a ≤ L → 2 ≤ X →
  (∀ i, choice_admissibility X (size L) (ρ i)) → choice_admissibility X (size L) h → jacobian_nondegeneracy_algebraic_independence_bounding T ρ x →
    conditions X (L + 900 * (a + 1)) (fun t : T => x t) (aeval x h)

def germ_transcendence_height : Prop := ∀ (a X L s : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (T : Fin s → K) (y : ι → K),
  IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a → (∀ l, conditions X L T (y l)) →
    (∀ P, choice_admissibility X (size L) P → conditions X (L + threshold_power a 1) T (aeval y P)) ∧ ∀ f, conditions X L T f → AlgebraicIndependent ℚ y →
      IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) f → conditions X (L + threshold_power a 1) y f

def germ_integral_polynomial_bound : Prop := ∀ (a X L s : ℕ) (K μ : Type) [Field K] [CharZero K] [Fintype μ] (T : Fin s → K) (y : μ → K)
  (b : K), IsTranscendenceBasis ℚ T → s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, conditions X L T (y m)) → conditions X L T b →
  IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → ∃ (P : Polynomial (MvPolynomial μ ℤ)) (N : ℕ), 0 < N ∧
    P.leadingCoeff = C (N : ℤ) ∧ height_bound_implications.algebraic_height_bounds_3.poly_of_mv_poly_bounded_algebraic_height_bounds_5 X (size (L + threshold_power a 3)) P ∧ P.eval₂ (aeval y).toRingHom b = 0

def germ_closure_properties_height_bound_roth_theorem_2 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ),
  (∀ X' L' f, 1 ≤ X → X ≤ X' → L ≤ L' → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X' L' f) ∧ (2 ≤ X → 𝒢.independent_pair_structure X L 𝒢.D ∧ ∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (𝒢.T i)) ∧
  (∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → 𝒢.K) (P : MvPolynomial ι ℤ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card ι ≤ 2 ^ a →
    (∀ l, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y l)) → choice_admissibility X (size L) P → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (aeval y P)) ∧
  (∀ f, 𝒢.valuation_compatibility_state_machine_expansion a X L 0 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 1) f⁻¹) ∧
  (∀ f (v : Derivation ℚ 𝒢.K 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (v (𝒢.T i))) →
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (v f)) ∧
  ∀ L' J, 𝒢.fundamental_strip a X L L' J → ((2 ^ size L' : ℕ) * Real.log X ≤ J) ∧ ∀ a₁ L₁ L₁', 𝒢.s ≤ a₁ → a₁ ≤ L₁ → 0 < L₁ →
    (L₁' ≤ L' → 𝒢.fundamental_strip a₁ X L₁ L₁' J) ∧ (∀ k, L₁ + threshold_power a₁ k ≤ L' → 𝒢.valuation_compatibility_state_machine_expansion a₁ X L₁ k) ∧
    ∀ k, L₁ + threshold_power a₁ k < L' → 𝒢.valuation_compatibility_state_machine_expansion a₁ (X ^ 2 ^ size L₁) L₁ k

def wit_jacobian_composition : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ), 𝒢.valuation_compatibility_state_machine_expansion a X L 2 →
  (∀ (μ ν : Type) [Fintype μ] [Fintype ν] (M : Matrix μ ν 𝒢.K), card ν ≤ a → (∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (M i j)) →
    (M.map 𝒢.z.val).rank = M.rank) ∧
  (∀ (μ : Type) [Fintype μ] [DecidableEq μ] (M : Matrix μ μ 𝒢.K), card μ ≤ a → (∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (M i j)) →
    𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) M.det ∧ (∀ i j, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (M⁻¹ i j)) ∧ M⁻¹.map 𝒢.z.val = (M.map 𝒢.z.val)⁻¹) ∧
  ∀ (κ : Type) [Fintype κ] (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.independent_pair_structure X L v → card κ ≤ 𝒢.s ∧
    (∀ c : κ → 𝒢.K, (∀ i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L ((∑ b, c b • v b) (𝒢.T i))) → ∀ b, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 2) (c b)) ∧
    ∀ (μ : Type) (A : μ → Fin 𝒢.s → 𝒢.K), (∀ m i, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (A m i)) → (∀ m b, ∑ i, A m i * v b (𝒢.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.independent_pair_structure X (L + threshold_power a 2) (Sum.elim v u) ∧ ∀ d : Derivation ℚ 𝒢.K 𝒢.K,
        d ∈ Submodule.span 𝒢.K (Set.range (Sum.elim v u)) ↔ ∀ m, ∑ i, A m i * d (𝒢.T i) = 0

def germ_dual_derivations : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (t : κ → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.valuation_compatibility_state_machine_expansion a X L 3 → 𝒢.lifting_hypotheses a X L t → 𝒢.independent_pair_structure X L v →
  wronskian_determinant_diophantine_approximation_framework_2_2 v t ≠ 0 → ∃ P : Matrix κ κ 𝒢.K, let v' := fun i => ∑ b, P i b • v b
    (∀ i b, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 3) (P i b)) ∧ P.map 𝒢.z.val = (scaled_submatrix (𝒢.z.val ∘ t) (𝒢.row_at_label v t) id)⁻¹ ∧
    (scaled_submatrix (𝒢.z.val ∘ t) (𝒢.row_at_label v t) id).det ≠ 0 ∧ 𝒢.independent_pair_structure X (L + threshold_power a 3) v' ∧
    (∀ i k, v' i (t k) = if i = k then t k else 0) ∧
    (lie_subalgebra_adelic_transcendence_setup (Submodule.span 𝒢.K (Set.range v)) → ∀ i k, ⁅v' i, v' k⁆ = 0)

def coordinate_dependence : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (β : Type) [Fintype β] (y : β → 𝒢.K),
  (AlgebraicIndependent ℚ y ↔ LinearIndependent 𝒢.K fun b i => 𝒢.D i (y b)) ∧ ∀ (a X L : ℕ) (f : 𝒢.K),
    𝒢.valuation_compatibility_state_machine_expansion a X L 2 → AlgebraicIndependent ℚ y → (∀ b, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y b)) → 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f →
    (∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0) → ∃ P : MvPolynomial (Option β) ℤ,
      choice_admissibility X (size (L + threshold_power a 2)) P ∧ aeval (fun o : Option β => o.elim f y) P = 0 ∧
        aeval (fun o : Option β => 𝒢.z.val (o.elim f y)) (pderiv none P) ≠ 0

def germ_absolute_value_bound : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ F) (a X L d : ℕ) (μ : Type) [Fintype μ]
  (y : μ → 𝒢.K) (b : 𝒢.K) (w : AbsoluteValue F ℝ), 𝒢.s ≤ a → a ≤ L → 2 ≤ X → card μ ≤ a → (∀ m, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (y m)) →
  𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L b → IsIntegral (Algebra.adjoin ℚ (Set.range y)) b → (∀ n : ℕ, n ≠ 0 → 1 ≤ w n * n ^ d) →
  (∀ m, w (𝒢.z.val (y m)) ≤ 1) → w (𝒢.z.val b) ≤ X ^ ((d + 1) * size (L + threshold_power a 4))

def germ_specialization_extension : Prop := ∀ (F₀ F : Type) [Field F₀] [Field F] [CharZero F] [Algebra F₀ F] (𝒢 : Germ F₀) (a X L : ℕ)
  (π τ : Type) [Fintype π] [Fintype τ] (p : π → 𝒢.K) (U : Finset τ) (ρ : τ → MvPolynomial (π ⊕ τ) ℤ) (ω : τ → F),
  𝒢.s ≤ a → a ≤ L → 2 ≤ X → card π + card τ ≤ 2 ^ a → (∀ k, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L (p k)) → (∀ i, choice_admissibility X (size L) (ρ i)) →
  jacobian_nondegeneracy_algebraic_independence_bounding U (fun i => subst (fun k => algebraMap F₀ F (𝒢.z.val (p k))) (ρ i)) ω →
    ∃ (𝒢' : Germ F) (ε : 𝒢.structure_embedding 𝒢') (c : τ → 𝒢'.K) (e : Fin 𝒢.s ⊕ U ≃ Fin 𝒢'.s),
      (∀ i, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X (L + threshold_power a 1) (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧ (∀ i, e (.inl i) = ε.e i) ∧
      (∀ i, 𝒢'.T (e (.inr i)) = c i) ∧ ∀ i ∉ U, aeval (Sum.elim (ε.j ∘ p) c) (ρ i) = 0

def rational_point_bound_property : Prop := ∀ (𝒢 : Germ ℚ) (a X L A : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ), 𝒢.s + card τ ≤ a →
  threshold_power a 3 ≤ A → 𝒢.fundamental_strip a X L (A ^ (2 * card τ + 2) * L) J →
    ∃ (𝒢' : Germ ℚ) (ε : 𝒢.structure_embedding 𝒢') (c : τ → 𝒢'.K) (X' L' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' ≤ A ^ (2 * card τ + 1) * L ∧
      𝒢'.s ≤ 𝒢.s + card τ ∧ (∀ i, 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X' L' (c i) ∧ 𝒢'.z.val (c i) = ω i) ∧
      (∀ k ∉ Set.range ε.e, 𝒢'.T k ∈ Set.range c) ∧ 𝒢'.fundamental_strip a X' L' (A * L') J

def germ_base_case_and_morphism_compatibility : Prop := (∀ (F₀ F : Type) [Field F₀] [Field F] [Algebra F₀ F] (𝒢 : Germ F₀) (𝒢' : Germ F)
    (ε : 𝒢.structure_embedding 𝒢') (X L : ℕ) f, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X L f → 𝒢'.is_regular_at_valuation_homogeneous_polynomials_3 X L (ε.j f)) ∧
  ∃ 𝒢 : Germ ℚ, 𝒢.s = 0 ∧ ∀ a L L' (J : ℝ), a ≤ L → 0 < L → (2 ^ size L' : ℕ) ≤ J → 𝒢.fundamental_strip a 2 L L' J

def matrix_word_data : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (J : ℝ) (ι κ β : Type) [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq β]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 0 < a → 𝒢.fundamental_strip a X L (threshold_power a 9 * L) J →
  𝒢.bounded_by_iterate_transcendence_lift_instances a X L J f → 𝒢.is_t_function_of_n X L v u → (∀ i l, v i (f l) = 0) → LinearIndependent ℚ (𝒢.row_at_label u f).row →
    ¬ witt_vector_bound (𝒢.z.val ∘ f) (empty_index_matrix ι) (𝒢.row_at_label u f) (J / a)

def polynomial_height_and_tower_bounds : Prop := four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → (∀ a, four_distinct_indices.jacobian_determinant_valuation_bounds a (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors a)^[81]) → germ_height_propagation
def height_transfer_and_size_bounds : Prop := dual_exists → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → germ_height_propagation → germ_transcendence_height
def chain_to_height_bound_roth_theorem_3 : Prop := derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → germ_transcendence_height → germ_closure_properties_height_bound_roth_theorem_2
def germ_closure_properties_imply_matrix_rank_determinant : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition
def chain_to_height_bound_roth_theorem_4 : Prop := germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → germ_dual_derivations
def transcendence_basis_derivations_2 : Prop := dual_exists → germ_transcendence_height → germ_closure_properties_height_bound_roth_theorem_2 → coordinate_dependence
def iterates_imply : Prop := four_distinct_indices.growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → (∀ a, four_distinct_indices.coefficient_height_bound_number_field_approximation_and_witt_vectors a (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors a)^[81]) → germ_transcendence_height →
  germ_integral_polynomial_bound
def absolute_value_bounds_2 : Prop := germ_integral_polynomial_bound → germ_absolute_value_bound
def approximation_algebraic_properties : Prop := extension_field_existence → dual_exists → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → germ_height_propagation → germ_specialization_extension
def iteration_implies_main_result : Prop := partial_derivative_substitution → germ_closure_properties_height_bound_roth_theorem_2 → germ_specialization_extension → rational_point_bound_property
def singleton_degree_approximation : Prop := One.main_statement_specialized → submatrix_bound_and_trivial_cases → germ_closure_properties_height_bound_roth_theorem_2 → wit_jacobian_composition → coordinate_dependence → matrix_word_data

end bounded_height_framework_2.V.height_bound_roth_theorem
