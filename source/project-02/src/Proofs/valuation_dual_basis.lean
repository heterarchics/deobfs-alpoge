import Proofs.valuation_chart_height

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties IntermediateField
open scoped ENNReal

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def admissible_data_condition_linear_recurrence_and_polynomial_bounds (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def uniformizer_with_discrete_value_group (O : ValuationSubring K) (π : K) : Prop :=
  is_uniformizer_height_valuation_transfer O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def valuation_dominates (Y' Y : auxiliary_polynomial_system_height_bound_transcendence L K) : Prop := ∀ b', ∃ b, Y.local_deriv_bound b ≤ Y'.local_deriv_bound b'

def compatible_with_intermediate_field (X : auxiliary_polynomial_system_height_bound_transcendence L K) {E : IntermediateField L K} (Y : auxiliary_polynomial_system_height_bound_transcendence L E) : Prop := ∀ O, is_valuation_ring_of_chart X O →
  O.comap (algebraMap E K) = ⊤ ∨ is_valuation_ring_of_chart Y (O.comap (algebraMap E K))

def lattice_pairing_integer_def {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def reindexed_matrix_det {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def wit_jacobian_determinant {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace delta_structure
variable {X : auxiliary_polynomial_system_height_bound_transcendence L K} (Δ : delta_structure X)

variable (X) in
def empty : delta_structure X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def dominates_at_j (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def is_integral_over_adjoin {p m : ℕ} (O : ValuationSubring K) (ω : tensor_exterior_power L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (approximation_step_frobenius_approximation_convergence : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (approximation_step_frobenius_approximation_convergence a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.dominates_at_j O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.dominates_at_j O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (approximation_step_frobenius_approximation_convergence a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (z a e) : tensor_exterior_power L K p m)

def delta_solution_property {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  is_proportional_family L p m (fun i => omega_tprod L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.is_integral_over_adjoin O (omega_tprod L m τ (f i))

end delta_structure

def main_valuation_theorem_height_valuation_transfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ wit_jacobian_determinant D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / wit_jacobian_determinant D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.dominates_at_j O j x ∧ y = x ^ Δ.weight j))

def gluing_data_structure_effective_nullstellensatz_projective : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : tensor_exterior_power L K p m), ∃ f, ω = omega_tprod L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : tensor_exterior_power L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (z e)) = ∏ e, reindexed_matrix_det D (z e)

def exists_smooth_refinement : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : auxiliary_polynomial_system_height_bound_transcendence L K),
  ∃ Y' : auxiliary_polynomial_system_height_bound_transcendence L K, smooth_locus_def Y' ∧ valuation_dominates Y' Y

def coordinate_ring_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ),
  has_transcendence_basis L K n → smooth_locus_def X → ∀ b, smooth_affine_conditions_n n (X.local_deriv_bound b)

def conjunction_of_bounds : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ) b
  (q : PrimeSpectrum (X.local_deriv_bound b)), has_transcendence_basis L K n → smooth_locus_def X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, span_closed (X.stalk_image_subring b q) z = localization_set X b q

def local_kahler_spanning : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ) b
  (q : PrimeSpectrum (X.local_deriv_bound b)) (z : Fin n → K), q.asIdeal.IsMaximal → span_closed (X.stalk_image_subring b q) z = localization_set X b q →
    ∀ w ∈ X.stalk_image_subring b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.stalk_image_subring b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def exists_finite_dimensional : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → ∃ n, has_transcendence_basis L K n

def special_inverse_set : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.local_deriv_bound b)), q.asIdeal.IsMaximal ∧ X.stalk_image_subring b q ⊆ O

def dvr_residue_field_finite : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (O : ValuationSubring K),
  is_valuation_ring_of_chart X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, uniformizer_with_discrete_value_group O π

def height_bound_valuation_framework : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ)
  (O : ValuationSubring K), has_transcendence_basis L K n → smooth_locus_def X → is_valuation_ring_of_chart X O → n_residue_valuation_subring L n O

def prime_spectrum_membership_transfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ) b
  (q : PrimeSpectrum (X.local_deriv_bound b)) (w : K), has_transcendence_basis L K n → smooth_locus_def X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.stalk_image_subring b p → w ∈ O) → w ∈ X.stalk_image_subring b q

def finite_nonunit_valuation_subrings : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (a : K), a ≠ 0 →
  {O | is_valuation_ring_of_chart X O ∧ O.valuation a ≠ 1}.Finite

def valuation_comap_preserves_property_height_valuation_transfer_3 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), has_transcendence_basis L K n → has_transcendence_basis L E p → n_residue_valuation_subring L n O → O.comap (algebraMap E K) ≠ ⊤ →
    n_residue_valuation_subring L p (O.comap (algebraMap E K))

def submodule_filtration_floor_decomposition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (T : Finset K),
  ∃ Y' : auxiliary_polynomial_system_height_bound_transcendence L K, valuation_dominates Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.local_deriv_bound b ∨ z⁻¹ ∈ Y'.local_deriv_bound b

def germ_implicit_function : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), has_transcendence_basis L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def deformation_existence_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : auxiliary_polynomial_system_height_bound_transcendence L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), has_transcendence_basis L K p → smooth_locus_def Y → O ≠ ⊤ → (∀ a ∈ Y.local_deriv_bound b, a ∈ O) →
  admissible_data_condition_linear_recurrence_and_polynomial_bounds L O z → (∀ i, ∃ g ∈ Y.local_deriv_bound b, ∃ h ∈ Y.local_deriv_bound b, O.valuation h = 1 ∧ z i = g / h) → is_valuation_ring_of_chart Y O

def intermediate_field_valuation_embedding : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (n p : ℕ), has_transcendence_basis L K n → has_transcendence_basis L E p → smooth_locus_def X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, is_valuation_ring_of_chart X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), admissible_data_condition_linear_recurrence_and_polynomial_bounds L O fun i => (Y.x (σ i) : K)

def intermediate_field_structure_transfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (E : IntermediateField L K), smooth_locus_def X → Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E) → ∃ Y : auxiliary_polynomial_system_height_bound_transcendence L E, smooth_locus_def Y ∧ compatible_with_intermediate_field X Y

def unit_ratio_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ) b
  (q : PrimeSpectrum (X.local_deriv_bound b)) (z : Fin n → K), has_transcendence_basis L K n → q.asIdeal.IsMaximal →
  span_closed (X.stalk_image_subring b q) z = localization_set X b q → ∃ D : Fin n → Derivation L K K, lattice_pairing_integer_def D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.stalk_image_subring b p, D i w ∈ X.stalk_image_subring b p

def has_laurent_expansion_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), lattice_pairing_integer_def D z → omega_tprod L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, reindexed_matrix_det (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => kaehler_differential_wedge L p (z ∘ J e) : tensor_exterior_power L K p m)

def chain_of_boxes : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, kaehler_differential_wedge L p y = j • kaehler_differential_wedge L p τ ∧
    ∀ D : Fin p → Derivation L K K, reindexed_matrix_det D (fun i => (y i : K)) = j * reindexed_matrix_det D fun i => (τ i : K)

def algebraic_independence_valuation_equivalence : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (is_proportional_family L p m (fun i => omega_tprod L m τ (f i)) ↔
    is_proportional_family L p m fun i => omega_tprod L m (fun a => (τ a : K)) (f i : K))

def wronskian_decomposition_over_set : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → is_expressible_over_set L p m S (omega_tprod L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, reindexed_matrix_det (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, reindexed_matrix_det (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), has_transcendence_basis L E p →
  (∀ a : L, algebraMap L K a ∈ O) → is_uniformizer_height_valuation_transfer O π → is_uniformizer_height_valuation_transfer (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (reindexed_matrix_det D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (reindexed_matrix_det D fun i => (y i : K)) ≤ O.valuation (u : K))

def level_weight_valuation_formula : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (n : ℕ) b (q : PrimeSpectrum (X.local_deriv_bound b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), local_solution_data_height_valuation_transfer Δ b q z ι → lattice_pairing_integer_def D z → is_valuation_ring_of_chart X O → X.stalk_image_subring b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → valuation_bound_height_valuation_transfer Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ is_uniformizer_height_valuation_transfer O (z i) ∧ valuation_bound_height_valuation_transfer Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def transfer_property_main_height_valuation_transfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.local_deriv_bound b))
  (z : Fin n → K) ι, admissible_system Δ n → compatible_with_intermediate_field X Y → IsTranscendenceBasis L τ →
  has_good_reduction_property Y (valuation_invariant_height_valuation_transfer X (valuation_bound_height_valuation_transfer Δ) E) (omega_tprod L m τ g) → q.asIdeal.IsMaximal →
  local_solution_data_height_valuation_transfer Δ b q z ι → tensor_representable_in_set Δ (X.stalk_image_subring b q) z ι (omega_tprod L m (fun a => (τ a : K)) (g : K))

def valuation_bound_property_height_valuation_transfer : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.local_deriv_bound b)) (z : Fin n → K) ι (ω : tensor_exterior_power L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → local_solution_data_height_valuation_transfer Δ b q z ι → tensor_representable_in_set Δ (X.stalk_image_subring b q) z ι ω → X.stalk_image_subring b q ⊆ O →
    Δ.is_integral_over_adjoin O ω

def valuation_subring_existence_statement : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), uniformizer_with_discrete_value_group O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    is_expressible_over_set L p m (O : Set K) (omega_tprod L m w (c / (∏ i, w i) ^ m))

def algebraic_dependence_transfer_height_valuation_transfer : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (p m : ℕ) (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  has_transcendence_basis L E p → Δ.delta_solution_property m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, has_good_reduction_property Y (valuation_invariant_height_valuation_transfer X (valuation_bound_height_valuation_transfer Δ) E) (omega_tprod L m τ (f i))

def nonempty_subvariety_preservation_height_valuation_transfer_3 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E)

def lift_to_intermediate_field : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.delta_solution_property m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L E) ∧ is_algebraically_closed_in E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def empty_diagram_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (E : IntermediateField L K), has_good_reduction_invariant E → has_dense_specialization (delta_structure.empty X) E

def diagram_relation_equivalence : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), admissible_system Δ n →
    (joint_solvability_condition Δ n m τ f ↔ Δ.delta_solution_property m τ f)

def transcendental_adjoin_condition : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → has_good_reduction_invariant (adjoin L {t})

end bounded_height_framework.height_valuation_transfer
