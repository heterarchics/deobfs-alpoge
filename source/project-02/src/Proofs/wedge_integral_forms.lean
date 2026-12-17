import Proofs.exterior_power_integrality
import Proofs.holomorphic_integral_sheaf
import Proofs.localization_subalgebra

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.height_valuation_transfer

namespace bounded_height_framework.schanuel_main

variable {L K : Type} [Field L] [Field K] [Algebra L K] {t p n : ℕ}

def wedge_with_extra_derivation (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K) : K :=
  ∑ a, c a * reindexed_matrix_det D (Fin.cons r (y a))

def evaluated_atom (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) : K :=
  ∑ a, reindexed_matrix_det D (Fin.cons (c a) (y a))

def has_bounded_lift (ω : ⋀[K]^p Ω[K⁄L]) : Prop := ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → decomposition_property O ω

def maps_to_approximation_maps (X : auxiliary_polynomial_system_height_bound_transcendence L K) (r : K) (y : Fin (X.M + 1) → L) (v : L) : Prop :=
  ∃ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e ∧ H.IsHomogeneous e ∧ aeval y H ≠ 0 ∧
    r = aeval X.x G / aeval X.x H ∧ v = aeval y G / aeval y H

def kaehler_differential_span_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (T : Finset K),
  Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → has_transcendence_basis L K n → ∃ X : auxiliary_polynomial_system_height_bound_transcendence L K, smooth_locus_def X ∧ ∀ b (q : PrimeSpectrum (X.local_deriv_bound b)),
    q.asIdeal.IsMaximal → ∃ z : Fin n → K, (∀ i, z i ∈ X.stalk_image_subring b q) ∧
      (∀ w ∈ X.stalk_image_subring b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.stalk_image_subring b q) ∧
        KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) ∧
      ∀ O : ValuationSubring K, X.stalk_image_subring b q ⊆ O → (∀ i, O.valuation (z i) = 1) → ∀ a ∈ T, a ∈ O

def spec_map_vanishing : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (n : ℕ), has_transcendence_basis ℂ K n → smooth_locus_def X →
  ∃ (s r : ℕ) (G : Fin s → MvPolynomial (Fin (X.M + 1)) ℂ), n + 1 + r = X.M + 1 ∧ (∀ j, ∃ e, (G j).IsHomogeneous e) ∧
    (∀ y, is_special_point_height_valuation_transfer X y ↔ y ≠ 0 ∧ ∀ j, eval y (G j) = 0) ∧ ∀ y, is_special_point_height_valuation_transfer X y → ∃ μ : Fin r → Fin s,
      LinearIndependent ℂ (fun a i => eval y (pderiv i (G (μ a)))) ∧
        ∃ h, eval y h ≠ 0 ∧ ∀ j, h * G j ∈ Ideal.span (Set.range fun a => G (μ a))

def wedge_well_defined_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ ω : ⋀[K]^p Ω[K⁄L], ∃ (t : ℕ) (c : Fin t → K) (y : _), ω = submodule_2 L c y) ∧ ∀ (t t' : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
    (submodule_2 L c y = submodule_2 L c' y' → ∀ D : Fin p → Derivation L K K, ∑ a, c a * reindexed_matrix_det D (y a) = ∑ a, c' a * reindexed_matrix_det D (y' a)) ∧
    ∀ (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K), lattice_pairing_integer_def D z → (∀ J : Fin p → Fin n, Function.Injective J →
      ∑ a, c a * reindexed_matrix_det (D ∘ J) (y a) = ∑ a, c' a * reindexed_matrix_det (D ∘ J) (y' a)) → submodule_2 L c y = submodule_2 L c' y'

def Dual : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (z : Fin n → K),
  (IsTranscendenceBasis L z → ∃ D : Fin n → Derivation L K K, lattice_pairing_integer_def D z) ∧ ∀ (X : auxiliary_polynomial_system_height_bound_transcendence L K) b
    (q : PrimeSpectrum (X.local_deriv_bound b)), has_transcendence_basis L K n → (∀ w ∈ X.stalk_image_subring b q, ∃ c : Fin n → K,
      (∀ i, c i ∈ X.stalk_image_subring b q) ∧ KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)) →
      ∃ D : Fin n → Derivation L K K, lattice_pairing_integer_def D z ∧ ∀ p ≤ q, ∀ i, ∀ w ∈ X.stalk_image_subring b p, D i w ∈ X.stalk_image_subring b p

def wedge_Leibniz_property : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ)
  (D : Fin (p + 1) → Derivation L K K) (c : Fin t → K) (y : Fin t → Fin p → K) (r : K),
  (∀ (t' : ℕ) (c' : Fin t' → K) (y' : _), submodule_2 L c y = submodule_2 L c' y' → wedge_with_extra_derivation D c y r = wedge_with_extra_derivation D c' y' r) ∧
  ∀ (D' : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K), lattice_pairing_integer_def D' z →
    wedge_with_extra_derivation D' c y r = ∑ l, D' l r * wedge_with_extra_derivation D' c y (z l) ∧ wedge_with_extra_derivation D c y r = reindexed_matrix_det D z * wedge_with_extra_derivation D' c y r ∧
      evaluated_atom D c y = reindexed_matrix_det D z * evaluated_atom D' c y

def wedge_trace_identity_schanuel_main_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p t : ℕ) (D : Fin (p + 1) → Derivation L K K)
  (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K), lattice_pairing_integer_def D z →
    ∑ l, D l (wedge_with_extra_derivation D c y (z l)) = evaluated_atom D c y

def wedge_base_change : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (p t t' : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K) (c' : Fin t' → K) (y' : Fin t' → Fin p → K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → submodule_2 L c y = submodule_2 L c' y' →
    submodule_2 L' (φ ∘ c) (fun a => φ ∘ y a) = submodule_2 L' (φ ∘ c') fun a => φ ∘ y' a

def main_implication_framework : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  (φ : K →+* K') (n : ℕ) (D : Fin n → Derivation L K K) (z : Fin n → K) (D' : Derivation L' K' K') (w : K),
  (∀ a : L, φ (algebraMap L K a) ∈ Set.range (algebraMap L' K')) → lattice_pairing_integer_def D z → D' (φ w) = ∑ i, φ (D i w) * D' (φ (z i))

def witt_vector_coeff_bounds : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → Nonempty (E →+* ℂ)

def transcendence_basis_extension_to_complex : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (n : ℕ) (τ : Fin n → K),
  Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → IsTranscendenceBasis L τ → ∃ (K' : Type) (_ : Field K') (_ : Algebra ℂ K') (φ : K →+* K'),
    (∀ a : L, φ (algebraMap L K a) = algebraMap ℂ K' (algebraMap L ℂ a)) ∧ Nonempty (auxiliary_polynomial_system_height_bound_transcendence ℂ K') ∧
      IsTranscendenceBasis ℂ (φ ∘ τ)

def derivation_valuation_membership_schanuel_main : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 1) → Derivation L K K) (z : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K) (i : Fin (p + 1)),
  lattice_pairing_integer_def D z → (∀ a, ∀ w ∈ O, D a w ∈ O) → uniformizer_with_discrete_value_group O (z i) → decomposition_property O (submodule_2 L c y) →
    wedge_with_extra_derivation D c y (z i) ∈ O ∧ ∀ l, z i * wedge_with_extra_derivation D c y (z l) ∈ O

def matrix_split_data : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (O O' : ValuationSubring K) (π : K)
  (ω : ⋀[K]^(p + 1) Ω[K⁄L]), uniformizer_with_discrete_value_group O π → decomposition_property O' ω → ∃ (t t' : ℕ) (g : Fin t → K) (u : Fin t → Fin p → K)
    (g' : Fin t' → K) (u' : Fin t' → Fin (p + 1) → K), (∀ a, g a ∈ O' ∧ ∀ i, O.valuation (u a i) = 1) ∧
      (∀ a, g' a ∈ O' ∧ ∀ i, O.valuation (u' a i) = 1) ∧ ω = submodule_2 L (fun a => g a / (π * ∏ i, u a i))
        (fun a => Fin.cons π (u a)) + submodule_2 L (fun a => g' a / ∏ i, u' a i) u'

def residue_field_derivation_reduction : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ)
  (O : ValuationSubring K) (D : Fin (n + 1) → Derivation L K K) (z : Fin (n + 1) → O) (i : Fin (n + 1))
  (hD : ∀ a, ∀ w ∈ O, D a w ∈ O), has_transcendence_basis L K (n + 1) → is_valuation_ring_of_chart X O → lattice_pairing_integer_def D (fun l => (z l : K)) →
  is_uniformizer_height_valuation_transfer O (z i) → ∃ (κ : Type) (_ : Field κ) (_ : Algebra L κ) (φ : O →+* κ) (D' : Fin n → Derivation L κ κ),
    Function.Surjective φ ∧ (∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) ∧
    (∀ (a : L) h, φ ⟨algebraMap L K a, h⟩ = algebraMap L κ a) ∧ Nonempty (auxiliary_polynomial_system_height_bound_transcendence L κ) ∧ has_transcendence_basis L κ n ∧
    lattice_pairing_integer_def D' (fun a => φ (z (i.succAbove a))) ∧ ∀ a (w : O), D' a (φ w) = φ ⟨D (i.succAbove a) w, hD _ _ w.2⟩

def wronskian_vanishing_over_complex (p : ℕ) : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K)
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K), Nonempty (auxiliary_polynomial_system_height_bound_transcendence ℂ K) → has_transcendence_basis ℂ K (p + 1) →
    has_bounded_lift (submodule_2 ℂ c y) → lattice_pairing_integer_def D z → evaluated_atom D c y = 0

def short_element_data : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (p t : ℕ) (O : ValuationSubring K)
  (D : Fin (p + 2) → Derivation ℂ K K) (z : Fin (p + 2) → K) (c : Fin t → K) (y : Fin t → Fin (p + 1) → K)
  (i : Fin (p + 2)), wronskian_vanishing_over_complex p → has_transcendence_basis ℂ K (p + 2) → is_valuation_ring_of_chart X O → lattice_pairing_integer_def D z → (∀ l, z l ∈ O) →
    (∀ a, ∀ w ∈ O, D a w ∈ O) → is_uniformizer_height_valuation_transfer O (z i) → has_bounded_lift (submodule_2 ℂ c y) → evaluated_atom D c y ∈ O

def frame_condition_D (X : auxiliary_polynomial_system_height_bound_transcendence L K) (c : Fin t → K) (y : Fin t → Fin p → K) : Prop :=
  ∀ b (q : PrimeSpectrum (X.local_deriv_bound b)), q.asIdeal.IsMaximal → ∃ (z : Fin (p + 1) → K) (D : _), lattice_pairing_integer_def (L := L) D z ∧
    (∀ l, z l ∈ X.stalk_image_subring b q ∧ ∀ w ∈ X.stalk_image_subring b q, D l w ∈ X.stalk_image_subring b q) ∧ evaluated_atom D c y ∈ X.stalk_image_subring b q ∧
      ∀ l, wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i ∈ X.stalk_image_subring b q

def bounded_height_number_field_structure : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (p t : ℕ) (c : Fin t → K) (y : Fin t → Fin p → K),
  (∀ p', p = p' + 1 → wronskian_vanishing_over_complex p') → Nonempty (auxiliary_polynomial_system_height_bound_transcendence ℂ K) → has_transcendence_basis ℂ K (p + 1) → has_bounded_lift (submodule_2 ℂ c y) →
    ∃ X : auxiliary_polynomial_system_height_bound_transcendence ℂ K, smooth_locus_def X ∧ frame_condition_D X c y

def evaluation_at_maximal_ideal : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → L) b,
  is_special_point_height_valuation_transfer X y → y b ≠ 0 → ∃ (q : PrimeSpectrum (X.local_deriv_bound b)) (ev : center_subring q →ₐ[L] L), q.asIdeal.IsMaximal ∧
    ∀ r v, maps_to_approximation_maps X r y v ↔ ∃ h : r ∈ center_subring q, ev ⟨r, h⟩ = v

def scale_params : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → L) (c : L),
  c ≠ 0 → (is_special_point_height_valuation_transfer X y → is_special_point_height_valuation_transfer X (c • y)) ∧ ∀ r v, maps_to_approximation_maps X r y v → maps_to_approximation_maps X r (c • y) v

def homogeneous_vanishing_and_dense_evaluation : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K),
  (∀ (G : MvPolynomial (Fin (X.M + 1)) ℂ) (e : ℕ), G.IsHomogeneous e → (∀ y, is_special_point_height_valuation_transfer X y → aeval y G = 0) →
    aeval X.x G = 0) ∧ ∀ T : Finset K, ∃ y, is_special_point_height_valuation_transfer X y ∧ ∀ r ∈ T, ∃ v, maps_to_approximation_maps X r y v

structure good_parametrization_structure [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (b : Fin (X.M + 1)) (D : Fin n → Derivation ℂ K K) (z : Fin n → K)
    (U : Set (Fin n → ℂ)) (W : Set (Fin (X.M + 1) → ℂ)) (ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ) : Prop where
  dual : lattice_pairing_integer_def D z
  isOpen : IsOpen U ∧ IsOpen W
  smooth : ContDiffOn ℂ 1 ψ U
  point : ∀ w ∈ U, is_special_point_height_valuation_transfer X (ψ w) ∧ ψ w b = 1 ∧ ψ w ∈ W
  surjective_cover : ∀ y ∈ W, is_special_point_height_valuation_transfer X y → y b = 1 → ∃ w ∈ U, ψ w = y
  compact : ∀ C ⊆ W, IsCompact C → IsCompact {w ∈ U | ψ w ∈ C}
  value : ∀ w ∈ U, ∀ i, maps_to_approximation_maps X (z i) (ψ w) (w i)
  deriv : ∀ w ∈ U, ∀ i l, maps_to_approximation_maps X (D i (X.x l / X.x b)) (ψ w) (fderiv ℂ ψ w (Pi.single i 1) l)

def base_nonvanishing_transfer : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (n : ℕ) b (y : Fin (X.M + 1) → ℂ)
  (D : Fin n → Derivation ℂ K K) (z : Fin n → K) (T : Finset K), has_transcendence_basis ℂ K n → smooth_locus_def X → is_special_point_height_valuation_transfer X y →
  y b = 1 → lattice_pairing_integer_def D z → (∀ i, ∃ v, maps_to_approximation_maps X (z i) y v) → (∀ i l, ∃ v, maps_to_approximation_maps X (D i (X.x l / X.x b)) y v) →
  (∀ r ∈ T, ∃ v, maps_to_approximation_maps X r y v) →
    ∃ U W ψ, good_parametrization_structure X b D z U W ψ ∧ y ∈ W ∧ ∀ r ∈ T, ∀ w ∈ U, ∃ v, maps_to_approximation_maps X r (ψ w) v

def smooth_function_differentiation_rule : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (n : ℕ) b (D : Fin n → Derivation ℂ K K)
  (z : Fin n → K) U W ψ (S : Set (Fin n → ℂ)) (r : K) (g : (Fin n → ℂ) → ℂ), good_parametrization_structure X b D z U W ψ → IsOpen S → S ⊆ U →
  (∀ w ∈ S, maps_to_approximation_maps X r (ψ w) (g w)) →
    ContDiffOn ℂ 1 g S ∧ ∀ w ∈ S, ∀ i, maps_to_approximation_maps X (D i r) (ψ w) (fderiv ℂ g w (Pi.single i 1))

def auxiliary_structure_neighborhood_homogeneous_units : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (n : ℕ) b b'
  (D D' : Fin n → Derivation ℂ K K) (z z' : Fin n → K) U U' W W' ψ ψ', good_parametrization_structure X b D z U W ψ →
  good_parametrization_structure X b' D' z' U' W' ψ' → IsOpen {w ∈ U | ψ w b' ≠ 0 ∧ (ψ w b')⁻¹ • ψ w ∈ W'} ∧
    ∃ T : (Fin n → ℂ) → Fin n → ℂ, ∀ w ∈ U, ψ w b' ≠ 0 → (ψ w b')⁻¹ • ψ w ∈ W' → T w ∈ U' ∧
      ψ' (T w) = (ψ w b')⁻¹ • ψ w ∧ DifferentiableAt ℂ T w ∧ maps_to_approximation_maps X (reindexed_matrix_det D z') (ψ w) (fderiv ℂ T w).det ∧
        ∀ i l, maps_to_approximation_maps X (D i (z' l)) (ψ w) (fderiv ℂ T w (Pi.single i 1) l)

def derivation_weighted_sum_identity : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (p t : ℕ) b
  (D : Fin (p + 1) → Derivation ℂ K K) (z : Fin (p + 1) → K) U W ψ (c : Fin t → K) (y : Fin t → Fin p → K)
  (h : ℂ) (g : Fin (p + 1) → (Fin (p + 1) → ℂ) → ℂ), good_parametrization_structure X b D z U W ψ →
  (∀ l, ∀ w ∈ U, maps_to_approximation_maps X (wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) (ψ w) (g l w)) → ∀ w ∈ U,
    maps_to_approximation_maps X (evaluated_atom D c y) (ψ w) h → (∀ l, w l ≠ 0) → ∑ l, fderiv ℂ (g l) w (Pi.single l 1) / proper_subtree l w = h

def derivation_comparison_proportionality : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (p t : ℕ) (P : Fin (X.M + 1) → ℂ)
  (D D' : Fin (p + 1) → Derivation ℂ K K) (z z' : Fin (p + 1) → K) (c : Fin t → K) (y : Fin t → Fin p → K)
  (w w' g g' : Fin (p + 1) → ℂ) (h h' δ : ℂ) (A : Fin (p + 1) → Fin (p + 1) → ℂ), is_special_point_height_valuation_transfer X P → lattice_pairing_integer_def D z →
  lattice_pairing_integer_def D' z' → (∀ l, maps_to_approximation_maps X (z l) P (w l) ∧ maps_to_approximation_maps X (z' l) P (w' l) ∧
    maps_to_approximation_maps X (wedge_with_extra_derivation D c y (z l) * ∏ i ∈ Finset.univ.erase l, z i) P (g l) ∧
    maps_to_approximation_maps X (wedge_with_extra_derivation D' c y (z' l) * ∏ i ∈ Finset.univ.erase l, z' i) P (g' l) ∧ ∀ i, maps_to_approximation_maps X (D i (z' l)) P (A i l)) →
  maps_to_approximation_maps X (evaluated_atom D c y) P h → maps_to_approximation_maps X (evaluated_atom D' c y) P h' → maps_to_approximation_maps X (reindexed_matrix_det D z') P δ → h = δ * h' ∧
    ((∀ l, w l ≠ 0 ∧ w' l ≠ 0) → ∀ l, ∑ i, g i / proper_subtree i w * A i l = δ * (g' l / proper_subtree l w'))

def derivation_combination_vanishes : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] (X : auxiliary_polynomial_system_height_bound_transcendence ℂ K) (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (D : Fin (p + 1) → Derivation ℂ K K), has_transcendence_basis ℂ K (p + 1) → smooth_locus_def X → frame_condition_D X c y →
    evaluated_atom D c y = 0

def ring_like_structure_on_relation : Prop := ∀ p, wronskian_vanishing_over_complex p

def eval_polynomial_at_z : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (ω : ⋀[K]^p Ω[K⁄L]) (f : K), f ≠ 0 → integral_element_tensor_product O (line_chart (m + 1) ω f) → ∃ (t : ℕ) (c : Fin t → K)
    (y : Fin t → Fin p → K), (∀ a, f * c a ^ (m + 1) ∈ O) ∧ ω = submodule_2 L (fun a => c a / ∏ i, y a i) y

def lattice_determinant_property : Prop := ∀ (L K : Type) [Field L] [Algebra L ℂ] [Field K] [Algebra L K] (p m t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K) (f s : K), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → f ≠ 0 → (∀ O : ValuationSubring K,
    (∀ a : L, algebraMap L K a ∈ O) → integral_element_tensor_product O (line_chart m (submodule_2 L c y) f) ∧ integral_element_tensor_product O (line_chart m (submodule_2 L c y) (s * f))) →
    submodule_2 L c (fun a => (Fin.cons s (y a) : Fin (p + 1) → K)) = 0

def bounded_weighted_integral_existence : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p t : ℕ) (c : Fin t → K)
  (y : Fin t → Fin p → K), Nonempty (auxiliary_polynomial_system_height_bound_transcendence L K) → (∀ s : Fin p → K, AlgebraicIndependent L s →
    (∀ i, submodule_2 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → ∃ a : K, submodule_2 L c y = a • kaehler_differential_wedge L p s) ∧
  ∀ s : Fin (p + 1) → K, AlgebraicIndependent L s →
    (∀ i, submodule_2 L c (fun a => (Fin.cons (s i) (y a) : Fin (p + 1) → K)) = 0) → submodule_2 L c y = 0

def valuation_wronskian_and_bounds : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p : ℕ) (ω : ⋀[K]^p Ω[K⁄L]) (f : K),
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → integral_element_tensor_product O (line_chart 0 ω f)) → IsAlgebraic L f

def valuation_membership_from_structural_schanuel_main_2 : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K)
  (η : tensor_exterior_power L K p m), (is_expressible_over_set L p m (O : Set K) η → integral_element_tensor_product O η) ∧ ∀ (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X),
    (∀ a : L, algebraMap L K a ∈ O) → Δ.is_integral_over_adjoin O η → integral_element_tensor_product O η

end bounded_height_framework.schanuel_main
