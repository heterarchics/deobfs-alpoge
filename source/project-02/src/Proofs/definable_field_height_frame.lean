import Proofs.field_height_frame
import Proofs.structure_bundles
import Proofs.definable_intermediate_field

noncomputable section

namespace bounded_height_framework.definable_field_height_frame

open reduced_basis_valuation derivation_extension_lattice_reduction IntermediateField
open scoped NNReal

def combinatorial_data_structure : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F),
  10 ^ 20 ≤ genus_2 Ω F → frame_separates_derivations X → ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e →
  Submodule.span Ω (Set.range e) = X.R 2 0 → ∃ (P N : Finset Ω) (c : Ω) (w : ℕ) (ε : ℝ), c ≠ 0 ∧ 0 < ε ∧
    (∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ (b : ring_hom_data L t) (p : ℝ), valuation_threshold_property L X b.1 p →
      sigma_function b.1 P N c ≤ w * (neg_log (atom_2 Ω (frame_sup_norm_reduced_basis_valuation X 2 b.1) e) - p)) ∧
    frame_height_property_holds X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : derivation_interpolation_data L F' t, C.X = X' → ε * C.scaled_la_minus_delta ≤ ht L t i P - ht L t i N

def growth_param_conditions : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F), 2 ≤ genus_2 Ω F →
  ∃ (χ : Finset Ω) (c : ℝ), 0 < c ∧ (∀ d : Derivation ℤ Ω Ω, (∀ a ∈ χ, d a = 0) → Flat F d) ∧
    frame_height_property_holds X fun L _ F' _ _ _ _ _ _ t X' i _ => ∀ C : derivation_interpolation_data L F' t, C.X = X' → ht L t i χ ≤ c * C.scaled_la_minus_delta

def dual_extension_main_theorem : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F],
  2 ≤ genus_2 Ω F → ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra (algebraicClosure (definable_intermediate_field k Ω F) Ω) F₀)
    (_ : alg_closed_char_zero_with_transcendental_ext (algebraicClosure (definable_intermediate_field k Ω F) Ω) F₀) (j : F₀ →+* F),
      compatible_field_extension (algebraMap (algebraicClosure (definable_intermediate_field k Ω F) Ω) Ω) j

structure number_field_setup (k Ω F : Type) {K : Type} [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] {r : ℕ} (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K) : Prop where
  card : r + 4 = 3 * genus_2 Ω F
  basis : IsTranscendenceBasis k x
  dual : ∀ i j, δ i (x j) = if i = j then 1 else 0
  fg : (⊤ : IntermediateField k K).FG
  alg : Algebra.IsAlgebraic K Ω
  lifts : ∀ σ : Ω ≃ₐ[K] Ω, valuation_basis_data F σ
  pullback_uniqueness : ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω (algebraMap k K c)) = 0) → Flat F d → d = 0

def conditional_statement_wrapper (p : ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω]
    [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (r : ℕ) (_ : Fin (r + 1) → K), (Fin (r + 1) → Derivation k K K) → Prop) : Prop :=
  ∀ (k Ω F K : Type) [Field k] [Field K] [Field Ω] [Field F] [Algebra k K] [Algebra K Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F]
    (r : ℕ) (x : Fin (r + 1) → K) (δ : Fin (r + 1) → Derivation k K K), number_field_setup k Ω F x δ → 10 ^ 20 ≤ genus_2 Ω F →
      p k Ω F K r x δ

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ}

structure valuation_subring_with_free_points (O : ValuationSubring K) (z : Fin r → K) : Prop where
  const : ∀ a, algebraMap k K a ∈ O
  proper : O ≠ ⊤
  mem : ∀ i, z i ∈ O
  free : ∀ P : MvPolynomial (Fin r) k, P ≠ 0 → O.valuation (MvPolynomial.aeval z P) = 1

variable {k} in
def wronskian_determinant_definable_field_height_frame (δ : Fin (r + 1) → Derivation k K K) (t : K) (z : Fin r → K) : K :=
  (Matrix.of fun i j => δ j (Matrix.vecCons t z i)).det

end

def main_conjecture_with_frame : Prop := conditional_statement_wrapper fun k Ω F K _ _ _ _ _ _ _ _ r _ δ =>
  ∃ (X : Frame Ω F) (e : Fin (r + 1) → F) (J : Ω), frame_separates_derivations X ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = X.R 2 0 ∧ J ≠ 0 ∧ ∀ (O : ValuationSubring K) (z : Fin r → K), valuation_subring_with_free_points k O z →
      ∃ (t : K) (L : Subfield Ω) (b : ring_hom_data L (algebraMap K Ω t)), t ∈ O ∧ transcendental_extension_setup L (algebraMap K Ω t) ∧
        (∀ c, algebraMap K Ω (algebraMap k K c) ∈ L) ∧ wronskian_determinant_definable_field_height_frame δ t z ≠ 0 ∧ (∀ a, b.1 (algebraMap K Ω a) ≤ 1 → a ∈ O) ∧
        ∀ σ : Ω ≃ₐ[K] Ω, ∃ b' : ring_hom_data L (algebraMap K Ω t), b.row_op_closed_property σ b' ∧ valuation_threshold_property L X b'.1
          (neg_log (atom_2 Ω (frame_sup_norm_reduced_basis_valuation X 2 b'.1) e) - neg_log (b'.1 (J / algebraMap K Ω (wronskian_determinant_definable_field_height_frame δ t z))))

def ultraproduct_transfer_framework : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (X : Frame Ω F),
  3 ≤ genus_2 Ω F → frame_separates_derivations X → ∀ (L Ω' : Type) [Field L] [Field Ω'] [Algebra L Ω'] (t : Ω'), transcendental_extension_setup L t →
    ∀ i : Ω →+* Ω', ∃ (F' : Type) (_ : Field F') (_ : Algebra Ω' F') (_ : alg_closed_char_zero_with_transcendental_ext Ω' F') (C : derivation_interpolation_data L F' t)
      (j : F →+* F'), compatible_field_extension i j ∧ C.X.x = j X.x

def analytic_extension_into_cone : Prop := conditional_statement_wrapper fun k _ _ K _ _ _ _ _ _ _ _ r x δ => ∃ (f : K) (n : ℕ), f ≠ 0 ∧
  ∀ (O : ValuationSubring K) (z : Fin r → K), valuation_subring_with_free_points k O z →
    ∃ t ∈ O, wronskian_determinant_definable_field_height_frame δ t z ≠ 0 ∧ f / wronskian_determinant_definable_field_height_frame δ t z ^ n ∈ O ∧ ∀ i, x i * (f / wronskian_determinant_definable_field_height_frame δ t z ^ n) ∈ O

def transcendence_degree_realization : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (r : ℕ),
  r + 4 = 3 * genus_2 Ω F → Algebra.trdeg k (definable_intermediate_field k Ω F) = (r + 1 : ℕ) →
    ∃ (Ω₀ F₀ : Type) (_ : Field Ω₀) (_ : Field F₀) (_ : Algebra (definable_intermediate_field k Ω F) Ω₀) (_ : Algebra Ω₀ F₀)
      (_ : alg_closed_char_zero_with_transcendental_ext Ω₀ F₀) (x : Fin (r + 1) → definable_intermediate_field k Ω F) (δ : Fin (r + 1) → Derivation k _ _),
        number_field_setup k Ω₀ F₀ x δ

end bounded_height_framework.definable_field_height_frame
