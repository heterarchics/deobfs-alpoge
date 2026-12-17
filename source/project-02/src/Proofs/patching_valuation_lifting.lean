import Proofs.height_bound_conjecture_3
import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

open Module reduced_basis_valuation special_subvariety_dynamical_conjectures smooth_proper_integral_curve Scheme IsLocalRing

set_option linter.unusedVariables false

def height_bounded_by {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def short_element_data : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), derivation_is_jacobian δ → derivation_formally_unramified δ → height_bounded_by (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def patching_compatibility (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure patching_data_valuation_ring_core : Prop where
  patch : ∀ i, affine_chart_data_scheme_theoretic_main O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition O W → ∃ i, (B i : Set K) ⊆ W
  shift_deriv : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring dual_algebraic_closure_Q), height_bounded_by (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), smooth_proper_integral_curve.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  symmetric_approximation_existence : ∀ i j, patching_compatibility (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  composition_is_well_behaved : ∀ W : ValuationSubring K, Scheme.weighted_homogeneous_support_condition O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ patching_compatibility (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def reduction_predicate_wrapper (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K]
    [Algebra dual_algebraic_closure_Q K] (_ : Frame dual_algebraic_closure_Q K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring dual_algebraic_closure_Q),
    (O →+* Q) → Prop) : Prop := holds_for_all_frame_extensions fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring dual_algebraic_closure_Q) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F dual_algebraic_closure_Q a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : dual_algebraic_closure_Q) = algebraMap F dual_algebraic_closure_Q a) → p X d O Q ι

def dual_vector_structure : Prop := reduction_predicate_wrapper fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, affine_chart_data_scheme_theoretic_main O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K) (π : B →+* Q),
    ∀ b : B, P.upper_tail_sup 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] (B : Set K₀)
    (Q : ValuationSubring dual_algebraic_closure_Q) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap dual_algebraic_closure_Q K '' Q)

def scale_params : Prop := reduction_predicate_wrapper fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, affine_chart_data_scheme_theoretic_main O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.weighted_homogeneous_support_condition O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ b ∈ B, P.upper_tail_sup 0 (algebraMap K₀ K b)) → P.upper_tail_sup 0 h) → ∃ (κ : dual_algebraic_closure_Q)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap dual_algebraic_closure_Q K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap dual_algebraic_closure_Q K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap dual_algebraic_closure_Q K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : dual_algebraic_closure_Q) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := reduction_predicate_wrapper fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  patching_data_valuation_ring_core O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def configuration_from_hypotheses : Prop := short_element_data
def implies_lifting : Prop := scheme_data_bundle → conjecture_bundle_reduced_basis_valuation → dual_vector_structure
def implies_bounded_lifting : Prop := scheme_data_bundle → conjecture_bundle_reduced_basis_valuation → scale_params
def implies_core : Prop := scheme_data_bundle → conjecture_bundle_reduced_basis_valuation → dual_vector_structure → scale_params → Core

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
