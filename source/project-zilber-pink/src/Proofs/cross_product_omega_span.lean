import Mathlib
import Proofs.sl3_derivation_taylor_series
import Proofs.derivation_extension_norms
import Proofs.gamma_transform_vanishing
import Proofs.ideal_transcendence_geometry

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.S

noncomputable section

def commutator_x {R : Type} [CommRing R] (p q : Fin 3 → R) : Fin 3 → R :=
  ![p 0 * q 1 - p 1 * q 0, 2 * (p 0 * q 2 - p 2 * q 0), p 1 * q 2 - p 2 * q 1]

def pointwise_cross_product_derivation_bracket_main_results {R ι : Type} [CommRing R] (u v : ι → Fin 3 → R) : ι → Fin 3 → R :=
  fun i => commutator_x (u i) (v i)

def cross_product_matrix_derivation_bracket_main_results {R : Type} [CommRing R] (p : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun j m => commutator_x p (Pi.single m 1) j

def omega {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K) : Fin 3 → K :=
  ![(δ t - elliptic_torsion_conjecture.a l * s * δ l) - (δ s + 2 * elliptic_torsion_conjecture.a l * r * s * δ l) / s * t +
      (-(δ r + (1 / 2 + elliptic_torsion_conjecture.a l * r ^ 2) * δ l) / s) * t ^ 2,
    (δ s + 2 * elliptic_torsion_conjecture.a l * r * s * δ l) / s - 2 * (-(δ r + (1 / 2 + elliptic_torsion_conjecture.a l * r ^ 2) * δ l) / s) * t,
    -(δ r + (1 / 2 + elliptic_torsion_conjecture.a l * r ^ 2) * δ l) / s]

def omega_family {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : ι → K)
    (δ : Derivation C K K) : ι → Fin 3 → K :=
  fun i => omega (t i) (l i) (s i) (r i) δ

def omega_span (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule K (ι → Fin 3 → K) :=
  Submodule.span K (Set.range (omega_family (C := C) t l s r))

def pair_shift (C K ι : Type) [Field C] [Field K] [Algebra C K] : (ι → Fin 3 → C) →ₗ[C] (ι → Fin 3 → K) :=
  ((Algebra.linearMap C K).compLeft (Fin 3)).compLeft ι

def omega_comap (C : Type) {K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (t l s r : ι → K) : Submodule C (ι → Fin 3 → C) :=
  ((omega_span C t l s r).restrictScalars C).comap (pair_shift C K ι)

def transition_matrix_derivation_bracket_main_results {K : Type} [Field K] (t s r : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1 / s, t / s, t ^ 2 / s;
     r / s, r * t / s + 1 / 2, r * t ^ 2 / s + t;
     r ^ 2 / s, r ^ 2 * t / s + r, r ^ 2 * t ^ 2 / s + 2 * r * t + s]

def transition_matrix_mul {K : Type} [Field K] (t s r : K) (q : Fin 3 → K) : Fin 3 → K := (transition_matrix_derivation_bracket_main_results t s r).mulVec q

def inverse_root_difference {F : Type} [Field F] (e0 e1 : F) : F := 1 / (e1 - e0)

def scaled_root_difference {F : Type} [Field F] (e0 e1 e2 : F) : F := inverse_root_difference e0 e1 * (e2 - e0)

def weighted_expression {F : Type} [Field F] (P e0 e1 e2 : F) : F := inverse_root_difference e0 e1 * P - (2 * scaled_root_difference e0 e1 e2 - 1) / 3

def j_invariant_like {F : Type} [Field F] (l : F) : F := 256 * (l ^ 2 - l + 1) ^ 3 / (l ^ 2 * (l - 1) ^ 2)

def restrict_derivation_derivation_bracket_main_results {C F : Type} [Field C] [Field F] [Algebra C F] (D : Derivation C F F)
    (L : IntermediateField C F) (lam : F →ₗ[L] L) : Derivation C L L :=
  lam.compDer (D.compAlgebraMap L)

structure Std (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (ι : Type)
    (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)) : Prop where
  section_value_nonzero : ∀ i, s i ≠ 0
  l_nonzero : ∀ i, l i ≠ 0
  l_ne_one_2 : ∀ i, l i ≠ 1
  transcendental_all : ∀ i, Transcendental C (t i)
  transcendental_l : ∀ i, Transcendental C (l i)
  fg : (⊤ : IntermediateField C K).FG
  lt_def_2 : ∀ D ∈ transfer_structure_transfer_structure_and_integral_closure, ∀ i, D (t i) = elliptic_torsion_conjecture.a (l i) * s i * D (l i) ∧
    D (s i) = -2 * elliptic_torsion_conjecture.a (l i) * r i * s i * D (l i) ∧
    D (r i) = -(1 / 2 + elliptic_torsion_conjecture.a (l i) * r i ^ 2) * D (l i)
  ne : ∃ D ∈ transfer_structure_transfer_structure_and_integral_closure, D ≠ 0
  ker : ∀ f : K, (∀ D ∈ transfer_structure_transfer_structure_and_integral_closure, D f = 0) → ∃ c : C, algebraMap C K c = f

def transcendence_degree_subadditivity_derivation_bracket_main_results : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F), rank_in_subset C (A ∪ B) ≤ rank_in_subset C A + rank_in_subset C B

def valuation_of_invariant_element : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin C B) a) → rank_in_subset C (A ∪ B) = rank_in_subset C B

def two_pair_approximation : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (A B : Set F),
    rank_in_subset C (A ∪ B) = rank_in_subset C B + rank_in_subset (IntermediateField.adjoin C B) A

def transcendence_degree_scalar_tower_le : Prop :=
  ∀ (C C' F : Type) [Field C] [Field C'] [Field F] [Algebra C C'] [Algebra C' F] [Algebra C F]
    [IsScalarTower C C' F] (A : Set F), rank_in_subset C' A ≤ rank_in_subset C A

def transcendence_degree_aeval_invariance : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [Algebra C F] [Algebra C F'] (ι : Type)
    (x : ι → F) (y : ι → F'),
    (∀ p : MvPolynomial ι C, MvPolynomial.aeval x p = 0 ↔ MvPolynomial.aeval y p = 0) →
      ∀ S : Set ι, rank_in_subset C (x '' S) = rank_in_subset C (y '' S)

def transcendence_degree_quotient_fraction_ring : Prop :=
  ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime],
    ((ideal_transcendence_degree q : ℕ) : ℕ∞) = rank_in_subset ℂ (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) ℂ ⧸ q) (FractionRing (MvPolynomial (Fin n) ℂ ⧸ q))
        (Ideal.Quotient.mk q (MvPolynomial.X i)))

def derivation_nonzero_on_transcendental_derivation_bracket_main_results : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    ∀ y : F, Transcendental K y → ∃ δ : Derivation K F F, δ y = 1

def derivation_vanishes_on_algebraic_derivation_bracket_main_results : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F] (δ : Derivation K F F) (y : F),
    IsAlgebraic K y → δ y = 0

def derivation_space_finite_dim_bound : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [CharZero K] [Algebra K F], (⊤ : IntermediateField K F).FG →
    Module.Finite F (Derivation K F F) ∧
      (Module.finrank F (Derivation K F F) : ℕ∞) ≤ rank_in_subset K (Set.univ : Set F)

def derivation_restricts_to_adjoin_derivation_bracket_main_results_3 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (δ : Derivation C F F) (S : Set F),
    (∀ y ∈ S, δ y ∈ IntermediateField.adjoin C S) →
      ∃ δ' : Derivation C (IntermediateField.adjoin C S) (IntermediateField.adjoin C S),
        ∀ f : IntermediateField.adjoin C S, (δ' f : F) = δ f

def derivation_algebraic_in_adjoin : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (δ : Derivation C F F)
    (L : IntermediateField C F), (∀ f ∈ L, δ f ∈ L) →
      ∀ y : F, IsAlgebraic L y → δ y ∈ IntermediateField.adjoin L {y}

def derivation_extension_alg_closed : Prop :=
  ∀ (C F F' : Type) [Field C] [Field F] [Field F'] [IsAlgClosed C] [CharZero C] [Algebra C F]
    [Algebra C F'] [Algebra F F'] [IsScalarTower C F F'] [FiniteDimensional F F']
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
      ∃ D' : Derivation C F' F', (∀ f : F, D' (algebraMap F F' f) = algebraMap F F' (D f)) ∧
        ∀ f' : F', D' f' = 0 → ∃ c : C, algebraMap C F' c = f'

def derivation_elliptic_curve_single_root_derivation_bracket_main_results : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) → D Q = D t * (4 * (P * Q - R)) →
      D R = D t * (6 * (P * R - Q ^ 2)) → e ^ 3 - 3 * Q * e + 2 * R = 0 →
        D e = D t * (2 * P * e + 2 * e ^ 2 - 4 * Q)

def derivation_elliptic_curve_three_roots : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (D : Derivation C F F)
    (t P Q R e0 e1 e2 : F), Q ^ 3 ≠ R ^ 2 → D P = D t * (P ^ 2 - Q) →
      D Q = D t * (4 * (P * Q - R)) → D R = D t * (6 * (P * R - Q ^ 2)) →
      e0 ^ 3 - 3 * Q * e0 + 2 * R = 0 → e1 ^ 3 - 3 * Q * e1 + 2 * R = 0 →
      e2 ^ 3 - 3 * Q * e2 + 2 * R = 0 → e0 ≠ e1 → e0 ≠ e2 → e1 ≠ e2 →
        inverse_root_difference e0 e1 ≠ 0 ∧ scaled_root_difference e0 e1 e2 ≠ 0 ∧ scaled_root_difference e0 e1 e2 ≠ 1 ∧
        D t = elliptic_torsion_conjecture.a (scaled_root_difference e0 e1 e2) * inverse_root_difference e0 e1 * D (scaled_root_difference e0 e1 e2) ∧
        D (inverse_root_difference e0 e1) =
          -2 * elliptic_torsion_conjecture.a (scaled_root_difference e0 e1 e2) * weighted_expression P e0 e1 e2 * inverse_root_difference e0 e1 * D (scaled_root_difference e0 e1 e2) ∧
        D (weighted_expression P e0 e1 e2) =
          -(1 / 2 + elliptic_torsion_conjecture.a (scaled_root_difference e0 e1 e2) * weighted_expression P e0 e1 e2 ^ 2) * D (scaled_root_difference e0 e1 e2) ∧
        1728 * Q ^ 3 / (Q ^ 3 - R ^ 2) = j_invariant_like (scaled_root_difference e0 e1 e2)

def transcendence_degree_j_function_bound : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [CharZero F] [Algebra C F] (ι : Type) [Fintype ι]
    (t l s r x : ι → F), (∀ i, l i ≠ 0) → (∀ i, l i ≠ 1) → (∀ i, x i = j_invariant_like (l i)) →
      rank_in_subset C (Set.range t ∪ Set.range l ∪ Set.range s ∪ Set.range r) ≤
        rank_in_subset C (Set.range t) + rank_in_subset C (Set.range x) + 2 * (Fintype.card ι : ℕ∞)

def derivation_kernel_intermediate_field_derivation_bracket_main_results : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] (D : Derivation C F F),
    (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) → ∀ L : IntermediateField C F,
      (∃ f ∈ L, D f ≠ 0) →
        (∃ lam : F →ₗ[L] L, restrict_derivation_derivation_bracket_main_results D L lam ≠ 0) ∧
          ∀ f : L, (∀ lam : F →ₗ[L] L, restrict_derivation_derivation_bracket_main_results D L lam f = 0) → ∃ c : C, algebraMap C L c = f

def derivation_weierstrass_transfer : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : Algebra C K) (t' l s r : ι → K)
        (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
        Std C K ι t' l s r transfer_structure_transfer_structure_and_integral_closure ∧
        rank_in_subset C (Set.univ : Set K) ≤
          rank_in_subset C (Set.range t) + rank_in_subset C (Set.range (append_five Q R)) + 2 * (Fintype.card ι : ℕ∞) ∧
        (∀ i k : ι, rank_in_subset C ({t' i, t' k} : Set K) = rank_in_subset C ({t i, t k} : Set F)) ∧
        (∀ i k : ι, rank_in_subset C ({append_five Q R i, append_five Q R k} : Set F) ≤ rank_in_subset C ({l i, l k} : Set K))

def omega_vanishes_under_derivation_relations_derivation_bracket_main_results : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → δ t = elliptic_torsion_conjecture.a l * s * δ l →
      δ s = -2 * elliptic_torsion_conjecture.a l * r * s * δ l → δ r = -(1 / 2 + elliptic_torsion_conjecture.a l * r ^ 2) * δ l →
        omega t l s r δ = 0

def omega_bracket_identity : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ δ' : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      omega t l s r ⁅δ, δ'⁆ = (fun j => δ (omega t l s r δ' j)) - (fun j => δ' (omega t l s r δ j)) +
        commutator_x (omega t l s r δ) (omega t l s r δ')

def transition_matrix_determinant_is_one_half : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → (transition_matrix_derivation_bracket_main_results t s r).det = 1 / 2

def transition_matrix_vector_product_identity : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (t s r : K), s ≠ 0 → transition_matrix_mul t s r ![t ^ 2, -2 * t, 1] = ![0, 0, s]

def derivation_map_rule : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K)
    (δ : Derivation C K K), s ≠ 0 → l ≠ 0 → l ≠ 1 →
      (transition_matrix_derivation_bracket_main_results t s r).map δ = δ l • (elliptic_torsion_conjecture.M.matrix_from_element_and_half l * transition_matrix_derivation_bracket_main_results t s r) + transition_matrix_derivation_bracket_main_results t s r * cross_product_matrix_derivation_bracket_main_results (omega t l s r δ)

def omega_linearity_derivation_bracket_main_results : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero K] [Algebra C K] (t l s r : K) (f : K)
    (δ δ' : Derivation C K K), omega t l s r (f • δ + δ') = f • omega t l s r δ + omega t l s r δ'

def omega_span_not_top_under_degree_bound : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
    Std C K ι t l s r transfer_structure_transfer_structure_and_integral_closure → rank_in_subset C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      omega_span C t l s r ≠ ⊤

def ideal_span_characterization : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
    Std C K ι t l s r transfer_structure_transfer_structure_and_integral_closure →
      omega_span C t l s r = Submodule.span K (pair_shift C K ι '' (omega_comap C t l s r : Set (ι → Fin 3 → C)))

def bracket_closure : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
    Std C K ι t l s r transfer_structure_transfer_structure_and_integral_closure → ∀ u ∈ omega_comap C t l s r, ∀ v ∈ omega_comap C t l s r, pointwise_cross_product_derivation_bracket_main_results u v ∈ omega_comap C t l s r

def proper_2 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
    Std C K ι t l s r transfer_structure_transfer_structure_and_integral_closure → rank_in_subset C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) →
      omega_comap C t l s r ≠ ⊤

def ring_hom_row_transfer : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
    Std C K ι t l s r transfer_structure_transfer_structure_and_integral_closure →
    omega_span C t l s r = Submodule.span K (pair_shift C K ι '' (omega_comap C t l s r : Set (ι → Fin 3 → C))) →
      ∀ (i : ι) (q : Fin 3 → C), ∃ h ∈ omega_comap C t l s r, h i = q

def ackermann_dominating_class : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (ι : Type) [Fintype ι] (h : Submodule C (ι → Fin 3 → C)),
    (∀ u ∈ h, ∀ v ∈ h, pointwise_cross_product_derivation_bracket_main_results u v ∈ h) → h ≠ ⊤ → (∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) →
      ∃ i k : ι, i ≠ k ∧ ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (commutator_x p q) = commutator_x (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i)

def integral_closure_valuation_2 : Prop :=
  ∀ (C K : Type) [Field C] [Field K] [CharZero C] [IsAlgClosed C] [CharZero K] [Algebra C K]
    (ι : Type) [Fintype ι] (t l s r : ι → K) (transfer_structure_transfer_structure_and_integral_closure : Set (Derivation C K K)),
    Std C K ι t l s r transfer_structure_transfer_structure_and_integral_closure →
    omega_span C t l s r = Submodule.span K (pair_shift C K ι '' (omega_comap C t l s r : Set (ι → Fin 3 → C))) →
      ∀ i k : ι, i ≠ k → ∀ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
        (∀ p q, θ (commutator_x p q) = commutator_x (θ p) (θ q)) → (∀ u ∈ omega_comap C t l s r, u k = θ (u i)) →
          rank_in_subset C ({t i, t k} : Set K) ≤ 1 ∧ rank_in_subset C ({l i, l k} : Set K) ≤ 1

def gl_final_implication : Prop :=
  transcendence_degree_subadditivity_derivation_bracket_main_results → valuation_of_invariant_element → two_pair_approximation → transcendence_degree_scalar_tower_le → transcendence_degree_aeval_invariance → transcendence_degree_quotient_fraction_ring → derivation_nonzero_on_transcendental_derivation_bracket_main_results → derivation_vanishes_on_algebraic_derivation_bracket_main_results → derivation_space_finite_dim_bound → derivation_restricts_to_adjoin_derivation_bracket_main_results_3 → derivation_algebraic_in_adjoin → derivation_extension_alg_closed →
    derivation_elliptic_curve_single_root_derivation_bracket_main_results → derivation_elliptic_curve_three_roots → transcendence_degree_j_function_bound → derivation_kernel_intermediate_field_derivation_bracket_main_results → derivation_weierstrass_transfer → omega_vanishes_under_derivation_relations_derivation_bracket_main_results → omega_bracket_identity → transition_matrix_determinant_is_one_half → transition_matrix_vector_product_identity → derivation_map_rule → omega_linearity_derivation_bracket_main_results →
      omega_span_not_top_under_degree_bound → ideal_span_characterization → bracket_closure → proper_2 → ring_hom_row_transfer → ackermann_dominating_class → integral_closure_valuation_2 → ideal_geometry_conjectures.derivation_algebraic_independence_bound

theorem bracket_rational_agreement (p q : Fin 3 → ℚ) : commutator_x p q = abc_analytic_foundation.I.commutator_x p q := rfl

theorem bracket_basis_computation : commutator_x (![1, 0, 0] : Fin 3 → ℚ) ![0, 1, 0] = ![1, 0, 0] ∧
    commutator_x (![1, 0, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 2, 0] ∧
    commutator_x (![0, 1, 0] : Fin 3 → ℚ) ![0, 0, 1] = ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext j <;> fin_cases j <;> simp [commutator_x]

example : Prop := elliptic_torsion_conjecture.M.int_2x2_matrix ∧ elliptic_torsion_conjecture.M.block_matrix_type ∧ elliptic_torsion_conjecture.G.unique_extension_of_derivation_localization ∧ elliptic_torsion_conjecture.G.unique_extension_of_derivation_finite_dim

end

end ideal_geometry_conjectures.S
