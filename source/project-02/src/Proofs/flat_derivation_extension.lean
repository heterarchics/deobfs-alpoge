import Proofs.valuation_approximation_uniform
import Proofs.valuation_reduced_basis

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, good_element_condition_growth_sequence_moments d a ∧ ∀ P : valuation_subring_data_reduced_basis_valuation Ω F, P.upper_tail_sup 0 (a P.frame_K_of_other_place)

def valuation_basis_data (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def linear_constraints [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def restrict_2 (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def half_module (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ restrict_2 a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def singular_point (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure quadratic_extension_data (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : valuation_subring_data_reduced_basis_valuation Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (half_module a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.to_fin_conversion x = -a ∧ P.to_fin_conversion y = -b
  reg : ∀ Q : valuation_subring_data_reduced_basis_valuation Ω F, Q ≠ P → Q.upper_tail_sup 0 x ∧ Q.upper_tail_sup 0 y

end

def derivation_nondegeneracy : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def standard_extension_exists : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), compatible_field_extension i j

def transfer_properties : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), compatible_field_extension i j →
  alg_closed_char_zero_with_transcendental_ext k' F' ∧ genus_2 k' F' = genus_2 k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : valuation_subring_data_reduced_basis_valuation k' F', (∃ P : valuation_subring_data_reduced_basis_valuation k F, ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) ∨ ∀ f, P'.upper_tail_sup 0 (j f)) ∧
  (∀ P : valuation_subring_data_reduced_basis_valuation k F, ∃! P' : valuation_subring_data_reduced_basis_valuation k' F', ∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) ∧
  (∀ (E : divisor_data k F) (E' : divisor_data k' F'), (∀ P P', (∀ f, P'.to_fin_conversion (j f) = P.to_fin_conversion f) → E' P' = E P) →
    (∀ P', (∀ f, P'.upper_tail_sup 0 (j f)) → E' P' = 0) → bounded_element_submodule k' E' = .span k' (j '' bounded_element_submodule k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), good_element_condition_growth_sequence_moments d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', good_element_condition_growth_sequence_moments d' a' ∧ ∀ f, a' (j f) = j (a f)

def frame_transfer_derivation_extension_lattice_reduction : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), compatible_field_extension i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def flatness_and_rank_transfer : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), compatible_field_extension i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), good_element_condition_growth_sequence_moments d a →
    good_element_condition_growth_sequence_moments d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 0 (a P.frame_K_of_other_place)) ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k' F', P.upper_tail_sup 0 (a' P.frame_K_of_other_place)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, frame_deriv_sum X' a' (j q) = i (frame_deriv_sum X a q)

def derivation_vanishing_implies_range_membership : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), compatible_field_extension i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), good_element_condition_growth_sequence_moments d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def combined_properties_conjunction_derivation_extension_lattice_reduction : Prop := transfer_properties ∧ frame_transfer_derivation_extension_lattice_reduction ∧ flatness_and_rank_transfer ∧ derivation_vanishing_implies_range_membership

def automorphism_transfer_across_embedding : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), compatible_field_extension i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → valuation_basis_data F σ → valuation_basis_data F' τ

def valuation_aeval_commutes : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), compatible_field_extension i j →
  2 ≤ genus_2 k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), compatible_field_extension (i.comp σ.toRingHom) j' → valuation_basis_data F σ

def has_basis_decomposition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def complex_extension_automorphism_fixed_points : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  compatible_field_extension i.toRingHom j → ∀ μ ∈ finite_set_of_pullbacks Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ finite_set_of_pullbacks Ω' F' ∧ (valuation_basis_data F' σ → σ (i μ) = i μ)

def subexponential_growth_ultrafilter_limit_independence : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def row_op_closed_property : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F], 2 ≤ genus_2 Ω F →
  ∀ d, linear_constraints d → Flat F d → ∀ μ ∈ finite_set_of_pullbacks Ω F, d μ = 0

def derivation_independence_on_transcendental_extension : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), transcendental_extension_setup L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, linear_constraints (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def extension_frame_data : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ genus_2 k F → Fintype.card ι + 3 = 3 * genus_2 k F →
  (∀ i, good_element_condition_growth_sequence_moments (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, frame_deriv_sum X (a i) q = 0) → q = 0)

def trivial_automorphism_under_frame_condition : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F),
  3 ≤ genus_2 k F → frame_separates_derivations X → ∀ j : F ≃ₐ[k] F, j = 1

def ramification_height : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], good_hypothesis Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ finite_set_of_pullbacks Ω F, σ μ = μ) → valuation_basis_data F σ

def action_condition_reduced_basis_valuation : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (t : Ω),
  transcendental_extension_setup L t → ∀ N : finite_intermediate_fields L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, valuation_basis_data F γ) →
    ∃ C : derivation_interpolation_data L F t, C.N = N

def intermediate_field_finite_generation_and_fixed_point_property : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def indexing_map_density_and_fiber_bounds : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (restrict_2 a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, singular_point (half_module a b c) p

def algebraically_closed_extension_with_bounded_transcendence_degree : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def exists_polynomial_solution : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : alg_closed_char_zero_with_transcendental_ext k F) (x y : F) (P : valuation_subring_data_reduced_basis_valuation k F), quadratic_extension_data F a b c x y P

def irreducibility_criterion_prop : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : valuation_subring_data_reduced_basis_valuation k F), 2 ≤ a → 2 ≤ b → a.Coprime b → quadratic_extension_data F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, singular_point (half_module a b c) p) → 2 * (genus_2 k F + Z.card) ≤ (a - 1) * (b - 1)

def existence_with_transcendence_degree_bound : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : alg_closed_char_zero_with_transcendental_ext Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : valuation_subring_data_reduced_basis_valuation Ω F) (s : ℕ), quadratic_extension_data F a b c x y P ∧ genus_2 Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' restrict_2 a b)) Ω

def frame_existence_with_triviality : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : alg_closed_char_zero_with_transcendental_ext Ω F) (X : Frame Ω F) (s : ℕ), genus_2 Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, linear_constraints d → good_element_condition_growth_sequence_moments d a → frame_deriv_sum X a q = 0) → q = 0

def derivation_triviality_existence : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : alg_closed_char_zero_with_transcendental_ext Ω F), genus_2 Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, linear_constraints d → Flat F d → d = 0

def uniqueness_of_embeddings : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F], 2 ≤ genus_2 Ω F →
  Algebra.trdeg ℂ Ω = (3 * genus_2 Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, linear_constraints d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), compatible_field_extension i.toRingHom j → compatible_field_extension e.toRingHom j' → Set.range i = Set.range e

def padic_norm_unit_ideal : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F], 2 ≤ genus_2 Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, valuation_basis_data F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), compatible_field_extension i.toRingHom j ∧ compatible_field_extension e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def main_conjecture_alias : Prop := derivation_nondegeneracy
def standard_extension_alias : Prop := conjecture_bundle_reduced_basis_valuation → standard_extension_exists
def implication_to_derivation_extension_lattice_reduction_3 : Prop := conjecture_bundle_reduced_basis_valuation → transfer_properties
def double_implication_to : Prop := conjecture_bundle_reduced_basis_valuation → transfer_properties → frame_transfer_derivation_extension_lattice_reduction
def triple_implication_to_derivation_extension_lattice_reduction_2 : Prop := conjecture_bundle_reduced_basis_valuation → transfer_properties → frame_transfer_derivation_extension_lattice_reduction → flatness_and_rank_transfer
def implication_chain_to_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → derivation_nondegeneracy → transfer_properties → derivation_vanishing_implies_range_membership
def implication_to_derivation_extension_lattice_reduction_4 : Prop := conjecture_bundle_reduced_basis_valuation → combined_properties_conjunction_derivation_extension_lattice_reduction → automorphism_transfer_across_embedding
def triple_implication_to_derivation_extension_lattice_reduction_3 : Prop := conjecture_bundle_reduced_basis_valuation → derivation_nondegeneracy → combined_properties_conjunction_derivation_extension_lattice_reduction → valuation_aeval_commutes
def theorem_type_10_lattice_axioms_to_valuation_compat : Prop := conjecture_bundle_reduced_basis_valuation → has_basis_decomposition
def prop_implication_a : Prop := combined_properties_conjunction_derivation_extension_lattice_reduction → complex_extension_automorphism_fixed_points
def prop_alias_bounded_rank_factorization : Prop := subexponential_growth_ultrafilter_limit_independence
def sum_type_lift_extension : Prop := conjecture_bundle_reduced_basis_valuation → subexponential_growth_ultrafilter_limit_independence → row_op_closed_property
def prop_implication_c_derivation_extension_lattice_reduction : Prop := derivation_nondegeneracy → derivation_independence_on_transcendental_extension
def prop_implication_d_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → extension_frame_data
def prop_implication_e_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → trivial_automorphism_under_frame_condition
def prop_implication_f_derivation_extension_lattice_reduction : Prop := valuation_aeval_commutes → has_basis_decomposition → ramification_height
def setup_skeleton_isomorphism_implies_action_condition : Prop := conjecture_bundle_reduced_basis_valuation → has_basis_decomposition → action_condition_reduced_basis_valuation
def statement_j_alias : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → Core → standard_extension_exists → combined_properties_conjunction_derivation_extension_lattice_reduction → automorphism_transfer_across_embedding → complex_extension_automorphism_fixed_points → row_op_closed_property → derivation_independence_on_transcendental_extension →
  extension_frame_data → trivial_automorphism_under_frame_condition → ramification_height → action_condition_reduced_basis_valuation → height_bounded_by
def prop_alias_intermediate_field_finite_generation : Prop := intermediate_field_finite_generation_and_fixed_point_property
def prop_large_implication_b : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → derivation_nondegeneracy → has_basis_decomposition → complex_extension_automorphism_fixed_points → row_op_closed_property → intermediate_field_finite_generation_and_fixed_point_property → canonical_field_finitely_generated_bound
def prop_alias_coprime_pair_cardinality_zero_set : Prop := indexing_map_density_and_fiber_bounds
def prop_alias_algebraically_closed_bounded_transcendence : Prop := algebraically_closed_extension_with_bounded_transcendence_degree
def prop_scheme_implies_diophantine_approximation_main_8_3 : Prop := conjecture_bundle_reduced_basis_valuation → exists_polynomial_solution
def prop_implication_i_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → irreducibility_criterion_prop
def prop_large_implication_c : Prop := indexing_map_density_and_fiber_bounds → algebraically_closed_extension_with_bounded_transcendence_degree → exists_polynomial_solution → irreducibility_criterion_prop → intermediate_field_finite_generation_and_fixed_point_property → existence_with_transcendence_degree_bound
def prop_chain_a_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → derivation_nondegeneracy → existence_with_transcendence_degree_bound → frame_existence_with_triviality
def prop_chain_b_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → derivation_nondegeneracy → extension_frame_data → frame_existence_with_triviality → derivation_triviality_existence
def prop_chain_c_derivation_extension_lattice_reduction : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → derivation_nondegeneracy → combined_properties_conjunction_derivation_extension_lattice_reduction → extension_frame_data → uniqueness_of_embeddings
def prop_simple_implication : Prop := conjecture_bundle_reduced_basis_valuation → padic_norm_unit_ideal
def prop_chain_d_derivation_extension_lattice_reduction : Prop := valuation_aeval_commutes → derivation_triviality_existence → uniqueness_of_embeddings → padic_norm_unit_ideal → exists_shimura_data_for_all_genus

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
