import Proofs.valuation_height_axioms
import Proofs.valuation_reduced_basis

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module
open scoped NNReal

def exists_extending_reduced_basis : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), has_orthogonal_basis b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      orthogonal_basis b ν (Fin.append e e')

def reduced_basis_det_valuation : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), orthogonal_basis b ν e →
    atom_2 Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def drop_difference_via_scaling : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ orthogonal_basis b ν e ∧ orthogonal_basis b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, neg_log (b (c i))

def reduced_basis_join : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → has_orthogonal_basis b (ν ⊔ ν') W

def reduced_basis_map_linear : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    has_orthogonal_basis b ν W → has_orthogonal_basis b (derivation_quotient_rule_derivation_quotient_extension ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = derivation_quotient_rule_derivation_quotient_extension ν f W y

def drop_submodule_bound : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * neg_log c ≤ drop ν ν' W'

def drop_lower_bound_via_dual : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, neg_log (c j) - neg_log (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def exists_integral_basis_for_prime : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (P : valuation_subring_data_reduced_basis_valuation L N.1), ∃ b : ring_hom_data L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def surjective_basis_correspondence {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : finite_intermediate_fields L t)
    (π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ ring_hom_data.equivalent_characters N b b') ∧
    ∀ b (a : N.1), neg_log (b.1 a) = (π b).to_fin_conversion a * b.stdBasis_x N

def dedekind_domain_and_basis_surjection : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ N : finite_intermediate_fields L t, alg_closed_char_zero_with_transcendental_ext L N.1 ∧ ∃ π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1, surjective_basis_correspondence N π

def divisor_sum_formula : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1), surjective_basis_correspondence N π → ∀ ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ,
    finite_dg_structure (fun b => ψ (π b) * b.stdBasis_x N) ∧
      step_mean (fun b => ψ (π b) * b.stdBasis_x N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def frame_element_valuation_identity : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1), surjective_basis_correspondence N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.stdBasis_x N = 1 - b.stdBasis_x N + 2 * min 0 (neg_log (b.1 t))

def divisor_mass_property : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  integral_axioms (step_mean (L := L) (t := t))

def product_of_fast_cauchy_sequences : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : ring_hom_data L t → ℝ), f 0 0 = 0 → finite_dg_structure φ → finite_dg_structure ψ → finite_dg_structure fun b => f (φ b) (ψ b)

def filter_closure_under_intersection : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b

def filter_complement_of_relation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), generic_valuation_property fun b' => ¬ring_hom_data.equivalent_characters N b b'

def filter_finite_cover : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (p : ring_hom_data L t → Prop), generic_valuation_property p →
    ∃ s : Finset (ring_hom_data L t), ∀ b, p b ∨ ∃ b' ∈ s, ring_hom_data.equivalent_characters N b b'

def valuation_nonneg_and_zero_on_unit : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ a : Ω, a ≠ 0 → finite_dg_structure (fun b : ring_hom_data L t => neg_log (b.1 a)) ∧ step_mean (fun b : ring_hom_data L t => neg_log (b.1 a)) = 0

def automorphism_maps_filter_point : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ring_hom_data L t), ∃ b', b.row_op_closed_property γ b'

def neighborhood_implies_automorphism_equivalence : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (b b' : ring_hom_data L t), ring_hom_data.equivalent_characters N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ b'

def automorphism_invariant_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : ring_hom_data L t → ℝ), finite_dg_structure φ → (∀ b b', b.row_op_closed_property γ b' → ψ b = φ b') →
    finite_dg_structure ψ ∧ step_mean ψ = step_mean φ

def approximation_by_base_field_reduced_basis_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (b : ring_hom_data L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def valuation_attains_integer_multiples : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), 0 < b.stdBasis_x N ∧ (∃ w ∈ N.1, neg_log (b.1 w) = b.stdBasis_x N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, neg_log (b.1 a) = n * b.stdBasis_x N

def existence_of_galois_extension : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N : finite_intermediate_fields L t) (s : Finset Ω), ∃ N' : finite_intermediate_fields L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def ramification_tame_data : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (N N' : finite_intermediate_fields L t) (b : ring_hom_data L t) (w : Ω), w ∈ N.1 → neg_log (b.1 w) = b.stdBasis_x N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.row_op_closed_property γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, neg_log (b.1 a) = n * neg_log (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def norm_downward_closed : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (W W' : Submodule Ω V), admissible_norm ν W → W' ≤ W → admissible_norm ν W'

def norm_on_span_of_independent : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), admissible_norm ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → finite_dg_structure (fun b => neg_log (atom_2 Ω (ν b) e)) ∧
      volume_of_submodule ν (.span Ω (Set.range e)) = step_mean (fun b => neg_log (atom_2 Ω (ν b) e)) ∧ (∃ N, number_field_p_adic_transfer N ν e) ∧
        generic_valuation_property fun b => orthogonal_basis b.1 (ν b) e

def norm_on_cyclic_submodule : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), admissible_norm ν W → v ∈ W → v ≠ 0 →
    finite_dg_structure (fun b => neg_log (ν b v)) ∧ volume_of_submodule ν (Ω ∙ v) = norm_of_vector ν v

def norm_difference_is_bounded : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V), admissible_norm ν W → admissible_norm ν' W →
    finite_dg_structure (fun b => drop (ν b) (ν' b) W) ∧ volume_of_submodule ν W - volume_of_submodule ν' W = step_mean fun b => drop (ν b) (ν' b) W

def norm_under_linear_map : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), admissible_norm ν W →
    admissible_norm (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) ∧
      volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) = volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker f)

def subadditivity_under_linear_map : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : ring_hom_data L t → ℝ≥0), admissible_norm ν W → admissible_norm ν' (W.map f) → (∀ b, 0 < φ b) → finite_dg_structure (fun b => neg_log (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * step_mean (fun b => neg_log (φ b)) ≤
        volume_of_submodule ν' (W.map f)

def height_modular_inequality_reduced_basis_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (A B : Submodule Ω V), admissible_norm ν (A ⊔ B) →
    volume_of_submodule ν A + volume_of_submodule ν B ≤ volume_of_submodule ν (A ⊔ B) + volume_of_submodule ν (A ⊓ B)

def height_of_product_reduced_basis_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    admissible_norm ν W → admissible_norm ν' W' →
    admissible_norm (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      volume_of_submodule (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = volume_of_submodule ν W + volume_of_submodule ν' W'

def density_of_minimal_vectors : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), admissible_norm ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ volume_of_submodule ν W / finrank Ω W - ε ≤ norm_of_vector ν v

def height_attainment_via_admissible_norm : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V), admissible_norm ν W → ∃ a, lipschitz_volume_bound ν W a

def height_bilinear_map_bound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (nu_prime : ring_hom_data L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), admissible_norm ν W → admissible_norm ν' W' →
    admissible_norm nu_prime (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', nu_prime b (f v v') ≤ ν b v * ν' b v') → lipschitz_volume_bound ν W a → lipschitz_volume_bound ν' W' a' →
      lipschitz_volume_bound nu_prime (Submodule.map₂ f W W') (a + a')

def lattice_coefficient_representation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : ring_hom_data L t),
    LinearIndependent Ω e → number_field_p_adic_transfer N ν e → has_orthogonal_basis b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        orthogonal_basis b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def rank_bound_via_lattice : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → number_field_p_adic_transfer N ν e → admissible_norm ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * volume_of_submodule ν (.span Ω (Set.range e))

def is_good_lattice_basis {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  number_field_p_adic_transfer N ν e ∧ ∀ b : ring_hom_data L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    orthogonal_basis b.1 (ν b) fun i => ∑ j, g i j • e j

def existence_of_good_lattice_reduced_basis_valuation : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    number_field_p_adic_transfer N ν e → admissible_norm ν (.span Ω (Set.range e)) → ∃ N' : finite_intermediate_fields L t, N.1 ≤ N'.1 ∧ is_good_lattice_basis N' ν e

def uniform_density_gap : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ N : finite_intermediate_fields L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → is_good_lattice_basis N ν e → admissible_norm ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ volume_of_submodule ν (.span Ω (Set.range e)) / r - h ≤ norm_of_vector ν v

def density_dim_two : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), admissible_norm ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ volume_of_submodule ν W / 2 - ε ≤ norm_of_vector ν v


def valuation_lattice_structure_implication : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), valuation_lattice_structure Ω V V' b

def integral_valuation_structure_implication : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → integral_valuation_structure L t

def active_vertex_implies_extending_reduced_basis : Prop := exists_extending_reduced_basis

def reduced_basis_det_valuation_prop : Prop := reduced_basis_det_valuation

def box_twist_len_implies_extended_basis_chain : Prop := exists_extending_reduced_basis → reduced_basis_det_valuation → drop_difference_via_scaling

def prop_c_implies_d : Prop := drop_difference_via_scaling → reduced_basis_join

def prop_a_implies_e : Prop := exists_extending_reduced_basis → reduced_basis_map_linear

def prop_a_b_c_e_f : Prop := exists_extending_reduced_basis → reduced_basis_det_valuation → drop_difference_via_scaling → reduced_basis_map_linear → drop_submodule_bound

def prop_b_c_g : Prop := reduced_basis_det_valuation → drop_difference_via_scaling → drop_lower_bound_via_dual

def prop_is_h : Prop := existence_of_galois_extension

def prop_is_i : Prop := automorphism_maps_filter_point

def prop_j_h_k : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → exists_integral_basis_for_prime

def prop_j_k_l : Prop := conjecture_bundle_reduced_basis_valuation → exists_integral_basis_for_prime → dedekind_domain_and_basis_surjection

def prop_j_l_m : Prop := conjecture_bundle_reduced_basis_valuation → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples

def configuration_from_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → dedekind_domain_and_basis_surjection → approximation_by_base_field_reduced_basis_valuation

def prop_j_h_l_o_reduced_basis_valuation : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → neighborhood_implies_automorphism_equivalence

def prop_j_h_l_m_p : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → filter_closure_under_intersection

def prop_h_p_q : Prop := existence_of_galois_extension → filter_closure_under_intersection → product_of_fast_cauchy_sequences

def prop_j_l_m_r : Prop := conjecture_bundle_reduced_basis_valuation → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → filter_complement_of_relation

def prop_j_h_l_s : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → filter_finite_cover

def prop_a_reduced_basis_valuation : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → filter_finite_cover → filter_complement_of_relation → divisor_mass_property

def representable_as_sum : Prop := conjecture_bundle_reduced_basis_valuation → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → filter_complement_of_relation → divisor_mass_property → divisor_sum_formula

def valuation_derivation_jacobian : Prop := conjecture_bundle_reduced_basis_valuation → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → frame_element_valuation_identity

def alias_of_prop_d : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → divisor_mass_property → divisor_sum_formula → valuation_nonneg_and_zero_on_unit

def prop_e_reduced_basis_valuation : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → automorphism_maps_filter_point → neighborhood_implies_automorphism_equivalence → filter_finite_cover → divisor_mass_property → divisor_sum_formula → automorphism_invariant_valuation

def prop_f_reduced_basis_valuation : Prop := conjecture_bundle_reduced_basis_valuation → existence_of_galois_extension → dedekind_domain_and_basis_surjection → valuation_attains_integer_multiples → neighborhood_implies_automorphism_equivalence → ramification_tame_data

def prop_g_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed

def prop_h_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent

def prop_i_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → norm_on_cyclic_submodule

def prop_j_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_on_span_of_independent → norm_difference_is_bounded

def prop_k_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_on_span_of_independent → height_of_product_reduced_basis_valuation

def prop_l_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → norm_difference_is_bounded → norm_under_linear_map

def prop_m_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → norm_under_linear_map → subadditivity_under_linear_map

def prop_n_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → height_of_product_reduced_basis_valuation → norm_under_linear_map → subadditivity_under_linear_map → height_modular_inequality_reduced_basis_valuation

def prop_o_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → norm_on_cyclic_submodule → height_attainment_via_admissible_norm

def implies_valuation_and_integral_structure_to_conclusion : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → lattice_coefficient_representation

def six_hypotheses_imply_conclusion_reduced_basis_valuation : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → conjecture_bundle_reduced_basis_valuation → norm_downward_closed → norm_on_span_of_independent → lattice_coefficient_representation → rank_bound_via_lattice

def five_hypotheses_imply_good_lattice_existence : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → lattice_coefficient_representation → existence_of_good_lattice_reduced_basis_valuation

def seven_hypotheses_imply_uniform_density_gap : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → conjecture_bundle_reduced_basis_valuation → norm_downward_closed → norm_on_span_of_independent → norm_on_cyclic_submodule → uniform_density_gap

def nine_hypotheses_imply_conclusion : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → conjecture_bundle_reduced_basis_valuation → norm_downward_closed → norm_on_span_of_independent → norm_on_cyclic_submodule → existence_of_good_lattice_reduced_basis_valuation → uniform_density_gap → density_dim_two

def ten_hypotheses_imply_height_attainment : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → norm_on_cyclic_submodule → norm_under_linear_map → height_attainment_via_admissible_norm → height_modular_inequality_reduced_basis_valuation → density_dim_two → density_of_minimal_vectors

def eleven_hypotheses_imply_subadditivity : Prop := valuation_lattice_structure_implication → integral_valuation_structure_implication → norm_downward_closed → norm_on_span_of_independent → norm_on_cyclic_submodule → norm_under_linear_map → subadditivity_under_linear_map → height_attainment_via_admissible_norm → density_of_minimal_vectors → height_bilinear_map_bound

structure master_proof_structure : Prop where
  sub : active_vertex_implies_extending_reduced_basis
  h_det_valuation : reduced_basis_det_valuation_prop
  common : box_twist_len_implies_extended_basis_chain
  inter : prop_c_implies_d
  prop_a_implies_e_3 : prop_a_implies_e
  prop_a_b_c_e_f_2 : prop_a_b_c_e_f
  prop_b_c_g_2 : prop_b_c_g
  level : prop_is_h
  move : prop_is_i
  extend : prop_j_h_k
  restr : prop_j_k_l
  pair_AD_satisfies : prop_j_l_m
  residue : configuration_from_hypotheses
  conj : prop_j_h_l_o_reduced_basis_valuation
  both : prop_j_h_l_m_p
  map₂ : prop_h_p_q
  off : prop_j_l_m_r
  finite : prop_j_h_l_s
  integral_axioms_2 : prop_a_reduced_basis_valuation
  sum : representable_as_sum
  frame : valuation_derivation_jacobian
  product : alias_of_prop_d
  inv : prop_e_reduced_basis_valuation
  chain_from_atTop_convergence : prop_f_reduced_basis_valuation
  h_reduced_basis_prop : prop_g_reduced_basis_valuation
  reduced_basis_proof : prop_h_reduced_basis_valuation
  reduced_basis_prop : prop_i_reduced_basis_valuation
  prop_reduced_basis_2 : prop_j_reduced_basis_valuation
  dProd : prop_k_reduced_basis_valuation
  prop_reduced_basis : prop_l_reduced_basis_valuation
  reduced_basis_prop_2 : prop_m_reduced_basis_valuation
  h_reduced_basis_prop_2 : prop_n_reduced_basis_valuation
  prop_o_reduced_basis : prop_o_reduced_basis_valuation
  h_valuation_integral_to_conclusion : implies_valuation_and_integral_structure_to_conclusion
  six_hyp_imply_conclusion : six_hypotheses_imply_conclusion_reduced_basis_valuation
  good_lattice_existence : five_hypotheses_imply_good_lattice_existence
  uniform_density_gap_2 : seven_hypotheses_imply_uniform_density_gap
  nine_implies_conclusion : nine_hypotheses_imply_conclusion
  height_attainment : ten_hypotheses_imply_height_attainment
  ker_to_kahler_tensor : eleven_hypotheses_imply_subadditivity

end bounded_height_framework.reduced_basis_valuation
