import Proofs.orthogonal_basis_norm
import Proofs.laurent_series_valuation_4

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation

open IntermediateField Module
open scoped NNReal

structure valuation_lattice_structure (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', has_orthogonal_basis b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      orthogonal_basis b ν (Fin.append e e')
  det_divided_formula : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), orthogonal_basis b ν e →
    atom_2 Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ orthogonal_basis b ν e ∧ orthogonal_basis b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, neg_log (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → has_orthogonal_basis b (ν ⊔ ν') W
  valuation_preserved_2 : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, has_orthogonal_basis b ν W → has_orthogonal_basis b (derivation_quotient_rule_derivation_quotient_extension ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = derivation_quotient_rule_derivation_quotient_extension ν f W y
  lattice_valuation_bound : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * neg_log c ≤ drop ν ν' W'
  val_lattice_cond : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    has_orthogonal_basis b ν W → has_orthogonal_basis b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, neg_log (c j) - neg_log (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure integral_valuation_structure : Prop where
  integral_axioms_2 : integral_axioms (step_mean (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : ring_hom_data L t → ℝ), f 0 0 = 0 → finite_dg_structure φ → finite_dg_structure ψ → finite_dg_structure fun b => f (φ b) (ψ b)
  both : ∀ p q : ring_hom_data L t → Prop, generic_valuation_property p → generic_valuation_property q → generic_valuation_property fun b => p b ∧ q b
  off : ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), generic_valuation_property fun b' => ¬ring_hom_data.equivalent_characters N b b'
  finite : ∀ (N : finite_intermediate_fields L t) (p : ring_hom_data L t → Prop), generic_valuation_property p →
    ∃ s : Finset (ring_hom_data L t), ∀ b, p b ∨ ∃ b' ∈ s, ring_hom_data.equivalent_characters N b b'
  product : ∀ a : Ω, a ≠ 0 → finite_dg_structure (fun b : ring_hom_data L t => neg_log (b.1 a)) ∧ step_mean (fun b : ring_hom_data L t => neg_log (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : ring_hom_data L t), ∃ b', b.row_op_closed_property γ b'
  conj : ∀ (N : finite_intermediate_fields L t) (b b' : ring_hom_data L t), ring_hom_data.equivalent_characters N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : ring_hom_data L t → ℝ), finite_dg_structure φ → (∀ b b', b.row_op_closed_property γ b' → ψ b = φ b') →
    finite_dg_structure ψ ∧ step_mean ψ = step_mean φ
  residue : ∀ (b : ring_hom_data L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  pair_AD_satisfies : ∀ (N : finite_intermediate_fields L t) (b : ring_hom_data L t), 0 < b.stdBasis_x N ∧ (∃ w ∈ N.1, neg_log (b.1 w) = b.stdBasis_x N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, neg_log (b.1 a) = n * b.stdBasis_x N
  level : ∀ (N : finite_intermediate_fields L t) (s : Finset Ω), ∃ N' : finite_intermediate_fields L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : ∀ N : finite_intermediate_fields L t, alg_closed_char_zero_with_transcendental_ext L N.1 ∧ ∃ π : ring_hom_data L t → valuation_subring_data_reduced_basis_valuation L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ ring_hom_data.equivalent_characters N b b') ∧ (∀ b (a : N.1), neg_log (b.1 a) = (π b).to_fin_conversion a * b.stdBasis_x N) ∧
    (∀ ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ, finite_dg_structure (fun b => ψ (π b) * b.stdBasis_x N) ∧
      step_mean (fun b => ψ (π b) * b.stdBasis_x N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.stdBasis_x N = 1 - b.stdBasis_x N + 2 * min 0 (neg_log (b.1 t))
  chain_from_atTop_convergence : ∀ (N N' : finite_intermediate_fields L t) (b : ring_hom_data L t) (w : Ω), w ∈ N.1 → neg_log (b.1 w) = b.stdBasis_x N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.row_op_closed_property γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, neg_log (b.1 a) = n * neg_log (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.row_op_closed_property γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure height_function_structure_reduced_basis_valuation (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : ring_hom_data L t → V → ℝ≥0) W W', admissible_norm ν W → W' ≤ W → admissible_norm ν W'
  basis : ∀ (ν : ring_hom_data L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), admissible_norm ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → finite_dg_structure (fun b => neg_log (atom_2 Ω (ν b) e)) ∧
      volume_of_submodule ν (.span Ω (Set.range e)) = step_mean (fun b => neg_log (atom_2 Ω (ν b) e)) ∧ (∃ N, number_field_p_adic_transfer N ν e) ∧
        generic_valuation_property fun b => orthogonal_basis b.1 (ν b) e
  line : ∀ (ν : ring_hom_data L t → V → ℝ≥0) W v, admissible_norm ν W → v ∈ W → v ≠ 0 →
    finite_dg_structure (fun b => neg_log (ν b v)) ∧ volume_of_submodule ν (Ω ∙ v) = norm_of_vector ν v
  drop_eq : ∀ (ν ν' : ring_hom_data L t → V → ℝ≥0) W, admissible_norm ν W → admissible_norm ν' W →
    finite_dg_structure (fun b => drop (ν b) (ν' b) W) ∧ volume_of_submodule ν W - volume_of_submodule ν' W = step_mean fun b => drop (ν b) (ν' b) W
  derivation_quotient_well_defined_derivation_quotient_extension : ∀ (ν : ring_hom_data L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, admissible_norm ν W →
    admissible_norm (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) ∧
      volume_of_submodule (fun b => derivation_quotient_rule_derivation_quotient_extension (ν b) f W) (W.map f) = volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : ring_hom_data L t → ℝ≥0),
    admissible_norm ν W → admissible_norm ν' (W.map f) → (∀ b, 0 < φ b) → finite_dg_structure (fun b => neg_log (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      volume_of_submodule ν W - volume_of_submodule ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * step_mean (fun b => neg_log (φ b)) ≤ volume_of_submodule ν' (W.map f)
  norm_from_rows_subtraction_inequality : ∀ (ν : ring_hom_data L t → V → ℝ≥0) A B, admissible_norm ν (A ⊔ B) → volume_of_submodule ν A + volume_of_submodule ν B ≤ volume_of_submodule ν (A ⊔ B) + volume_of_submodule ν (A ⊓ B)
  prod : ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) W W', admissible_norm ν W → admissible_norm ν' W' →
    admissible_norm (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      volume_of_submodule (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = volume_of_submodule ν W + volume_of_submodule ν' W'
  small : ∀ (ν : ring_hom_data L t → V → ℝ≥0) W (ε : ℝ), admissible_norm ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ volume_of_submodule ν W / finrank Ω W - ε ≤ norm_of_vector ν v
  bounded : ∀ (ν : ring_hom_data L t → V → ℝ≥0) W, admissible_norm ν W → ∃ a, lipschitz_volume_bound ν W a
  tensor : ∀ (ν : ring_hom_data L t → V → ℝ≥0) (ν' : ring_hom_data L t → V' → ℝ≥0) (nu_prime : ring_hom_data L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', admissible_norm ν W → admissible_norm ν' W' → admissible_norm nu_prime (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', nu_prime b (f v v') ≤ ν b v * ν' b v') → lipschitz_volume_bound ν W a → lipschitz_volume_bound ν' W' a' →
      lipschitz_volume_bound nu_prime (Submodule.map₂ f W W') (a + a')
  lift_relation_to_base_field : ∀ (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : ring_hom_data L t),
    LinearIndependent Ω e → number_field_p_adic_transfer N ν e → has_orthogonal_basis b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        orthogonal_basis b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : finite_intermediate_fields L t) (ν : ring_hom_data L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → number_field_p_adic_transfer N ν e → admissible_norm ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * volume_of_submodule ν (.span Ω (Set.range e))

structure combined_axioms_bundle : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), valuation_lattice_structure Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → integral_valuation_structure L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      height_function_structure_reduced_basis_valuation L t V V' V''

end bounded_height_framework.reduced_basis_valuation
