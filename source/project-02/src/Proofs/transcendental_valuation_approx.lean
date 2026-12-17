import Proofs.gauss_valuation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def gauss_norm_exists : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), rank_one_valuation_extension L b → gauss_valuation_axioms L b

def valuation_extension_property_alias_valuation_main_theorems : Prop := gauss_norm_exists

def transcendental_valuation_characterization : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F),
  ((∀ c, w (algebraMap Ω F c) = b c) → (valuation_subring_condition_Frame b w z ↔ w z ≤ 1 ∧ ∀ l : L, ¬w (z - card_le_pow_self Ω l) < 1)) ∧
  (valuation_subring_condition_Frame b w z → w z = 1 ∧ valuation_subring_condition_Frame b w z⁻¹ ∧ (∀ c : Ω, z ≠ algebraMap Ω F c) ∧
    ∀ u e : Ω, b u = 1 → b e ≤ 1 → valuation_subring_condition_Frame b w (algebraMap Ω F u * z + algebraMap Ω F e))

def transcendental_valuation_characterization_alias : Prop := transcendental_valuation_characterization

def transcendental_rational_approximation : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b w z →
  (∀ p, w (aeval z p) = gauss_valuation_poly b p) ∧ Transcendental Ω z ∧
  ∀ (J : Type) [Finite J] (r : J → Ω⟮z⟯), ∃ (p : J → Polynomial Ω) (q : Polynomial Ω), gauss_valuation_poly b q = 1 ∧
    ∀ j, w (r j) = gauss_valuation_poly b (p j) ∧ (r j : F) * aeval z q = aeval z (p j)

def extension_implies_approximation : Prop := gauss_norm_exists → transcendental_rational_approximation

def transcendental_valuation_extension_valuation_residue_field_approximation_2 : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z →
  ∃ w : Valuation Ω⟮z⟯ ℝ≥0, valuation_subring_condition_Frame b w (AdjoinSimple.gen Ω z)

def extension_implies_transcendental_extension : Prop := gauss_norm_exists → transcendental_valuation_extension_valuation_residue_field_approximation_2

def algebraic_valuation_extension : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  (v : Valuation K ℝ≥0), ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def algebraic_valuation_extension_alias : Prop := algebraic_valuation_extension

def valuation_composition_property : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [Algebra.IsAlgebraic K F]
  (w₀ : Valuation K ℝ≥0) (w : Valuation F ℝ≥0), derivation_extension_property_derivation_valuation_extension b w₀ → (∀ r, w (algebraMap K F r) = w₀ r) → derivation_extension_property_derivation_valuation_extension b w

def valuation_composition_property_alias : Prop := valuation_composition_property

def transcendental_adjoin_valuation_property : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b w z → derivation_extension_property_derivation_valuation_extension b (w.comap (algebraMap Ω⟮z⟯ F)) ∧
  (∀ w', valuation_subring_condition_Frame b w' z ↔ ∀ r : Ω⟮z⟯, w' r = w r) ∧ (Algebra.IsAlgebraic Ω⟮z⟯ F → derivation_extension_property_derivation_valuation_extension b w)

def main_hypothesis_chain_implies_conclusion : Prop := gauss_norm_exists → transcendental_rational_approximation → valuation_composition_property → transcendental_adjoin_valuation_property

def approximation_sequence : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, derivation_extension_property_derivation_valuation_extension b (v i)) → ∀ (a : ι → F) (s : ℝ≥0), 0 < s → ∃ f, ∀ i, v i (f - a i) < s

def approximation_from_main_hypotheses : Prop := gauss_norm_exists → approximation_sequence

def valuation_extension_finite : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (w₀ : Valuation K ℝ≥0), derivation_extension_property_derivation_valuation_extension b w₀ → ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧
    ∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w

def extension_from_approximation : Prop := algebraic_valuation_extension → valuation_composition_property → approximation_sequence → valuation_extension_finite

def transcendental_valuation_property : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ z : F, Transcendental Ω z → FiniteDimensional Ω⟮z⟯ F →
  ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ solution_completeness b v z

def transcendental_from_extension : Prop := transcendental_valuation_extension_valuation_residue_field_approximation_2 → algebraic_valuation_extension → transcendental_adjoin_valuation_property → valuation_extension_finite → transcendental_valuation_property

def short_element_data : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0)
  (z : ι → F), Function.Injective v → (∀ i, valuation_subring_condition_Frame b (v i) (z i)) →
    ∃ (S : galois_frame_structure L) (V : valuation_reduction_data_reduced_basis_valuation F S) (e : S.ι ≃ ι), compatible_valuation_axioms b V ∧ ∀ i, V.v i = v (e i) ∧ V.z i = z (e i)

def configuration_from_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_valuation_characterization → transcendental_rational_approximation → short_element_data

def galois_valuation_separation : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (ι : Type) [Finite ι] (v : ι → Valuation F ℝ≥0), Function.Injective v →
  (∀ i, derivation_extension_property_derivation_valuation_extension b (v i)) → ∀ σ : F ≃ₐ[Ω] F, IsOfFinOrder σ → σ ≠ 1 → ∀ i, (∃ j, ∀ a, v j a = v i (σ a)) →
    ∃ a, (∀ j, v j a ≤ 1) ∧ v i (σ a - a) = 1

def separation_from_approximation : Prop := approximation_sequence → galois_valuation_separation

def galois_valuation_extension : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F] [IsGalois K F]
  (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), Function.Injective v →
  (∀ i, derivation_extension_property_derivation_valuation_extension b (v i)) → (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) →
    has_orthogonal_basis w₀ (sup_valuation_family v) (⊤ : Submodule K F)

def galois_extension_from_separation : Prop := galois_valuation_separation → galois_valuation_extension

def valuation_extension_galois_general : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (K : Type) [Field K] [Algebra Ω K] [Algebra K F] [IsScalarTower Ω K F] [FiniteDimensional K F]
  (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (w₀ : Valuation K ℝ≥0), derivation_extension_property_derivation_valuation_extension b w₀ →
  (∀ w, (∀ r, w (algebraMap K F r) = w₀ r) ↔ ∃ i, v i = w) → has_orthogonal_basis w₀ (sup_valuation_family v) (⊤ : Submodule K F)

def general_extension_from_hypotheses_valuation_residue_field_approximation_3 : Prop := combined_axioms_bundle → algebraic_valuation_extension → valuation_composition_property → valuation_extension_finite → galois_valuation_extension → valuation_extension_galois_general

def transcendental_valuation_extension_valuation_residue_field_approximation_3 : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0) (i : ι),
  FiniteDimensional Ω⟮z⟯ F → solution_completeness b v z → has_orthogonal_basis ((v i).comap (algebraMap Ω⟮z⟯ F)) (sup_valuation_family v) (⊤ : Submodule Ω⟮z⟯ F)

def valuation_ring_implication_a : Prop := transcendental_adjoin_valuation_property → valuation_extension_galois_general → transcendental_valuation_extension_valuation_residue_field_approximation_3

def finite_dim_submodule_bound : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] [Nonempty ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → solution_completeness b v z → ∀ W : Submodule Ω F, Module.Finite Ω W → has_orthogonal_basis b (sup_valuation_family v) W

def valuation_ring_implication_b_valuation_residue_field_approximation_2 : Prop := combined_axioms_bundle → gauss_norm_exists → transcendental_rational_approximation → transcendental_valuation_extension_valuation_residue_field_approximation_3 → finite_dim_submodule_bound

def trace_charpoly_valuation_bound : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) [FiniteDimensional Ω⟮z⟯ F] (ι : Type) [Fintype ι]
  (v : ι → Valuation F ℝ≥0), solution_completeness b v z → ∀ a, (∀ i, v i a ≤ 1) → ∀ i, v i (Algebra.trace Ω⟮z⟯ F a) ≤ 1 ∧
    ∀ k, v i ((LinearMap.mulLeft Ω⟮z⟯ a).charpoly.coeff k) ≤ 1

def valuation_ring_implication_c : Prop := transcendental_rational_approximation → transcendental_valuation_extension_valuation_residue_field_approximation_3 → transcendental_adjoin_valuation_property → trace_charpoly_valuation_bound

def derivative_polynomial_valuation_existence : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (z : F) (ι : Type) [Fintype ι] (v : ι → Valuation F ℝ≥0),
  FiniteDimensional Ω⟮z⟯ F → solution_completeness b v z → ∀ a, (∀ i, v i a ≤ 1) → ∃ q : Polynomial Ω⟮z⟯,
    ∀ i, (∀ k, v i (q.coeff k) ≤ 1) ∧ v i (aeval a q) < 1 ∧ v i (aeval a (derivative q)) = 1

def valuation_ring_implication_d_valuation_residue_field_approximation_3 : Prop := transcendental_rational_approximation → trace_charpoly_valuation_bound → transcendental_adjoin_valuation_property → derivative_polynomial_valuation_existence

def derivation_submodule_bound : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), valuation_subring_condition_Frame b w z →
  (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ r : Ω⟮z⟯, w (a r) ≤ w r

def valuation_ring_implication_e : Prop := gauss_norm_exists → transcendental_rational_approximation → derivation_submodule_bound

def derivation_full_space_bound : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ (w : Valuation F ℝ≥0) (z : F) (a : Derivation ℤ F F), valuation_subring_condition_Frame b w z →
  FiniteDimensional Ω⟮z⟯ F → (∀ c, w (a (algebraMap Ω F c)) ≤ b c) → w (a z) ≤ 1 → ∀ f, w (a f) ≤ w f

def local_implication_double_c : Prop := transcendental_rational_approximation → transcendental_adjoin_valuation_property → approximation_sequence → transcendental_valuation_property → transcendental_valuation_extension_valuation_residue_field_approximation_3 → derivative_polynomial_valuation_existence → derivation_submodule_bound → derivation_full_space_bound

def bounded_height_number_field_structure : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b w z →
  ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → ∃ C : ℝ≥0, ∀ (a : Fin r → Ω) j, b (a j) ≤ C * w (∑ k, a k • e k)

def implies_fg_condition : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → derivation_full_space_bound → bounded_height_number_field_structure

def finite_submodule_valuation_bound : Prop := unconditional_valuation_property_lift fun L Ω F _ _ _ _ _ b =>
  ∀ [alg_closed_char_zero_with_transcendental_ext Ω F] (w : Valuation F ℝ≥0) (z : F), valuation_subring_condition_Frame b w z →
  ∀ W : Submodule Ω F, Module.Finite Ω W → has_orthogonal_basis b w W

def valuation_ring_implication_h_valuation_residue_field_approximation : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → transcendental_rational_approximation → transcendental_adjoin_valuation_property → approximation_sequence → transcendental_valuation_property → finite_dim_submodule_bound → bounded_height_number_field_structure →
  finite_submodule_valuation_bound

def main_valuation_theorem_valuation_residue_field_approximation : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ b : ring_hom_data L t, rank_one_valuation_extension L b.1

def norm_product_implies_integral_closure : Prop := combined_axioms_bundle → main_valuation_theorem_valuation_residue_field_approximation

def bounded_module_condition_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  V.main_prop_structure b

def bounded_module_from_four_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_valuation_characterization → transcendental_adjoin_valuation_property → bounded_module_condition_valuation_residue_field_approximation

def finite_module_span_condition : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
  has_orthogonal_basis b (fun q => Finset.univ.sup fun i => V.v i (q * s i)) W

def finite_module_from_hypotheses : Prop := combined_axioms_bundle → finite_submodule_valuation_bound → bounded_module_condition_valuation_residue_field_approximation → finite_module_span_condition

def integral_element_condition_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f → ∀ a ∈ V.A Ω f,
  ∃ (n : ℕ) (p : Fin n → Polynomial Ω), (∀ j, gauss_valuation_poly b (p j) ≤ 1) ∧ a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0

def integral_element_from_five_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_valuation_characterization → transcendental_rational_approximation → trace_charpoly_valuation_bound → integral_element_condition_valuation_residue_field_approximation

def valuation_extension_condition_valuation_residue_field_approximation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f → ∀ a ∈ V.A Ω f,
  (∀ β, V.is_wth_power_form f β → V.is_wth_power_form a β) ∧ (∀ x : valuation_subring_data_reduced_basis_valuation Ω F, x.upper_tail_sup 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1) ∧
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - card_le_pow_self Ω l) < 1 → ∃ l' : L, w (a - card_le_pow_self Ω l') < 1

def valuation_extension_from_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → bounded_module_condition_valuation_residue_field_approximation → integral_element_condition_valuation_residue_field_approximation → valuation_extension_condition_valuation_residue_field_approximation

def valuation_boundedness_condition : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f → V.good_element_axioms b f

def valuation_boundedness_from_six_hypotheses_valuation_residue_field_approximation_3 : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_valuation_characterization → bounded_module_condition_valuation_residue_field_approximation → valuation_extension_condition_valuation_residue_field_approximation → valuation_boundedness_condition

def norm_product_formula_valuation_residue_field_approximation : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  [∀ i, FiniteDimensional k (K i)] (α : ∀ i, K i), Algebra.norm k α = ∏ i, Algebra.norm k (α i)

def norm_product_formula_alias_valuation_residue_field_approximation_3 : Prop := norm_product_formula_valuation_residue_field_approximation

def transcendental_norm_divisibility : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] (K : ι → Type) [∀ i, Field (K i)] [∀ i, Algebra k (K i)]
  (y α : ∀ i, K i) (d : ℕ) (ε : Fin d → ∀ i, K i) (m : Matrix (Fin d) (Fin d) (Polynomial k)) (q : Polynomial k),
  (∀ i, Transcendental k (y i)) →
  (∀ p : Fin d → Polynomial k, (∀ i, ∑ j, aeval (y i) (p j) * ε j i = 0) → p = 0) →
  (∀ u : ∀ i, K i, ∃ (p : Fin d → Polynomial k) (s : Polynomial k), s ≠ 0 ∧
    ∀ i, aeval (y i) s * u i = ∑ j, aeval (y i) (p j) * ε j i) →
  q ≠ 0 → (∀ j i, aeval (y i) q * α i * ε j i = ∑ l, aeval (y i) (m l j) * ε l i) →
    ∃ P Q : ι → Polynomial k, m.det * ∏ i, Q i = q ^ d * ∏ i, P i ∧
      ∀ i, Q i ≠ 0 ∧ (Algebra.norm k⟮y i⟯ (α i) : K i) * aeval (y i) (Q i) = aeval (y i) (P i)

def norm_product_implies_transcendental_divisibility : Prop := norm_product_formula_valuation_residue_field_approximation → transcendental_norm_divisibility

def span_surjectivity_condition : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f → ∃ (d : ℕ) (e : Fin d → F), (∀ i j, V.v i (e j) ≤ 1) ∧
  (∀ p : Fin d → Polynomial Ω, ∑ j, aeval f (p j) * e j = 0 → p = 0) ∧
  (∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), gauss_valuation_poly b q = 1 ∧
    ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, gauss_valuation_poly b (p k j) ≤ sup_valuation_family V.v (a k)) ∧
  (∀ p : Fin d → Polynomial L, (∀ i, ∑ j, aeval (V.red i f) (p j) * V.red i (e j) = 0) → p = 0) ∧
  ∀ u : ∀ i, S.K i, ∃ (p : Fin d → Polynomial L) (s : Polynomial L), s ≠ 0 ∧
    ∀ i, aeval (V.red i f) s * u i = ∑ j, aeval (V.red i f) (p j) * V.red i (e j)

def prop_hypothesis_chain_four : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_valuation_characterization → transcendental_rational_approximation → approximation_sequence → transcendental_valuation_extension_valuation_residue_field_approximation_3 → bounded_module_condition_valuation_residue_field_approximation → span_surjectivity_condition

def norm_factorization_property : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a, solution_completeness b V.v f → (∀ i, V.v i a ≤ 1) →
  ∃ (p q : Polynomial Ω) (p' q' : Polynomial L) (P Q : S.ι → Polynomial L), reduction_data_structure_perturbed_var_map_bounds b p p' ∧ reduction_data_structure_perturbed_var_map_bounds b q q' ∧ q' ≠ 0 ∧
    (Algebra.norm Ω⟮f⟯ a : F) * aeval f q = aeval f p ∧ p' * ∏ i, Q i = q' * ∏ i, P i ∧ ∀ i, Q i ≠ 0 ∧
      (Algebra.norm L⟮V.red i f⟯ (V.red i a) : S.K i) * aeval (V.red i f) (Q i) = aeval (V.red i f) (P i)

def norm_factorization_implication_valuation_residue_field_approximation_3 : Prop := gauss_norm_exists → transcendental_rational_approximation → bounded_module_condition_valuation_residue_field_approximation → transcendental_norm_divisibility → span_surjectivity_condition → norm_factorization_property

def norm_root_multiplicity_sum_formula : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (f a : F) (p q : Polynomial k),
  (∀ c : k, f ≠ algebraMap k F c) → a ≠ 0 → q ≠ 0 → (Algebra.norm k⟮f⟯ a : F) * aeval f q = aeval f p → p ≠ 0 ∧
    ∀ c : k, ∑ᶠ (x : valuation_subring_data_reduced_basis_valuation k F) (_ : x.upper_tail_sup 0 f ∧ x.val f = c), x.to_fin_conversion a = p.rootMultiplicity c - q.rootMultiplicity c

def root_multiplicity_formula_implication : Prop := conjecture_bundle_reduced_basis_valuation → norm_root_multiplicity_sum_formula

def valuation_root_multiplicity_correspondence : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0), rank_one_valuation_extension L b →
  ∀ (p : Polynomial Ω) (p' : Polynomial L) (l : L), reduction_data_structure_perturbed_var_map_bounds b p p' → p' ≠ 0 →
    ∑ᶠ (c : Ω) (_ : b (c - algebraMap L Ω l) < 1), (p.rootMultiplicity c : ℤ) = p'.rootMultiplicity l

def valuation_root_multiplicity_implication_valuation_residue_field_approximation_3 : Prop := gauss_norm_exists → valuation_root_multiplicity_correspondence

def pullback_context : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f a (l : L), solution_completeness b V.v f → (∀ i, V.v i a = 1) →
  ∑ᶠ (x : valuation_subring_data_reduced_basis_valuation Ω F) (_ : x.upper_tail_sup 0 f ∧ b (x.val f - algebraMap L Ω l) < 1), x.to_fin_conversion a =
    ∑ᶠ (β : S.dependent_pair_type) (_ : V.is_wth_power_form f β ∧ V.ev β f = l), β.2.to_fin_conversion (V.red β.1 a)

def lattice_axioms_implies_separating_functionals : Prop := conjecture_bundle_reduced_basis_valuation → gauss_norm_exists → transcendental_valuation_characterization → bounded_module_condition_valuation_residue_field_approximation → norm_factorization_property → norm_root_multiplicity_sum_formula → valuation_root_multiplicity_correspondence → pullback_context

def degree_additivity_under_valuation : Prop := unconditional_valuation_extension_property fun L Ω F _ _ _ _ _ b S V =>
  ∀ f, solution_completeness b V.v f →
  (property_closed_under_division Ω f).derivation_negativity_degree = ∑ i, (property_closed_under_division L (V.red i f)).derivation_negativity_degree

def degree_additivity_implication : Prop := conjecture_bundle_reduced_basis_valuation → transcendental_valuation_characterization → bounded_module_condition_valuation_residue_field_approximation → pullback_context → degree_additivity_under_valuation

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
