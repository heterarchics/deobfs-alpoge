import Proofs.admissible_pair_lattice

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.Pair

open Module IntermediateField
open scoped NNReal Classical

set_option linter.unusedVariables false

def pair_property_adjoin_ratios : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (E : divisor_data k F)
  (U : Submodule k F), U ≤ bounded_element_submodule k E → E.degree_2 + 2 < 2 * finrank k U → 2 ≤ finrank k U →
    adjoin k {f | ∃ u ∈ U, ∃ u' ∈ U, f = u / u'} = ⊤

def finite_separation_property : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), frame_pair_structure X X' g U →
  2 * g + 1 < finrank k U → ∃ n : ℕ, ∃ p ∈ U ^ n, p.1 ≠ 0 ∧ p.2 = 0

def matrix_reduction_step : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), frame_pair_structure X X' g U →
  2 * g + 1 < finrank k U → ∀ E E', U.map (.fst k F F') ≤ bounded_element_submodule k E → independent_pair_structure (U.map (.snd k F F')) E' →
    ∃ U₁ ≤ U, ∃ E₁ : divisor_data k F, finrank k U₁ + 1 = finrank k U ∧ E₁.degree_2 + 1 = E.degree_2 ∧
      U₁.map (.fst k F F') ≤ bounded_element_submodule k E₁ ∧ independent_pair_structure (U₁.map (.snd k F F')) E'

def pair_property_existence_of_E : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ), U ≤ X.R 2 0 → 3 * genus_2 k F ≤ finrank k U + c + 3 → c + 4 ≤ genus_2 k F →
    ∃ E, independent_pair_structure U E ∧ 4 * (genus_2 k F : ℤ) - 4 - c ≤ E.degree_2 ∧ E.degree_2 ≤ 4 * (genus_2 k F : ℤ) - 4

def pullback_context : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (U : Submodule k F)
  (E E₀ : divisor_data k F), independent_pair_structure U E → 2 ≤ finrank k U → ∃ s ∈ U, ∃ s' ∈ U, ∃ Γ : Finset (valuation_subring_data_reduced_basis_valuation k F), s ≠ 0 ∧ s' ≠ 0 ∧
    (Γ.card : ℤ) = E.degree_2 ∧ ∀ P ∈ Γ, E₀ P = 0 ∧ P.to_fin_conversion s = 1 ∧ P.to_fin_conversion s' = 0

def galois_stabilizer_arithmetic : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F)
  (U : Submodule k F) (c : ℕ) (Γ : Finset (valuation_subring_data_reduced_basis_valuation k F)), U ≤ X.R 2 0 → 3 * genus_2 k F ≤ finrank k U + c + 3 →
  100 ≤ genus_2 k F → Γ.card ≤ 4 * genus_2 k F → (∀ P ∈ Γ, X.K P = 0) →
    ∃ W ≤ U ^ 5, Module.Finite k W ∧ Γ.card ≤ finrank k W + 25 * c ∧ ∀ w ∈ W, (∀ P ∈ Γ, P.upper_tail_sup 0 w) ∧
      ((∀ P ∈ Γ, P.upper_tail_sup 1 w) → w = 0)

def dynamical_system_data : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (s s' : F)
  (Γ : Finset (valuation_subring_data_reduced_basis_valuation k F)) (W : Submodule k F) (n : ℕ), s ≠ 0 → s' ≠ 0 → (∀ P ∈ Γ, P.to_fin_conversion s = 1 ∧ P.to_fin_conversion s' = 0) →
  Module.Finite k W → (∀ w ∈ W, (∀ P ∈ Γ, P.upper_tail_sup 0 w) ∧ ((∀ P ∈ Γ, P.upper_tail_sup 1 w) → w = 0)) →
    (n + 1) * finrank k W ≤ finrank k (Submodule.span k {s, s'} ^ n * W : Submodule k F)

def pair_property_ninety_fifth_power_bound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F)
  (U U₁ : Submodule k F) (c : ℕ) (E : divisor_data k F), U ≤ X.R 2 0 → U₁ ≤ U → 3 * genus_2 k F ≤ finrank k U + c + 3 →
  100 ≤ genus_2 k F → independent_pair_structure U₁ E → 2 ≤ finrank k U₁ → 4 * (genus_2 k F : ℤ) - 4 - c ≤ E.degree_2 →
  E.degree_2 ≤ 4 * (genus_2 k F : ℤ) - 4 →
    96 * (4 * (genus_2 k F : ℤ) - 4 - 26 * c) ≤ finrank k (U₁ ^ 95 * U ^ 5 : Submodule k F)

def pair_property_hundredth_power_rank : Prop := ∀ (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k F'] (X : Frame k F) (X' : Frame k F') (g : ℕ) (U : Submodule k (F × F')), frame_pair_structure X X' g U →
  ∀ c, 3 * g ≤ finrank k U + c + 3 → 100 * c ≤ g → 1000 ≤ g → 400 * g ≤ finrank k (U ^ 100 : Submodule k _)

def geometric_data : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (X : Frame k F) (σ : k ≃+* k),
  ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : alg_closed_char_zero_with_transcendental_ext k F') (X' : Frame k F') (j : F ≃+* F'),
    (∀ c, j (algebraMap k F c) = algebraMap k F' (σ c)) ∧ genus_2 k F' = genus_2 k F ∧
      ∀ n q, q ∈ X.R n 0 ↔ j q ∈ X'.R n 0

def subadditive_monotone_functional : Prop := ∀ (Ω V V' V'' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  [AddCommGroup V''] [Module Ω V''] (b : Valuation Ω ℝ≥0) (A : Set V),
  (∀ (ν : V' → ℝ≥0) (W' : Submodule Ω V') (f : V →ₗ[Ω] V') (s : ℝ≥0), has_orthogonal_basis b ν W' → (∀ v ∈ A, f v ∈ W' ∧ ν (f v) ≤ s) →
    ∀ v ∈ Submodule.span Ω A, ν (f v) ≤ s * norm_closure b A v) ∧
  (∀ (r : ℕ) (e : Fin r → V), LinearIndependent Ω e → (∀ i, e i ∈ A) →
    (∀ v ∈ A, ∃ c : Fin r → Ω, (∀ i, b (c i) ≤ 1) ∧ v = ∑ i, c i • e i) → orthogonal_basis b (norm_closure b A) e) ∧
  (∀ A₁ : Set V, A ⊆ A₁ → ∀ v ∈ Submodule.span Ω A, norm_closure b A₁ v ≤ norm_closure b A v) ∧
  ∀ (A' : Set V') (A'' : Set V'') (f : V →ₗ[Ω] V' →ₗ[Ω] V''), (∀ v ∈ A, ∀ v' ∈ A', f v v' ∈ A'') →
    ∀ v ∈ Submodule.span Ω A, ∀ v' ∈ Submodule.span Ω A', norm_closure b A'' (f v v') ≤ norm_closure b A v * norm_closure b A' v'

def local_finite_subset_existence : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ N : finite_intermediate_fields L t,
  (∀ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) → finite_dg_structure (galois_invariant_weight N σ)) ∧ (finrank L⟮t⟯ N.1 = 1 → N.defect_value = -2) ∧
  (finrank L⟮t⟯ N.1 ≠ 1 →
    ∃ σ : Ω ≃ₐ[L⟮t⟯] Ω, (∃ c ∈ N.1, σ c ≠ c) ∧ N.defect_value + 2 ≤ finrank L⟮t⟯ N.1 * step_mean (galois_invariant_weight N σ))

def is_data_bundle : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → ∀ (V : Type) [AddCommGroup V]
  [Module Ω V] (ν : ring_hom_data L t → V → ℝ≥0) (W : Submodule Ω V), admissible_norm ν W →
  (∀ a ε : ℝ, 0 < ε → 0 ≤ a → (∀ W' ≤ W, volume_of_submodule ν W' ≤ 0) →
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - volume_of_submodule ν W ∧ lipschitz_volume_bound ν U (a + ε)) ∧
  (∀ ν' a, admissible_norm ν' W → (∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) → lipschitz_volume_bound ν W a → lipschitz_volume_bound ν' W a) ∧
  (∀ a : ℝ, (∀ v ∈ W, v ≠ 0 → norm_of_vector ν v ≤ a) → volume_of_submodule ν W ≤ finrank Ω W * a) ∧ volume_of_submodule ν (⊥ : Submodule Ω V) = 0

def frobenius_data_unitary_approximation_setup : Prop := universal_predicate_over_admissible fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  LinearIndependent Ω (j ∘ e) ∧ admissible_norm ν' (.span Ω (Set.range (j ∘ e))) ∧
  volume_of_submodule ν' (.span Ω (Set.range (j ∘ e))) = volume_of_submodule ν (.span Ω (Set.range e)) ∧
  (∀ v, v ∈ Submodule.span Ω (Set.range e) ↔ j v ∈ Submodule.span Ω (Set.range (j ∘ e))) ∧
  (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → norm_of_vector ν' (j v) = norm_of_vector ν v) ∧
  ∀ N' : finite_intermediate_fields L t, N.1 ≤ N'.1 → IsGalois L⟮t⟯ N'.1 → number_field_p_adic_transfer N' ν e ∧ number_field_p_adic_transfer N' ν' (j ∘ e)

def pair_property_product_valuation_bound : Prop := universal_predicate_over_admissible fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e => ∀ b,
  Submodule.span Ω (pair_test_set N σ j ν ν' e b) = both Ω j e ∧ has_orthogonal_basis b.1 (pair_norm_function N σ j ν ν' e b) (both Ω j e) ∧
  drop (fun p : V × V' => ν b p.1 ⊔ ν' b p.2) (pair_norm_function N σ j ν ν' e b) (both Ω j e) = r * galois_invariant_weight N σ b ∧
  ∀ p ∈ both Ω j e, ν b p.1 ⊔ ν' b p.2 ≤ pair_norm_function N σ j ν ν' e b p ∧
    Real.exp (-galois_invariant_weight N σ b) * pair_norm_function N σ j ν ν' e b p ≤ (ν b p.1 ⊔ ν' b p.2 : ℝ≥0)

def pair_valuation_bound_condition : Prop := universal_predicate_over_admissible fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  admissible_norm (pair_norm_function N σ j ν ν' e) (both Ω j e) ∧
  volume_of_submodule (pair_norm_function N σ j ν ν' e) (both Ω j e) = 2 * volume_of_submodule ν (.span Ω (Set.range e)) - r * step_mean (galois_invariant_weight N σ) ∧
  ∀ J ≤ both Ω j e, ∀ a : ℝ, (∀ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 → norm_of_vector ν v ≤ a) →
    volume_of_submodule (pair_norm_function N σ j ν ν' e) J + (finrank Ω J - r : ℝ) * step_mean (galois_invariant_weight N σ) ≤ finrank Ω J * a

def decomposition_data_ball_containment_transcendence : Prop := universal_predicate_over_admissible fun L Ω _ _ _ t N σ V V' _ _ _ _ r j ν ν' e =>
  (∀ b (a : Fin r → Ω) i, b.1 (a i) ≤ ν b (∑ l, a l • e l)) →
  2 * volume_of_submodule ν (.span Ω (Set.range e)) ≤ volume_of_submodule (pair_norm_function N σ j ν ν' e) (.span Ω (Set.range fun i => (e i, j (e i)))) ∧
  ∀ W' ≤ Submodule.span Ω (Set.range fun i => (e i, j (e i))), volume_of_submodule (pair_norm_function N σ j ν ν' e) W' ≤ 0

def Dual : Prop := uniform_property_across_extensions fun _ Ω F _ _ _ _ _ _ _ C => ∀ (r : ℕ) d₀ (d : Fin r → _) a₀ a, derivation_system_structure C d₀ d a₀ a →
  ∃ e : Fin r → F, LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = .span Ω {q | q ∈ C.X.R 2 0 ∧ frame_deriv_sum C.X a₀ q = 0} ∧ (∀ γ i, C.ρ γ (e i) = e i) ∧
    ∀ c : Fin r → Ω, ∑ l, c l • e l ∈ C.X.R 2 0 ∧ frame_deriv_sum C.X a₀ (∑ l, c l • e l) = 0 ∧
      ∀ i, frame_deriv_sum C.X (a i) (∑ l, c l • e l) = c i

def pair_galois_descent_condition : Prop := uniform_property_across_extensions fun L Ω F _ _ _ _ _ _ t C => ∀ (σ : Ω ≃ₐ[L⟮t⟯] Ω) (F' : Type) [Field F'] [Algebra Ω F']
  (j : F ≃+* F'), (∃ c ∈ C.N.1, σ c ≠ c) → (∀ c, j (algebraMap Ω F c) = algebraMap Ω F' (σ c)) →
  ∃ ν' : ℤ → ring_hom_data L t → F' → ℝ≥0,
  (∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R n 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → admissible_pair_structure C.N σ j.toAddEquiv (C.hat n) (ν' n) e ∧
      ∀ q, q ∈ lattice_span_set C.N e ↔ q ∈ Submodule.span Ω (Set.range e) ∧ ∀ γ, C.ρ γ q = q) ∧
  ∀ (r : ℕ) (e : Fin r → F) (U : Submodule Ω (F × F')) (a : ℝ), LinearIndependent Ω e → (∀ i, e i ∈ C.X.R 2 0) →
    (∀ γ i, C.ρ γ (e i) = e i) → U ≤ both Ω j.toAddEquiv e → lipschitz_volume_bound (pair_norm_function C.N σ j.toAddEquiv (C.hat 2) (ν' 2) e) U a →
    ∀ n : ℕ, ∃ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f ∧
      Submodule.span Ω (Set.range f) = C.X.R (2 * (n + 1)) 0 ∧ (∀ γ i, C.ρ γ (f i) = f i) ∧
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
      lipschitz_volume_bound (pair_norm_function C.N σ j.toAddEquiv (C.hat (2 * (n + 1))) (ν' (2 * (n + 1))) f) (U ^ (n + 1)) ((n + 1) * a)

def derivation_control_implies_transition_matrix : Prop := conjecture_bundle_reduced_basis_valuation → pair_property_adjoin_ratios
def prop_separation : Prop := conjecture_bundle_reduced_basis_valuation → pair_property_adjoin_ratios → finite_separation_property
def main_log_height_bound : Prop := conjecture_bundle_reduced_basis_valuation → finite_separation_property → matrix_reduction_step
def lattice_axioms_implies_extension_existence : Prop := conjecture_bundle_reduced_basis_valuation → pair_property_existence_of_E
def lattice_axioms_implies_separating_functionals : Prop := conjecture_bundle_reduced_basis_valuation → pullback_context
def lattice_axioms_implies_fifth_power_submodule : Prop := conjecture_bundle_reduced_basis_valuation → galois_stabilizer_arithmetic
def lattice_axioms_implies_hyperfilter_extension : Prop := conjecture_bundle_reduced_basis_valuation → dynamical_system_data
def rational_pair_aeval : Prop := conjecture_bundle_reduced_basis_valuation → pullback_context → galois_stabilizer_arithmetic → dynamical_system_data → pair_property_ninety_fifth_power_bound
def combined_properties_implies_hundredth_power_rank : Prop := conjecture_bundle_reduced_basis_valuation → matrix_reduction_step → pair_property_existence_of_E → pair_property_ninety_fifth_power_bound → pair_property_hundredth_power_rank
def prop_chain_to_ac : Prop := conjecture_bundle_reduced_basis_valuation → geometric_data
def order_prop_single : Prop := subadditive_monotone_functional
def pair_implication_galois_bound : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → local_finite_subset_existence
def base_implies_target_d : Prop := combined_axioms_bundle → is_data_bundle
def prop_j_h_l_o_reduced_basis_valuation : Prop := combined_axioms_bundle → frobenius_data_unitary_approximation_setup
def pair_implication_product_valuation_bound : Prop := combined_axioms_bundle → subadditive_monotone_functional → frobenius_data_unitary_approximation_setup → pair_property_product_valuation_bound
def pair_implication_valuation_bound_condition : Prop := combined_axioms_bundle → local_finite_subset_existence → is_data_bundle → frobenius_data_unitary_approximation_setup → pair_property_product_valuation_bound → pair_valuation_bound_condition
def pair_prop_5 : Prop := combined_axioms_bundle → subadditive_monotone_functional → local_finite_subset_existence → is_data_bundle → frobenius_data_unitary_approximation_setup → pair_property_product_valuation_bound → pair_valuation_bound_condition → decomposition_data_ball_containment_transcendence
def pair_prop_dual : Prop := conjecture_bundle_reduced_basis_valuation → derivation_extension_and_trace → Dual
def pair_prop_core : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → subadditive_monotone_functional → is_data_bundle → frobenius_data_unitary_approximation_setup → pair_property_product_valuation_bound → pair_valuation_bound_condition → pair_galois_descent_condition
def implies_core : Prop := conjecture_bundle_reduced_basis_valuation → combined_axioms_bundle → valuation_growth_and_submultiplicativity → nonnegativity_and_upper_bound → bounded_depth_valuation_condition → pair_property_hundredth_power_rank → geometric_data → local_finite_subset_existence → is_data_bundle →
  frobenius_data_unitary_approximation_setup → pair_valuation_bound_condition → decomposition_data_ball_containment_transcendence → Dual → pair_galois_descent_condition → Core

end bounded_height_framework.reduced_basis_valuation.Pair
