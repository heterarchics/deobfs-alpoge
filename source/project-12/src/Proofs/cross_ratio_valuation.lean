import Proofs.valuation_derivation_props

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def cross_ratio_quotient_valuation_derivation_core (D : Derivation K F F) (b : Fin 4 → F) (drop_first_var_aeval : K) (i j : Fin 4) : F :=
  pairwise_wronskian D b j i / (b i * b j * algebraMap K F drop_first_var_aeval)

def valuation_close_to_constant (D : Derivation K F F) (b : Fin 4 → F) (drop_first_var_aeval c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j - algebraMap K F c) < 1

def complex_edge_consistency {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def h_permutation_agree.ratio_well_defined_under_hypotheses : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => valuation_family_main_theorem.closure_set D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → derivation_kernel_condition D → transcendental_degree_one_with_rational_algebraic K F → valuation_family_main_theorem.sub_equiv_inductive D a → valuation_family_main_theorem.max_valuation_uniform K a →
  valuation_family_main_theorem.le_base D a ⊆ B → Core C → (∀ x, valuation_respects_norm K (C.S x).base_valuation) → valuation_family_main_theorem.uniform_shift_bound_section_bundle_quotient → valuation_family_main_theorem.Choice → valuation_family_main_theorem.choice_nonvanishing →
  (∀ x, valuation_family_main_theorem.Flat (C.S x) (valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a) X ∧
    valuation_family_main_theorem.valuation_level_and_approximation (C.S x) (valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).base_valuation 2 * L ^ 2 ≤ X) →
  support_function_maximizer_membership K fun j => valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a j / valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a 3

def h_permutation_agree.permutation_agreement_data : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def h_permutation_agree.edge_constant_difference_prop : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (drop_first_var_aeval c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → complex_edge_consistency C → (∀ x, valuation_respects_norm K (C.S x).base_valuation) →
  (∀ δ i j, cross_ratio_quotient_valuation_derivation_core D b drop_first_var_aeval i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  valuation_close_to_constant D b drop_first_var_aeval c ((C.S e.1).w e.2) → valuation_close_to_constant D b drop_first_var_aeval c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def h_permutation_agree.weight_vector_difference_prop : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (drop_first_var_aeval : K) (sc_nnreal l_prime : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → complex_edge_consistency C → (∀ x, valuation_respects_norm K (C.S x).base_valuation) →
  (∀ δ i j, la D a i j / algebraMap K F drop_first_var_aeval ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖sc_nnreal i‖ ≤ 1) → (∀ i, ‖l_prime i‖ ≤ 1) → sc_nnreal 3 = 0 → l_prime 3 = 0 → sc_nnreal 0 = sc_nnreal 1 + sc_nnreal 2 → l_prime 0 = l_prime 1 + l_prime 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    norm_sup ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval sc_nnreal ((C.S e.1).w e.2) → valuation_bound_condition_valuation_derivation_core D a drop_first_var_aeval l_prime ((C.S e'.1).w e'.2) → ∀ i, ‖sc_nnreal i - l_prime i‖ < 1

end bounded_height_framework.valuation_derivation_core
