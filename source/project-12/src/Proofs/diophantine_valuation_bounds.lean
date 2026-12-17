import Proofs.eighth_power_permutations
import Proofs.kaehler_rank_formula

noncomputable section
namespace bounded_height_framework.valuation_family_main_theorem
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

def odd_coefficient_diophantine_finiteness : Prop := ∀ c : Fin 4 → ℤ, (∀ i, Odd (c i)) →
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ ∑ i, c i * y i ^ 8 = 0 ∧ (∀ i, y i ≠ 0) ∧
    ∀ i j, i ≠ j → c i * y i ^ 8 + c j * y j ^ 8 ≠ 0}.Finite
def two_eighth_power_finiteness : Prop :=
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 = y 2 ^ 8 + y 3 ^ 8 ∧
    y 0 ^ 8 ≠ y 2 ^ 8 ∧ y 0 ^ 8 ≠ y 3 ^ 8}.Finite ∧
  {y : Fin 4 → ℤ | Finset.univ.gcd y = 1 ∧ y 0 ^ 8 + y 1 ^ 8 + y 2 ^ 8 = y 3 ^ 8}.Finite

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
  (a : Fin 4 → F) (ζ : F) (X : Γ)
def row_op_closed_property : Prop := ∃ i j, S.base_valuation (a i) = norm_sup S.base_valuation a ∧ ∀ c : K, ¬ S.base_valuation (a j / a i - algebraMap K F c) < 1
def height_bounded_by : Prop := X ≠ 0 ∧ valuation_int_part X = 0 ∧ case_split_max_value D S.base_valuation S.δ0 a ζ ≤ X ^ 2 ∧ ∀ d, case_split_max_value D (S.w d) (S.δ d) a ζ ≤ X ^ 2
def Top : Prop := height_bounded_by S a ζ X ∧ case_split_max_value D S.base_valuation S.δ0 a ζ = X ^ 2 ∧ case_split_companion_value D S.base_valuation S.δ0 a ζ ≤ S.base_valuation 2 * X ∧
  ∀ d, case_split_companion_value D (S.w d) (S.δ d) a ζ ≤ S.w d 2 * X
def Flat : Prop := X ≠ 0 ∧ valuation_int_part X = 0 ∧ normalization_structure D S.base_valuation S.δ0 a X ∧ ∀ d, normalization_structure D (S.w d) (S.δ d) a X
def valuation_level_and_approximation (L : Γ) : Prop := transition_coefficient_ratio D S.base_valuation a = L ∧ (∀ d, transition_coefficient_ratio D (S.w d) a = L) ∧
  (S.base_valuation (a 0) = S.base_valuation (a 1) → S.base_valuation (a 2) = S.base_valuation (a 3) →
    ∃ κ : K, S.base_valuation (lam D a - algebraMap K F κ) < S.base_valuation (algebraMap K F κ))
def dir_nonzero_neg_cond (d : S.Dir) : Prop := witt_congruence_pair (S.w d) a ∧ valuation_int_part (term_qmmesj (S.w d) a) < 0
def max_valuation_uniform (K : Type) [Field K] [Algebra K F] (a : Fin 4 → F) : Prop :=
  ∀ u, theory_with_continuous_lub K u → ∀ i j, i ≠ j → max (u (a i)) (u (a j)) = norm_sup u a
end

def holds_free_lattice_evaluation (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F},
    complex_structure_derivation_valuation_complex 2 K F D → (Fin 4 → F) → F → Γ → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ), z ^ 8 = -1 → sub_equiv_inductive D a → P S a (algebraMap K F z) X

def uniform_shift_bound_section_bundle_quotient : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F), w 2 < 1 → approximation_sequence 2 w δ →
  (∀ a : Fin 4 → F, a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 →
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) +
      (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ w 2 * norm_sup w a ^ 8) ∧
  ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
    max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))
def choice_nonvanishing : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ _ => case_split_max_value D S.base_valuation S.δ0 a ζ ≠ 0 ∧ ∀ d,
  case_split_max_value D (S.w d) (S.δ d) a ζ ≠ 0 ∧ log_cubed_bound (case_split_max_value D (S.w d) (S.δ d) a ζ) = log_cubed_bound (case_split_max_value D S.base_valuation S.δ0 a ζ) ∧
  ∀ i, (∃ s, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a ζ (i, s))) → ∃ s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ (i, s))
def Choice : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), w 2 < 1 → approximation_sequence 2 w δ →
  ζ ^ 8 = -1 → sub_equiv_inductive D a → ∀ q, sub_equiv_inductive D (permuted_b a ζ q) ∧ (def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) →
    case_split_max_value D w δ a ζ = def_valuation_family_main_theorem_10 D w δ (permuted_b a ζ q) ∧ case_split_companion_value D w δ a ζ = conditional_bound_or_sup D w δ (permuted_b a ζ q) ∧
    ∀ q', def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q') → q'.1 = q.1)
def choice_max_order_preservation : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ X => height_bounded_by S a ζ X → ∀ d,
  log_cubed_bound (max (case_split_companion_value D (S.w d) (S.δ d) a ζ) (S.base_valuation 2 * X)) = log_cubed_bound (max (case_split_companion_value D S.base_valuation S.δ0 a ζ) (S.base_valuation 2 * X))
def choice_dominance : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ X => height_bounded_by S a ζ X → S.base_valuation 2 * X < case_split_companion_value D S.base_valuation S.δ0 a ζ →
  (∀ d, case_split_companion_value D (S.w d) (S.δ d) a ζ ≤ case_split_companion_value D S.base_valuation S.δ0 a ζ) →
  ¬ row_op_closed_property S a ∧ ∀ d, case_split_companion_value D (S.w d) (S.δ d) a ζ = case_split_companion_value D S.base_valuation S.δ0 a ζ
def choice_nonneg_valuation : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ _ => ∀ d B, le_base D a ⊆ B → S.independent_pair_structure B d →
  0 ≤ valuation_int_part (case_split_max_value D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ valuation_int_part (case_split_companion_value D (S.w d) (S.δ d) a ζ) ∧ ∀ g ∈ le_base D a, valuation_int_part (S.w d g) = 0
def choice_nonneg_extended : Prop := holds_free_lattice_evaluation fun {K _} _ _ _ {D} S a ζ _ => max_valuation_uniform K a → ∀ d n, 0 ≤ n →
  S.punctured_disk_root_topology (closure_set D (S.δ d) a ζ) n d → 0 ≤ valuation_int_part (case_split_max_value D (S.w d) (S.δ d) a ζ) ∧ 0 ≤ valuation_int_part (case_split_companion_value D (S.w d) (S.δ d) a ζ) ∧
  0 ≤ valuation_int_part (pair_sup D (S.w d) a) ∧ ∀ q, valuation_int_part (term_qmmesj (S.w d) (permuted_b a ζ q)) = 0 ∧ 0 ≤ valuation_int_part (cross_pair_norm D (S.w d) (permuted_b a ζ q)) ∧
    0 ≤ valuation_int_part (term_ajacic (S.w d) (permuted_b a ζ q))
def valuation_comparison_property : Prop := ∀ (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (w w' : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F), ζ ^ 8 = -1 → sub_equiv_inductive D a →
  (∀ g ∈ closure_set D δ a ζ, (w g ≤ 1 ↔ w' g ≤ 1)) →
  (∀ f ∈ ({fun v => case_split_max_value D v δ a ζ, fun v => case_split_companion_value D v δ a ζ, fun v => pair_sup D v a} : Set (Valuation F Γ → Γ)),
    ∃ g ∈ closure_set D δ a ζ, f w = w g ∧ f w' = w' g) ∧
  ∀ q, (def_valuation_family_main_theorem_9 D w δ (permuted_b a ζ q) ↔ def_valuation_family_main_theorem_9 D w' δ (permuted_b a ζ q)) ∧ (witt_congruence_pair w (permuted_b a ζ q) ↔ witt_congruence_pair w' (permuted_b a ζ q)) ∧
    ∀ f ∈ ({fun v => term_qmmesj v (permuted_b a ζ q), fun v => min_pair_ratio v (permuted_b a ζ q), fun v => cross_pair_norm D v (permuted_b a ζ q),
      fun v => term_ajacic v (permuted_b a ζ q)} : Set (Valuation F Γ → Γ)), ∃ g ∈ bounded_integer_span_derivation_valuation_complex 20 (test_list D δ a ζ), f w = w g ∧ f w' = w' g
def choice_top_preservation : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → main_conjunction_structure D S.base_valuation S.δ0 a ζ X →
  ∀ d, main_conjunction_structure D (S.w d) (S.δ d) a ζ X
def choice_flat_propagation : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  normalization_structure D S.base_valuation S.δ0 (flat_case_split ζ i a) X → Flat S (flat_case_split ζ i a) X
def choice_flat_negation : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a ζ X => Top S a ζ X → ∀ i,
  exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split ζ i a) X → ¬ normalization_structure D S.base_valuation S.δ0 (flat_case_split ζ i a) X → ¬ row_op_closed_property S a ∧
  (∀ d, ¬ normalization_structure D (S.w d) (S.δ d) (flat_case_split ζ i a) X) ∧
  ((∀ d, case_split_max_value D (S.w d) (S.δ d) a ζ = X ^ 2 → 0 ≤ valuation_int_part (min_pair_ratio (S.w d) (flat_case_split ζ i a) * pair_sup D (S.w d) a)) →
    ∀ d, case_split_max_value D (S.w d) (S.δ d) a ζ = X ^ 2 ∧ valuation_int_part (min_pair_ratio (S.w d) (flat_case_split ζ i a) * pair_sup D (S.w d) a) = 0)
def choice_flat_bound : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a _ X => Flat S a X →
  (∀ d, transition_coefficient_ratio D (S.w d) a ≤ transition_coefficient_ratio D S.base_valuation a) → valuation_level_and_approximation S a (transition_coefficient_ratio D S.base_valuation a)
def triple_nat : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a _ X => ∀ L, Flat S a X → valuation_level_and_approximation S a L →
  (witt_congruence_pair S.base_valuation a → S.base_valuation (def_valuation_family_main_theorem_2 D a) < X ∨ ∀ d, S.w d (def_valuation_family_main_theorem_2 D a) = X) ∧
  (X < S.base_valuation 2 * L ^ 2 → min_pair_ratio S.base_valuation a = 1 → witt_congruence_pair S.base_valuation a ∧ (row_op_closed_property S a → S.base_valuation (def_valuation_family_main_theorem_2 D a) < X ∧
    (∃ d, term_qmmesj (S.w d) a < 1) ∧ ∃ d, term_qmmesj (S.w d) (swap_last_two a) < 1))
def complex_witness_predicate : Prop := holds_free_lattice_evaluation fun S a _ X => ∀ L, Flat S a X → valuation_level_and_approximation S a L →
  Flat S (swap_last_two a) X ∧ valuation_level_and_approximation S (swap_last_two a) L
def outer_case_with_solution_equality : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a _ X => ∀ L d0, Flat S a X → valuation_level_and_approximation S a L → term_qmmesj S.base_valuation a < 1 →
  ¬ witt_congruence_pair S.base_valuation a → witt_congruence_pair (S.w d0) a → X = S.base_valuation 2 * term_qmmesj S.base_valuation a ^ 4 * L ^ 2 ∧
  ((∃ d, dir_nonzero_neg_cond S a d ∧ S.w d (def_valuation_family_main_theorem_2 D a) = X) ∨
    (∃ d d', d ≠ d' ∧ dir_nonzero_neg_cond S a d ∧ dir_nonzero_neg_cond S a d') ∧ ∀ d, valuation_int_part (term_ajacic (S.w d) a) = 0)
def flat_bound_and_valuation_inequality : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} S a _ X => ∀ L d1 d2, Flat S a X → valuation_level_and_approximation S a L →
  X < S.base_valuation 2 * L ^ 2 → min_pair_ratio S.base_valuation a = 1 → approximation_data_structure_inner_product_convergence S d1 → 0 < valuation_int_part (S.w d1 (a 1 / a 3)) →
  (∀ d, d ≠ d1 → d ≠ d2 → valuation_int_part (S.w d (a 1 / a 3)) = 0) → (∀ d, cross_pair_norm D (S.w d) a ≤ cross_pair_norm D S.base_valuation a) →
  term_ajacic S.base_valuation a ≤ S.base_valuation 16 ∧ (valuation_int_part (term_ajacic (S.w d1) a) ≤ 2 * valuation_int_part (S.w d1 (a 1 / a 3)) ∨
    valuation_int_part (term_ajacic (S.w d2) a) ≤ 2 * valuation_int_part (S.w d1 (a 1 / a 3)))
def valuation_geometric_conditions : Prop := holds_free_lattice_evaluation fun {_ F} _ _ _ {_} S _ _ _ => ∀ (A : F) (m : ℤ) d1 d2, 0 < m →
  S.base_valuation (A ^ 8 - 1) = S.base_valuation 8 → (∀ d, d ≠ d1 → 0 ≤ valuation_int_part (S.w d (A ^ 8 - 1))) →
  -8 * m ≤ valuation_int_part (S.w d1 (A ^ 8 - 1)) → 6 * m ≤ valuation_int_part (S.w d2 (A ^ 8 - 1)) → False
def eighth_power_approximation_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F)
    (u : Valuation F Γ) : Prop := theory_with_continuous_lub K u ∧ ∃ (c : Fin 4 → K) (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  Function.Injective r ∧ n 0 ≠ n 1 ∧ n 0 ≠ n 2 ∧ n 0 + n 3 ≠ 0 ∧ ∀ i, n i ≠ 0 ∧ 8 ∣ padicValRat 2 (n i) ∧
    c i ^ 8 = n i ∧ u (a i - algebraMap K F (c i)) < 1 ∧ u (D (a i) / a i - algebraMap K F (κ * r i)) < 1
def valuation_data_diophantine_approximation_framework_2 : Prop := holds_free_lattice_evaluation fun {K _} _ _ _ {D} S a ζ X => ∀ d u, X ≠ 0 → eighth_power_approximation_condition D a u →
  resolution_approximation_system 2 K (closure_set D (S.δ d) a ζ) (S.w d) (S.δ d) u → ¬ main_conjunction_structure D (S.w d) (S.δ d) a ζ X ∧
  ∀ i, normalization_structure D (S.w d) (S.δ d) (flat_case_split ζ i a) X → X < S.w d 2 * transition_coefficient_ratio D (S.w d) (flat_case_split ζ i a) ^ 2

def core_predicate_holds (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type},
    (V → complex_structure_derivation_valuation_complex 2 K F D) → (Fin 4 → F) → F → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F) (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)),
    z ^ 8 = -1 → sub_equiv_inductive D a → max_valuation_uniform K a → le_base D a ⊆ B → Core C → P C.S a (algebraMap K F z)
def top_predicate_with_square_condition : Prop := core_predicate_holds fun {_ _} _ _ _ {D _} S a ζ => (∃ x, row_op_closed_property (S x) a) ∧ ∃ X, (∃ x, Top (S x) a ζ X) ∧
  ∀ x, case_split_max_value D (S x).base_valuation (S x).δ0 a ζ = X ^ 2 → Top (S x) a ζ X
def bounded_index_compression : Prop := core_predicate_holds fun {_ _} _ _ _ {D _} S a ζ => ∃ X, X ≠ 0 ∧
  ((∀ x d, main_conjunction_structure D ((S x).w d) ((S x).δ d) a ζ X) ∨
    ∃ i L, ∀ x, Flat (S x) (flat_case_split ζ i a) X ∧ valuation_level_and_approximation (S x) (flat_case_split ζ i a) L)
def decomposition_data_submodule_elimination_and_entropy_2 : Prop := core_predicate_holds fun S a ζ => ∀ X i L, (∀ x, Flat (S x) (flat_case_split ζ i a) X ∧ valuation_level_and_approximation (S x) (flat_case_split ζ i a) L) →
  ∀ x, (S x).base_valuation 2 * L ^ 2 ≤ X
def wronskian_linear_combination : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
  (c : Fin 4 → K) (a : Fin 4 → F), derivation_kernel_condition D → (∀ i, c i ≠ 0 ∧ a i ≠ 0) → ∑ i, algebraMap K F (c i) * a i ^ 8 = 0 →
  (∀ i j, i ≠ j → algebraMap K F (c i) * a i ^ 8 + algebraMap K F (c j) * a j ^ 8 ≠ 0) → (∃ i j, pairwise_wronskian D a i j ≠ 0) →
  (∀ i j, i ≠ j → pairwise_wronskian D a i j ≠ 0) ∧ max_valuation_uniform K a ∧ ∀ u, theory_with_continuous_lub K u → ∃ g, u g ≤ 1 ∧ u (D g) = 1
def derivation_valuation_existence_valuation_family_main_theorem : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L), transcendental_degree_one_with_rational_algebraic k L →
  k⟮t⟯ = ⊤ → ∃ (D : Derivation k L L) (u : Valuation L Γ), derivation_kernel_condition D ∧ theory_with_continuous_lub k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1
def modular_action_structure : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (a : Fin 4 → F) (u : Valuation F Γ), derivation_kernel_condition D → sc_good_map_lattice 2 D → sub_equiv_inductive D a → ¬ eighth_power_approximation_condition D a u

def valuation_family_structure (P : Prop) : Prop := uniform_shift_bound_section_bundle_quotient → Choice → choice_nonvanishing → P
def top_predicate_derivation : Prop := choice_nonvanishing → choice_max_order_preservation → choice_dominance → choice_nonneg_valuation → choice_nonneg_extended → valuation_comparison_property → top_predicate_with_square_condition
def conclusion_from_choice_and_conditions : Prop := Choice → choice_nonvanishing → choice_nonneg_valuation → choice_nonneg_extended → valuation_comparison_property → top_predicate_with_square_condition → choice_top_preservation → choice_flat_propagation →
  choice_flat_negation → choice_flat_bound → bounded_index_compression
def alternative_conclusion_chain : Prop := Choice → choice_nonneg_valuation → choice_nonneg_extended → valuation_comparison_property → top_predicate_with_square_condition → triple_nat → complex_witness_predicate → outer_case_with_solution_equality → flat_bound_and_valuation_inequality → valuation_geometric_conditions → decomposition_data_submodule_elimination_and_entropy_2
def implication_to_padic_alg_cl : Prop := wronskian_linear_combination → bounded_index_compression → decomposition_data_submodule_elimination_and_entropy_2 → valuation_data_diophantine_approximation_framework_2 → modular_action_structure
def prop_chain_seven_hypotheses : Prop := step_function_structure_matrix_step_filtration_foundations → cubic_dominated_by_u_cubic_dominated_bounds → finite_nonunit_valuations_valuation_derivation_framework → wronskian_linear_combination → derivation_valuation_existence_valuation_family_main_theorem → modular_action_structure → odd_coefficient_diophantine_finiteness
def opaque_prop_implies_choice : Prop := uniform_shift_bound_section_bundle_quotient → Choice
def implies_valuation_invariance_under_perm : Prop := uniform_shift_bound_section_bundle_quotient → Choice → choice_nonvanishing
def hypothesis_implies : Prop := odd_coefficient_diophantine_finiteness → two_eighth_power_finiteness

theorem main_composite_theorem_valuation_family_main_theorem_3 (e1 : step_function_structure_matrix_step_filtration_foundations) (e2 : cubic_dominated_by_u_cubic_dominated_bounds) (ratio_bilinear_derivation_difference : finite_nonunit_valuations_valuation_derivation_framework) (r : uniform_shift_bound_section_bundle_quotient) (c : opaque_prop_implies_choice)
    (t : implies_valuation_invariance_under_perm) (h1 : valuation_family_structure choice_max_order_preservation) (h2 : valuation_family_structure choice_dominance) (h3 : choice_nonneg_valuation) (h4 : choice_nonneg_extended) (h5 : valuation_comparison_property)
    (reduction_coordinate_height_dichotomy : valuation_family_structure choice_top_preservation) (h7 : valuation_family_structure choice_flat_propagation) (z_sub_x_ne_zero : valuation_family_structure choice_flat_negation) (h_sub_ne_zero : valuation_family_structure choice_flat_bound) (eval_sum_result : valuation_family_structure triple_nat)
    (h_pow_le_3 : complex_witness_predicate) (hd_one_one : valuation_family_structure outer_case_with_solution_equality) (h12 : valuation_family_structure flat_bound_and_valuation_inequality) (h13 : valuation_geometric_conditions) (one_minus_s_sq : valuation_family_structure valuation_data_diophantine_approximation_framework_2) (g1 : top_predicate_derivation) (g2 : conclusion_from_choice_and_conditions)
    (unit_valuation_of_u3 : alternative_conclusion_chain) (analytic_zeta_polynomial_dependence_result : wronskian_linear_combination) (integer_null_vector_existence_result : derivation_valuation_existence_valuation_family_main_theorem) (auxiliary_lie_divisor_coefficient_bound : implication_to_padic_alg_cl) (main_hypotheses_implication_lie_lattice_entry_bounds : prop_chain_seven_hypotheses) : odd_coefficient_diophantine_finiteness :=
  have c := c r
  have t := t r c
  have e := g1 t (h1 r c t) (h2 r c t) h3 h4 h5
  main_hypotheses_implication_lie_lattice_entry_bounds e1 e2 ratio_bilinear_derivation_difference analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result (auxiliary_lie_divisor_coefficient_bound analytic_zeta_polynomial_dependence_result (g2 c t h3 h4 h5 e (reduction_coordinate_height_dichotomy r c t) (h7 r c t) (z_sub_x_ne_zero r c t) (h_sub_ne_zero r c t))
    (unit_valuation_of_u3 c h3 h4 h5 e (eval_sum_result r c t) h_pow_le_3 (hd_one_one r c t) (h12 r c t) h13) (one_minus_s_sq r c t))

end bounded_height_framework.valuation_family_main_theorem
