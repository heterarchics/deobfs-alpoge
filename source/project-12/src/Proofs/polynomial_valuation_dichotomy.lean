import Proofs.valuation_search_tree

noncomputable section
namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv

def polynomial_degree_sum_bound (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def polynomial_bound_char_zero : Prop := ∀ (k : Type) [Field k] [CharZero k], polynomial_degree_sum_bound k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def valuation_divisibility_property_valuation_dichotomy_main (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, theory_with_continuous_lub K v → (∃ t, valuation_int_part (v t) = 1) → ∀ i, P i (to_fin_conversion v u i)
def odd_reciprocal_sum_condition (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def eighth_power_approximation_condition (v : Valuation F Γ) : Prop := theory_with_continuous_lub K v ∧ (∃ t, valuation_int_part (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (derivative_ratio_valuation_dichotomy_main D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def row_op_closed_property : Prop := ∃ i j, S.base_valuation (u i) = norm_sup S.base_valuation u ∧ ∀ c : K, ¬ S.base_valuation (u j / u i - algebraMap K F c) < 1
def ratio_mod_p (d : S.Dir) : ℤ := valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, ratio_mod_p u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, ratio_mod_p u S d = 0
def indexed_flatness_condition (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u k = total_rank_sum D S.base_valuation S.δ0 u) ∧
  (k ∉ I → ∃ Y, valuation_int_part Y = 0 ∧ normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < total_rank_sum D S.base_valuation S.δ0 u)
end

def type_c (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), sub_equiv_inductive D u → P D u
def no_odd_reciprocal_divisibility : Prop := type_c fun {K _} _ _ _ D u => search_tree_exists D → valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, odd_reciprocal_sum_condition k → ¬ valuation_divisibility_property_valuation_dichotomy_main K u fun i e => (k i : ℤ) ∣ e
def no_valuation_approximation : Prop := type_c fun {K _} _ _ _ D u => search_tree_exists D → valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ eighth_power_approximation_condition D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  type_c fun D u => ∀ w δ q, w 2 < 1 → approximation_sequence 2 w δ → q_add_mul_structure w δ q → P D u w δ q
def holds_free_lattice_evaluation (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : complex_structure_derivation_valuation_complex 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  type_c fun {K F} _ _ _ D u => ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) q0 q, (∃ t, alg_indep_data_algebraic_independence_bounding S t) → q_add_mul_structure S.base_valuation S.δ0 q0 →
    (∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) → P u S q0 q
def core_predicate_holds (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    search_tree_structure D B (fun δ q => permuted_extended_span_set D δ q u) → Prop) : Prop :=
  type_c fun {K _} _ _ _ D u => valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, le_base u ⊆ B →
    ∀ C : search_tree_structure D B (fun δ q => permuted_extended_span_set D δ q u), P u C

def alg_closed_differential_existence_valuation_dichotomy_main_3 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : complex_structure_derivation_valuation_complex 2 K (RatFunc K) D), D RatFunc.X = 1 → S.number_field_p_adic_transfer → (∃ t, alg_indep_data_algebraic_independence_bounding S t) ∧ ∀ d, ∃ t, is_special_element_valuation_dichotomy_main (S.w d) t
def valuation_approximation_property_valuation_dichotomy_main_3 : Prop := type_c fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → approximation_sequence 2 w δ → is_special_element_valuation_dichotomy_main w t →
  ∃ q, q_add_mul_structure w δ q
def entropy_admissibility : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (submodule_x D δ q (g * g') h - submodule_x D δ q g h - submodule_x D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (submodule_x D δ q (-1) h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 ∧
  w (submodule_x D δ q h h - derivative_ratio_valuation_dichotomy_main D h ^ 2) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * submodule_x D δ q g (1 + h) - h ^ 2 * submodule_x D δ q g h - h * derivative_ratio_valuation_dichotomy_main D g * (derivative_ratio_valuation_dichotomy_main D h - derivative_ratio_valuation_dichotomy_main D g)) ≤
      w 2 * max (w (delta_symbol_half D δ g (1 + h))) (w (derivative_ratio_valuation_dichotomy_main D g)) * w (derivative_ratio_valuation_dichotomy_main D g))
def quadratic_form_val_bound : Prop := Val fun D u w δ q => w (u 3) = norm_sup w u →
  w (u 1 * delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) + u 0 * delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * specific_cross_term D δ q u + u 0 ^ 2 * specific_cross_term D δ q (u ∘ swap 0 1) - u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * weight_function_sum_of_ratios D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ^ 2
def derivation_difference_bound : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.base_valuation (submodule_x D (S.δ d) (q d) g h - submodule_x D S.δ0 q0 g h) ≤ S.base_valuation 2 * size D S.base_valuation S.δ0 g h ^ 2
def nonzero_symmetric_valuation : Prop := Val fun D u w δ _ => total_rank_sum D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u) ∧
  (cross_pair_norm D w u < pair_sup D w u → total_rank_sum D w δ u = key_bound D w δ u)
def choice_nonvanishing : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S _ _ => ∀ d, log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = log_cubed_bound (total_rank_sum D S.base_valuation S.δ0 u)
def permutation_existence_and_bound : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ solution_form D w δ q (u ∘ σ) E) ∧
  ∀ E, solution_form D w δ q u E → valuation_lt_r w u E ≤ total_rank_sum D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → solution_form D w δ q (u ∘ σ) E' →
    valuation_lt_r w u (E - E') ≤ w 2 ^ 49 * total_rank_sum D w δ u
def approx_agreement_structure : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  solution_form D S.base_valuation S.δ0 q0 u E → solution_form D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  valuation_lt_r S.base_valuation u (E - E') ≤ S.base_valuation 2 ^ 49 * total_rank_sum D S.base_valuation S.δ0 u
def order_degree_valuation_bound : Prop := Val fun D u w δ q => main_arithmetic_geometry_results D w δ q u → cross_pair_norm D w u < pair_sup D w u →
  cross_pair_norm D w u < min_pair_ratio w u ^ 2 * pair_sup D w u ∧ (¬ witt_congruence_pair D w u → min_pair_ratio w u < 1 ∧ total_rank_sum D w δ u = (min_pair_ratio w u * pair_sup D w u) ^ 14) ∧
  (witt_congruence_pair D w u → total_rank_sum D w δ u = (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8 ∧ case_bound D w δ u < min_pair_ratio w u * pair_sup D w u ∧
    (pair_sup D w u * cross_pair_norm D w u) ^ 7 < total_rank_sum D w δ u ∧
    ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 < total_rank_sum D w δ u)
def nondegenerate_implies_sub : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S q0 _ => ¬ main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u → Sub u S
def degenerate_case_sub_and_flat : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S q0 _ => main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u → ¬ exists_small_pair D S.base_valuation u → ¬ all_sums_small S.base_valuation u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ exists_small_pair D (S.w d) u) ∧ (row_op_closed_property u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def mixed_case_sub_and_flat : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S q0 _ => main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u → ¬ exists_small_pair D S.base_valuation u → all_sums_small S.base_valuation u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ exists_small_pair D (S.w d) u)
def order_degree_sub_flat_consequence : Prop := holds_free_lattice_evaluation fun {K F} _ _ _ {D} u S q0 _ => main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u → cross_pair_norm D S.base_valuation u < pair_sup D S.base_valuation u →
  Sub u S ∧ (Flat u S → S.base_valuation (u 0) = S.base_valuation (u 1) → S.base_valuation (u 0) < norm_sup S.base_valuation u →
    (∀ c : K, ¬ S.base_valuation (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def choice_nonneg_valuation : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S _ q => ∀ d B, le_base u ⊆ B → (S.independent_pair_structure B d → 0 ≤ ratio_mod_p u S d) ∧
  (subalgebra_stability_property S (q d) B d → ∀ k, 0 ≤ valuation_int_part (normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u k))
def choice_nonneg_extended : Prop := type_c fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), theory_with_continuous_lub K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → n ≤ valuation_int_part (v (D g))) ∧ n - e ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, to_fin_conversion v u i = 0 ∨ a ≤ to_fin_conversion v u i) → (∀ g ∈ closure_set D δ u, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ valuation_int_part (total_rank_sum D w δ u)
def valuation_nonneg_divisibility : Prop := holds_free_lattice_evaluation fun {K _} _ _ _ {D} u S _ q => valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  valuation_direction_compatibility S (q d) (permuted_extended_span_set D (S.δ d) (q d) u) d → normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ valuation_int_part (normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u k) ∧
  (valuation_int_part (normed_field_to_absolute_value_eq_norm D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ to_fin_conversion (S.w d) u i)
def valuation_comparison_property : Prop := type_c fun D u => ∀ w w' δ q, ((∀ g ∈ closure_set D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ closure_set D δ u, total_rank_sum D w δ u = w g ∧ total_rank_sum D w' δ u = w' g) ∧ closure_set D δ u ⊆ permuted_extended_span_set D δ q u ∧
  ((∀ g ∈ permuted_extended_span_set D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (normed_field_to_absolute_value_eq_norm D w δ q u k = 0 ∧ normed_field_to_absolute_value_eq_norm D w' δ q u k = 0) ∨ ∃ g ∈ permuted_extended_span_set D δ q u, normed_field_to_absolute_value_eq_norm D w δ q u k = w g ∧ normed_field_to_absolute_value_eq_norm D w' δ q u k = w' g)
def sub_u_condition : Prop := holds_free_lattice_evaluation fun u S _ _ => Sub u S
def rational_sum_bound : Prop := type_c fun {K F} _ _ _ D _ => ∀ (S : complex_structure_derivation_valuation_complex 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  set_derivative_valuation_condition S X → S.base_valuation g = 1 → (∀ a : K, ¬ S.base_valuation (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.base_valuation (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.base_valuation (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (valuation_int_part (S.w d g) < 0 → (l : ℤ) ∣ valuation_int_part (S.w d g)) ∧ ∀ i, 0 < valuation_int_part (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ valuation_int_part (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def permutation_valuation_decrease : Prop := holds_free_lattice_evaluation fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → indexed_flatness_condition u S q I → row_op_closed_property u S →
  (∀ d, pair_sup D (S.w d) u ≤ pair_sup D S.base_valuation u) → ∃ σ : Perm (Fin 4), cross_pair_norm D S.base_valuation (u ∘ σ) < pair_sup D S.base_valuation u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def valuation_data_diophantine_approximation_framework_2 : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, eighth_power_approximation_condition D u v → resolution_approximation_system 2 K (permuted_extended_span_set D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * total_rank_sum D w δ u < normed_field_to_absolute_value_eq_norm D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
def lattice_integral_closure (k : Fin 4 → ℕ) : Prop := ∀ x d, valuation_direction_compatibility (C.S x) (C.q x d) (permuted_extended_span_set D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ to_fin_conversion ((C.S x).w d) u i
def index_set_condition (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, total_rank_sum D (C.S x).base_valuation (C.S x).δ0 u = X) ∧ ∀ x, indexed_flatness_condition u (C.S x) (C.q x) I
end

def bounded_index_compression : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => (∃ I, index_set_condition u C I) ∧ (lattice_integral_closure u C (fun _ => 7) ∨ ∀ x d k,
  normed_field_to_absolute_value_eq_norm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u)
def permutation_existence_from_index_set : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → index_set_condition u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  row_op_closed_property u (C.S x) ∧ cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < pair_sup D (C.S x).base_valuation u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def no_decrease_univ : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => index_set_condition u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  row_op_closed_property u (C.S x) → ¬ cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < pair_sup D (C.S x).base_valuation u
def no_decrease_pair : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, index_set_condition u C {σ 0, σ 1} →
  row_op_closed_property u (C.S x) → ¬ cross_pair_norm D (C.S x).base_valuation (u ∘ σ) < pair_sup D (C.S x).base_valuation u
def empty_index_set_no_divisibility : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => index_set_condition u C ∅ → (∃ x, ¬ exists_small_pair D (C.S x).base_valuation u) →
  ∀ k, odd_reciprocal_sum_condition k → ¬ lattice_integral_closure u C k
def empty_index_set_all_satisfied_no_divisibility : Prop := core_predicate_holds fun {_ _} _ _ _ {D} u {_} C => index_set_condition u C ∅ → (∀ x, exists_small_pair D (C.S x).base_valuation u) →
  ∀ k, odd_reciprocal_sum_condition k → ¬ lattice_integral_closure u C k

def polynomial_data_structure : Prop := valuation_approximation_property_valuation_dichotomy_main_3 ∧ entropy_admissibility ∧ quadratic_form_val_bound ∧ derivation_difference_bound
def Loc : Prop := polynomial_data_structure ∧ nonzero_symmetric_valuation ∧ choice_nonvanishing ∧ permutation_existence_and_bound ∧ approx_agreement_structure ∧ order_degree_valuation_bound
def bounded_by_power_set : Prop := Loc ∧ nondegenerate_implies_sub ∧ degenerate_case_sub_and_flat ∧ mixed_case_sub_and_flat ∧ order_degree_sub_flat_consequence ∧ sub_u_condition ∧ choice_nonneg_valuation ∧ choice_nonneg_extended ∧ valuation_nonneg_divisibility ∧ valuation_comparison_property
def prop_many_hyp_implies : Prop := entropy_admissibility → quadratic_form_val_bound
def implies_nonzero_symmetric_valuation : Prop := polynomial_data_structure → nonzero_symmetric_valuation
def implies_valuation_invariance_under_perm : Prop := polynomial_data_structure → nonzero_symmetric_valuation → choice_nonvanishing
def implies_permutation_existence_and_bound : Prop := polynomial_data_structure → nonzero_symmetric_valuation → permutation_existence_and_bound
def implies_approx_agreement_structure : Prop := polynomial_data_structure → nonzero_symmetric_valuation → permutation_existence_and_bound → approx_agreement_structure
def implies_order_degree_valuation_bound : Prop := polynomial_data_structure → nonzero_symmetric_valuation → order_degree_valuation_bound
def implication_chain_to_sub_flat_consequence : Prop := nonzero_symmetric_valuation → nondegenerate_implies_sub → degenerate_case_sub_and_flat → mixed_case_sub_and_flat → order_degree_sub_flat_consequence → sub_u_condition
def implication_to_padic_alg_cl : Prop := main_theorems_and_valuation_conditions → alg_closed_differential_existence_valuation_dichotomy_main_3 → bounded_by_power_set → polynomial_degree_sum_bound (PadicAlgCl 2)
def padic_alg_cl2_implies_char_zero_polynomial_bound : Prop := polynomial_degree_sum_bound (PadicAlgCl 2) → polynomial_bound_char_zero
def eight_hypotheses_implies_no_odd_div_and_no_val_approx : Prop := bounded_index_compression → permutation_existence_from_index_set → no_decrease_univ → no_decrease_pair → empty_index_set_no_divisibility → empty_index_set_all_satisfied_no_divisibility → valuation_comparison_property → valuation_data_diophantine_approximation_framework_2 → no_odd_reciprocal_divisibility ∧ no_valuation_approximation
def loc_implies_nondeg_fails_gives_sub : Prop := Loc → nondegenerate_implies_sub
def loc_implies_degenerate_case_sub_and_flat : Prop := Loc → degenerate_case_sub_and_flat
def loc_implies_mixed_case_sub_and_flat : Prop := Loc → mixed_case_sub_and_flat
def loc_implies_order_degree_sub_flat_consequence : Prop := Loc → order_degree_sub_flat_consequence
def loc_implies_permutation_valuation_decrease : Prop := Loc → permutation_valuation_decrease
def loc_implies_projective_line_param : Prop := Loc → valuation_data_diophantine_approximation_framework_2
def conclusion_from_choice_and_conditions : Prop := bounded_by_power_set → bounded_index_compression
def full_conditions_imply_permutation_existence : Prop := bounded_by_power_set → permutation_valuation_decrease → permutation_existence_from_index_set
def full_conditions_imply_no_decrease_univ : Prop := bounded_by_power_set → no_decrease_univ
def full_conditions_imply_no_decrease_pair : Prop := bounded_by_power_set → no_decrease_pair
def full_conditions_rational_bound_imply_empty_no_divisibility : Prop := bounded_by_power_set → rational_sum_bound → empty_index_set_no_divisibility
def full_conditions_rational_bound_imply_empty_all_satisfied_no_divisibility : Prop := bounded_by_power_set → rational_sum_bound → empty_index_set_all_satisfied_no_divisibility

theorem main_conjunction_theorem_valuation_dichotomy_main (l : main_theorems_and_valuation_conditions) (a1 : alg_closed_differential_existence_valuation_dichotomy_main_3) (a2 : valuation_approximation_property_valuation_dichotomy_main_3) (a3 : entropy_admissibility) (a_le_t_minus_invR_times_J_with_Q : prop_many_hyp_implies) (ackermann_bound_by_A : derivation_difference_bound) (g23_has_valuation_one : implies_nonzero_symmetric_valuation)
    (product_le_exponential : implies_valuation_invariance_under_perm) (card_le_two_pow_threshold : implies_permutation_existence_and_bound) (complex_expression_le_bound : implies_approx_agreement_structure) (bound_le_two_pow_threshold : implies_order_degree_valuation_bound) (c1 : loc_implies_nondeg_fails_gives_sub) (c2 : loc_implies_degenerate_case_sub_and_flat)
    (matrix_divisibility_implies_subspace_preservation : loc_implies_mixed_case_sub_and_flat) (four_element_fin_vector : loc_implies_order_degree_sub_flat_consequence) (shifted_cl_index : implication_chain_to_sub_flat_consequence) (d1 : choice_nonneg_valuation) (d2 : choice_nonneg_extended) (d3 : valuation_nonneg_divisibility)
    (two_le_W3_two_pow_2 : valuation_comparison_property) (e1 : implication_to_padic_alg_cl) (e2 : padic_alg_cl2_implies_char_zero_polynomial_bound) (f1 : rational_sum_bound) (f2 : loc_implies_permutation_valuation_decrease) (parametric_hypotheses_imply_cardinality_bound : loc_implies_projective_line_param)
    (g1 : conclusion_from_choice_and_conditions) (g2 : full_conditions_imply_permutation_existence) (unit_valuation_of_u3 : full_conditions_imply_no_decrease_univ) (analytic_zeta_polynomial_dependence_result : full_conditions_imply_no_decrease_pair)
    (integer_null_vector_existence_result : full_conditions_rational_bound_imply_empty_no_divisibility) (auxiliary_lie_divisor_coefficient_bound : full_conditions_rational_bound_imply_empty_all_satisfied_no_divisibility) (main_hypotheses_implication_lie_lattice_entry_bounds : eight_hypotheses_implies_no_odd_div_and_no_val_approx) : polynomial_bound_char_zero ∧ no_odd_reciprocal_divisibility ∧ no_valuation_approximation :=
  have A : polynomial_data_structure := ⟨a2, a3, a_le_t_minus_invR_times_J_with_Q a3, ackermann_bound_by_A⟩
  have L : Loc := ⟨A, g23_has_valuation_one A, product_le_exponential A (g23_has_valuation_one A), card_le_two_pow_threshold A (g23_has_valuation_one A), complex_expression_le_bound A (g23_has_valuation_one A) (card_le_two_pow_threshold A (g23_has_valuation_one A)), bound_le_two_pow_threshold A (g23_has_valuation_one A)⟩
  have G : bounded_by_power_set := ⟨L, c1 L, c2 L, matrix_divisibility_implies_subspace_preservation L, four_element_fin_vector L, shifted_cl_index (g23_has_valuation_one A) (c1 L) (c2 L) (matrix_divisibility_implies_subspace_preservation L) (four_element_fin_vector L), d1, d2, d3, two_le_W3_two_pow_2⟩
  ⟨e2 (e1 l a1 G), main_hypotheses_implication_lie_lattice_entry_bounds (g1 G) (g2 G (f2 L)) (unit_valuation_of_u3 G) (analytic_zeta_polynomial_dependence_result G) (integer_null_vector_existence_result G f1) (auxiliary_lie_divisor_coefficient_bound G f1) two_le_W3_two_pow_2 (parametric_hypotheses_imply_cardinality_bound L)⟩

end bounded_height_framework.valuation_dichotomy_main
