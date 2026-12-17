import Proofs.factorial_power_auxiliary
import Proofs.companion_matrix_algebra
import Proofs.matrix_rank_congruence_sum
import Proofs.computable_enumeration

namespace matrix_quadratic_forms_2.solution_search_encoding

open Finset Matrix ring_automorphism_lifting.K rational_grid_height_bounds factorial_growth_bounds_and_computability

abbrev solution_encoding_type (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : short_element_data f) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (scaled_tower_exponent_bound g k) → short_element_data f)

def scaled_lift_map_definition {r t : ℕ} (l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) t) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) : short_element_data f :=
  indicator_map ζ y (approximation_hypotheses_valuation_definitions.up l) ((scaled_tower_exponent_bound g k / r) • approximation_hypotheses_valuation_definitions.up b)

def main_solution_predicate (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ : short_element_data f) (c : Finset (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) k))
    (v : Fin m → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k) → short_element_data f) (o : Fin m → short_element_data f)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → short_element_data f) : Prop :=
  let M := scaled_tower_exponent_bound g k
  let t := fun (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k)) (l : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up a).2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ (approximation_hypotheses_valuation_definitions.up a).1 then scaled_lift_map_definition k ζ y l b else 0
  let z := fun {r : ℕ} (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) => scaled_lift_map_definition k ζ y (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 1) b
  ((∃ a ∈ c, approximation_hypotheses_valuation_definitions.up a = 0) ∧ main_hypothesis ζ y) ∧ (matrix_rank (Sum.elim v t) = matrix_rank v ∧ matrix_rank v = matrix_rank t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ matrix_rank F +
      matrix_rank (fun l (μ : Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) => ∏ a, v (μ a) l) = m ^ tower_exponent_bound_matrix_quadratic_forms g (16 * k)) ∧
    (∀ l, approximation_hypotheses_valuation_definitions.up l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8, scaled_integrality_condition Z pair_to_fin_equiv
      (fun b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 => if sub_module_monotone_structure 2 (approximation_hypotheses_valuation_definitions.up b') (approximation_hypotheses_valuation_definitions.up b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k), sub_module_monotone_structure (16 * k / 9) (approximation_hypotheses_valuation_definitions.up a) 0 → sub_module_monotone_structure (16 * k / 9) (approximation_hypotheses_valuation_definitions.up b) 0 →
      scaled_integrality_condition Z pair_to_fin_equiv
        (fun b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k) => if sub_module_monotone_structure (16 * k / 3) (approximation_hypotheses_valuation_definitions.up b') (approximation_hypotheses_valuation_definitions.up b) then z b' else 0) (3 * δ) (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (sub_module_monotone_structure (4 * M * k) (approximation_hypotheses_valuation_definitions.up l) ((4 * M) • approximation_hypotheses_valuation_definitions.up a) → commutator_or_integrality Z κ (2 * δ) (v i l) (v i' l)) ∧
      (sub_module_monotone_structure (16 * M / 3 * k) (approximation_hypotheses_valuation_definitions.up l) ((16 * M / 3) • approximation_hypotheses_valuation_definitions.up a) → commutator_or_integrality Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ : short_element_data f) (c : Finset (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) k))
    (v : Fin m → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k * scaled_tower_exponent_bound g k) → short_element_data f) (o : Fin m → short_element_data f)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → short_element_data f) : Decidable (main_solution_predicate k ζ y Z κ δ c v o F) := by
  unfold main_solution_predicate
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def bounded_witness_existence_solution_search_encoding (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → short_element_data f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => polynomial_eval_set f (rational_grid B), bounded_orbit_point T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → short_element_data f) → Prop) [∀ s f κ, Decidable (@P s f κ)] :
    Decidable (bounded_witness_existence_solution_search_encoding T H B P) := by
  unfold bounded_witness_existence_solution_search_encoding
  infer_instance

def discriminant_witness (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → Fin n → ℚ) : Prop := bounded_witness_existence_solution_search_encoding T H B fun {_ f} κ =>
  ∃ ζ ∈ polynomial_eval_set f (rational_grid B), ∃ y ∈ Fintype.piFinset fun _ => polynomial_eval_set f (rational_grid B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => polynomial_eval_set f (rational_grid B),
      main_solution_predicate k ζ y (root_set f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → Fin n → ℚ) : Decidable (discriminant_witness T δ g k H B o F) := by
  unfold discriminant_witness
  infer_instance

def encode_solution_to_list_pair {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) : solution_encoding_type n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def candidate_solution_finset_solution_search_encoding_3 (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (solution_encoding_type n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (tower_exponent_bound_matrix_quadratic_forms p.1 (16 * k)) → Fin p.2.1 => box T ((H + 1) ^ (3 * n)) |
        discriminant_witness T δ p.1 k H B x.1 x.2}.image fun x => encode_solution_to_list_pair x.1 x.2

def bounded_search (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (solution_encoding_type n)) :=
  (Nat.rfind fun B => Part.some (decide (bounded_witness_existence_solution_search_encoding T H B fun _ => True))).map (candidate_solution_finset_solution_search_encoding_3 T δ b k H)

def height_bound_formula_solution_search_encoding (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n + (matrix_of_D_r_w T δ).det.num.natAbs + (b + n) + 3

def full_partial_solution_search (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (solution_encoding_type n)) :=
  let S := bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E
  let k := (aux_func_bS_composition (b + n) S).factorial
  bounded_search T δ b k (aux_func_bnS_expansion (b + n) (height_bound_formula_solution_search_encoding T δ b) S + 2 * scaled_tower_exponent_bound b k ^ 2)

def full_partial_solution_search_definition (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (solution_encoding_type n)) :=
  full_partial_solution_search T (composed_bound_function_matrix_quadratic_forms e C (b + n)) δ b

open galois_stabilizer_spec

noncomputable def encode_2 {K : field_structure_def} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : algebraic_closure_Q_galois_stabilizer_arithmetic := (∑ i, v i • β i : K)

noncomputable def solution_encoding_type.mv_to_adjoin {K : field_structure_def} (β : Module.Basis (Fin n) ℚ K) (x : solution_encoding_type n) : constraint_data_type :=
  (x.1.map (encode_2 β), x.2.map (·.map (Prod.map (encode_2 β) id)))

def main_correctness_statement : Prop := ∀ e C, elimination_height_bounds.determinant_height_bound_statement e C → ∀ (K : field_structure_def) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) → ∃ out ∈ full_partial_solution_search_definition T e C δ b,
      (∀ x ∈ out, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A) ∧
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A → ∃ x ∈ out, cone_lift_structure (x.mv_to_adjoin β) A

end matrix_quadratic_forms_2.solution_search_encoding
