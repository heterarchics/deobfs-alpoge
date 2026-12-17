import Proofs.effective_degree_bounds
import Proofs.companion_matrix_encoding

section
open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open Finset Matrix all_bounds_with_ackermann_constants

abbrev solution_encoding_type (n : ℕ) : Type := List (Fin n → ℚ) × List (List ((Fin n → ℚ) × List ℕ))

section
variable {s n g m j : ℕ} {f : Fin (s + 1) → ℤ} (k : ℕ) (ζ : short_element_data f) (y : pair_of_fin_functions (Fin g)
    (scaled_tower_exponent_bound g k) → short_element_data f)

def scaled_lattice_point_evaluation {r t : ℕ} (l : pair_of_fin_functions (Fin g) t) (b : pair_of_fin_functions (Fin g) r) : short_element_data f :=
  indicator_map ζ y (pair_nat_to_int_cast l) ((scaled_tower_exponent_bound g k / r) • pair_nat_to_int_cast b)

def complex_algebraic_independence_condition (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ : short_element_data f)
    (c : Finset (pair_of_fin_functions (Fin g) k))
    (v : Fin m → pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) → short_element_data f) (o : Fin m → short_element_data f)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → short_element_data f) : Prop :=
  let M := scaled_tower_exponent_bound g k
  let t := fun (b : pair_of_fin_functions (Fin g) (16 * k)) (l : pair_of_fin_functions (Fin g) (16 * k * M)) =>
    if ∀ a ∈ c, (k : ℤ) ∣ (pair_nat_to_int_cast b).1 ⬝ᵥ (pair_nat_to_int_cast a).2 - (pair_nat_to_int_cast b).2 ⬝ᵥ
      (pair_nat_to_int_cast a).1 then scaled_lattice_point_evaluation k ζ y l b else 0
  let z := fun {r : ℕ} (b : pair_of_fin_functions (Fin g) r) => scaled_lattice_point_evaluation k ζ y (0 : pair_of_fin_functions (Fin g) 1) b
  ((∃ a ∈ c, pair_nat_to_int_cast a = 0) ∧ composite_hypothesis_on_root_and_rank ζ y) ∧ (max_nonsingular_submatrix_rank (Sum.elim v t) = max_nonsingular_submatrix_rank v ∧
    max_nonsingular_submatrix_rank v = max_nonsingular_submatrix_rank t) ∧
    ((∀ i l, ∑ μ, F i μ * ∏ a, v (μ a) l = 0) ∧ max_nonsingular_submatrix_rank F +
      max_nonsingular_submatrix_rank (fun l (μ : Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) => ∏ a,
        v (μ a) l) = m ^ tower_exponent_bound_matrix_quadratic_forms g (16 * k)) ∧
    (∀ l, pair_nat_to_int_cast l = 0 → ∀ i, v i l = o i) ∧
    (∀ a b : pair_of_fin_functions (Fin g) 8, scaled_approximation_condition_solution_search_encoding Z pair_to_nat_via_fin_equiv
      (fun b' : pair_of_fin_functions (Fin g) 8 =>
        if sub_module_monotone_structure 2 (pair_nat_to_int_cast b') (pair_nat_to_int_cast b) then z b' else 0) (2 * δ) (z a)) ∧
    (∀ a b : pair_of_fin_functions (Fin g) (16 * k), sub_module_monotone_structure (16 * k / 9) (pair_nat_to_int_cast a) 0 →
      sub_module_monotone_structure (16 * k / 9) (pair_nat_to_int_cast b) 0 →
      scaled_approximation_condition_solution_search_encoding Z pair_to_nat_via_fin_equiv
        (fun b' : pair_of_fin_functions (Fin g) (16 * k) =>
          if sub_module_monotone_structure (16 * k / 3) (pair_nat_to_int_cast b') (pair_nat_to_int_cast b) then z b' else 0) (3 * δ)
            (z a)) ∧
    ∀ l, ∀ a ∈ c, ∀ i i', (sub_module_monotone_structure (4 * M * k) (pair_nat_to_int_cast l) ((4 * M) • pair_nat_to_int_cast a) →
      commutation_or_special_condition Z κ (2 * δ) (v i l) (v i' l)) ∧
      (sub_module_monotone_structure (16 * M / 3 * k) (pair_nat_to_int_cast l) ((16 * M / 3) • pair_nat_to_int_cast a) →
        commutation_or_special_condition Z κ (3 * δ) (v i l) (v i' l))

instance (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (δ : short_element_data f)
    (c : Finset (pair_of_fin_functions (Fin g) k))
    (v : Fin m → pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) → short_element_data f) (o : Fin m → short_element_data f)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → short_element_data f) :
      Decidable (complex_algebraic_independence_condition k ζ y Z κ δ c v o F) := by
  unfold complex_algebraic_independence_condition
  iterate 6 refine @instDecidableAnd _ _ inferInstance ?_
  infer_instance

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def bounded_search_with_property (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → short_element_data f) → Prop) : Prop :=
  ∃ s ∈ range B, ∃ f ∈ Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B,
    ∃ κ ∈ Fintype.piFinset fun _ => polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B), bounded_orbit_point T H B κ ∧ P κ

instance (H B : ℕ) (P : ∀ {s} {f : Fin (s + 1) → ℤ}, (Fin n → short_element_data f) → Prop) [∀ s f κ,
    Decidable (@P s f κ)] :
    Decidable (bounded_search_with_property T H B P) := by
  unfold bounded_search_with_property
  infer_instance

def validity_conditions_ring_homomorphism_compatibility (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → Fin n → ℚ) : Prop :=
      bounded_search_with_property T H B fun {_ f} κ =>
  ∃ ζ ∈ polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B), ∃ y ∈ Fintype.piFinset fun _ =>
    polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B), ∃ c,
    ∃ v ∈ Fintype.piFinset fun _ => Fintype.piFinset fun _ => polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B),
      complex_algebraic_independence_condition k ζ y (root_set_of_polynomial f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
        F a μ i • κ i

instance (δ : Fin n → ℚ) (g k H B : ℕ) {m j : ℕ} (o : Fin m → Fin n → ℚ)
    (F : Fin j → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → Fin n → ℚ) :
      Decidable (validity_conditions_ring_homomorphism_compatibility T δ g k H B o F) := by
  unfold validity_conditions_ring_homomorphism_compatibility
  infer_instance

def encode_rational_data_as_list_tuple {d m j : ℕ} (o : Fin m → Fin n → ℚ) (F : Fin j → (Fin d → Fin m) → Fin n → ℚ) :
    solution_encoding_type n :=
  (List.ofFn o, List.ofFn fun a => List.ofFn fun c =>
    (F a (finFunctionFinEquiv.symm c), List.ofFn fun i => (finFunctionFinEquiv.symm c i : ℕ)))

def finite_search_yields_rational_solution (δ : Fin n → ℚ) (b k H B : ℕ) : Finset (solution_encoding_type n) :=
  (range (b + 1) ×ˢ range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
    {x ∈ (Fintype.piFinset fun _ : Fin p.2.1 =>
      pairing_pattern_structure.bounded_vector_finite_set T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2.2 =>
      Fintype.piFinset fun _ : Fin (tower_exponent_bound_matrix_quadratic_forms p.1 (16 * k)) → Fin p.2.1 =>
        pairing_pattern_structure.bounded_vector_finite_set T ((H + 1) ^ (3 * n)) |
        validity_conditions_ring_homomorphism_compatibility T δ p.1 k H B x.1 x.2}.image fun x => encode_rational_data_as_list_tuple x.1 x.2

def diophantine_bound (δ : Fin n → ℚ) (b : ℕ) : ℕ :=
  n.factorial * (n * (∑ i, ∑ j, ∑ k, (T i j k).natAbs) ^ 2) ^ n +
    (pairing_pattern_structure.generalized_resultant_matrix T δ).det.num.natAbs + (b + n) + 3

end matrix_quadratic_forms.solution_search_encoding

end

namespace matrix_quadratic_forms.solution_search_encoding

def auxiliary_bound_D_R_c (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def auxiliary_bound_expression_solution_search_encoding (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + auxiliary_bound_D_R_c D R A.factorial

def dim_param_b_definition {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  auxiliary_bound_expression_solution_search_encoding (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end matrix_quadratic_forms.solution_search_encoding

namespace matrix_quadratic_forms.solution_search_encoding

open all_bounds_with_ackermann_constants

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def finset_construction_from_params (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (solution_encoding_type n) :=
  let S := aux_bne_expression (b + n) (diophantine_bound T δ b) E
  let k := (aux_func_bS_composition (b + n) S).factorial
  let H := aux_func_bnS_expansion (b + n) (diophantine_bound T δ b) S + 2 * scaled_tower_exponent_bound b k ^ 2
  finite_search_yields_rational_solution T δ b k H (dim_param_b_definition T H)

def finset_with_shifted_params (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Finset (solution_encoding_type n) :=
  finset_construction_from_params T (composed_bound_function_matrix_quadratic_forms e C (b + n)) δ b

end matrix_quadratic_forms.solution_search_encoding
