import Proofs.finset_integral_approximation
import Proofs.diophantine_factorial_representation

namespace matrix_quadratic_forms_2.solution_search_encoding

open Finset ring_automorphism_lifting.K rational_grid_height_bounds factorial_growth_bounds_and_computability

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (genus_k_level_type g k) := inferInstance

instance : Fintype (genus_k_level_type g k) := inferInstance

instance : DecidableEq (solution_encoding_type n) := inferInstance

def proportional_to_val (q d : ℕ) (o : Fin m → short_element_data f) (v : Fin m → genus_k_level_type g k → short_element_data f)
    (v' : Fin m' → genus_k_level_type g k → short_element_data f) (S : Finset (genus_k_level_type g k × genus_k_level_type g k)) : Prop :=
  let row_at_label := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) => (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, sub_module_monotone_structure q (approximation_hypotheses_valuation_definitions.up l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, matrix_rank (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t, o (u.2 t) else 0) row_at_label) ≠ matrix_rank row_at_label

instance (q d : ℕ) (o : Fin m → short_element_data f) (v : Fin m → genus_k_level_type g k → short_element_data f)
    (v' : Fin m' → genus_k_level_type g k → short_element_data f) (S : Finset (genus_k_level_type g k × genus_k_level_type g k)) :
    Decidable (proportional_to_val q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def perm_preserves_agreement_sets (r : short_element_data f) (v : Fin m → genus_k_level_type g k → short_element_data f) (l l' : genus_k_level_type g k) : Prop :=
  ∀ i j, alt_preserves_relation r (v i l) * v j l' = alt_preserves_relation r (v j l) * v i l'

instance (r : short_element_data f) (v : Fin m → genus_k_level_type g k → short_element_data f) (l l' : genus_k_level_type g k) :
    Decidable (perm_preserves_agreement_sets r v l l') := by
  unfold perm_preserves_agreement_sets
  infer_instance

variable (f g k n) in
abbrev configuration_type_solution_search_encoding : Type := Σ m, ((Fin m → short_element_data f) × (Fin m → genus_k_level_type g k → short_element_data f)) × solution_encoding_type n

instance : DecidableEq (configuration_type_solution_search_encoding n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (short_element_data f)) (κ : Fin n → short_element_data f) (q d : ℕ)

def related_configurations (x y : configuration_type_solution_search_encoding n g k f) : Prop := ∃ S : Finset (genus_k_level_type g k × genus_k_level_type g k),
  (∃ p ∈ S, approximation_hypotheses_valuation_definitions.up p.1 = 0 ∧ approximation_hypotheses_valuation_definitions.up p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, sub_module_monotone_structure (16 * k * scaled_tower_exponent_bound g k) (approximation_hypotheses_valuation_definitions.up p'.1) (2 • approximation_hypotheses_valuation_definitions.up p.1) ∧
      sub_module_monotone_structure (16 * k * scaled_tower_exponent_bound g k) (approximation_hypotheses_valuation_definitions.up p'.2) (2 • approximation_hypotheses_valuation_definitions.up p.2)) ∧
    (∀ r ∈ Z, (∀ i, alt_preserves_relation r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, perm_preserves_agreement_sets r x.2.1.2 p.1 p'.1 ∧ perm_preserves_agreement_sets r y.2.1.2 p.2 p'.2) ∧
    proportional_to_val q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ proportional_to_val q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : configuration_type_solution_search_encoding n g k f) : Decidable (related_configurations Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

def solution_encoding_type.encode_2 (x : solution_encoding_type n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def minimal_related_set (L : Finset (configuration_type_solution_search_encoding n g k f)) : Finset (solution_encoding_type n) :=
  {x ∈ L | ∀ y ∈ L, related_configurations Z κ q d x y → x.2.2.encode_2 ≤ y.2.2.encode_2}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def approximation_condition_solution_search_encoding (B : ℕ) (ζ : short_element_data f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → genus_k_level_type g k → short_element_data f) : Prop :=
  ∃ c : Finset _, (∀ a, sub_module_monotone_structure q (approximation_hypotheses_valuation_definitions.up a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ => polynomial_eval_set f (rational_grid B),
    main_solution_predicate k ζ y (root_set f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i, F a μ i • κ i

instance (B : ℕ) (ζ : short_element_data f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m → genus_k_level_type g k → short_element_data f) :
    Decidable (approximation_condition_solution_search_encoding κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def role_composition_with_sign_type (H B : ℕ) (ζ : short_element_data f) : Finset (configuration_type_solution_search_encoding n g k f) := (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin p.1 => box T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : genus_k_level_type g k => polynomial_eval_set f (rational_grid B) |
    approximation_condition_solution_search_encoding κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2), encode_solution_to_list_pair x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def solution_finset (g k q d H B : ℕ) : Finset (Finset (solution_encoding_type n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => polynomial_eval_set f (rational_grid B)) ×ˢ polynomial_eval_set f (rational_grid B) | bounded_orbit_point T H B x.1 ∧
      x.2 ^ (2 * scaled_tower_exponent_bound g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * scaled_tower_exponent_bound g k ^ 2), x.2 ^ j ≠ 1}.image fun x =>
        minimal_related_set (root_set f B) x.1 q d (role_composition_with_sign_type g k x.1 q T δ H B x.2)

def optimal_solution_union (S : Finset (Finset (solution_encoding_type n))) : Finset (solution_encoding_type n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.encode_2 ≤ ∑ x ∈ o', 2 ^ x.encode_2}.biUnion id

def tower_height_expression (b n S k : ℕ) : ℕ :=
  let B := factorial_growth_bounds_and_computability.aux_func_large_bound b n S (bound_b_k b k)
  let D := tower_function_8 b n k B + n * B * (2 * bound_b_k b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def candidate_solution_finset_solution_search_encoding_2 (E b : ℕ) : Finset (solution_encoding_type n) :=
  let S := bounding_function_b_n_E (b + n) (height_bound_formula_solution_search_encoding T δ b) E
  let q := (aux_func_bS_composition (b + n) S).factorial
  let d := 4 ^ diophantine_formula_with_offset (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (degree_bound_formula_matrix_quadratic_forms_3 g q d).factorial
    let H := tower_height_expression (b + n) (height_bound_formula_solution_search_encoding T δ b) S k + 2 * scaled_tower_exponent_bound g k ^ 2
    optimal_solution_union (solution_finset T δ g k q d H (dim_param_b_definition T H))

def candidate_finset_from_functions (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (solution_encoding_type n) :=
  candidate_solution_finset_solution_search_encoding_2 T δ (composed_bound_function_matrix_quadratic_forms e C (b + n)) b

open galois_stabilizer_spec

def main_approximation_conjecture_solution_search_encoding : Prop := ∀ e C, elimination_height_bounds.determinant_height_bound_statement e C → ∀ (K : field_structure_def) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (encode_2 β δ) →
      (∀ x ∈ candidate_finset_from_functions T δ e C b, ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A ∧ cone_lift_structure (x.mv_to_adjoin β) A) ∧
        (∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, cover_structure b (encode_2 β δ) A → ∃ x ∈ candidate_finset_from_functions T δ e C b, cone_lift_structure (x.mv_to_adjoin β) A) ∧
          ∀ x ∈ candidate_finset_from_functions T δ e C b, ∀ y ∈ candidate_finset_from_functions T δ e C b, ∀ A B : proper_integral_group_object_galois_stabilizer_arithmetic K,
            cone_lift_structure (x.mv_to_adjoin β) A → cone_lift_structure (y.mv_to_adjoin β) B → isomorphic_divisor_classes A B → x = y

end matrix_quadratic_forms_2.solution_search_encoding
