import Proofs.odd_variable_eval

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties Encodable implication_to

namespace computable_arithmetic_operations

variable {α β : Type} [Primcodable α] [Primcodable β] (D : arithmetically_definable_relation_axioms)
include D

theorem computable_binary_op_composition {φ ψ : α → (ℕ → ℂ) → ℂ} {op : ℂ → ℂ → ℂ} {Q : (ℕ → ℂ) → Prop}
    (hQ : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (_ : α) z => Q z) (q_iff_op : ∀ z : ℕ → ℂ, Q z ↔ z 0 = op (z 3) (z 1))
    (hφ : binary_tree φ) (hψ : binary_tree ψ) : binary_tree fun a x => op (φ a x) (ψ a x) := by
  refine computable_recursion_from_list D (computable_bool_branch D hφ hψ) (l := fun _ => [true, false]) (Computable.const _) hQ fun a x => ?_
  simp only [q_iff_op, interleave_zero_eq_x0, interleave_three_eq_y1, eval_at_one_gives_y0]
  exact (encode_pair_existence_iff (G := fun u v => x 0 = op u v)).symm

theorem computable_unary_op_composition {φ : α → (ℕ → ℂ) → ℂ} {op : α → ℂ → ℂ} {Q : α → (ℕ → ℂ) → Prop} (hQ : arithmetically_definable_computable_polynomial_axioms_and_schanuel Q)
    (q_iff_op : ∀ a z, Q a z ↔ z 0 = op a (z 1)) (hφ : binary_tree φ) : binary_tree fun a x => op a (φ a x) := by
  refine computable_recursion_from_list D (computable_pair_unit_fst D hφ) (l := fun _ => [()]) (Computable.const _) hQ fun a x => ?_
  simp only [q_iff_op, interleave_zero_eq_x0, eval_at_one_gives_y0]
  exact (singleton_sequence_iff (G := fun u => x 0 = op a u)).symm

theorem computable_addition_computable_arithmetic_operations (orbit_separation : eval_ring_homomorphism_properties) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    binary_tree fun a x => φ a x + ψ a x :=
  computable_binary_op_composition D (op := (· + ·)) (semi_computable_mv_poly_root D orbit_separation (X 0 - (X 3 + X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem computable_subtraction_computable_arithmetic_operations (orbit_separation : eval_ring_homomorphism_properties) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    binary_tree fun a x => φ a x - ψ a x :=
  computable_binary_op_composition D (op := (· - ·)) (semi_computable_mv_poly_root D orbit_separation (X 0 - (X 3 - X 1))) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem computable_multiplication (orbit_separation : eval_ring_homomorphism_properties) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    binary_tree fun a x => φ a x * ψ a x :=
  computable_binary_op_composition D (op := (· * ·)) (semi_computable_mv_poly_root D orbit_separation (X 0 - X 3 * X 1)) (fun z => by simp [sub_eq_zero]) hφ hψ

theorem computable_division (orbit_separation : eval_ring_homomorphism_properties) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    binary_tree fun a x => φ a x / ψ a x := by
  have hQ : arithmetically_definable_computable_polynomial_axioms_and_schanuel fun (_ : α) (z : ℕ → ℂ) => (z 1 = 0 ∧ z 0 = 0) ∨ (¬ z 1 = 0 ∧ z 0 * z 1 = z 3) :=
    congr_number_field_bounds_and_homogeneous_components_2 (D.or (D.and (semi_computable_mv_poly_root D orbit_separation (X 1)) (semi_computable_mv_poly_root D orbit_separation (X 0)))
      (D.and (semi_computable_mv_poly_nonroot D orbit_separation (X 1)) (semi_computable_mv_poly_root D orbit_separation (X 0 * X 1 - X 3)))) fun _ z => by
        simp [sub_eq_zero]
  refine computable_binary_op_composition D (op := (· / ·)) hQ (fun z => ?_) hφ hψ
  by_cases h : z 1 = 0
  · simp [h]
  · simp [h, eq_div_iff h]

theorem computable_sequence_indexing (group_action_orbit_separation : computable_polynomial_axioms) {f : α → ℕ} (hf : Computable f) : binary_tree fun a x => x (f a) :=
  congr_number_field_bounds_and_homogeneous_components_2 (D.zero (group_action_orbit_separation.sub (group_action_orbit_separation.var (f := fun _ : α => 0) (Computable.const 0))
    (group_action_orbit_separation.var (f := fun a => f a + 1) (by fun_prop)))).1 fun a x => by simp [sub_eq_zero]

theorem computable_integer_coection (group_action_orbit_separation : computable_polynomial_axioms) {f : α → ℤ} (hf : Computable f) : binary_tree fun a (_ : ℕ → ℂ) => (f a : ℂ) :=
  congr_number_field_bounds_and_homogeneous_components_2 (D.zero (group_action_orbit_separation.sub (group_action_orbit_separation.var (f := fun _ : α => 0) (Computable.const 0)) (group_action_orbit_separation.int hf))).1
    fun a x => by simp [sub_eq_zero]

theorem computable_natural_power (group_action_orbit_separation : computable_polynomial_axioms) {φ : α → (ℕ → ℂ) → ℂ} {n : α → ℕ} (hφ : binary_tree φ) (hn : Computable n) :
    binary_tree fun a x => φ a x ^ n a := by
  have hP : computable_function_closure_2 fun a => (X 0 - ∏ _i ∈ Finset.range (n a), X 1 : MvPolynomial ℕ ℤ) :=
    group_action_orbit_separation.sub (group_action_orbit_separation.var (f := fun _ : α => 0) (Computable.const 0))
      (group_action_orbit_separation.prod (p := fun _ : α × ℕ => (X 1 : MvPolynomial ℕ ℤ)) hn
        (group_action_orbit_separation.var (f := fun _ : α × ℕ => 1) (Computable.const 1)))
  exact computable_unary_op_composition D (op := fun a u => u ^ n a) (D.zero hP).1 (fun a z => by simp [sub_eq_zero]) hφ

theorem computable_tuple_from_computable_components (group_action_orbit_separation : computable_polynomial_axioms) {c : α → signed_nat_list} {φ : α × ℕ → (ℕ → ℂ) → ℂ} (hc : Computable c) (hφ : binary_tree φ) :
    binary_tree fun a x => (c a).val fun i => φ (a, i) x := by
  have h0 : computable_function_closure_2 fun a => (c a).val (X : ℕ → MvPolynomial ℕ ℤ) := ⟨c, hc, fun _ => rfl⟩
  have h1 : computable_function_closure_2 fun q : α × ℕ => (X (2 * q.2 + 1) : MvPolynomial ℕ ℤ) := group_action_orbit_separation.var (by fun_prop)
  have hP := group_action_orbit_separation.sub (group_action_orbit_separation.var (f := fun _ : α => 0) (Computable.const 0)) (group_action_orbit_separation.subst h0 h1)
  refine computable_recursion_from_list D hφ (l := fun a => List.range (bound (c a))) (number_field_discriminant_height_bounds.computable_function_closure_3.nat_rank_implies_real_rank (computable_bound_preservation hc))
    (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, aeval_odd_variable_substitution, interleave_zero_eq_x0, interleave_odd_index_computable_relations_and_chain_vanishing, encode_nat_eq_id, List.mem_range, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i => φ (a, i) fun i => x (i + 1), fun i _ => rfl, h⟩
  · rintro ⟨y, hy, h⟩
    rw [h]
    exact cast_respects_equality _ fun m hm i hi => hy i (index_lt_bound_computable_arithmetic_operations _ m hm i hi)

theorem computable_list_sum_computable_arithmetic_operations {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : binary_tree φ) (hl : Computable l) :
    binary_tree fun a x => ((l a).map fun b => φ (a, b) x).sum := by
  refine computable_recursion_from_list D hφ hl (computable_eq_zero_of_computable_valued D (P := fun a => cons_zero_then_odd_map ((l a).map encode)) (computable_sum_poly_from_computable_list hl))
    fun a x => ?_
  simp only [sum_poly_eval_at_odd_indices_eq, List.map_map, Function.comp_def, interleave_zero_eq_x0, interleave_odd_index_computable_relations_and_chain_vanishing, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem computable_list_prod_computable_arithmetic_operations {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} (hφ : binary_tree φ) (hl : Computable l) :
    binary_tree fun a x => ((l a).map fun b => φ (a, b) x).prod := by
  refine computable_recursion_from_list D hφ hl (computable_eq_zero_of_computable_valued D (P := fun a => multiset_prod_list ((l a).map encode)) (computable_prod hl))
    fun a x => ?_
  simp only [prod_poly_eval_at_odd_indices_eq, List.map_map, Function.comp_def, interleave_zero_eq_x0, interleave_odd_index_computable_relations_and_chain_vanishing, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := β) k).elim 0 fun b => φ (a, b) fun i => x (i + 1), fun b _ => by simp [encodek], ?_⟩
    rw [h]
    congr 1
    exact List.map_congr_left fun b _ => by simp [encodek]
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    exact List.map_congr_left hy

theorem computable_matrix_det (group_action_orbit_separation : computable_polynomial_axioms) {n : α → ℕ} {φ : α × ℕ × ℕ → (ℕ → ℂ) → ℂ} (hn : Computable n) (hφ : binary_tree φ) :
    binary_tree fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det := by
  have hP : computable_function_closure_2 fun a => (X 0 - (Matrix.of fun i j : Fin (n a) =>
      (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det) :=
    group_action_orbit_separation.sub (group_action_orbit_separation.var (f := fun _ : α => 0) (Computable.const 0))
      (group_action_orbit_separation.det hn (group_action_orbit_separation.var (f := fun q : α × ℕ × ℕ => 2 * encode (q.2.1, q.2.2) + 1) (by fun_prop)))
  refine computable_recursion_from_list D hφ (l := fun a => grid_pairs (n a)) (computable_universe_from_computable_nat hn) (D.zero hP).1 fun a x => ?_
  simp only [map_sub, aeval_X, eval_det, interleave_zero_eq_x0, interleave_odd_index_computable_relations_and_chain_vanishing, sub_eq_zero]
  constructor
  · intro h
    refine ⟨fun k => (decode (α := ℕ × ℕ) k).elim 0 fun q => φ (a, q) fun i => x (i + 1),
      fun q _ => by dsimp only; rw [encodek]; rfl, ?_⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply, encodek]
    rfl
  · rintro ⟨y, hy, h⟩
    rw [h]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    exact hy _ (pair_in_index_finset i.2 j.2)

theorem computable_fintype_sum_prod {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {φ : α × β → (ℕ → ℂ) → ℂ}
    (he : computable_enumeration e) (hφ : binary_tree φ) :
    (binary_tree fun a x => ∑ i, φ (a, e a i) x) ∧ binary_tree fun a x => ∏ i, φ (a, e a i) x := by
  obtain ⟨L, hL, h_measure_bound_3⟩ := he
  refine ⟨congr_number_field_bounds_and_homogeneous_components_3 (computable_list_sum_computable_arithmetic_operations D hφ hL) fun a x => ?_, congr_number_field_bounds_and_homogeneous_components_3 (computable_list_prod_computable_arithmetic_operations D hφ hL) fun a x => ?_⟩
  · rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, h_measure_bound_3, Multiset.map_map]
    rfl
  · rw [Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← Multiset.map_coe, h_measure_bound_3, Multiset.map_map]
    rfl

theorem computable_nat_recursion {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : binary_tree φ) (hψ : binary_tree ψ) :
    binary_tree fun (p : α × ℕ) x => cons_nat (φ p.1 x) (fun i => ψ (p.1, i) x) p.2 := by
  refine congr_number_field_bounds_and_homogeneous_components_3 (computable_if_pred D (b := fun p : α × ℕ => p.2 = 0) (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 Computable.snd (Computable.const 0))
    (computable_reindex D (f := (Prod.fst : α × ℕ → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (computable_reindex D (f := fun p : α × ℕ => (p.1, p.2 - 1)) (v := Prod.snd) hψ (by fun_prop) Computable.snd))
    fun p x => ?_
  obtain ⟨a, _ | k⟩ := p <;> rfl

theorem computable_list_indexing (group_action_orbit_separation : computable_polynomial_axioms) {T : α → List ℕ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hT : Computable T) (hψ : binary_tree ψ) :
    binary_tree fun (p : α × ℕ) x => indicator_fin2 (T p.1) (fun i => ψ (p.1, i) x) p.2 := by
  have hg : Computable fun p : α × ℕ => (p.1, (T p.1).getD p.2 0) :=
    Computable.fst.pair (number_field_discriminant_height_bounds.computable_function_closure_3.computable_list_getD_computable_function_closure_5 (hT.comp Computable.fst) Computable.snd (Computable.const 0))
  refine congr_number_field_bounds_and_homogeneous_components_3 (computable_if_pred D (b := fun p : α × ℕ => p.2 < (T p.1).length)
    (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_nat_lt_computable_function_closure_5 Computable.snd (number_field_discriminant_height_bounds.computable_function_closure_3.computable_list_length_computable_function_closure_5 (hT.comp Computable.fst)))
    (computable_reindex D (f := fun p : α × ℕ => (p.1, (T p.1).getD p.2 0)) (v := Prod.snd) hψ hg Computable.snd)
    (computable_integer_coection D group_action_orbit_separation (f := fun _ : α × ℕ => (0 : ℤ)) (Computable.const 0))) fun p x => ?_
  simp only [computable_polynomial_axioms_and_schanuel.indicator_fin2, list_map_getD_lemma]
  split_ifs <;> simp

end computable_arithmetic_operations

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
