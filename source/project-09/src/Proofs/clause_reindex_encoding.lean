import Proofs.chain_reindex_evaluation

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties Encodable

namespace implication_to

def even_interleave_x (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def odd_pair_encode (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def odd_pair_encode_shifted (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def pair_root_index (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def mod4_reindex : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def map_constraints_at_root (E : List signed_nat_list) (e : ℕ) : List signed_nat_list := E.map fun c => pre (pair_root_index e) (reindex_chain (odd_pair_encode_shifted e) c)

def build_polynomial_clause (l : List ℕ) : signed_nat_list := (l.map fun e => (false, [1, pair_root_index e])) ++ [(true, [])]

theorem eval_at_one_gives_y0 (x y : ℕ → ℂ) : matrix_patch x y 1 = y 0 := interleave_odd_index_computable_relations_and_chain_vanishing x y 0

theorem eval_compose_even_interleave (v : ℕ → ℕ) (x y : ℕ → ℂ) : matrix_patch x y ∘ even_interleave_x v = matrix_patch (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : even_interleave_x v (2 * k) = 2 * v k := by simp only [even_interleave_x, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_even_index_computable_relations_and_chain_vanishing]
  · have h : even_interleave_x v (2 * k + 1) = 2 * k + 1 := by simp only [even_interleave_x]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd_index_computable_relations_and_chain_vanishing]

theorem eval_compose_odd_pair (e : ℕ) (x y : ℕ → ℂ) : matrix_patch x y ∘ odd_pair_encode e = matrix_patch x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : odd_pair_encode e (2 * k) = 2 * k := by simp only [odd_pair_encode]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_even_index_computable_relations_and_chain_vanishing]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : odd_pair_encode e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [odd_pair_encode, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd_index_computable_relations_and_chain_vanishing]

theorem eval_compose_odd_pair_shifted (e : ℕ) (x y : ℕ → ℂ) :
    matrix_patch x y ∘ odd_pair_encode_shifted e = matrix_patch x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : odd_pair_encode_shifted e (2 * k) = 2 * k := by simp only [odd_pair_encode_shifted]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_even_index_computable_relations_and_chain_vanishing]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : odd_pair_encode_shifted e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [odd_pair_encode_shifted, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd_index_computable_relations_and_chain_vanishing]

theorem eval_at_pair_root (e : ℕ) (x y : ℕ → ℂ) : matrix_patch x y (pair_root_index e) = y (1 + Nat.pair e 0) := interleave_odd_index_computable_relations_and_chain_vanishing _ _ _

theorem eval_nested_compose_mod4 (x y w : ℕ → ℂ) : matrix_patch x (matrix_patch y w) ∘ mod4_reindex = matrix_patch (matrix_patch x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : mod4_reindex (2 * (2 * i)) = 2 * i := by simp only [mod4_reindex]; split_ifs <;> omega
      simp only [Function.comp_apply, h, interleave_even_index_computable_relations_and_chain_vanishing]
    · have h : mod4_reindex (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [mod4_reindex]; split_ifs <;> omega
      simp only [Function.comp_apply, h, interleave_even_index_computable_relations_and_chain_vanishing, interleave_odd_index_computable_relations_and_chain_vanishing]
  · have h : mod4_reindex (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [mod4_reindex]; split_ifs <;> omega
    simp only [Function.comp_apply, h, interleave_odd_index_computable_relations_and_chain_vanishing]

theorem constraint_list_iff (E : List signed_nat_list) (e : ℕ) (z : ℕ → ℂ) :
    truncation_cone_approximation (map_constraints_at_root E e) z ↔ ∀ c ∈ E, z (pair_root_index e) * c.val (z ∘ odd_pair_encode_shifted e) = 0 := by
  simp only [truncation_cone_approximation, map_constraints_at_root, List.forall_mem_map, prepend_chain_eval, reindex_chain_eval]

theorem polynomial_clause_evaluation (l : List ℕ) (z : ℕ → ℂ) :
    (build_polynomial_clause l).val z = z 1 * (l.map fun e => z (pair_root_index e)).sum - 1 := by
  induction l with
  | nil => simp [build_polynomial_clause, signed_nat_list.val]
  | cons e l ih =>
    simp only [build_polynomial_clause, signed_nat_list.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem ite_indicator_sum {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem congr_number_field_bounds_and_homogeneous_components_2 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : arithmetically_definable_computable_polynomial_axioms_and_schanuel R)
    (h : ∀ a x, R a x ↔ S a x) : arithmetically_definable_computable_polynomial_axioms_and_schanuel S := by
  obtain ⟨E, hE, h_taylor_eq⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (h_taylor_eq a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem computable_curried_pair_evaluation {v : γ × ℕ → ℕ} (boolean_component_weight : Computable v) :
    Computable fun p : γ × ℕ => even_interleave_x (fun i => v (p.1, i)) p.2 := by
  simp only [even_interleave_x]
  exact number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_key_indexed_pair_operation {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => odd_pair_encode (k p.1) p.2 := by
  simp only [odd_pair_encode]
  exact number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_key_indexed_pair_operation_shifted {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => odd_pair_encode_shifted (k p.1) p.2 := by
  simp only [odd_pair_encode_shifted]
  exact number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_second_component_operation : Computable fun p : γ × ℕ => mod4_reindex p.2 := by
  simp only [mod4_reindex]
  exact number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop)
    (number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite (number_field_discriminant_height_bounds.computable_function_closure_3.computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end implication_to

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
