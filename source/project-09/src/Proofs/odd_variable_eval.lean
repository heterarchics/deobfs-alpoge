import Proofs.interleave_encode_recursion

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties Encodable implication_to

namespace computable_arithmetic_operations

variable {α β : Type} [Primcodable α] [Primcodable β]

def bound (c : signed_nat_list) : ℕ := (c.map fun m => m.2.sum).sum + 1

def cons_zero_then_odd_map (L : List ℕ) : signed_nat_list := (false, [0]) :: L.map fun e => (true, [2 * e + 1])

def multiset_prod_list (L : List ℕ) : signed_nat_list := [(false, [0]), (true, L.map fun e => 2 * e + 1)]

def grid_pairs (m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range m).map fun j => (i, j)

theorem index_lt_bound_computable_arithmetic_operations (c : signed_nat_list) (m : Bool × List ℕ) (hm : m ∈ c) (i : ℕ) (hi : i ∈ m.2) : i < bound c := by
  have h1 : i ≤ m.2.sum := List.le_sum_of_mem hi
  have h2 : m.2.sum ≤ (c.map fun m => m.2.sum).sum := List.le_sum_of_mem (List.mem_map_of_mem hm)
  unfold bound
  omega

theorem cast_respects_equality (c : signed_nat_list) {y y' : ℕ → ℂ} (h : ∀ m ∈ c, ∀ i ∈ m.2, y i = y' i) : c.val y = c.val y' := by
  unfold signed_nat_list.val
  congr 1
  refine List.map_congr_left fun m hm => ?_
  rw [List.map_congr_left (h m hm)]

theorem aeval_polynomial_evaluation {S : Type} [CommRing S] (g : ℕ → S) (c : signed_nat_list) :
    aeval (R := ℤ) g (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val g := by
  have h := poly_val_map_commute (R := MvPolynomial ℕ ℤ) (S := S) (aeval (R := ℤ) g).toRingHom c X
  simpa [Function.comp_def] using h

theorem aeval_odd_variable_substitution (c : signed_nat_list) (z : ℕ → ℂ) :
    aeval (R := ℤ) z (aeval (R := ℤ) (fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)) (c.val X)) =
      c.val fun i => z (2 * i + 1) := by
  have h1 := poly_val_map_commute (R := MvPolynomial ℕ ℤ) (S := MvPolynomial ℕ ℤ)
    (aeval (R := ℤ) fun i => (X (2 * i + 1) : MvPolynomial ℕ ℤ)).toRingHom c X
  have h2 := poly_val_map_commute (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) z).toRingHom c fun i => X (2 * i + 1)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, aeval_X] at h1 h2
  rw [h1]
  exact h2

theorem sum_poly_eval_at_odd_indices_eq (L : List ℕ) (z : ℕ → ℂ) :
    (cons_zero_then_odd_map L).val z = z 0 - (L.map fun e => z (2 * e + 1)).sum := by
  induction L with
  | nil => simp [cons_zero_then_odd_map, signed_nat_list.val]
  | cons e L ih =>
    simp only [cons_zero_then_odd_map, signed_nat_list.val, List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.prod_nil,
      Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, neg_mul] at ih ⊢
    linear_combination ih

theorem prod_poly_eval_at_odd_indices_eq (L : List ℕ) (z : ℕ → ℂ) :
    (multiset_prod_list L).val z = z 0 - (L.map fun e => z (2 * e + 1)).prod := by
  simp [multiset_prod_list, signed_nat_list.val, List.map_map, Function.comp_def, sub_eq_add_neg]

theorem eval_det (m : ℕ) (z : ℕ → ℂ) :
    aeval z (Matrix.of fun i j : Fin m => (X (2 * encode ((i : ℕ), (j : ℕ)) + 1) : MvPolynomial ℕ ℤ)).det =
      (Matrix.of fun i j : Fin m => z (2 * encode ((i : ℕ), (j : ℕ)) + 1)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp

theorem pair_in_index_finset {m i j : ℕ} (hi : i < m) (hj : j < m) : (i, j) ∈ grid_pairs m :=
  List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩

theorem list_map_getD_lemma (l : List ℕ) (g : ℕ → ℂ) (k : ℕ) :
    (l.map g).getD k 0 = if k < l.length then g (l.getD k 0) else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h)]

section Computability

theorem computable_bound_preservation {c : α → signed_nat_list} (hc : Computable c) : Computable fun a => bound (c a) := by
  unfold bound
  exact Computable.succ.comp (number_field_discriminant_height_bounds.computable_function_closure_3.computable_nat_list_sum (number_field_discriminant_height_bounds.computable_function_closure_3.map hc (h := fun _ m => m.2.sum)
    (number_field_discriminant_height_bounds.computable_function_closure_3.computable_nat_list_sum (Computable.snd.comp Computable.snd))))

theorem computable_sum_poly_from_computable_list {l : α → List β} (hl : Computable l) :
    Computable fun a => cons_zero_then_odd_map ((l a).map encode) := by
  unfold cons_zero_then_odd_map
  exact number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (number_field_discriminant_height_bounds.computable_function_closure_3.map (number_field_discriminant_height_bounds.computable_function_closure_3.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
    (h := fun _ e => (true, [2 * e + 1]))
    ((Computable.const true).pair (number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.const []) (by fun_prop)))) (Computable.const _)

theorem computable_prod {l : α → List β} (hl : Computable l) :
    Computable fun a => multiset_prod_list ((l a).map encode) := by
  unfold multiset_prod_list
  exact number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (number_field_discriminant_height_bounds.computable_function_closure_3.cons_nat (Computable.const []) ((Computable.const true).pair
    (number_field_discriminant_height_bounds.computable_function_closure_3.map (number_field_discriminant_height_bounds.computable_function_closure_3.map hl (h := fun _ b => encode b) (Computable.encode.comp Computable.snd))
      (h := fun _ e => 2 * e + 1) (by fun_prop)))) (Computable.const _)

theorem computable_universe_from_computable_nat {n : α → ℕ} (hn : Computable n) : Computable fun a => grid_pairs (n a) := by
  unfold grid_pairs
  exact number_field_discriminant_height_bounds.computable_function_closure_3.computable_list_flatMap (number_field_discriminant_height_bounds.computable_function_closure_3.nat_rank_implies_real_rank hn) (h := fun a i => (List.range (n a)).map fun j => (i, j))
    (number_field_discriminant_height_bounds.computable_function_closure_3.map (number_field_discriminant_height_bounds.computable_function_closure_3.nat_rank_implies_real_rank (hn.comp Computable.fst)) (h := fun p j => (p.2, j))
      ((Computable.snd.comp Computable.fst).pair Computable.snd))

end Computability

end computable_arithmetic_operations

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
