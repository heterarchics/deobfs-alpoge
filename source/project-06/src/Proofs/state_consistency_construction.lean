module

public import Proofs.measure_zero_coloring

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {T η : ℕ} {coproduct_type Kv : Type}

abbrev state_type_c (η : ℕ) (Kv : Type) := (Bool × Bool × F × bool_vec η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev state_type_b (η : ℕ) (coproduct_type Kv : Type) := bool_vec η × ((Bool ⊕ coproduct_type) ⊕ Kv) ⊕ state_type_c η Kv
abbrev state_type_a (η : ℕ) (coproduct_type : Type) := bool_vec η × (Bool ⊕ coproduct_type) ⊕ Bool × (F × bool_vec η) × Option (Bool × Fin η)
def state_a_to_b_injection : state_type_a η coproduct_type → state_type_b η coproduct_type Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def three_function_construction (x : state_type_b η coproduct_type Kv → F) : Fin 3 → ((F × bool_vec η) ⊕ F × bool_vec η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![branching_selector (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
                       fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim sign_to_pair fun n => sign_to_pair (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    branching_selector (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim sign_to_pair fun n => sign_to_pair (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    branching_selector (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim sign_to_pair fun n => sign_to_pair (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma three_function_property_lemma (q p) : depends_on_single_coord fun x : state_type_b η coproduct_type Kv → F => three_function_construction x q p := by
  have : Nonempty (state_type_b η coproduct_type Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine selector_preserves_degree_bound ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .block_to_move _
    | exact .const _
    | exact depends_on_single_coord.depends_on_single_coord_if (fun _ => .block_to_move _) fun _ => .const _
    | exact fun _ => .block_to_move _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .block_to_move _])

variable [Fintype coproduct_type] [Fintype Kv]

def product_lattice_type (G : main_structure_unitary_approximation_setup T η) (y : bool_vec T × state_type_b η coproduct_type Kv → F) : Prop := ∀ (s : Bool) (n : F × bool_vec η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.shift_label s n.2, .inr ((s, false, n), r))

lemma consistency_indicator_bound (G : main_structure_unitary_approximation_setup T η) :
    expressible_by_small_circuit (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : bool_vec T × state_type_b η coproduct_type Kv → F => is_unit_of_is_unit_submodule (product_lattice_type G y) := by
  refine degree_monotone_circuit_complexity_encoding (measurable_forall fun s => measurable_forall fun n => measurable_and
    (measurable_forall fun k => measurable_ternary_op (.block_to_move _) (.block_to_move _) (.block_to_move (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (measurable_forall fun r => measurable_ternary_op (.block_to_move _) (.block_to_move _) (.block_to_move (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma main_decomposition_identity_multilinear_valuation_construction (G : main_structure_unitary_approximation_setup T η) (m : (linear_independence_degree_bound_pair_type T η → Bool ⊕ coproduct_type → F) → Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (ok : ∀ c, mf_truncation c → G.valid_encoding_structure_conditional_midpoint_protocol c (m c))
    (x : bool_vec T → bool_vec η × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) : product_no_Q_index x = ∑ u : bool_vec T → state_type_c η Kv → F,
      (is_unit_of_is_unit_submodule ((fun s (p : almost_complex_lattice_automorphic T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.color_weight_function (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          mf_truncation fun (j : linear_independence_degree_bound_pair_type T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, is_unit_of_is_unit_submodule (product_lattice_type G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      product_with_bool_split fun g p => three_function_construction (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [product_no_Q_index, product_with_bool_split, pair_function_decomposition_multilinear_valuation_construction fun p : linear_independence_degree_bound_pair_type T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, three_function_construction, Matrix.cons_val,
    selector_composition_identity, prod_ite_eq_ite_all, prop_to_field_indicator_mul, product_lattice_type, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : linear_independence_degree_bound_pair_type T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : linear_independence_degree_bound_pair_type T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → almost_complex_lattice_automorphic T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.color_weight_function c (m c) s p) (map_scalar_mult (group_action_on_matroid c) (G.build_triple c (m c) s) v p)
  refine (h_sum_indicator_eq.sum_ite_eq_left (fun g p => cond p.1.2.1 (G.extend_function_with_shift p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : mf_truncation c => main_structure_unitary_approximation_setup.protocol_correctness_iff h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.color_weight_function c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have eval_rename_sum_inr_eq_aeval_map : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [eval_rename_sum_inr_eq_aeval_map s g n r, (w g s n r).trans (eval_rename_sum_inr_eq_aeval_map ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, ideal_generation_bounds⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, ideal_generation_bounds⟩

lemma auxiliary_bound_with_finite_types (hc : column_extraction_existence) (coproduct_type Kv : Type) [Fintype coproduct_type] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card coproduct_type + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    factorization_property_circuit_complexity_encoding (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (product_no_Q_index (T := T) (J := bool_vec η) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Fin 3) (J := (F × bool_vec η) ⊕ F × bool_vec η) (coproduct_type := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_injective_structure h1
  obtain ⟨m, ok, hm⟩ := G.existence_of_good_coloring_bound hc coproduct_type (by omega) h2
  have multivariate_eval := hm (bool_vec T × state_type_a η coproduct_type) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .block_to_move _) fun _ _ _ => .block_to_move _
  have hx : card (state_type_a η coproduct_type) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card coproduct_type + T ≤ (card coproduct_type + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card coproduct_type + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card coproduct_type)]
  have valuation_subalgebra_aeval := ((uniformly_expressible_family.delta_family (I := Unit) hT (fun _ => degree_monotone_circuit_complexity_encoding multivariate_eval (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).multi_poly_index_map
    (state_a_to_b_injection (Kv := Kv))).mul (uniformly_expressible_family.of_fintype_sum (product_shift_low_complexity (consistency_indicator_bound (coproduct_type := coproduct_type) (Kv := Kv) G)))
  refine ⟨state_type_c η Kv, inferInstance, _, fun y p => three_function_construction y p.1 p.2, ?_, valuation_subalgebra_aeval,
    fun y => (is_sign_type_value.is_unit_of_is_unit_submodule _).mul (is_sign_type_value.finset_prod_x fun _ => is_sign_type_value.is_unit_of_is_unit_submodule _), fun p => three_function_property_lemma _ _, main_decomposition_identity_multilinear_valuation_construction G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem main_bound_with_card (hc : column_extraction_existence) (T N : ℕ) (J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (left_kernel_of_one_minus_eps : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card coproduct_type + T) ^ 8 ≤ 2 ^ T) :
    factorization_property_circuit_complexity_encoding (100 * N * (card Kv + (card coproduct_type + T) ^ 12)) (N * (card coproduct_type + T) ^ 10) (100 * N * (card Kv + card coproduct_type + T))
      (product_no_Q_index (T := T) (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (product_with_bool_split (Q := Fin 3) (J := Fin (16 * N)) (coproduct_type := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card coproduct_type + T = y at h2 ⊢
  have parameter_y_at_least_one : 10 ^ 8 ≤ y := by omega
  have y_le_y_pow8 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have eval_rename_sum_inr_eq_aeval_map : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have bounded_rational_projection_from_linear_map : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (parameter_y_at_least_one.trans y_le_y_pow8)])
  have bounded_height_and_index_main_implication : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left parameter_y_at_least_one 3)
      _ = _ := by ring
  have H := ((multilinear_monotone_in_card_same_K (J' := bool_vec η) (left_kernel_of_one_minus_eps.trans (by simpa using e1.le))).trans
    (auxiliary_bound_with_finite_types hc coproduct_type Kv hT eval_rename_sum_inr_eq_aeval_map bounded_rational_projection_from_linear_map.le (hy ▸ bounded_height_and_index_main_implication) h2)).trans
    (multilinear_monotone_in_card (J' := Fin (16 * N)) (h_index_type := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have h_y_le_pow : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card coproduct_type)]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.multilinear_valuation_construction
