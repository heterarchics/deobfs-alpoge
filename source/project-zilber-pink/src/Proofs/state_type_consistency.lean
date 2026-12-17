module
public import Proofs.multilinear_cardinality_bounds

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.close_to_complement
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

variable {T η : ℕ} {hensel_lift_structure Kv : Type}

abbrev state_type_c (η : ℕ) (Kv : Type) := (Bool × Bool × F × bool_vec η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev state_type_b (η : ℕ) (hensel_lift_structure Kv : Type) := bool_vec η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) ⊕ state_type_c η Kv
abbrev state_type_a (η : ℕ) (hensel_lift_structure : Type) := bool_vec η × (Bool ⊕ hensel_lift_structure) ⊕ Bool × (F × bool_vec η) × Option (Bool × Fin η)
def state_a_to_b_injection : state_type_a η hensel_lift_structure → state_type_b η hensel_lift_structure Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def three_function_construction (x : state_type_b η hensel_lift_structure Kv → F) : Fin 3 → ((F × bool_vec η) ⊕ F × bool_vec η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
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

private lemma cond_apply_preserves_property {ι : Type} {c : Prop} [Decidable c] {f g : (ι → F) → F} (hf : depends_on_single_coord f) (hg : depends_on_single_coord g) :
    depends_on_single_coord fun x => if c then f x else g x := by
  by_cases h : c <;> simpa [h]

lemma bilinear_map_satisfies_property (q p) : depends_on_single_coord fun x : state_type_b η hensel_lift_structure Kv → F => three_function_construction x q p := by
  have : Nonempty (state_type_b η hensel_lift_structure Kv) := ⟨.inl (0, .inl (.inl true))⟩
  fin_cases q <;> refine multilinear_composition_preserves_complexity (fun n => ?_) (fun n => ?_) (fun n k => ?_) (fun n k => ?_) p <;>
    rcases n with n | n <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
    first
    | exact depends_on_single_coord.projection_2 _
    | exact depends_on_single_coord.const _
    | exact cond_apply_preserves_property (depends_on_single_coord.projection_2 _) (depends_on_single_coord.const _)
    | (cases k <;> first | exact depends_on_single_coord.projection_2 _ | exact depends_on_single_coord.const _)

variable [Fintype hensel_lift_structure] [Fintype Kv]

def product_lattice_type (G : main_structure_unitary_approximation_setup T η) (y : bool_vec T × state_type_b η hensel_lift_structure Kv → F) : Prop := ∀ (s : Bool) (n : F × bool_vec η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.coprimality_of_Z_up s n.2, .inr ((s, false, n), r))

lemma evaluation_bound_with_exponential (G : main_structure_unitary_approximation_setup T η) :
    expressible_by_small_circuit (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : bool_vec T × state_type_b η hensel_lift_structure Kv → F => lift_equiv (product_lattice_type G y) := by
  have h (j : Bool × F × bool_vec η) := conjunction_measure_additive
    (universal_quantifier_measure_bound fun k : Kv => measurable_ternary_op (depends_on_single_coord.projection_2 (ι := bool_vec T × state_type_b η hensel_lift_structure Kv) (0, .inr ((j.1, false, j.2), .inl none)))
      (depends_on_single_coord.projection_2 (0, .inr ((j.1, false, j.2), .inr k))) (depends_on_single_coord.projection_2 (0, .inr ((j.1, false, j.2), .inl none)))
      fun a b _ => a ≠ 1 → b = 0)
    (universal_quantifier_measure_bound fun r : Option (Bool × Fin η) ⊕ Kv =>
      measurable_ternary_op (depends_on_single_coord.projection_2 (ι := bool_vec T × state_type_b η hensel_lift_structure Kv) (0, .inr ((j.1, true, j.2), r)))
        (depends_on_single_coord.projection_2 (G.coprimality_of_Z_up j.1 j.2.2, .inr ((j.1, false, j.2), r))) (depends_on_single_coord.projection_2 (0, .inr ((j.1, true, j.2), r)))
        fun a b _ => a = b)
  refine (universal_quantifier_measure_bound h).mono (le_of_eq ?_) fun y => ?_
  · simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, ZMod.card]
    ring
  · simp only [product_lattice_type, Prod.forall]

lemma multilinear_decomposition_identity (G : main_structure_unitary_approximation_setup T η) (m : (linear_independence_degree_bound_pair_type T η → Bool ⊕ hensel_lift_structure → F) → Bool → linear_independence_degree_bound_pair_type T η → bool_vec η) (ok : ∀ c, mf_truncation c → G.base_change_data c (m c))
    (x : bool_vec T → bool_vec η × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F) : product_no_Q_index x = ∑ u : bool_vec T → state_type_c η Kv → F,
      (lift_equiv ((fun s (p : almost_complex_lattice_automorphic T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.color_weight_function (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          mf_truncation fun (j : linear_independence_degree_bound_pair_type T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, lift_equiv (product_lattice_type G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      product_with_bool_split fun g p => three_function_construction (Sum.elim (x g) (u g)) p.1 p.2 := by
  rw [product_no_Q_index, cocore_extend_decomposition]
  simp only [product_with_bool_split, Fin.prod_univ_three, three_function_construction, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, commuting_identity, indicator_prod_eq_forall, ← truth_value_conjunction_multiplicative, Sum.elim_inl, Sum.elim_inr]
  let c : linear_independence_degree_bound_pair_type T η → Bool ⊕ hensel_lift_structure → F := fun j t => x j.1 (j.2, .inl t)
  let v : linear_independence_degree_bound_pair_type T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → almost_complex_lattice_automorphic T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.color_weight_function c (m c) s p) (map_submodule_by_linear (group_action_on_matroid c) (G.build_triple c (m c) s) v p)
  let u₀ : bool_vec T → state_type_c η Kv → F := fun g q =>
    cond q.1.2.1 (G.extend_function_with_shift q.1.1 (full q.1.1) g q.1.2.2) (full q.1.1 (g, q.1.2.2)) q.2
  refine (h_sum_indicator_eq.indicator_delta_left u₀ fun u => ?_).symm
  constructor
  · rintro ⟨⟨⟨h_pair_6, h_val_lt_one_6⟩, hw⟩, hp⟩
    have hc : ∀ s g n t, u g ((s, false, n), .inl t) = G.color_weight_function c (m c) s (g, n) t := fun s g n t =>
      congrFun (congrFun (congrFun h_pair_6 s) (g, n)) t
    have hr : ∀ s g n r, u g ((s, true, n), r) = u (g + G.coprimality_of_Z_up s n.2) ((s, false, n), r) := fun s g n r => by
      simpa only [add_zero, Sum.elim_inr] using (hw g s n).2 r
    have h0 : ∀ s g n k, G.color_weight_function c (m c) s (g, n) none ≠ 1 → u g ((s, false, n), .inr k) = 0 := fun s g n k h => by
      have := (hw g s n).1 k
      simp only [add_zero, Sum.elim_inr, hc] at this
      exact this h
    have key := (main_structure_unitary_approximation_setup.step_function_characterization_conditional_midpoint_protocol h_val_lt_one_6 (ok c h_val_lt_one_6) v fun s p k => u p.1 ((s, false, p.2), .inr k)).1
      ⟨fun s p h => funext fun k => h0 s p.1 p.2 k h, fun g => ?_, fun g => ?_, fun g => ?_⟩
    rotate_left
    · have := (hp g).1.1
      simp only [hc] at this
      exact this
    · have := (hp g).1.2
      simp only [hr, hc] at this
      exact this
    · have := (hp g).2
      simp only [hr, hc] at this
      exact this
    refine ⟨funext fun g => funext fun q => ?_, h_val_lt_one_6, key.2⟩
    obtain ⟨⟨s, b, n⟩, r⟩ := q
    have e : ∀ g, u g ((s, false, n), r) = full s (g, n) r := fun g => by
      rcases r with t | k
      · exact hc s g n t
      · exact congrFun (congrFun (key.1 s) (g, n)) k
    cases b
    · exact e g
    · rw [hr]
      exact e _
  · rintro ⟨rfl, h_val_lt_one_6, hmt⟩
    obtain ⟨h0, h1, h2, h3⟩ :=
      (main_structure_unitary_approximation_setup.step_function_characterization_conditional_midpoint_protocol h_val_lt_one_6 (ok c h_val_lt_one_6) v fun s => map_submodule_by_linear (group_action_on_matroid c) (G.build_triple c (m c) s) v).2 ⟨fun _ => rfl, hmt⟩
    refine ⟨⟨⟨rfl, h_val_lt_one_6⟩, fun g s n => ⟨fun k h => ?_, fun r => ?_⟩⟩, fun g => ⟨⟨h1 g, h2 g⟩, h3 g⟩⟩
    · simp only [add_zero, Sum.elim_inr] at h ⊢
      exact congrFun (h0 s (g, n) h) k
    · simp only [add_zero, Sum.elim_inr]
      rfl

lemma complexity_bound_via_parameters_multilinear_valuation_construction (hc : column_extraction_existence) (hensel_lift_structure Kv : Type) [Fintype hensel_lift_structure] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card hensel_lift_structure + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    decomposition_property_circuit_complexity_encoding_4 (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (product_no_Q_index (T := T) (J := bool_vec η) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (product_with_bool_split (Q := Fin 3) (J := (F × bool_vec η) ⊕ F × bool_vec η) (hensel_lift_structure := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := nonempty_configuration_type h1
  obtain ⟨m, hm, hpc⟩ := G.main_existence_with_adversary hc hensel_lift_structure (by omega) h2
  have hy : card hensel_lift_structure + T ≤ (card hensel_lift_structure + T) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hK : card (state_type_a η hensel_lift_structure) < x := calc
    card (state_type_a η hensel_lift_structure) = 2 ^ η * (2 + card hensel_lift_structure + 4 * (2 * η + 1)) := by
      simp [state_type_a, Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
      ring
    _ ≤ 2 ^ η * (15 * (card hensel_lift_structure + T)) := Nat.mul_le_mul_left _ (by omega)
    _ < 2 ^ η * (10 ^ 16 * (card hensel_lift_structure + T) ^ 5) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ hy)) (by positivity)
    _ = 10 ^ 16 * 2 ^ η * (card hensel_lift_structure + T) ^ 5 := by ring
    _ ≤ x := h3
  have hle : 10 ^ 16 * (2 ^ T * 2 ^ η) * (card hensel_lift_structure + T) ^ 5 ≤ x * 2 ^ T := by
    rw [show 10 ^ 16 * (2 ^ T * 2 ^ η) * (card hensel_lift_structure + T) ^ 5 = 2 ^ T * (10 ^ 16 * 2 ^ η * (card hensel_lift_structure + T) ^ 5) by ring,
      mul_comm x]
    exact Nat.mul_le_mul_left _ h3
  have h_pair_6 := hpc (bool_vec T × state_type_a η hensel_lift_structure) (fun z j t => z (j.1, .inl (j.2, t)))
    (fun z s p t => z (p.1, .inr (s, p.2, t))) (fun _ _ => depends_on_single_coord.projection_2 _) (fun _ _ _ => depends_on_single_coord.projection_2 _)
  refine ⟨state_type_c η Kv, inferInstance, fun y : bool_vec T → state_type_b η hensel_lift_structure Kv → F =>
      lift_equiv ((fun s (p : almost_complex_lattice_automorphic T η) t => y p.1 (.inr ((s, false, p.2), .inl t))) =
                 G.color_weight_function (fun j t => y j.1 (.inl (j.2, .inl t))) (m fun j t => y j.1 (.inl (j.2, .inl t))) ∧
        mf_truncation fun (j : linear_independence_degree_bound_pair_type T η) t => y j.1 (.inl (j.2, .inl t))) * ∏ g, lift_equiv (product_lattice_type G fun p => y (g + p.1) p.2),
    fun y p => three_function_construction y p.1 p.2, le_of_eq ?_, ?_, fun y => (is_sign_type_value.lift_equiv _).mul (is_sign_type_value.height_prod_le fun _ => is_sign_type_value.lift_equiv _),
    fun _ => bilinear_map_satisfies_property _ _, fun y => multilinear_decomposition_identity G m hm y⟩
  · simp [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_option]
    ring
  · exact ((uniformly_expressible_family.pair_bounded hT (fun _ => degree_monotone_circuit_complexity_encoding h_pair_6 hle) hK h4).project_all state_a_to_b_injection).mul (uniformly_expressible_family.of_exists_and_bound (approx_product_shift (evaluation_bound_with_exponential G)))

theorem complexity_bound_main (hc : column_extraction_existence) (T N : ℕ) (J hensel_lift_structure Kv : Type) [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (left_kernel_of_one_minus_eps : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card hensel_lift_structure + T) ^ 8 ≤ 2 ^ T) :
    decomposition_property_circuit_complexity_encoding_4 (100 * N * (card Kv + (card hensel_lift_structure + T) ^ 12)) (N * (card hensel_lift_structure + T) ^ 10) (100 * N * (card Kv + card hensel_lift_structure + T))
      (product_no_Q_index (T := T) (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (product_with_bool_split (Q := Fin 3) (J := Fin (16 * N)) (hensel_lift_structure := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := le_trans Nat.one_le_two_pow h1
  have h_pow_eq_k : 4 ≤ (card hensel_lift_structure + T) ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have hA1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hA2 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    omega
  have eta_le_one_2 : T / 2 + 1 ≤ Nat.log 2 N + 1 := by
    have := Nat.le_log_of_pow_le (by norm_num) h1
    omega
  have h_lift_solution : Nat.log 2 N + 1 < T := by
    have h4 : N * 4 ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ h_pow_eq_k) h2
    have e : 2 ^ T = 2 ^ (T - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : N ≠ 0) (show N < 2 ^ (T - 1) by omega)
    omega
  generalize Nat.log 2 N + 1 = η at hA1 hA2 eta_le_one_2 h_lift_solution
  set y := card hensel_lift_structure + T with hy
  have h_t_eq_s : T ≤ y := by omega
  have hx3 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 := calc
    10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
    _ = N * (2 * 10 ^ 16) * y ^ 5 := by ring
    _ ≤ N * y ^ 3 * y ^ 5 := by
      gcongr
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ^ 8 ≤ y) 3)
    _ = N * y ^ 8 := by ring
  refine decomposition_property_circuit_complexity_encoding_4.mono (((rank_monotone_in_index_size_variant ?_).trans (complexity_bound_via_parameters_multilinear_valuation_construction hc hensel_lift_structure Kv hT eta_le_one_2 h_lift_solution.le hx3 h2)).trans (rank_monotone_in_index_size ?_ ?_)) ?_ ?_ ?_
  · simp [ZMod.card]
    omega
  · simp [ZMod.card]
    omega
  · simp
    omega
  · have e1 : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := calc
      N * y ^ 8 * T ^ 4 ≤ N * y ^ 8 * y ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_t_eq_s 4)
      _ = N * y ^ 12 := by ring
    have e2 : 4 * 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 4 * (2 * N) * (2 * card Kv + 2 * T + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have g_inverse_lipschitz : N * T ≤ N * y ^ 12 := Nat.mul_le_mul_left _ (le_trans h_t_eq_s (Nat.le_self_pow (by norm_num) _))
    have eventually_property_c_at_top : N ≤ N * y ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  · simp only [zero_add, add_zero]
    calc N * y ^ 8 * T ^ 2 ≤ N * y ^ 8 * y ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_t_eq_s 2)
      _ = N * y ^ 10 := by ring
  · have bounded_height_and_index_main_implication : 8 * 2 ^ η * (2 * η + 1 + card Kv) ≤ 8 * (2 * N) * (2 * T + 1 + card Kv) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hA2) (by omega)
    have nonzero_weight_existence_main_implication_chains_2 : N ≤ N * T := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.close_to_complement
