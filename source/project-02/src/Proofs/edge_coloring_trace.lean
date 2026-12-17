import Proofs.cocycle_artin_hasse

open bounded_height_framework.height_bound_conjectures_2.Order

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

private theorem fixes_not_in_pair {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    rmk_dual e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [rmk_dual, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem down_down_id {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : rmk_dual e (rmk_dual e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [rmk_dual, Sym2.lift_mk]

private theorem trace_length_cons_step {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (apply_swaps_along_list ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (apply_swaps_along_list ε (rmk_dual (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [apply_swaps_along_list, h, Nat.add_comm]
  · simp [apply_swaps_along_list, h, fixes_not_in_pair _ _ h]

private theorem sublist_of_filter {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (apply_swaps_along_list ε v l).2.Sublist l
  | [], v => by simp [apply_swaps_along_list]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [apply_swaps_along_list, h, ite_true]
      exact (sublist_of_filter ε l _).cons_cons i
    · simp only [apply_swaps_along_list, h, ite_false]
      exact (sublist_of_filter ε l v).cons i

private theorem trace_length_sum_formula {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, rmk_dual (ε i) v ∈ A) →
      ∑ v ∈ A, (apply_swaps_along_list ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [apply_swaps_along_list]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, rmk_dual (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, rmk_dual (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (apply_swaps_along_list ε (rmk_dual (ε i) v) l).2.length = ∑ v ∈ A, (apply_swaps_along_list ε v l).2.length :=
      Finset.sum_nbij' (fun v => rmk_dual (ε i) v) (fun v => rmk_dual (ε i) v) hi hi
        (fun v _ => down_down_id _ v) (fun v _ => down_down_id _ v) (fun _ _ => rfl)
    simp only [trace_length_cons_step, Finset.sum_add_distrib, hsum, trace_length_sum_formula ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem non_diag_sym2_card {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, rmk_dual e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [rmk_dual, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [rmk_dual, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, frame_derivative_formula, h_valuation_bound_20⟩ := h
      have h_44 : p ∈ A := by
        rcases Sym2.mem_iff.1 h_valuation_bound_20 with rfl | rfl
        · exact frame_derivative_formula
        · exact hq frame_derivative_formula
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h_44, Or.inl rfl⟩
          · exact ⟨hp h_44, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v frame_derivative_formula => h v frame_derivative_formula

private theorem inverse_roundtrip {d : ℕ} (normalForm : rigidity_property) (l : List (Fin d)) (hl : valuation_compatibility_lattice_reduction_main l) : approx_construction (product_eval l) = l := by
  have hex : ∃ l', valuation_compatibility_lattice_reduction_main l' ∧ product_eval l' = product_eval l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (product_eval l)).unique hspec ⟨hl, rfl⟩

private theorem fin_range_filter_sum_eq_finset_sum {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem encode_finset_to_list (normalForm : rigidity_property) {d : ℕ} (S : Finset (Fin d)) :
    approx_construction (involution_of_finset S) = (List.finRange d).filter (· ∈ S) :=
  inverse_roundtrip normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem pairwise_list_length_minus_one {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → list_sign_sum l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [list_sign_sum]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have reduce_polynomial_identity_to_S : borel_step (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [list_sign_sum, reduce_polynomial_identity_to_S, pairwise_list_length_minus_one (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem orbit_involution_weight_equals_length_minus_one (normalForm : rigidity_property) (branch : tower_solution) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : minimal_poly_product ε v (involution_of_finset S) ≠ 1) :
    involution_weight (minimal_poly_product ε v (involution_of_finset S)) = ((approx_construction (minimal_poly_product ε v (involution_of_finset S))).length : ℤ) - 1 := by
  have h_tau_eq : ((apply_swaps_along_list ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (sublist_of_filter ε _ v)
  have h_deriv_formula : minimal_poly_product ε v (involution_of_finset S) = product_eval (apply_swaps_along_list ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [minimal_poly_product, encode_finset_to_list normalForm]
  have kernel_nonzero : (apply_swaps_along_list ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [h_deriv_formula, h0]; rfl)
  rw [h_deriv_formula, inverse_roundtrip normalForm _ (h_tau_eq.imp ne_of_lt).isChain, (branch d).1 _ (h_tau_eq.imp ne_of_lt).isChain]
  exact pairwise_list_length_minus_one _ h_tau_eq kernel_nonzero

private theorem mem_cocycle_weight_difference_2 {d : ℕ} (S : Finset (Fin d)) : involution_of_finset S ∈ sub_2 S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem action_power_fixed_point_nat (vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) (v : V) (j : ℕ)
    (h : minimal_poly_product ε (transport_vertex ε v g) (g ^ j) = 1) : minimal_poly_product ε v (g ^ j) = 1 := by
  have hW := vanishing_ideal_implies_cocycle_axioms_2 d V ε
  have hmul : ∀ u a b, transport_vertex ε u (a * b) = transport_vertex ε (transport_vertex ε u a) b ∧
      minimal_poly_product ε u (a * b) = minimal_poly_product ε u a * minimal_poly_product ε (transport_vertex ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have h_rk_apply : ∀ u, transport_vertex ε (transport_vertex ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : transport_vertex ε (transport_vertex ε v g) (g ^ j) = transport_vertex ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have multi_index_state_construction : transport_vertex ε (transport_vertex ε v (g ^ j)) g = transport_vertex ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have frame_derivative_formula : transport_vertex ε v (g ^ j) = v := by
    rw [← h_rk_apply (transport_vertex ε v (g ^ j)), multi_index_state_construction, h_rk_apply]
  have h1 : minimal_poly_product ε v (g ^ (j + 1)) = minimal_poly_product ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : minimal_poly_product ε v (g ^ (j + 1)) = minimal_poly_product ε v (g ^ j) * minimal_poly_product ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, frame_derivative_formula]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem orbit_length_sum_formula (normalForm : rigidity_property) (branch : tower_solution) (vanishing_ideal_implies_cocycle_axioms_2 : cocycle_action_axioms) (least : height_and_divisor_axioms)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), minimal_poly_product ε v (involution_of_finset S ^ j) ≠ 1) →
      involution_weight (minimal_poly_product ε v (involution_of_finset S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((approx_construction (minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ j)) (involution_of_finset S))).length : ℤ) - 2 * n - 1 := by
  have hW := vanishing_ideal_implies_cocycle_axioms_2 d V ε
  have hmul : ∀ u a b, transport_vertex ε u (a * b) = transport_vertex ε (transport_vertex ε u a) b ∧
      minimal_poly_product ε u (a * b) = minimal_poly_product ε u a * minimal_poly_product ε (transport_vertex ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v kernel_nonzero
    have h1 := kernel_nonzero 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact orbit_involution_weight_equals_length_minus_one normalForm branch ε S v h1
  | succ n ih =>
    intro v kernel_nonzero
    set c := involution_of_finset S with hc
    set w := transport_vertex ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), minimal_poly_product ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      kernel_nonzero j ⟨hj.1, by have := hj.2; omega⟩ (action_power_fixed_point_nat vanishing_ideal_implies_cocycle_axioms_2 ε c v j h0)
    have hP : minimal_poly_product ε v (c ^ (n + 1 + 1)) = minimal_poly_product ε v c * minimal_poly_product ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : minimal_poly_product ε v (c ^ (n + 1 + 1)) ≠ minimal_poly_product ε v c := by
      intro h
      rw [hP] at h
      exact kernel_nonzero (n + 1) ⟨by omega, by omega⟩
        (action_power_fixed_point_nat vanishing_ideal_implies_cocycle_axioms_2 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (mem_cocycle_weight_difference_2 S) _)
      (kernel_nonzero (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [group_weight_difference, hP, inv_mul_cancel_left] at hl
    have h1 := kernel_nonzero 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := orbit_involution_weight_equals_length_minus_one normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((approx_construction (minimal_poly_product ε (transport_vertex ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((approx_construction (minimal_poly_product ε (transport_vertex ε w (c ^ j)) c)).length : ℤ) +
          ((approx_construction (minimal_poly_product ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem trace_sum_equals_twice_incidence (normalForm : rigidity_property) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, rmk_dual (ε i) v ∈ A) :
    ∑ v ∈ A, (approx_construction (minimal_poly_product ε v (involution_of_finset S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have pairwise_lt_x : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have approx_construction_eq_l : approx_construction (involution_of_finset S) = L := inverse_roundtrip normalForm L (pairwise_lt_x.imp ne_of_lt).isChain
  have bounded_integer_matrix_span : ∀ v, approx_construction (minimal_poly_product ε v (involution_of_finset S)) = (apply_swaps_along_list ε v L).2 := fun v => by
    rw [minimal_poly_product, approx_construction_eq_l]
    exact inverse_roundtrip normalForm _ (((pairwise_lt_x.sublist (sublist_of_filter ε L v)).imp ne_of_lt).isChain)
  have a_jl_decomposition : ∀ i ∈ L, ∀ v ∈ A, rmk_dual (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [bounded_integer_matrix_span]
  rw [trace_length_sum_formula ε A L a_jl_decomposition, hL, fin_range_filter_sum_eq_finset_sum,
    Finset.sum_congr rfl fun i _ => non_diag_sym2_card (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem main_theorem_statement_group_cocycle_and_valuation_axioms : prop_chain_to_q := by
  intro normalForm branch vanishing_ideal_implies_cocycle_axioms_2 least d V _ _ ε S
  exact ⟨fun v n kernel_nonzero => orbit_length_sum_formula normalForm branch vanishing_ideal_implies_cocycle_axioms_2 least ε S n v kernel_nonzero,
    fun hε A hA => trace_sum_equals_twice_incidence normalForm ε S hε A hA⟩

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
