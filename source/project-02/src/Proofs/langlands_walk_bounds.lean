import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.approx_construction_roundtrip_and_pairwise
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma sublist_of_filter (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (apply_swaps_along_list ε v l).2.Sublist l
  | _, [] => by simp [apply_swaps_along_list]
  | v, i :: l => by
    unfold apply_swaps_along_list
    split_ifs
    · exact (sublist_of_filter ε _ l).cons_cons i
    · exact (sublist_of_filter ε v l).cons i

private lemma roundtrip_inverse (hN : rigidity_property) (g : Order.involution_group d) : valuation_compatibility_lattice_reduction_main (approx_construction g) ∧ product_eval (approx_construction g) = g :=
  Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = g) (hN d g).exists

private lemma roundtrip_left_inverse (hN : rigidity_property) {g : Order.involution_group d} {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) (hw : product_eval l = g) :
    approx_construction g = l :=
  (hN d g).unique (roundtrip_inverse hN g) ⟨hl, hw⟩

private lemma pairwise_distance_eq_one {a b : Fin d} (h : a < b) : borel_step (some a) (some b) = 1 := by
  simp only [borel_step]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma pairwise_length_identity : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → list_sign_sum l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [list_sign_sum]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := pairwise_length_identity (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [list_sign_sum, List.length_cons] at ih ⊢
    rw [pairwise_distance_eq_one hab]
    push_cast at ih ⊢
    omega

private lemma pairwise_construction (hN : rigidity_property) (hW : cocycle_action_axioms) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (approx_construction (minimal_poly_product ε w (involution_of_finset S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (sublist_of_filter ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have h_deriv_formula : minimal_poly_product ε w (involution_of_finset S) = product_eval (apply_swaps_along_list ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [h_deriv_formula, roundtrip_left_inverse hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem sum_length_equals_2n_minus_2 (hN : rigidity_property) (hB : tower_solution) (hW : cocycle_action_axioms) (hBC : length_formula_axioms)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (valuation_bound_submodule_2 : 0 < N) (h1 : minimal_poly_product ε v (involution_of_finset S ^ N) = 1)
    (exists_orthogonal_nilpotent_element : ∀ j, 0 < j → j < N → minimal_poly_product ε v (involution_of_finset S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((approx_construction (minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ j)) (involution_of_finset S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, minimal_poly_product ε w (g * h) = minimal_poly_product ε w g * minimal_poly_product ε (transport_vertex ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have approx_construction_empty : approx_construction (1 : Order.involution_group (d + 2)) = [] := roundtrip_left_inverse hN (by simp [valuation_compatibility_lattice_reduction_main]) (by simp [product_eval])
  have hlen : ∀ w, minimal_poly_product ε w (involution_of_finset S) ≠ 1 →
      involution_weight (minimal_poly_product ε w (involution_of_finset S)) = ((approx_construction (minimal_poly_product ε w (involution_of_finset S))).length : ℤ) - 1 := by
    intro w hw
    have kernel_nonzero : approx_construction (minimal_poly_product ε w (involution_of_finset S)) ≠ [] := by
      intro h
      apply hw
      rw [← (roundtrip_inverse hN (minimal_poly_product ε w (involution_of_finset S))).2, h]
      simp [product_eval]
    have := pairwise_length_identity _ (pairwise_construction hN hW ε S w) kernel_nonzero
    show list_sign_sum (approx_construction _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, approx_construction_empty]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact exists_orthogonal_nilpotent_element j (by omega) (by omega))
    have hsplit : minimal_poly_product ε v (involution_of_finset S ^ (n + 1 + 1)) =
        minimal_poly_product ε v (involution_of_finset S ^ (n + 1)) * minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ (n + 1))) (involution_of_finset S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have kernel_nonzero : minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ (n + 1))) (involution_of_finset S) ≠ 1 := by
      intro h
      exact exists_orthogonal_nilpotent_element (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ kernel_nonzero] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.approx_construction_roundtrip_and_pairwise
