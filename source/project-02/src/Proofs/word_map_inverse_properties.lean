import Proofs.cocycle_artin_hasse
import Proofs.swap_involution
import Proofs.generator_inversion_lemmas

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma gen_is_involution_order_weight_and_properties (i : Fin d) : gen i * gen i = (1 : Order.involution_group d) := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma gen_inverse_eq_gen (i : Fin d) : (gen i)⁻¹ = (gen i : Order.involution_group d) :=
  inv_eq_of_mul_eq_one_left (gen_is_involution_order_weight_and_properties i)

private lemma reverse_inverse (l : List (Fin d)) : product_eval l.reverse = (product_eval l)⁻¹ := by
  rw [product_eval, product_eval, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, gen_inverse_eq_gen]

private lemma reverse_preserved {l : List (Fin d)} (h : valuation_compatibility_lattice_reduction_main l) : valuation_compatibility_lattice_reduction_main l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma roundtrip_inverse (hN : rigidity_property) (g : Order.involution_group d) : valuation_compatibility_lattice_reduction_main (approx_construction g) ∧ product_eval (approx_construction g) = g :=
  Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = g) (hN d g).exists

private lemma roundtrip_left_inverse (hN : rigidity_property) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) {g : Order.involution_group d}
    (h : product_eval l = g) : approx_construction g = l :=
  (hN d g).unique (roundtrip_inverse hN g) ⟨hl, h⟩

private lemma word_map_of_inverse_is_reverse (hN : rigidity_property) (g : Order.involution_group d) : approx_construction g⁻¹ = (approx_construction g).reverse :=
  roundtrip_left_inverse hN (reverse_preserved (roundtrip_inverse hN g).1) (by rw [reverse_inverse, (roundtrip_inverse hN g).2])

private lemma truncated_word_length_bound (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (apply_swaps_along_list ε v l).2.length ≤ l.length := by
  induction l generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons i l ih =>
    rw [apply_swaps_along_list]
    split_ifs
    · simpa using ih _
    · exact (ih v).trans (Nat.le_succ _)

private lemma head_of_cons_in_sym2 (ε : Fin d → Sym2 V) (v : V) (i : Fin d) (l : List (Fin d))
    (h : (apply_swaps_along_list ε v (i :: l)).2 = i :: l) : v ∈ ε i := by
  by_contra frame_derivative_formula
  have hl := truncated_word_length_bound ε v l
  rw [apply_swaps_along_list, ite_eq_right frame_derivative_formula] at h
  have := congrArg List.length h
  simp at this
  omega

private theorem path_endpoint_membership (hN : rigidity_property) (hW : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (v : V) (g : Order.involution_group (d + 2)) (hg : g ∈ sub_2 S) :
    (∀ i, (approx_construction (minimal_poly_product ε v g)).head? = some i → v ∈ ε i) ∧
    (∀ i, (approx_construction (minimal_poly_product ε v g)).getLast? = some i → transport_vertex ε v g ∈ ε i) ∧ ∀ i ∈ approx_construction (minimal_poly_product ε v g), i ∈ S := by
  have head : ∀ (w : V) (k : Order.involution_group (d + 2)) i, (approx_construction (minimal_poly_product ε w k)).head? = some i → w ∈ ε i := by
    intro w k i hi
    have hk := ((hW d V ε w).2.2.2.2 k).2.2.2.1
    cases h : approx_construction (minimal_poly_product ε w k) with
    | nil => simp [h] at hi
    | cons j l =>
      rw [h] at hi hk
      simp only [List.head?_cons, Option.some.injEq] at hi
      subst hi
      exact head_of_cons_in_sym2 ε w j l hk
  refine ⟨head v g, ?_, ?_⟩
  · intro i hi
    have hmul := ((hW d V ε v).2.2.2.2 g).1 g⁻¹
    rw [mul_inv_cancel, (hW d V ε v).2.1, (hW d V ε v).2.2.1] at hmul
    have hinv : minimal_poly_product ε (transport_vertex ε v g) g⁻¹ = (minimal_poly_product ε v g)⁻¹ := eq_inv_of_mul_eq_one_right hmul.2.symm
    apply head (transport_vertex ε v g) g⁻¹ i
    rw [hinv, word_map_of_inverse_is_reverse hN, List.head?_reverse]
    exact hi
  · intro i hi
    have h1 := ((hW d V ε v).2.2.2.2 g).2.2.2.2.2 S hg
    exact (((hW d V ε v).2.2.2.2 (minimal_poly_product ε v g)).2.2.2.2.2 S h1.1).2 i hi

theorem main_theorem_chain_to_e : prop_chain_to_e := by
  intro hN hB hS hW d V _ _ ε a b φ ε' hφ h1 h2
  refine ⟨fun w => if w ∈ ε b ∧ w ∉ ε a then -1 else 0, fun v g hg => ?_⟩
  obtain ⟨h_offset_bound, h_deriv_formula⟩ := smooth_approximation_tools_2.generator_swap_laws.generator_involution_and_sym2_swap.coboundary_transform_explicit_correction hW ε ε' a b φ hφ h1 h2 v g hg
  refine ⟨h_offset_bound, ?_⟩
  rw [h_deriv_formula]
  obtain ⟨hhead, hlast, tuple_product_eq⟩ := path_endpoint_membership hN hW ε {a, b} v g hg
  have h_index_eq_ab : ∀ i ∈ approx_construction (minimal_poly_product ε v g), i = a ∨ i = b := fun i hi => by simpa using tuple_product_eq i hi
  obtain ⟨D2, ring_hom_valuation_descend, D1⟩ := smooth_approximation_tools_2.generator_swap_laws.generator_list_product_and_swap_index.word_length_change_under_automorphism hN hB φ hφ (minimal_poly_product ε v g) h_index_eq_ab
  by_cases hx : minimal_poly_product ε v g = 1
  · have hw : transport_vertex ε v g = v := by
      have := ((hW d V ε v).2.2.2.2 g).2.1
      rw [hx, (hW d V ε v).2.1] at this
      exact this.symm
    rw [hx, hw, map_one, mul_one]
    split_ifs <;> simp [gen_inverse_eq_gen, gen_is_involution_order_weight_and_properties]
  have kernel_nonzero : approx_construction (minimal_poly_product ε v g) ≠ [] := by
    intro h
    apply hx
    rw [← (roundtrip_inverse hN (minimal_poly_product ε v g)).2, h]
    rfl
  have first_map_eq : v ∉ ε a → (approx_construction (minimal_poly_product ε v g)).head? = some b := by
    intro hva
    rcases hi : (approx_construction (minimal_poly_product ε v g)).head? with _ | i
    · exact absurd (List.head?_eq_none_iff.1 hi) kernel_nonzero
    · rcases h_index_eq_ab i (List.mem_of_mem_head? hi) with rfl | rfl
      · exact absurd (hhead _ hi) hva
      · rfl
  have h_aux_7 : transport_vertex ε v g ∉ ε a → (approx_construction (minimal_poly_product ε v g)).getLast? = some b := by
    intro hwa
    rcases hi : (approx_construction (minimal_poly_product ε v g)).getLast? with _ | i
    · exact absurd (List.getLast?_eq_none_iff.1 hi) kernel_nonzero
    · rcases h_index_eq_ab i (List.mem_of_mem_getLast? hi) with rfl | rfl
      · exact absurd (hlast _ hi) hwa
      · rfl
  by_cases frame_derivative_formula : v ∈ ε b ∧ v ∉ ε a <;> by_cases hw : transport_vertex ε v g ∈ ε b ∧ transport_vertex ε v g ∉ ε a
  · obtain ⟨hw1, exists_lift_with_decomposition⟩ := D1 (first_map_eq frame_derivative_formula.2) (h_aux_7 hw.2)
    simp only [ite_eq_left frame_derivative_formula, ite_eq_left hw, gen_inverse_eq_gen]
    exact ⟨⟨fun h => absurd h exists_lift_with_decomposition, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, exists_lift_with_decomposition⟩ := D2 (first_map_eq frame_derivative_formula.2)
    simp only [ite_eq_left frame_derivative_formula, ite_eq_right hw, gen_inverse_eq_gen, mul_one]
    exact ⟨⟨fun h => absurd h exists_lift_with_decomposition, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · obtain ⟨hw1, exists_lift_with_decomposition⟩ := ring_hom_valuation_descend (h_aux_7 hw.2)
    simp only [ite_eq_right frame_derivative_formula, ite_eq_left hw, inv_one, one_mul]
    exact ⟨⟨fun h => absurd h exists_lift_with_decomposition, fun h => absurd h hx⟩, by rw [hw1]; ring⟩
  · simp only [ite_eq_right frame_derivative_formula, ite_eq_right hw, inv_one, one_mul, mul_one]
    exact ⟨MulEquiv.map_eq_one_iff φ, by rw [hS _ a b φ hφ]; ring⟩

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
