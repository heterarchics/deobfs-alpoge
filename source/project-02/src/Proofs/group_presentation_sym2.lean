import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem gen_is_involution_order_weight_and_properties (i : Fin d) : gen i * gen i = (1 : involution_group d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem gen_inverse_eq_gen (i : Fin d) : (gen i)⁻¹ = (gen i : involution_group d) :=
  inv_eq_of_mul_eq_one_right (gen_is_involution_order_weight_and_properties i)

private theorem list_prod_cons (i : Fin d) (l : List (Fin d)) : product_eval (i :: l) = gen i * product_eval l := by
  simp [product_eval]

private theorem list_prod_append (l m : List (Fin d)) : product_eval (l ++ m) = product_eval l * product_eval m := by
  simp [product_eval]

private theorem reverse_inverse (l : List (Fin d)) : product_eval l.reverse = (product_eval l)⁻¹ := by
  induction l with
  | nil => simp [product_eval]
  | cons i l ih =>
    rw [List.reverse_cons, list_prod_append, ih, list_prod_cons i l, mul_inv_rev, gen_inverse_eq_gen]
    simp [product_eval]

private theorem sym2_sq_eq_one (e : Sym2 V) : rmk_dual e * rmk_dual e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [rmk_dual, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem fixes_not_in_pair {e : Sym2 V} {v : V} (h : v ∉ e) : rmk_dual e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [rmk_dual, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem mem_iff_mem_x (e : Sym2 V) (v : V) : rmk_dual e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [rmk_dual, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def gen_if_mem (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : involution_group d := if v ∈ ε i then gen i else 1

private def borel_step (ε : Fin d → Sym2 V) (i : Fin d) (x : V × involution_group d) : V × involution_group d :=
  (rmk_dual (ε i) x.1, x.2 * gen_if_mem ε i x.1)

private theorem swap_map_involutive (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (borel_step ε i) := by
  rintro ⟨v, w⟩
  have h1 : rmk_dual (ε i) (rmk_dual (ε i) v) = v := by
    rw [← Perm.mul_apply, sym2_sq_eq_one, Perm.one_apply]
  have h2 : gen_if_mem ε i (rmk_dual (ε i) v) = gen_if_mem ε i v := by
    simp only [gen_if_mem, mem_iff_mem_x]
  have h3 : gen_if_mem ε i v * gen_if_mem ε i v = 1 := by
    unfold gen_if_mem
    split_ifs <;> simp [gen_is_involution_order_weight_and_properties]
  show (rmk_dual (ε i) (rmk_dual (ε i) v), w * gen_if_mem ε i v * gen_if_mem ε i (rmk_dual (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def swap_perm_from_involutive_borel_step (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × involution_group d) :=
  Function.Involutive.toPerm (borel_step ε i) (swap_map_involutive ε i)

private theorem swap_perm_sq_eq_one (ε : Fin d → Sym2 V) (i : Fin d) : swap_perm_from_involutive_borel_step ε i * swap_perm_from_involutive_borel_step ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact swap_map_involutive ε i x

private def presented_group_hom_to_perm (ε : Fin d → Sym2 V) : involution_group d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (rmk_dual (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, sym2_sq_eq_one, op_one])

private def presented_group_hom_to_swap_perm (ε : Fin d → Sym2 V) : involution_group d →* (Perm (V × involution_group d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (swap_perm_from_involutive_borel_step ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, swap_perm_sq_eq_one, op_one])

private theorem presented_group_hom_gen_maps_to_transposition (ε : Fin d → Sym2 V) (i : Fin d) : presented_group_hom_to_perm ε (gen i) = op (rmk_dual (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem presented_group_hom_gen_maps_to_swap (ε : Fin d → Sym2 V) (i : Fin d) : presented_group_hom_to_swap_perm ε (gen i) = op (swap_perm_from_involutive_borel_step ε i) :=
  PresentedGroup.toGroup.of _

private theorem perm_rep_action_on_element (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (presented_group_hom_to_perm ε (product_eval l)).unop v = (apply_swaps_along_list ε v l).1 := by
  induction l generalizing v with
  | nil => simp [product_eval, apply_swaps_along_list]
  | cons i l ih =>
    rw [list_prod_cons, map_mul, unop_mul, Perm.mul_apply, presented_group_hom_gen_maps_to_transposition, unop_op, ih]
    by_cases frame_derivative_formula : v ∈ ε i
    · simp [apply_swaps_along_list, frame_derivative_formula]
    · simp [apply_swaps_along_list, frame_derivative_formula, fixes_not_in_pair frame_derivative_formula]

private theorem swap_perm_rep_action_on_pair (ε : Fin d → Sym2 V) (v : V) (w : involution_group d) (l : List (Fin d)) :
    (presented_group_hom_to_swap_perm ε (product_eval l)).unop (v, w) = ((apply_swaps_along_list ε v l).1, w * product_eval (apply_swaps_along_list ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [product_eval, apply_swaps_along_list]
  | cons i l ih =>
    rw [list_prod_cons, map_mul, unop_mul, Perm.mul_apply, presented_group_hom_gen_maps_to_swap, unop_op]
    show (presented_group_hom_to_swap_perm ε (product_eval l)).unop (rmk_dual (ε i) v, w * gen_if_mem ε i v) = _
    rw [ih]
    by_cases frame_derivative_formula : v ∈ ε i
    · simp [apply_swaps_along_list, frame_derivative_formula, gen_if_mem, list_prod_cons, mul_assoc]
    · simp [apply_swaps_along_list, frame_derivative_formula, gen_if_mem, fixes_not_in_pair frame_derivative_formula]

private theorem sublist_of_filter (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (apply_swaps_along_list ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons i l ih =>
    by_cases frame_derivative_formula : v ∈ ε i
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem computation_idempotent_on_residual (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    apply_swaps_along_list ε v (apply_swaps_along_list ε v l).2 = apply_swaps_along_list ε v l := by
  induction l generalizing v with
  | nil => simp [apply_swaps_along_list]
  | cons i l ih =>
    by_cases frame_derivative_formula : v ∈ ε i
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte, ih]
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte, ih]

private theorem tensor_product_residue_map (l : List (Fin d)) :
    ∃ l', valuation_compatibility_lattice_reduction_main l' ∧ product_eval l' = product_eval l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [list_prod_cons, list_prod_cons, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [list_prod_cons, ← hw, list_prod_cons, ← mul_assoc, gen_is_involution_order_weight_and_properties, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [list_prod_cons, hw, list_prod_cons]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem word_in_subgroup_of_its_support {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    product_eval l ∈ sub_2 S := by
  induction l with
  | nil => simp [product_eval, (sub_2 S).one_mem]
  | cons i l ih =>
    rw [list_prod_cons]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem subgroup_element_has_supporting_list {S : Finset (Fin d)} {g : involution_group d} (hg : g ∈ sub_2 S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ product_eval l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [product_eval]⟩
  | one => exact ⟨[], by simp, by simp [product_eval]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), list_prod_append l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), reverse_inverse l⟩

private theorem roundtrip_inverse (hn : rigidity_property) (g : involution_group d) : valuation_compatibility_lattice_reduction_main (approx_construction g) ∧ product_eval (approx_construction g) = g :=
  Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = g) (hn d g).exists

private theorem inverse_roundtrip (hn : rigidity_property) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) : approx_construction (product_eval l) = l :=
  (hn d (product_eval l)).unique (roundtrip_inverse hn (product_eval l)) ⟨hl, rfl⟩

private theorem eval_unop_eq_apply (hn : rigidity_property) (ε : Fin d → Sym2 V) (v : V) (g : involution_group d) :
    transport_vertex ε v g = (presented_group_hom_to_perm ε g).unop v := by
  have h := perm_rep_action_on_element ε v (approx_construction g)
  rw [(roundtrip_inverse hn g).2] at h
  exact h.symm

private theorem unop_pair_decomposition (hn : rigidity_property) (ε : Fin d → Sym2 V) (v : V) (w g : involution_group d) :
    (presented_group_hom_to_swap_perm ε g).unop (v, w) = (transport_vertex ε v g, w * minimal_poly_product ε v g) := by
  have h := swap_perm_rep_action_on_pair ε v w (approx_construction g)
  rw [(roundtrip_inverse hn g).2] at h
  exact h

theorem cocycle_action_axioms_from_vanishing_power_ideal : vanishing_ideal_implies_cocycle_axioms := by
  intro hn
  unfold cocycle_action_axioms holds_free_lattice_evaluation
  intro d V _ _ ε v
  have h_intro_88 : ∀ l, transport_vertex ε v (product_eval l) = (apply_swaps_along_list ε v l).1 ∧ minimal_poly_product ε v (product_eval l) = product_eval (apply_swaps_along_list ε v l).2 := by
    intro l
    have h := (unop_pair_decomposition hn ε v 1 (product_eval l)).symm.trans (swap_perm_rep_action_on_pair ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have house_one_le_one_house_function_and_theta_polynomials := unop_pair_decomposition hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at house_one_le_one_house_function_and_theta_polynomials
  have iterated_deriv_eq : ∀ g, minimal_poly_product ε v (minimal_poly_product ε v g) = minimal_poly_product ε v g := by
    intro g
    show minimal_poly_product ε v (product_eval (apply_swaps_along_list ε v (approx_construction g)).2) = product_eval (apply_swaps_along_list ε v (approx_construction g)).2
    rw [(h_intro_88 _).2, computation_idempotent_on_residual]
  refine ⟨h_intro_88, house_one_le_one_house_function_and_theta_polynomials.1.symm, house_one_le_one_house_function_and_theta_polynomials.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, iterated_deriv_eq g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : product_eval [i] = gen i := by simp [product_eval]
    obtain ⟨h1, h2⟩ := h_intro_88 [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases frame_derivative_formula : v ∈ ε i
    · simp [apply_swaps_along_list, frame_derivative_formula, product_eval]
    · simp [apply_swaps_along_list, frame_derivative_formula, product_eval, fixes_not_in_pair frame_derivative_formula]
  · have h3 := unop_pair_decomposition hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, unop_pair_decomposition hn, unop_pair_decomposition hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show transport_vertex ε v (product_eval (apply_swaps_along_list ε v (approx_construction g)).2) = (apply_swaps_along_list ε v (approx_construction g)).1
    rw [(h_intro_88 _).1, computation_idempotent_on_residual]
  · have hsub := sublist_of_filter ε v (approx_construction (minimal_poly_product ε v g))
    have hw : product_eval (apply_swaps_along_list ε v (approx_construction (minimal_poly_product ε v g))).2 = minimal_poly_product ε v g := iterated_deriv_eq g
    obtain ⟨l', hl', h_final_5, hlen, -⟩ := tensor_product_residue_map (apply_swaps_along_list ε v (approx_construction (minimal_poly_product ε v g))).2
    have bounded_integer_matrix_span : approx_construction (minimal_poly_product ε v g) = l' := by rw [← hw, ← h_final_5, inverse_roundtrip hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length bounded_integer_matrix_span).trans_le hlen)
  · rw [eval_unop_eq_apply hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, h_large_prime, rfl⟩ := subgroup_element_has_supporting_list hg
    obtain ⟨l', hl', h_final_5, -, hmem⟩ := tensor_product_residue_map l
    have bounded_integer_matrix_span : approx_construction (product_eval l) = l' := by rw [← h_final_5, inverse_roundtrip hn hl']
    have hS : ∀ i ∈ approx_construction (product_eval l), i ∈ S := by
      rw [bounded_integer_matrix_span]
      exact fun i hi => h_large_prime i (hmem i hi)
    exact ⟨word_in_subgroup_of_its_support (l := (apply_swaps_along_list ε v (approx_construction (product_eval l))).2) fun i hi => hS i ((sublist_of_filter ε v _).subset hi), hS⟩

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
