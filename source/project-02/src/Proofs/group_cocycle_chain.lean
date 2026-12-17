import Proofs.cocycle_artin_hasse
import Proofs.encode_decode_roundtrip

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order Equiv encode_decode_roundtrip_and_cocycle

variable {d : ℕ} {V : Type} [DecidableEq V]

section Cut
variable [Fintype V] {a b : Fin (d + 2)}

private def support_list_for_element (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) (w : V) (t : Order.involution_group (d + 2)) :
    List (Fin (d + 2)) :=
  approx_construction (minimal_poly_product E w (ψ t))

private def flatten_triple_list (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) :
    List (V × Order.involution_group (d + 2) × Fin (d + 2)) → List (Fin (d + 2))
  | [] => []
  | (w, t, x) :: s => flatten_triple_list E ψ s ++ support_list_for_element E ψ w t ++ [x]

private def chain_condition_group_cocycle_and_valuation_axioms (ε : Fin (d + 2) → Sym2 V) (v : V) : V → List (V × Order.involution_group (d + 2) × Fin (d + 2)) → Prop
  | w, [] => w = v
  | w, (w₀, t₀, x) :: s => w = rmk_dual (ε x) (transport_vertex ε w₀ t₀) ∧ chain_condition_group_cocycle_and_valuation_axioms ε v w₀ s

private def is_valid_configuration (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.involution_group (d + 2))
    (s : List (V × Order.involution_group (d + 2) × Fin (d + 2))) (w : V) (t : Order.involution_group (d + 2)) : Prop :=
  t ∈ sub_2 {a, b} ∧ (∀ e ∈ s, e.2.1 ∈ sub_2 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) ∧ chain_condition_group_cocycle_and_valuation_axioms ε v w s ∧
    transport_vertex ε v g = transport_vertex ε w t

private def path_action_condition (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) (v : V) (g : Order.involution_group (d + 2))
    (s : List (V × Order.involution_group (d + 2) × Fin (d + 2))) (w : V) (t : Order.involution_group (d + 2)) : Prop :=
  minimal_poly_product E v (ψ g) = product_eval (flatten_triple_list E ψ s ++ support_list_for_element E ψ w t) ∧ valuation_compatibility_lattice_reduction_main (flatten_triple_list E ψ s ++ support_list_for_element E ψ w t)

private def partial_sum_over_indices (a b : Fin (d + 2)) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) : V → List (Fin (d + 2)) → ℤ
  | _, [] => 0
  | v, i :: l => (if i = a ∨ i = b then u (rmk_dual (ε i) v) - u v else 0) + partial_sum_over_indices a b ε u (rmk_dual (ε i) v) l

private def compatible_psi_condition (a b : Fin (d + 2)) (ε E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) : Prop :=
  (∀ w g, transport_vertex E w (ψ g) = transport_vertex ε w g) ∧ (∀ t ∈ sub_2 {a, b}, ψ t ∈ sub_2 {a, b}) ∧
    (∀ x, x ≠ a → x ≠ b → ψ (gen x) = gen x ∧ E x = ε x) ∧
    ∀ w, ∀ t ∈ sub_2 {a, b}, (minimal_poly_product E w (ψ t) = 1 ↔ minimal_poly_product ε w t = 1)

private def option_not_ab (a b : Fin (d + 2)) (o : Option (Fin (d + 2))) : Prop := ∀ x, o = some x → x ≠ a ∧ x ≠ b

private def option_eq_or_ab (a b : Fin (d + 2)) (o o' : Option (Fin (d + 2))) : Prop :=
  (o = o' ∧ option_not_ab a b o) ∨ ∃ p q, o = some p ∧ o' = some q ∧ (p = a ∨ p = b) ∧ (q = a ∨ q = b)

omit [Fintype V] in
private lemma identity_psi_compatible (ε : Fin (d + 2) → Sym2 V) : compatible_psi_condition a b ε ε 1 :=
  ⟨fun _ _ => rfl, fun _ ht => ht, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩

omit [Fintype V] in
private lemma path_last_index (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2)))
    (s : List (V × Order.involution_group (d + 2) × Fin (d + 2))) : (flatten_triple_list E ψ s).getLast? = s.head?.map fun e => e.2.2 := by
  cases s with
  | nil => rfl
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [flatten_triple_list]

omit [Fintype V] in
private lemma path_empty_iff (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2)))
    (s : List (V × Order.involution_group (d + 2) × Fin (d + 2))) : flatten_triple_list E ψ s = [] ↔ s = [] := by
  cases s with
  | nil => simp [flatten_triple_list]
  | cons e s =>
    obtain ⟨w, t, x⟩ := e
    simp [flatten_triple_list]

omit [Fintype V] in
private lemma product_equals_action (hN : rigidity_property) (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) (w : V)
    (t : Order.involution_group (d + 2)) : product_eval (support_list_for_element E ψ w t) = minimal_poly_product E w (ψ t) :=
  (roundtrip_inverse hN _).2

private lemma path_indices_in_ab (hw : cocycle_action_axioms) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.involution_group (d + 2))}
    (hc : compatible_psi_condition a b ε E ψ) {w : V} {t : Order.involution_group (d + 2)} (ht : t ∈ sub_2 {a, b}) :
    ∀ x ∈ support_list_for_element E ψ w t, x = a ∨ x = b := by
  intro x hx
  have := (cocycle_support_in_finset hw E (v := w) (hc.2.1 t ht)).2 x hx
  simpa using this

omit [Fintype V] in
private lemma path_empty_iff_trivial (hN : rigidity_property) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.involution_group (d + 2))}
    (hc : compatible_psi_condition a b ε E ψ) {w : V} {t : Order.involution_group (d + 2)} (ht : t ∈ sub_2 {a, b}) :
    support_list_for_element E ψ w t = [] ↔ minimal_poly_product ε w t = 1 := by
  rw [← hc.2.2.2 w t ht]
  constructor
  · intro h
    rw [← product_equals_action hN E ψ w t, h]
    simp [product_eval]
  · intro h
    simp only [support_list_for_element, h, encode_identity_is_nil hN]

private lemma gen_in_finset_ab {i : Fin (d + 2)} (hi : i = a ∨ i = b) : gen i ∈ sub_2 ({a, b} : Finset (Fin (d + 2))) :=
  Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

omit [Fintype V] in
private lemma last_path_not_ab {E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.involution_group (d + 2))}
    {s : List (V × Order.involution_group (d + 2) × Fin (d + 2))}
    (hs : ∀ e ∈ s, e.2.1 ∈ sub_2 {a, b} ∧ e.2.2 ≠ a ∧ e.2.2 ≠ b) :
    ∀ x ∈ (flatten_triple_list E ψ s).getLast?, x ≠ a ∧ x ≠ b := by
  intro x hx
  rw [path_last_index] at hx
  cases s with
  | nil => simp at hx
  | cons e s =>
    simp only [List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact (hs e (by simp)).2

private lemma prefix_predicate {P R : List (Fin (d + 2))} (h : valuation_compatibility_lattice_reduction_main (P ++ R)) : valuation_compatibility_lattice_reduction_main P :=
  (List.isChain_append.mp h).1

private lemma suffix_append_predicate {P R : List (Fin (d + 2))} (hP : valuation_compatibility_lattice_reduction_main P)
    (h_proj_orth : ∀ x ∈ P.getLast?, x ≠ a ∧ x ≠ b) (hR : valuation_compatibility_lattice_reduction_main R) (append_data_struct : ∀ y ∈ R, y = a ∨ y = b) : valuation_compatibility_lattice_reduction_main (P ++ R) := by
  refine List.isChain_append.mpr ⟨hP, hR, fun x hx y hy => ?_⟩
  have h1 := h_proj_orth x hx
  have h2 := append_data_struct y (List.mem_of_mem_head? hy)
  rcases h2 with rfl | rfl
  · exact h1.1
  · exact h1.2

section polynomial_conditions_structure
variable (hN : rigidity_property) (hw : cocycle_action_axioms) {ε E : Fin (d + 2) → Sym2 V} {ψ : MulAut (Order.involution_group (d + 2))}
  (hc : compatible_psi_condition a b ε E ψ) {v : V} {g : Order.involution_group (d + 2)} {s : List (V × Order.involution_group (d + 2) × Fin (d + 2))}
  {w : V} {t : Order.involution_group (d + 2)} (hB : is_valid_configuration a b ε v g s w t) (hG : path_action_condition E ψ v g s w t) {i : Fin (d + 2)}
include hN hw hc hB hG

private lemma path_condition_gen (hi : i = a ∨ i = b) : path_action_condition E ψ v (g * gen i) s w (t * gen i) := by
  have hd : transport_vertex E v (ψ g) = transport_vertex E w (ψ t) := by rw [hc.1, hc.1, hB.2.2.2]
  have ht' : t * gen i ∈ sub_2 {a, b} := mul_mem hB.1 (gen_in_finset_ab hi)
  refine ⟨?_, ?_⟩
  · rw [list_prod_append, product_equals_action hN, map_mul, map_mul, cocycle_mul_composition hw, cocycle_mul_composition hw, hG.1, list_prod_append, product_equals_action hN, hd,
      mul_assoc]
  · exact suffix_append_predicate (prefix_predicate hG.2) (last_path_not_ab hB.2.1) (roundtrip_inverse hN _).1 (path_indices_in_ab hw hc ht')

omit hN in
private lemma aux_lemma_gen_i_not_in_edge (hia : i ≠ a) (hib : i ≠ b) (hy : transport_vertex ε w t ∉ ε i) : path_action_condition E ψ v (g * gen i) s w t := by
  have hψ := hc.2.2.1 i hia hib
  refine ⟨?_, hG.2⟩
  rw [map_mul, cocycle_mul_composition hw, hψ.1, cocycle_of_generator hw, hψ.2, hc.1, hB.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hy), mul_one, hG.1]

private lemma aux_lemma_gen_i_in_edge_nontrivial (hia : i ≠ a) (hib : i ≠ b) (hy : transport_vertex ε w t ∈ ε i)
    (hn : ¬(minimal_poly_product ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i)) :
    path_action_condition E ψ v (g * gen i) ((w, t, i) :: s) (rmk_dual (ε i) (transport_vertex ε w t)) 1 := by
  have hψ := hc.2.2.1 i hia hib
  have support_empty : support_list_for_element E ψ (rmk_dual (ε i) (transport_vertex ε w t)) 1 = [] := by
    simp only [support_list_for_element, map_one, cocycle_identity_is_one_cocycle_weight_difference hw, encode_identity_is_nil hN]
  have hL : flatten_triple_list E ψ ((w, t, i) :: s) ++ support_list_for_element E ψ (rmk_dual (ε i) (transport_vertex ε w t)) 1 =
      (flatten_triple_list E ψ s ++ support_list_for_element E ψ w t) ++ [i] := by
    rw [support_empty, List.append_nil]
    rfl
  unfold path_action_condition
  rw [hL]
  refine ⟨?_, ?_⟩
  · rw [map_mul, cocycle_mul_composition hw, hψ.1, cocycle_of_generator hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), hG.1, list_prod_append (_ ++ _)]
    simp [product_eval]
  · refine List.isChain_append.mpr ⟨hG.2, List.isChain_singleton _, fun x hx y hy' => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'
    subst hy'
    by_cases hr : support_list_for_element E ψ w t = []
    · have h1 : minimal_poly_product ε w t = 1 := (path_empty_iff_trivial hN hc hB.1).mp hr
      rw [hr, List.append_nil, path_last_index] at hx
      intro hxi
      subst hxi
      exact hn ⟨h1, hx⟩
    · rw [List.getLast?_append_of_ne_nil _ hr] at hx
      rcases path_indices_in_ab hw hc hB.1 x (List.mem_of_getLast? hx) with rfl | rfl
      · exact fun h => hia h.symm
      · exact fun h => hib h.symm

private lemma aux_lemma_gen_i_in_edge_trivial (hia : i ≠ a) (hib : i ≠ b) (hy : transport_vertex ε w t ∈ ε i) (h1 : minimal_poly_product ε w t = 1) {w₀ : V}
    {t₀ : Order.involution_group (d + 2)} {s₀ : List (V × Order.involution_group (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    path_action_condition E ψ v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  have hψ := hc.2.2.1 i hia hib
  have hr : support_list_for_element E ψ w t = [] := (path_empty_iff_trivial hN hc hB.1).mpr h1
  have wronskian_valuation_bounds := hG.1
  have term_rlfrrq := hG.2
  simp only [flatten_triple_list, hr, List.append_nil] at wronskian_valuation_bounds term_rlfrrq
  refine ⟨?_, prefix_predicate term_rlfrrq⟩
  rw [map_mul, cocycle_mul_composition hw, hψ.1, cocycle_of_generator hw, hψ.2, hc.1, hB.2.2.2, ite_eq_left_of_eq_true _ _ (eq_true hy), wronskian_valuation_bounds, list_prod_append (_ ++ _)]
  simp [product_eval, mul_assoc, gen_is_involution_order_weight_and_properties]

end polynomial_conditions_structure

section h_section_20
variable (hw : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} {v : V} {g : Order.involution_group (d + 2)}
  {s : List (V × Order.involution_group (d + 2) × Fin (d + 2))} {w : V} {t : Order.involution_group (d + 2)} (hB : is_valid_configuration a b ε v g s w t)
  {i : Fin (d + 2)}
include hw hB

private lemma baldwick_property_endpoint_generator (hi : i = a ∨ i = b) : is_valid_configuration a b ε v (g * gen i) s w (t * gen i) := by
  refine ⟨mul_mem hB.1 (gen_in_finset_ab hi), hB.2.1, hB.2.2.1, ?_⟩
  rw [action_compatibility_cocycle_weight_difference hw, action_compatibility_cocycle_weight_difference hw, hB.2.2.2]

private lemma baldwick_property_not_in_edge (hy : transport_vertex ε w t ∉ ε i) : is_valid_configuration a b ε v (g * gen i) s w t := by
  refine ⟨hB.1, hB.2.1, hB.2.2.1, ?_⟩
  rw [action_compatibility_cocycle_weight_difference hw, action_of_generator hw, hB.2.2.2, swap_of_not_mem hy]

private lemma baldwick_property_in_edge (hia : i ≠ a) (hib : i ≠ b) :
    is_valid_configuration a b ε v (g * gen i) ((w, t, i) :: s) (rmk_dual (ε i) (transport_vertex ε w t)) 1 := by
  refine ⟨one_mem _, ?_, ⟨rfl, hB.2.2.1⟩, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hB.1, hia, hib⟩
    · exact hB.2.1 e he
  · rw [action_compatibility_cocycle_weight_difference hw, action_of_generator hw, hB.2.2.2, action_identity_is_identity hw]

private lemma baldwick_property_trivial_winding (h1 : minimal_poly_product ε w t = 1) {w₀ : V} {t₀ : Order.involution_group (d + 2)}
    {s₀ : List (V × Order.involution_group (d + 2) × Fin (d + 2))} (hs : s = (w₀, t₀, i) :: s₀) :
    is_valid_configuration a b ε v (g * gen i) s₀ w₀ t₀ := by
  subst hs
  obtain ⟨hw0, hch⟩ := hB.2.2.1
  have he := hB.2.1 (w₀, t₀, i) (by simp)
  refine ⟨he.1, fun e coroot_commutes_with_other_e => hB.2.1 e (List.mem_cons_of_mem _ coroot_commutes_with_other_e), hch, ?_⟩
  rw [action_compatibility_cocycle_weight_difference hw, action_of_generator hw, hB.2.2.2, trivial_cocycle_implies_trivial_action hw ε h1, hw0, encode_decode_roundtrip_and_cocycle.down_down_id]

end h_section_20

private lemma int_sign_same_when_same_sign {m n : ℤ} (h : (0 < m ∧ 0 < n) ∨ (m < 0 ∧ n < 0)) :
    Int.sign m = Int.sign n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Int.sign_eq_one_of_pos h1, Int.sign_eq_one_of_pos h2]
  · rw [Int.sign_eq_neg_one_of_neg h1, Int.sign_eq_neg_one_of_neg h2]

private lemma congruent_under (hab : (b : ℕ) = a + 1) {o o' r : Option (Fin (d + 2))} (h : option_eq_or_ab a b o o')
    (hr : option_not_ab a b r) : borel_step o r = borel_step o' r := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases r with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := hr x rfl
    have h_x_eq_const : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_abv_pos : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((x : ℕ) : ℤ) - (p : ℕ)) = Int.sign (((x : ℕ) : ℤ) - (q : ℕ))
    apply int_sign_same_when_same_sign
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma congruent_under_right (hab : (b : ℕ) = a + 1) {o r r' : Option (Fin (d + 2))} (ho : option_not_ab a b o)
    (h : option_eq_or_ab a b r r') : borel_step o r = borel_step o r' := by
  rcases h with ⟨rfl, -⟩ | ⟨p, q, rfl, rfl, hp, hq⟩
  · rfl
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨hxa, hxb⟩ := ho x rfl
    have h_x_eq_const : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
    have h_abv_pos : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
    show Int.sign (((p : ℕ) : ℤ) - (x : ℕ)) = Int.sign (((q : ℕ) : ℤ) - (x : ℕ))
    apply int_sign_same_when_same_sign
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

private lemma append_singleton_2 (log_height_bound_7 : tower_solution) (L : List (Fin (d + 2))) (i : Fin (d + 2)) :
    list_sign_sum (L ++ [i]) = list_sign_sum L + borel_step L.getLast? (some i) := by
  rw [(log_height_bound_7 (d + 2)).2.1 L [i]]
  rw [List.head?_cons, show list_sign_sum [i] = 0 from rfl, add_zero]

private lemma head_from_baldwick (hN : rigidity_property) (hw : cocycle_action_axioms) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.involution_group (d + 2))} (hc : compatible_psi_condition a b ε E ψ) {w : V} {t : Order.involution_group (d + 2)}
    (ht : t ∈ sub_2 {a, b}) : option_eq_or_ab a b (support_list_for_element ε 1 w t).head? (support_list_for_element E ψ w t).head? := by
  by_cases h : minimal_poly_product ε w t = 1
  · rw [(path_empty_iff_trivial hN (identity_psi_compatible ε) ht).mpr h, (path_empty_iff_trivial hN hc ht).mpr h]
    exact Or.inl ⟨rfl, fun x hx => by cases hx⟩
  · rcases hr : support_list_for_element ε 1 w t with _ | ⟨p, L⟩
    · exact absurd ((path_empty_iff_trivial hN (identity_psi_compatible ε) ht).mp hr) h
    rcases hr' : support_list_for_element E ψ w t with _ | ⟨q, L'⟩
    · exact absurd ((path_empty_iff_trivial hN hc ht).mp hr') h
    refine Or.inr ⟨p, q, rfl, rfl, path_indices_in_ab hw (identity_psi_compatible ε) ht p (by rw [hr]; simp),
      path_indices_in_ab hw hc ht q (by rw [hr']; simp)⟩

private lemma last_from_baldwick (hN : rigidity_property) (hw : cocycle_action_axioms) {ε E : Fin (d + 2) → Sym2 V}
    {ψ : MulAut (Order.involution_group (d + 2))} (hc : compatible_psi_condition a b ε E ψ) {v : V} {g : Order.involution_group (d + 2)}
    {s : List (V × Order.involution_group (d + 2) × Fin (d + 2))} {w : V} {t : Order.involution_group (d + 2)} (hB : is_valid_configuration a b ε v g s w t) :
    option_eq_or_ab a b (flatten_triple_list ε 1 s ++ support_list_for_element ε 1 w t).getLast? (flatten_triple_list E ψ s ++ support_list_for_element E ψ w t).getLast? := by
  have ht := hB.1
  by_cases h : minimal_poly_product ε w t = 1
  · rw [(path_empty_iff_trivial hN (identity_psi_compatible ε) ht).mpr h, (path_empty_iff_trivial hN hc ht).mpr h, List.append_nil,
      List.append_nil, path_last_index, path_last_index]
    refine Or.inl ⟨rfl, fun x hx => ?_⟩
    cases s with
    | nil => cases hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  · have h1 : support_list_for_element ε 1 w t ≠ [] := fun h' => h ((path_empty_iff_trivial hN (identity_psi_compatible ε) ht).mp h')
    have h2 : support_list_for_element E ψ w t ≠ [] := fun h' => h ((path_empty_iff_trivial hN hc ht).mp h')
    rw [List.getLast?_append_of_ne_nil _ h1, List.getLast?_append_of_ne_nil _ h2,
      List.getLast?_eq_some_getLast h1, List.getLast?_eq_some_getLast h2]
    exact Or.inr ⟨_, _, rfl, rfl, path_indices_in_ab hw (identity_psi_compatible ε) ht _ (List.getLast_mem h1),
      path_indices_in_ab hw hc ht _ (List.getLast_mem h2)⟩

private lemma additive_over_append (hw : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (u : V → ℤ) (l m : List (Fin (d + 2))) (v : V) :
    partial_sum_over_indices a b ε u v (l ++ m) = partial_sum_over_indices a b ε u v l + partial_sum_over_indices a b ε u (transport_vertex ε v (product_eval l)) m := by
  induction l generalizing v with
  | nil => simp [partial_sum_over_indices, product_eval, action_identity_is_identity hw]
  | cons i l ih =>
    rw [List.cons_append]
    simp only [partial_sum_over_indices]
    rw [ih, list_prod_cons, action_compatibility_cocycle_weight_difference hw, action_of_generator hw]
    ring

end Cut

section Main
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.involution_group (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

private lemma diff_invariant_under (log_height_bound_7 : tower_solution) (hab : (b : ℕ) = a + 1) {L L' : List (Fin (d + 2))} {i : Fin (d + 2)}
    (h : option_eq_or_ab a b L.getLast? L'.getLast?) (hia : i ≠ a) (hib : i ≠ b) :
    list_sign_sum (L' ++ [i]) - list_sign_sum (L ++ [i]) = list_sign_sum L' - list_sign_sum L := by
  rw [append_singleton_2 log_height_bound_7, append_singleton_2 log_height_bound_7,
    congruent_under hab h (fun x hx => by cases hx; exact ⟨hia, hib⟩)]
  ring

private lemma diff_change_under_coboundary (hN : rigidity_property) (hw : cocycle_action_axioms) (log_height_bound_7 : tower_solution) (hab : (b : ℕ) = a + 1)
    (hc : compatible_psi_condition a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ sub_2 {a, b}, involution_weight (minimal_poly_product ε' w (φ t)) = involution_weight (minimal_poly_product ε w t) + u (transport_vertex ε w t) - u w)
    {v : V} {g : Order.involution_group (d + 2)} {s : List (V × Order.involution_group (d + 2) × Fin (d + 2))} {w : V}
    {t : Order.involution_group (d + 2)} (hB : is_valid_configuration a b ε v g s w t) {i : Fin (d + 2)} (hi : i = a ∨ i = b) :
    list_sign_sum (flatten_triple_list ε' φ s ++ support_list_for_element ε' φ w (t * gen i)) - list_sign_sum (flatten_triple_list ε 1 s ++ support_list_for_element ε 1 w (t * gen i)) =
      list_sign_sum (flatten_triple_list ε' φ s ++ support_list_for_element ε' φ w t) - list_sign_sum (flatten_triple_list ε 1 s ++ support_list_for_element ε 1 w t) +
        (u (rmk_dual (ε i) (transport_vertex ε w t)) - u (transport_vertex ε w t)) := by
  have hout : option_not_ab a b (flatten_triple_list ε 1 s).getLast? := by
    rw [path_last_index]
    intro x hx
    cases s with
    | nil => simp at hx
    | cons e s =>
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact (hB.2.1 e (List.mem_cons_self ..)).2
  have hti : t * gen i ∈ sub_2 {a, b} :=
    mul_mem hB.1 (Subgroup.subset_closure ⟨i, by rcases hi with rfl | rfl <;> simp, rfl⟩)
  have hl : (flatten_triple_list ε' φ s).getLast? = (flatten_triple_list ε 1 s).getLast? := by rw [path_last_index, path_last_index]
  have height_eq_one_when_in_ring : ∀ t', list_sign_sum (support_list_for_element ε 1 w t') = involution_weight (minimal_poly_product ε w t') := fun t' => rfl
  have height_of_pair_u_one : ∀ t', list_sign_sum (support_list_for_element ε' φ w t') = involution_weight (minimal_poly_product ε' w (φ t')) := fun t' => rfl
  have hsplit : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) (t' : Order.involution_group (d + 2)),
      list_sign_sum (flatten_triple_list E ψ s ++ support_list_for_element E ψ w t') = list_sign_sum (flatten_triple_list E ψ s) + borel_step (flatten_triple_list E ψ s).getLast? (support_list_for_element E ψ w t').head? +
        list_sign_sum (support_list_for_element E ψ w t') := fun E ψ t' => (log_height_bound_7 (d + 2)).2.1 _ _
  rw [hsplit, hsplit, hsplit, hsplit, hl,
    ← congruent_under_right hab hout (head_from_baldwick hN hw hc hti), ← congruent_under_right hab hout (head_from_baldwick hN hw hc hB.1),
    height_eq_one_when_in_ring, height_eq_one_when_in_ring, height_of_pair_u_one, height_of_pair_u_one, hu w _ hti, hu w _ hB.1, action_compatibility_cocycle_weight_difference hw, action_of_generator hw]
  ring

private lemma exists_spectral_decomp (hN : rigidity_property) (hw : cocycle_action_axioms) (log_height_bound_7 : tower_solution) (hab : (b : ℕ) = a + 1)
    (hc : compatible_psi_condition a b ε ε' φ) (u : V → ℤ)
    (hu : ∀ w, ∀ t ∈ sub_2 {a, b}, involution_weight (minimal_poly_product ε' w (φ t)) = involution_weight (minimal_poly_product ε w t) + u (transport_vertex ε w t) - u w)
    (v : V) (l : List (Fin (d + 2))) : ∃ s w t, is_valid_configuration a b ε v (product_eval l) s w t ∧ path_action_condition ε 1 v (product_eval l) s w t ∧
      path_action_condition ε' φ v (product_eval l) s w t ∧
      list_sign_sum (flatten_triple_list ε' φ s ++ support_list_for_element ε' φ w t) - list_sign_sum (flatten_triple_list ε 1 s ++ support_list_for_element ε 1 w t) = partial_sum_over_indices a b ε u v l := by
  induction l using List.reverseRecOn with
  | nil =>
    have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))), support_list_for_element E ψ v 1 = [] := by
      intro E ψ
      simp [support_list_for_element, cocycle_identity_is_one_cocycle_weight_difference hw, encode_identity_is_nil hN]
    refine ⟨[], v, 1, ⟨one_mem _, by simp, rfl, by simp [product_eval]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [flatten_triple_list, hr, product_eval, cocycle_identity_is_one_cocycle_weight_difference hw]
    · simp [flatten_triple_list, hr, valuation_compatibility_lattice_reduction_main]
    · simp [flatten_triple_list, hr, product_eval, cocycle_identity_is_one_cocycle_weight_difference hw]
    · simp [flatten_triple_list, hr, valuation_compatibility_lattice_reduction_main]
    · simp [flatten_triple_list, hr, partial_sum_over_indices, list_sign_sum]
  | append_singleton l i ih =>
    obtain ⟨s, w, t, hB, wronskian_valuation_bounds, term_rlfrrq, hT⟩ := ih
    have h_intro_88 : product_eval (l ++ [i]) = product_eval l * gen i := by rw [list_prod_append]; simp [product_eval]
    have h_diff_det : partial_sum_over_indices a b ε u v (l ++ [i]) = partial_sum_over_indices a b ε u v l +
        (if i = a ∨ i = b then u (rmk_dual (ε i) (transport_vertex ε w t)) - u (transport_vertex ε w t) else 0) := by
      rw [additive_over_append hw, hB.2.2.2]
      simp [partial_sum_over_indices]
    rw [h_intro_88, h_diff_det]
    by_cases hi : i = a ∨ i = b
    · refine ⟨s, w, t * gen i, baldwick_property_endpoint_generator hw hB hi, path_condition_gen hN hw (identity_psi_compatible ε) hB wronskian_valuation_bounds hi,
        path_condition_gen hN hw hc hB term_rlfrrq hi, ?_⟩
      rw [diff_change_under_coboundary hN hw log_height_bound_7 hab hc u hu hB hi, hT]
      simp only [hi, ↓reduceIte]
    simp only [hi, ↓reduceIte, add_zero]
    have hia : i ≠ a := fun h => hi (Or.inl h)
    have hib : i ≠ b := fun h => hi (Or.inr h)
    by_cases hy : transport_vertex ε w t ∈ ε i
    · by_cases hp : minimal_poly_product ε w t = 1 ∧ (s.head?.map fun e => e.2.2) = some i
      · obtain ⟨h1, hs⟩ := hp
        cases s with
        | nil => simp at hs
        | cons e s₀ =>
          obtain ⟨w₀, t₀, x⟩ := e
          simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hs
          subst hs
          have hB' := baldwick_property_trivial_winding hw hB h1 rfl
          refine ⟨s₀, w₀, t₀, hB', aux_lemma_gen_i_in_edge_trivial hN hw (identity_psi_compatible ε) hB wronskian_valuation_bounds hia hib hy h1 rfl,
            aux_lemma_gen_i_in_edge_trivial hN hw hc hB term_rlfrrq hia hib hy h1 rfl, ?_⟩
          rw [← hT, flatten_triple_list, flatten_triple_list, (path_empty_iff_trivial hN (identity_psi_compatible ε) hB.1).2 h1, (path_empty_iff_trivial hN hc hB.1).2 h1,
            List.append_nil, List.append_nil, diff_invariant_under log_height_bound_7 hab (last_from_baldwick hN hw hc hB') hia hib]
      · refine ⟨(w, t, i) :: s, rmk_dual (ε i) (transport_vertex ε w t), 1, baldwick_property_in_edge hw hB hia hib,
          aux_lemma_gen_i_in_edge_nontrivial hN hw (identity_psi_compatible ε) hB wronskian_valuation_bounds hia hib hy hp, aux_lemma_gen_i_in_edge_nontrivial hN hw hc hB term_rlfrrq hia hib hy hp, ?_⟩
        have hr : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))) (w' : V), support_list_for_element E ψ w' 1 = [] := by
          intro E ψ w'
          simp [support_list_for_element, cocycle_identity_is_one_cocycle_weight_difference hw, encode_identity_is_nil hN]
        rw [← hT, flatten_triple_list, flatten_triple_list, hr, hr, List.append_nil, List.append_nil,
          diff_invariant_under log_height_bound_7 hab (last_from_baldwick hN hw hc hB) hia hib]
    · exact ⟨s, w, t, baldwick_property_not_in_edge hw hB hy, aux_lemma_gen_i_not_in_edge hw (identity_psi_compatible ε) hB wronskian_valuation_bounds hia hib hy,
        aux_lemma_gen_i_not_in_edge hw hc hB term_rlfrrq hia hib hy, hT⟩

end Main

theorem main_result_183 : prop_chain_to_g := by
  intro hN log_height_bound_7 hS hw hSB d V _ _ ε a b φ ε' hφ hb ha ho
  obtain ⟨u, hu⟩ := hSB d V ε a b φ ε' hφ hb ha
  have hab : (b : ℕ) = a + 1 := hφ.1
  have h_offset_bound := action_invariant_under_relabeling hN hw hφ hb ha ho
  have hle : sub_2 {a, b} ≤ (sub_2 {a, b}).comap φ.toMonoidHom := by
    rw [sub_2, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hga : gen a ∈ sub_2 {a, b} := Subgroup.subset_closure ⟨a, by simp, rfl⟩
    have hgb : gen b ∈ sub_2 {a, b} := Subgroup.subset_closure ⟨b, by simp, rfl⟩
    rcases hx with rfl | rfl
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.1]
      exact hgb
    · simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hφ.2.2.1]
      exact mul_mem (mul_mem hgb hga) hgb
  have hc : compatible_psi_condition a b ε ε' φ :=
    ⟨h_offset_bound, fun t ht => hle ht, fun x h1 h2 => ⟨hφ.2.2.2 x h1 h2, ho x h1 h2⟩, fun w t ht => (hu w t ht).2.1⟩
  have linear_indep_scaling : ∀ w, ∀ t ∈ sub_2 {a, b}, involution_weight (minimal_poly_product ε' w (φ t)) = involution_weight (minimal_poly_product ε w t) + u (transport_vertex ε w t) - u w :=
    fun w t ht => (hu w t ht).2.2
  have hD : ∀ v l, involution_weight (minimal_poly_product ε' v (φ (product_eval l))) - involution_weight (minimal_poly_product ε v (product_eval l)) = partial_sum_over_indices a b ε u v l := by
    intro v l
    obtain ⟨s, w, t, -, wronskian_valuation_bounds, term_rlfrrq, hT⟩ := exists_spectral_decomp hN hw log_height_bound_7 hab hc u linear_indep_scaling v l
    have h1 := wronskian_valuation_bounds.1
    simp only [MulAut.one_apply] at h1
    rw [term_rlfrrq.1, h1, sign_via_list_encode hN term_rlfrrq.2, sign_via_list_encode hN wronskian_valuation_bounds.2, hT]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v g, (minimal_poly_product ε' v (φ g) = 1 ↔ minimal_poly_product ε v g = 1) := by
    intro v g
    obtain ⟨s, w, t, hB, wronskian_valuation_bounds, term_rlfrrq, -⟩ := exists_spectral_decomp hN hw log_height_bound_7 hab hc u linear_indep_scaling v (approx_construction g)
    rw [(roundtrip_inverse hN g).2] at hB wronskian_valuation_bounds term_rlfrrq
    have key : ∀ (E : Fin (d + 2) → Sym2 V) (ψ : MulAut (Order.involution_group (d + 2))), compatible_psi_condition a b ε E ψ →
        path_action_condition E ψ v g s w t → (minimal_poly_product E v (ψ g) = 1 ↔ s = [] ∧ minimal_poly_product ε w t = 1) := by
      intro E ψ hc' hG
      rw [hG.1, ← path_empty_iff E ψ s, ← path_empty_iff_trivial hN hc' hB.1, ← List.append_eq_nil_iff]
      exact ⟨decode_identity_implies_nil hN hG.2, fun h => by rw [h]; simp [product_eval]⟩
    have ceiling_quotient_formula := key ε 1 (identity_psi_compatible ε) wronskian_valuation_bounds
    simp only [MulAut.one_apply] at ceiling_quotient_formula
    rw [key ε' φ hc term_rlfrrq, ceiling_quotient_formula]
  refine ⟨?_, fun v g => ⟨h_offset_bound v g, house_one_le_one_house_function_and_theta_polynomials v g, fun h => ?_⟩⟩
  · rw [((hS (d + 2) a b).2 φ hφ).1 Finset.univ (fun _ => Finset.mem_univ _), Finset.map_univ_equiv]
  · have e1 : minimal_poly_product ε v h = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) (g⁻¹ * h) := by
      rw [← cocycle_mul_composition hw, mul_inv_cancel_left]
    have e2 : minimal_poly_product ε' v (φ h) = minimal_poly_product ε' v (φ g) * minimal_poly_product ε' (transport_vertex ε v g) (φ (g⁻¹ * h)) := by
      rw [← h_offset_bound v g, ← cocycle_mul_composition hw, ← map_mul, mul_inv_cancel_left]
    have m1 : (minimal_poly_product ε v g)⁻¹ * minimal_poly_product ε v h = minimal_poly_product ε (transport_vertex ε v g) (g⁻¹ * h) := by
      rw [e1, inv_mul_cancel_left]
    have double_poly_map : (minimal_poly_product ε' v (φ g))⁻¹ * minimal_poly_product ε' v (φ h) = minimal_poly_product ε' (transport_vertex ε v g) (φ (g⁻¹ * h)) := by
      rw [e2, inv_mul_cancel_left]
    unfold group_weight_difference
    rw [m1, double_poly_map]
    have Dg := hD v (approx_construction g)
    have iterated_partial_deriv_iterated_derivations_taylor_expansion := hD (transport_vertex ε v g) (approx_construction (g⁻¹ * h))
    have complexified_derivative_map := hD v (approx_construction g ++ approx_construction (g⁻¹ * h))
    rw [(roundtrip_inverse hN g).2] at Dg
    rw [(roundtrip_inverse hN (g⁻¹ * h)).2] at iterated_partial_deriv_iterated_derivations_taylor_expansion
    rw [additive_over_append hw, list_prod_append, (roundtrip_inverse hN g).2, (roundtrip_inverse hN (g⁻¹ * h)).2, mul_inv_cancel_left] at complexified_derivative_map
    linarith

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
