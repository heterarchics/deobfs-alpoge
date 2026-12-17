import Proofs.cocycle_artin_hasse

open bounded_height_framework.height_bound_conjectures_2.Order

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma sublist_of_filter (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (apply_swaps_along_list ε v l).2.Sublist l
  | _, [] => by simp [apply_swaps_along_list]
  | v, i :: l => by
    unfold apply_swaps_along_list
    split_ifs
    · exact (sublist_of_filter ε _ l).cons_cons i
    · exact (sublist_of_filter ε v l).cons i

private lemma walk_append_decomposition (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    apply_swaps_along_list ε v (u ++ w) = ((apply_swaps_along_list ε (apply_swaps_along_list ε v u).1 w).1, (apply_swaps_along_list ε v u).2 ++ (apply_swaps_along_list ε (apply_swaps_along_list ε v u).1 w).2)
  | _, [], _ => by simp [apply_swaps_along_list]
  | v, i :: u, w => by
    simp only [List.cons_append, apply_swaps_along_list]
    split_ifs <;> simp [walk_append_decomposition ε _ u w]

private lemma walk_remaining_tail_membership (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (apply_swaps_along_list ε v (u ++ c :: w)).2 = u ++ c :: w) : (apply_swaps_along_list ε v u).1 ∈ ε c := by
  rw [walk_append_decomposition] at h
  have h1 := (sublist_of_filter ε v u).length_le
  have h2 := (sublist_of_filter ε (apply_swaps_along_list ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (apply_swaps_along_list ε (apply_swaps_along_list ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (sublist_of_filter ε (apply_swaps_along_list ε v u).1 w).length_le
  simp only [apply_swaps_along_list, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma walk_pairwise_head_bound (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u epsilon_index : List (Fin d)), (apply_swaps_along_list ε v L).2 = u ++ epsilon_index → ∀ j ∈ L, (apply_swaps_along_list ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, epsilon_index.head? = some b ∧ b ≤ j
  | [], _, v, u, epsilon_index, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, epsilon_index, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (apply_swaps_along_list ε w L).2, i < a := fun w a ha => hL.1 a ((sublist_of_filter ε w L).subset ha)
    by_cases frame_derivative_formula : v ∈ ε i
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (apply_swaps_along_list ε (rmk_dual (ε i) v) u').1 ∈ ε j := by simpa [apply_swaps_along_list, frame_derivative_formula] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (apply_swaps_along_list ε (rmk_dual (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine walk_pairwise_head_bound ε L hL.2 _ u' epsilon_index hK j hj hx' ?_
          intro a h_idempotent_6
          rcases u' with _ | ⟨b, u''⟩
          · simp at h_idempotent_6
          · exact ha a (by rw [List.getLast?_cons_cons]; exact h_idempotent_6)
    · simp only [apply_swaps_along_list, frame_derivative_formula, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact frame_derivative_formula (by simpa [apply_swaps_along_list] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (apply_swaps_along_list ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact walk_pairwise_head_bound ε L hL.2 v u epsilon_index hK j hj hx ha

private lemma pairwise_distance_eq_one {a b : Fin d} (h : a < b) : borel_step (some a) (some b) = 1 := by
  simp only [borel_step]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma comparison_function_neg_one {a b : Fin d} (h : b < a) : borel_step (some a) (some b) = -1 := by
  simp only [borel_step]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem prop_chain_to_k_holds : prop_chain_to_k := by
  intro hNF log_height_bound_7 hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, integrality_adjoint_kernel_2, chain_link⟩ := log_height_bound_7 (d + 2)
  have h_decomposition : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (apply_swaps_along_list ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    h_decomposition.sublist (sublist_of_filter ε v _)
  have hδ : minimal_poly_product ε v (involution_of_finset S) = product_eval (apply_swaps_along_list ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : valuation_compatibility_lattice_reduction_main (approx_construction (minimal_poly_product ε v h)) ∧ product_eval (approx_construction (minimal_poly_product ε v h)) = minimal_poly_product ε v h := by
    unfold approx_construction
    exact Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = minimal_poly_product ε v h) (hNF _ _).exists
  have h_weyl_norm := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ approx_construction (minimal_poly_product ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (minimal_poly_product ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', kernel_nonzero⟩ := integrality_adjoint_kernel_2 (apply_swaps_along_list ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (approx_construction (minimal_poly_product ε v h))
  rw [hδ, ← hr.2, hK, hr', chain_link u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) kernel_nonzero]
  have walk_head_bound := walk_pairwise_head_bound ε _ h_decomposition v u v' hK
  have add_order_eq_n : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
    rw [hK, List.pairwise_append] at hKs
    intro a ha b hb
    exact hKs.2.2 a (List.mem_of_getLast? ha) b (List.mem_of_mem_head? hb)
  rcases w' with _ | ⟨c, w''⟩
  · rcases v' with _ | ⟨b, v''⟩
    · exact absurd (by rw [← hr.2, hr', ← hK, hδ]) hpd
    · rcases hu : u.getLast? with _ | a
      · rw [List.getLast?_eq_none_iff] at hu
        subst hu
        exact absurd (by rw [← hr.2, hr']; rfl) hp1
      · simp only [List.head?_cons, List.head?_nil]
        rw [pairwise_distance_eq_one (add_order_eq_n a (by simp [hu]) b rfl)]
        simp [borel_step]
  · have hx : (apply_swaps_along_list ε v u).1 ∈ ε c := walk_remaining_tail_membership ε v u w'' c (by rw [← hr']; exact h_weyl_norm)
    have supported_by_k : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => kernel_nonzero b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, h_deform_prop⟩ := walk_head_bound c supported_by_k hx (by simp [hu])
      rw [hb, List.head?_cons, pairwise_distance_eq_one (lt_of_le_of_ne h_deform_prop (hbc b hb))]
      simp [borel_step]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : valuation_compatibility_lattice_reduction_main (u ++ c :: w''))
        rw [valuation_compatibility_lattice_reduction_main, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, h_deform_prop⟩ := walk_head_bound c supported_by_k hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, pairwise_distance_eq_one (add_order_eq_n a (by simp [hu]) b (by simp [hb])),
          pairwise_distance_eq_one (lt_of_le_of_ne h_deform_prop (hbc b hb)), pairwise_distance_eq_one hlt]
        norm_num
      · rcases frame_derivative_formula : v'.head? with _ | b
        · rw [List.head?_cons, comparison_function_neg_one hlt]
          simp [borel_step]
        · have hab := add_order_eq_n a (by simp [hu]) b (by simp [frame_derivative_formula])
          rw [List.head?_cons, pairwise_distance_eq_one hab, comparison_function_neg_one (hlt.trans hab), comparison_function_neg_one hlt]
          norm_num

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
