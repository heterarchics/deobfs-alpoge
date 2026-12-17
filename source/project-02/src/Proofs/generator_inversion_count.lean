import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ}

private lemma gen_is_involution_order_weight_and_properties (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

private lemma gen_mul_gen_mul_cancel (x : Fin d) (g : involution_group d) : gen x * (gen x * g) = g := by
  rw [← mul_assoc, gen_is_involution_order_weight_and_properties, one_mul]

private lemma list_prod_nil_eq_one : product_eval ([] : List (Fin d)) = 1 := by simp [product_eval]

private lemma list_prod_cons (x : Fin d) (l : List (Fin d)) : product_eval (x :: l) = gen x * product_eval l := by
  simp [product_eval]

private lemma list_prod_append (l m : List (Fin d)) : product_eval (l ++ m) = product_eval l * product_eval m := by
  simp [product_eval]

private lemma inversion_count_cons (x : Fin d) (l : List (Fin d)) :
    list_sign_sum (x :: l) = borel_step (some x) l.head? + list_sign_sum l := by
  cases l <;> rfl

private lemma inversion_count_pair (x y : Fin d) : borel_step (some x) (some y) =
    if (x : ℕ) < y then 1 else if (y : ℕ) < x then -1 else 0 := by
  show Int.sign (((y : ℕ) : ℤ) - (x : ℕ)) = _
  split_ifs with h1 h2
  · exact Int.sign_eq_one_of_pos (by omega)
  · exact Int.sign_eq_neg_one_of_neg (by omega)
  · have h : ((y : ℕ) : ℤ) - (x : ℕ) = 0 := by omega
    rw [h]
    rfl

private lemma inversion_count_adjacent_swap_right {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    borel_step (some x) (some y) = borel_step (some x) (some z) := by
  have h_x_eq_const : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_abv_pos : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [inversion_count_pair] <;>
    split_ifs <;> omega

private lemma inversion_count_adjacent_swap_left {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hxa : x ≠ a)
    (hxb : x ≠ b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    borel_step (some y) (some x) = borel_step (some z) (some x) := by
  have h_x_eq_const : (x : ℕ) ≠ a := fun h => hxa (Fin.ext h)
  have h_abv_pos : (x : ℕ) ≠ b := fun h => hxb (Fin.ext h)
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp only [inversion_count_pair] <;>
    split_ifs <;> omega

private lemma inversion_count_additive_adjacent {a b x y z : Fin d} (hab : (b : ℕ) = a + 1) (hx : x = a ∨ x = b)
    (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    borel_step (some x) (some y) + borel_step (some y) (some z) = borel_step (some x) (some z) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [inversion_count_pair] <;> split_ifs <;> omega

private lemma fin3_distinct_indices_equality {a b x y z : Fin d} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b)
    (hz : z = a ∨ z = b) (hzx : z ≠ x) (hxy : x ≠ y) : z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    first | rfl | exact absurd rfl hzx | exact absurd rfl hxy

private lemma eq_last_expr {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∀ (B : List (Fin d)) (x : Fin d), valuation_compatibility_lattice_reduction_main (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      list_sign_sum (x :: B) = borel_step (some x) (some ((x :: B).getLast (List.cons_ne_nil x B)))
  | [], x, _, _ => by simp [list_sign_sum, inversion_count_pair]
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := eq_last_expr hab B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    rw [show list_sign_sum (x :: y :: B) = borel_step (some x) (some y) + list_sign_sum (y :: B) from rfl, ih,
      List.getLast_cons_cons]
    exact inversion_count_additive_adjacent hab (hx x (by simp)) (hx y (by simp))
      (hx _ (List.mem_cons_of_mem _ (List.getLast_mem _)))

private lemma mul_aut_gen_formula {a b : Fin d} {φ : MulAut (involution_group d)} (hφ : adjacent_transvection a b φ) (x : Fin d)
    (hx : x = a ∨ x = b) : φ (gen x) = gen b * gen a * gen x := by
  rcases hx with rfl | rfl
  · rw [hφ.2.1, mul_assoc, gen_is_involution_order_weight_and_properties, mul_one]
  · rw [hφ.2.2.1]

private lemma gen_b_gen_a_involution {a b : Fin d} (x : Fin d) (hx : x = a ∨ x = b) :
    gen b * gen a * gen x * (gen b * gen a) = gen x := by
  rcases hx with rfl | rfl <;> simp only [mul_assoc, gen_is_involution_order_weight_and_properties, gen_mul_gen_mul_cancel, mul_one]

private lemma mul_aut_case_split {a b : Fin d} {φ : MulAut (involution_group d)} (hφ : adjacent_transvection a b φ) :
    ∀ (B : List (Fin d)) (x : Fin d), valuation_compatibility_lattice_reduction_main (x :: B) → (∀ y ∈ x :: B, y = a ∨ y = b) →
      ((x :: B).getLast (List.cons_ne_nil x B) = x → φ (product_eval (x :: B)) = gen b * gen a * product_eval (x :: B)) ∧
      ((x :: B).getLast (List.cons_ne_nil x B) ≠ x → φ (product_eval (x :: B)) = product_eval (x :: B))
  | [], x, _, hx => by
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    simp only [list_prod_cons, list_prod_nil_eq_one, mul_one]
    exact mul_aut_gen_formula hφ x (hx x (by simp))
  | y :: B, x, hr, hx => by
    have hr' := List.isChain_cons_cons.mp hr
    have ih := mul_aut_case_split hφ B y hr'.2 (fun z hz => hx z (List.mem_cons_of_mem _ hz))
    have hxab := hx x (by simp)
    have y_in_icc := hx y (by simp)
    have hx_mem := hx _ (List.mem_cons_of_mem _ (List.getLast_mem (List.cons_ne_nil y B)))
    rw [List.getLast_cons_cons]
    constructor
    · intro hzx
      have hzy : (y :: B).getLast (List.cons_ne_nil y B) ≠ y := by
        rw [hzx]
        exact hr'.1
      rw [list_prod_cons, map_mul, ih.2 hzy, mul_aut_gen_formula hφ x hxab, mul_assoc (gen b * gen a)]
    · intro hzx
      have hzy := fin3_distinct_indices_equality hxab y_in_icc hx_mem hzx hr'.1
      rw [list_prod_cons, map_mul, ih.1 hzy, mul_aut_gen_formula hφ x hxab]
      calc gen b * gen a * gen x * (gen b * gen a * product_eval (y :: B))
          = gen b * gen a * gen x * (gen b * gen a) * product_eval (y :: B) := by simp only [mul_assoc]
        _ = gen x * product_eval (y :: B) := by rw [gen_b_gen_a_involution x hxab]

private lemma exists_equiv_list_same {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (involution_group d)}
    (hφ : adjacent_transvection a b φ) (x : Fin d) (B : List (Fin d)) (hr : valuation_compatibility_lattice_reduction_main (x :: B))
    (hx : ∀ y ∈ x :: B, y = a ∨ y = b) :
    ∃ c C, valuation_compatibility_lattice_reduction_main (c :: C) ∧ (∀ y ∈ c :: C, y = a ∨ y = b) ∧ product_eval (c :: C) = φ (product_eval (x :: B)) ∧
      list_sign_sum (c :: C) = list_sign_sum (x :: B) := by
  have kernel_nonzero : a ≠ b := fun h => by rw [h] at hab; omega
  have h_z_eval := mul_aut_case_split hφ B x hr hx
  have h_teichmuller_zero := eq_last_expr hab B x hr hx
  by_cases hzx : (x :: B).getLast (List.cons_ne_nil x B) = x
  · rcases hx x (by simp) with hxa | hxb
    · subst hxa
      rcases B with _ | ⟨y, C⟩
      · refine ⟨b, [], List.isChain_singleton _, by simp, ?_, rfl⟩
        rw [list_prod_cons, list_prod_cons, list_prod_nil_eq_one, mul_one, mul_one, hφ.2.1]
      · have hr' := List.isChain_cons_cons.mp hr
        have hy : y = b := by
          rcases hx y (by simp) with h | h
          · exact absurd h.symm hr'.1
          · exact h
        subst hy
        rcases C with _ | ⟨w, D⟩
        · exact absurd (by simpa using hzx) kernel_nonzero.symm
        · have phi_sum_le_r := List.isChain_cons_cons.mp hr'.2
          have h_witness_93 : ∀ t ∈ w :: D, t = x ∨ t = y := fun t ht => hx t (by simp [ht])
          have hw : w = x := by
            rcases h_witness_93 w (by simp) with h | h
            · exact h
            · exact absurd h.symm phi_sum_le_r.1
          refine ⟨w, D, phi_sum_le_r.2, h_witness_93, ?_, ?_⟩
          · rw [h_z_eval.1 hzx]
            simp only [list_prod_cons, mul_assoc, gen_mul_gen_mul_cancel]
          · rw [eq_last_expr hab D w phi_sum_le_r.2 h_witness_93, h_teichmuller_zero, hzx]
            simp only [List.getLast_cons_cons] at hzx
            rw [hzx, hw]
    · subst hxb
      refine ⟨x, a :: x :: B, ?_, ?_, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨kernel_nonzero.symm, List.isChain_cons_cons.mpr ⟨kernel_nonzero, hr⟩⟩
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact hx t (by simp [h])
      · rw [h_z_eval.1 hzx, list_prod_cons, list_prod_cons, mul_assoc]
      · have hB' : valuation_compatibility_lattice_reduction_main (x :: a :: x :: B) :=
          List.isChain_cons_cons.mpr ⟨kernel_nonzero.symm, List.isChain_cons_cons.mpr ⟨kernel_nonzero, hr⟩⟩
        have hab' : ∀ t ∈ x :: a :: x :: B, t = a ∨ t = x := by
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact hx t (by simp [h])
        rw [eq_last_expr hab (a :: x :: B) x hB' hab', h_teichmuller_zero, List.getLast_cons_cons,
          List.getLast_cons_cons]
  · exact ⟨x, B, hr, hx, (h_z_eval.2 hzx).symm, rfl⟩

private lemma list_split_ab_prefix (a b : Fin d) :
    ∀ l : List (Fin d), ∃ B m, l = B ++ m ∧ (∀ y ∈ B, y = a ∨ y = b) ∧
      ∀ y ∈ m.head?, ¬ (y = a ∨ y = b)
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | x :: l => by
    by_cases hx : x = a ∨ x = b
    · obtain ⟨B, m, rfl, hB, hm⟩ := list_split_ab_prefix a b l
      exact ⟨x :: B, m, rfl, by simpa [hx] using hB, hm⟩
    · exact ⟨[], x :: l, rfl, by simp, fun y hy => by simp at hy; exact hy ▸ hx⟩

private lemma mul_aut_list_preservation (hB : tower_solution) {a b : Fin d} (hab : (b : ℕ) = a + 1)
    {φ : MulAut (involution_group d)} (hφ : adjacent_transvection a b φ) :
    ∀ (n : ℕ) (l : List (Fin d)), l.length ≤ n → valuation_compatibility_lattice_reduction_main l → ∃ l', valuation_compatibility_lattice_reduction_main l' ∧ product_eval l' = φ (product_eval l) ∧
      list_sign_sum l' = list_sign_sum l ∧ (l = [] → l' = []) ∧
      (∀ y, l.head? = some y → y ≠ a → y ≠ b → l'.head? = some y) ∧
      (∀ y, l.head? = some y → (y = a ∨ y = b) → ∃ y', l'.head? = some y' ∧ (y' = a ∨ y' = b)) := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    have h : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    exact ⟨[], List.isChain_nil, by simp [list_prod_nil_eq_one], rfl, fun _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro l hl h_main_bound_4
    obtain ⟨B, m, rfl, h_split_eq, hm⟩ := list_split_ab_prefix a b l
    rcases B with _ | ⟨x, B⟩
    · rcases m with _ | ⟨x, m⟩
      · exact ⟨[], List.isChain_nil, by simp [list_prod_nil_eq_one], rfl, fun _ => rfl, by simp, by simp⟩
      · have hx : ¬ (x = a ∨ x = b) := hm x rfl
        push Not at hx
        have h_map_degree : valuation_compatibility_lattice_reduction_main (x :: m) := h_main_bound_4
        have hlen : m.length ≤ n := by simp at hl; omega
        obtain ⟨m', hr', hw', ht', hnil, hout, opaque_X_property_from_group_data⟩ := ih m hlen (List.isChain_cons.mp h_map_degree).2
        have hhead : ∀ y ∈ m'.head?, x ≠ y := by
          intro y hy
          rcases h_house_bound_m : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_house_bound_m)] at hy
            simp at hy
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_opaque_property⟩ := opaque_X_property_from_group_data w h_house_bound_m hw
              rw [hy'] at hy
              have h_eval_pair : y' = y := Option.some.inj hy
              rw [← h_eval_pair]
              rintro rfl
              rcases h_opaque_property with h | h
              · exact hx.1 h
              · exact hx.2 h
            · push Not at hw
              rw [hout w h_house_bound_m hw.1 hw.2] at hy
              have hwy : w = y := Option.some.inj hy
              rw [← hwy]
              exact (List.isChain_cons.mp h_map_degree).1 w h_house_bound_m
        have reduce_polynomial_identity_to_S : borel_step (some x) m'.head? = borel_step (some x) m.head? := by
          rcases h_house_bound_m : m.head? with _ | w
          · rw [hnil (List.head?_eq_none_iff.mp h_house_bound_m)]
            rfl
          · by_cases hw : w = a ∨ w = b
            · obtain ⟨y', hy', h_opaque_property⟩ := opaque_X_property_from_group_data w h_house_bound_m hw
              rw [hy']
              exact inversion_count_adjacent_swap_right hab hx.1 hx.2 h_opaque_property hw
            · push Not at hw
              rw [hout w h_house_bound_m hw.1 hw.2]
        refine ⟨x :: m', List.isChain_cons.mpr ⟨hhead, hr'⟩, ?_, ?_, by simp, ?_, ?_⟩
        · rw [List.nil_append, list_prod_cons, list_prod_cons, map_mul, hw', hφ.2.2.2 x hx.1 hx.2]
        · rw [List.nil_append]
          rw [inversion_count_cons, inversion_count_cons, reduce_polynomial_identity_to_S, ht']
        · intro y hy _ _
          simpa using hy
        · intro y hy y_in_icc
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
          subst hy
          exact absurd y_in_icc (by push Not; exact hx)
    · have h_map_degree := List.isChain_append.mp h_main_bound_4
      obtain ⟨h_ih_result_3, hrm, -⟩ := h_map_degree
      have hlen : m.length ≤ n := by simp at hl; omega
      obtain ⟨m', hr', hw', ht', hnil, hout, -⟩ := ih m hlen hrm
      have hmm : m'.head? = m.head? := by
        rcases h_house_bound_m : m.head? with _ | w
        · rw [hnil (List.head?_eq_none_iff.mp h_house_bound_m)]
          rfl
        · have hw := hm w h_house_bound_m
          push Not at hw
          exact hout w h_house_bound_m hw.1 hw.2
      obtain ⟨c, C, h_r_ne_zero, h_equiv_list_same, h_cont_diff_11, h_trdeg_bound⟩ := exists_equiv_list_same hab hφ x B h_ih_result_3 h_split_eq
      have hlast : ∀ p q : Fin d, (p = a ∨ p = b) → (q = a ∨ q = b) →
          borel_step (some p) m.head? = borel_step (some q) m.head? := by
        intro p q hp hq
        rcases h_house_bound_m : m.head? with _ | w
        · rfl
        · have hw := hm w h_house_bound_m
          push Not at hw
          exact inversion_count_adjacent_swap_left hab hw.1 hw.2 hp hq
      refine ⟨(c :: C) ++ m', ?_, ?_, ?_, by simp, ?_, ?_⟩
      · refine List.isChain_append.mpr ⟨h_r_ne_zero, hr', fun p hp q hq => ?_⟩
        rw [hmm] at hq
        have hpab := h_equiv_list_same p (List.mem_of_getLast? hp)
        rintro rfl
        exact hm p hq hpab
      · rw [list_prod_append, list_prod_append, map_mul, h_cont_diff_11, hw']
      · rw [(hB d).2.1 (c :: C) m', (hB d).2.1 (x :: B) m, h_trdeg_bound, ht', hmm,
          List.getLast?_eq_some_getLast (List.cons_ne_nil c C),
          List.getLast?_eq_some_getLast (List.cons_ne_nil x B),
          hlast _ _ (h_equiv_list_same _ (List.getLast_mem _)) (h_split_eq _ (List.getLast_mem _))]
      · intro y hy hya hyb
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hy
        rcases h_split_eq x (by simp) with h | h
        · exact absurd (hy.symm.trans h) hya
        · exact absurd (hy.symm.trans h) hyb
      · intro y _ _
        exact ⟨c, rfl, h_equiv_list_same c (by simp)⟩

theorem main_order_theorem_order_weight_and_properties_3 : order_prop_6_order_weight_and_properties_2 := by
  intro hNF hB d a b φ hφ g
  obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hNF d g
  obtain ⟨l', hr', hw', ht', -⟩ := mul_aut_list_preservation hB hφ.1 hφ l.length l le_rfl hl
  rw [← hw', (hB d).1 l' hr', (hB d).1 l hl, ht']

end bounded_height_framework.height_bound_conjectures_2.Order
