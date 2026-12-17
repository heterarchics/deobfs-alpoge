import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.generator_swap_laws.generator_list_product_and_swap_index
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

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

private def up_succ_decomposition_operator_norm_indicator_properties (a b i : Fin d) : Fin d := if i = a then b else a

private def option_indicator (b : Fin d) (o : Option (Fin d)) : ℤ := if o = some b then 1 else 0

private lemma option_indicator_some_eq (b : Fin d) : option_indicator b (some b) = 1 := by simp [option_indicator]

private lemma option_indicator_some_neq {a b : Fin d} (h : a ≠ b) : option_indicator b (some a) = 0 := by
  simp [option_indicator, h]

private lemma swap_index_at_a (a b : Fin d) : up_succ_decomposition_operator_norm_indicator_properties a b a = b := by simp [up_succ_decomposition_operator_norm_indicator_properties]

private lemma swap_index_at_b {a b : Fin d} (h : a ≠ b) : up_succ_decomposition_operator_norm_indicator_properties a b b = a := by
  simp [up_succ_decomposition_operator_norm_indicator_properties, Ne.symm h]

private lemma option_succ_eq_one {a b : Fin d} (hab : (b : ℕ) = a + 1) : borel_step (some a) (some b) = 1 := by
  show Int.sign (((b : ℕ) : ℤ) - (a : ℕ)) = 1
  rw [hab]; push_cast; simp

private lemma adjacent_pair_cocycle_value {a b : Fin d} (hab : (b : ℕ) = a + 1) : borel_step (some b) (some a) = -1 := by
  show Int.sign (((a : ℕ) : ℤ) - (b : ℕ)) = -1
  rw [hab]; push_cast; simp

private lemma cocycle_sum_telescoping {a b : Fin d} (hab : (b : ℕ) = a + 1) (l : List (Fin d)) (h : valuation_compatibility_lattice_reduction_main l)
    (hp : ∀ i ∈ l, i = a ∨ i = b) : list_sign_sum l = option_indicator b l.getLast? - option_indicator b l.head? := by
  have kernel_nonzero : a ≠ b := fun e => by rw [e] at hab; omega
  induction l with
  | nil => simp [list_sign_sum, option_indicator]
  | cons x t ih =>
    cases t with
    | nil => simp [list_sign_sum, option_indicator]
    | cons y l =>
      have h' := List.isChain_cons_cons.mp h
      rw [inversion_count_cons, ih h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))]
      simp only [List.head?_cons, List.getLast?_cons_cons]
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [option_succ_eq_one hab, option_indicator_some_eq, option_indicator_some_neq kernel_nonzero]; ring
      · rw [adjacent_pair_cocycle_value hab, option_indicator_some_eq, option_indicator_some_neq kernel_nonzero]; ring
      · exact absurd rfl h'.1

private lemma map_preserves_is_chain {a b : Fin d} (kernel_nonzero : a ≠ b) : ∀ l : List (Fin d), valuation_compatibility_lattice_reduction_main l → (∀ i ∈ l, i = a ∨ i = b) →
    valuation_compatibility_lattice_reduction_main (l.map (up_succ_decomposition_operator_norm_indicator_properties a b))
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: l, h, hp => by
      have h' := List.isChain_cons_cons.mp h
      have ih := map_preserves_is_chain kernel_nonzero (y :: l) h'.2 (fun i hi => hp i (List.mem_cons_of_mem _ hi))
      rw [List.map_cons] at ih ⊢
      refine List.isChain_cons_cons.mpr ⟨?_, ih⟩
      rcases hp x (by simp) with hx | hx <;> rcases hp y (by simp) with hy | hy <;> rw [hx, hy] <;>
        rw [hx, hy] at h'
      · exact absurd rfl h'.1
      · rw [swap_index_at_a, swap_index_at_b kernel_nonzero]; exact Ne.symm kernel_nonzero
      · rw [swap_index_at_a, swap_index_at_b kernel_nonzero]; exact kernel_nonzero
      · exact absurd rfl h'.1

private lemma map_preserves_two_element_support {a b : Fin d} (kernel_nonzero : a ≠ b) (l : List (Fin d)) (hp : ∀ i ∈ l, i = a ∨ i = b) :
    ∀ i ∈ l.map (up_succ_decomposition_operator_norm_indicator_properties a b), i = a ∨ i = b := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases hp j hj with h | h <;> rw [h]
  · rw [swap_index_at_a]; exact Or.inr rfl
  · rw [swap_index_at_b kernel_nonzero]; exact Or.inl rfl

private lemma conjugation_identity_on_two_element_words {a b : Fin d} (kernel_nonzero : a ≠ b) (φ : MulAut (involution_group d)) (ha : φ (gen a) = gen b)
    (hb : φ (gen b) = gen b * gen a * gen b) : ∀ l : List (Fin d), (∀ i ∈ l, i = a ∨ i = b) →
    gen b * φ (product_eval l) * gen b = product_eval (l.map (up_succ_decomposition_operator_norm_indicator_properties a b))
  | [], _ => by simp [list_prod_nil_eq_one, gen_is_involution_order_weight_and_properties]
  | x :: l, hp => by
      have hx : gen b * φ (gen x) * gen b = gen (up_succ_decomposition_operator_norm_indicator_properties a b x) := by
        rcases hp x (by simp) with h | h <;> rw [h]
        · rw [ha, swap_index_at_a, mul_assoc, gen_mul_gen_mul_cancel]
        · rw [hb, swap_index_at_b kernel_nonzero]; simp only [mul_assoc, gen_mul_gen_mul_cancel, gen_is_involution_order_weight_and_properties, mul_one]
      rw [list_prod_cons, map_mul, List.map_cons, list_prod_cons,
        ← conjugation_identity_on_two_element_words kernel_nonzero φ ha hb l (fun i hi => hp i (List.mem_cons_of_mem _ hi)), ← hx]
      simp only [mul_assoc, gen_mul_gen_mul_cancel]

theorem word_length_change_under_automorphism (hN : rigidity_property) (hB : tower_solution) {a b : Fin d}
    (φ : MulAut (Order.involution_group d)) (hφ : adjacent_transvection a b φ) (x : Order.involution_group d) (hl : ∀ i ∈ approx_construction x, i = a ∨ i = b) :
    ((approx_construction x).head? = some b → involution_weight (gen b * φ x) = involution_weight x + 1 ∧ gen b * φ x ≠ 1) ∧
    ((approx_construction x).getLast? = some b → involution_weight (φ x * gen b) = involution_weight x - 1 ∧ φ x * gen b ≠ 1) ∧
    ((approx_construction x).head? = some b → (approx_construction x).getLast? = some b →
      involution_weight (gen b * φ x * gen b) = involution_weight x ∧ gen b * φ x * gen b ≠ 1) := by
  obtain ⟨hab, ha, hb, -⟩ := hφ
  have kernel_nonzero : a ≠ b := fun e => by rw [e] at hab; omega
  have hspec : valuation_compatibility_lattice_reduction_main (approx_construction x) ∧ product_eval (approx_construction x) = x := Classical.epsilon_spec (hN d x).exists
  have hwx : involution_weight x = list_sign_sum (approx_construction x) := rfl
  generalize approx_construction x = r at hspec hwx hl
  obtain ⟨hr, hx⟩ := hspec
  have linear_indep_scaling : ∀ l, valuation_compatibility_lattice_reduction_main l → (∀ i ∈ l, i = a ∨ i = b) →
      involution_weight (product_eval l) = option_indicator b l.getLast? - option_indicator b l.head? := fun l h hp => by
    rw [(hB d).1 l h, cocycle_sum_telescoping hab l h hp]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l : List (Fin d), valuation_compatibility_lattice_reduction_main l → product_eval l = 1 → l = [] := fun l h hw =>
    (hN d 1).unique ⟨h, hw⟩ ⟨List.isChain_nil, list_prod_nil_eq_one⟩
  have hconj : gen b * φ x * gen b = product_eval (r.map (up_succ_decomposition_operator_norm_indicator_properties a b)) := by rw [← hx]; exact conjugation_identity_on_two_element_words kernel_nonzero φ ha hb r hl
  rw [hwx, cocycle_sum_telescoping hab r hr hl]
  have hy1 : gen b * φ x = product_eval (r.map (up_succ_decomposition_operator_norm_indicator_properties a b)) * gen b := by
    rw [← hconj, mul_assoc _ (gen b) (gen b), gen_is_involution_order_weight_and_properties, mul_one]
  have hy2 : φ x * gen b = gen b * product_eval (r.map (up_succ_decomposition_operator_norm_indicator_properties a b)) := by
    rw [← hconj]; simp only [mul_assoc, gen_mul_gen_mul_cancel]
  have h_m_le_n := map_preserves_is_chain kernel_nonzero r hr hl
  have hmp := map_preserves_two_element_support kernel_nonzero r hl
  refine ⟨fun hh => ?_, fun hl' => ?_, fun hh hl' => ?_⟩
  · rw [hy1]
    rcases hlast : r.getLast? with _ | z
    · rw [List.getLast?_eq_none_iff] at hlast; simp [hlast] at hh
    obtain ⟨poly_f, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr0 : poly_f ≠ [] := by rintro rfl; simp at hh; exact kernel_nonzero hh
      have hc := List.isChain_append.mp hr
      have hp0 : ∀ i ∈ poly_f, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_last_is_b : poly_f.getLast? = some b := by
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr0)
        rw [hw]
        rcases hp0 w (List.mem_of_getLast? hw) with e | e
        · exact absurd e (hc.2.2 w (by simp [hw]) z (by simp))
        · rw [e]
      have h_head_eq : poly_f.head? = some b := by
        cases poly_f with
        | nil => exact absurd rfl hr0
        | cons w t => simpa using hh
      rw [List.map_append, list_prod_append, List.map_singleton, swap_index_at_a, mul_assoc, list_prod_cons, list_prod_nil_eq_one,
        mul_one, gen_is_involution_order_weight_and_properties, mul_one]
      have hm0 := map_preserves_is_chain kernel_nonzero poly_f hc.1 hp0
      refine ⟨?_, fun e => ?_⟩
      · rw [linear_indep_scaling _ hm0 (map_preserves_two_element_support kernel_nonzero poly_f hp0), List.getLast?_map, List.head?_map, h_last_is_b, h_head_eq]
        simp only [hh, Option.map_some, swap_index_at_b kernel_nonzero, option_indicator_some_eq, option_indicator_some_neq kernel_nonzero]
        norm_num
      · exact (List.map_eq_nil_iff.mp (house_one_le_one_house_function_and_theta_polynomials _ hm0 e)) |> hr0
    ·
      have h_main_bound_4 : valuation_compatibility_lattice_reduction_main ((poly_f ++ [z]).map (up_succ_decomposition_operator_norm_indicator_properties a z) ++ [z]) := by
        refine List.isChain_append.mpr ⟨h_m_le_n, List.isChain_singleton _, fun p hp q hq => ?_⟩
        rw [List.getLast?_map, hlast] at hp
        simp only [Option.map_some, swap_index_at_b kernel_nonzero, Option.mem_def, Option.some.injEq] at hp
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
        rw [← hp, ← hq]; exact kernel_nonzero
      have hw := linear_indep_scaling _ h_main_bound_4 (fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact hmp i h
        · exact Or.inr (List.mem_singleton.mp h))
      rw [list_prod_append, list_prod_cons, list_prod_nil_eq_one, mul_one] at hw
      refine ⟨?_, fun e => ?_⟩
      · rw [hw]
        simp only [hh, List.getLast?_concat, List.head?_append, List.head?_map, Option.map_some,
          swap_index_at_b kernel_nonzero, Option.some_or, option_indicator_some_eq, option_indicator_some_neq kernel_nonzero]
        norm_num
      · have e' : product_eval ((poly_f ++ [z]).map (up_succ_decomposition_operator_norm_indicator_properties a z) ++ [z]) = 1 := by
          rw [list_prod_append, list_prod_cons, list_prod_nil_eq_one, mul_one]; exact e
        simpa using house_one_le_one_house_function_and_theta_polynomials _ h_main_bound_4 e'
  · rw [hy2]
    rcases hhead : r.head? with _ | z
    · rw [List.head?_eq_none_iff] at hhead; simp [hhead] at hl'
    obtain ⟨r1, rfl⟩ := List.head?_eq_some_iff.mp hhead
    rcases hl z (by simp) with hz | hz <;> subst hz
    ·
      have hr1 : r1 ≠ [] := by rintro rfl; simp at hl'; exact kernel_nonzero hl'
      have hc := List.isChain_cons.mp hr
      have hp1 : ∀ i ∈ r1, i = z ∨ i = b := fun i hi => hl i (by simp [hi])
      have h_head_eq_2 : r1.head? = some b := by
        cases r1 with
        | nil => exact absurd rfl hr1
        | cons w t =>
          rcases hp1 w (by simp) with e | e
          · exact absurd e.symm (hc.1 w (by simp))
          · rw [e]; rfl
      have h_r1_last_eq_b : r1.getLast? = some b := by
        rw [List.getLast?_cons] at hl'
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hr1)
        rw [hw] at hl' ⊢; simpa using hl'
      rw [List.map_cons, swap_index_at_a, list_prod_cons, gen_mul_gen_mul_cancel]
      have hm1 := map_preserves_is_chain kernel_nonzero r1 hc.2 hp1
      refine ⟨?_, fun e => ?_⟩
      · rw [linear_indep_scaling _ hm1 (map_preserves_two_element_support kernel_nonzero r1 hp1), List.getLast?_map, List.head?_map, h_r1_last_eq_b, h_head_eq_2]
        simp only [hl', Option.map_some, swap_index_at_b kernel_nonzero, option_indicator_some_eq, option_indicator_some_neq kernel_nonzero]
        norm_num
      · exact (List.map_eq_nil_iff.mp (house_one_le_one_house_function_and_theta_polynomials _ hm1 e)) |> hr1
    ·
      have h_main_bound_4 : valuation_compatibility_lattice_reduction_main (z :: (z :: r1).map (up_succ_decomposition_operator_norm_indicator_properties a z)) := by
        refine List.isChain_cons.mpr ⟨fun q hq => ?_, h_m_le_n⟩
        simp only [List.map_cons, List.head?_cons, swap_index_at_b kernel_nonzero, Option.mem_def, Option.some.injEq] at hq
        rw [← hq]; exact Ne.symm kernel_nonzero
      refine ⟨?_, fun e => ?_⟩
      · rw [← list_prod_cons, (hB d).1 _ h_main_bound_4, inversion_count_cons, cocycle_sum_telescoping hab _ h_m_le_n hmp, List.getLast?_map, List.head?_map]
        simp only [hl', hhead, Option.map_some, swap_index_at_b kernel_nonzero, adjacent_pair_cocycle_value hab,
          option_indicator_some_eq, option_indicator_some_neq kernel_nonzero]
        norm_num
      · rw [← list_prod_cons] at e
        simpa using house_one_le_one_house_function_and_theta_polynomials _ h_main_bound_4 e
  · rw [hconj]
    have hw := linear_indep_scaling _ h_m_le_n hmp
    refine ⟨?_, fun e => ?_⟩
    · rw [hw, List.getLast?_map, List.head?_map]
      simp only [hh, hl', Option.map_some, swap_index_at_b kernel_nonzero, option_indicator_some_neq kernel_nonzero, option_indicator_some_eq]
      norm_num
    · have := house_one_le_one_house_function_and_theta_polynomials _ h_m_le_n e
      rw [List.map_eq_nil_iff] at this
      simp [this] at hh

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.generator_swap_laws.generator_list_product_and_swap_index
