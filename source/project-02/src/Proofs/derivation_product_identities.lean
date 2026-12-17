import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ}

private lemma gen_is_involution_order_weight_and_properties (i : Fin d) : gen i * gen i = 1 := by
  unfold gen
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma gen_inverse_eq_gen (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_left (gen_is_involution_order_weight_and_properties i)

private lemma list_prod_append (u v : List (Fin d)) : product_eval (u ++ v) = product_eval u * product_eval v := by
  simp [product_eval, List.map_append, List.prod_append]

private lemma reverse_inverse (l : List (Fin d)) : product_eval l.reverse = (product_eval l)⁻¹ := by
  rw [product_eval, product_eval, List.prod_inv_reverse, List.map_map, List.map_reverse]
  simp [Function.comp_def, gen_inverse_eq_gen]

private lemma antisymmetric_order_weight_and_properties (x y : Option (Fin d)) : borel_step y x = -borel_step x y := by
  rcases x with _ | a <;> rcases y with _ | b <;> simp [borel_step, ← Int.sign_neg]

private lemma inversion_count_cons (a : Fin d) (l : List (Fin d)) :
    list_sign_sum (a :: l) = borel_step (some a) l.head? + list_sign_sum l := by
  cases l with
  | nil => simp [list_sign_sum, borel_step]
  | cons b t => simp [list_sign_sum]

private lemma append_formula (u v : List (Fin d)) :
    list_sign_sum (u ++ v) = list_sign_sum u + borel_step u.getLast? v.head? + list_sign_sum v := by
  induction u with
  | nil => simp [list_sign_sum, borel_step]
  | cons a t ih =>
    rw [List.cons_append, inversion_count_cons, ih, inversion_count_cons a t]
    cases t with
    | nil => simp [list_sign_sum, borel_step]
    | cons b s =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      ring

private lemma reverse_negation (l : List (Fin d)) : list_sign_sum l.reverse = -list_sign_sum l := by
  induction l with
  | nil => simp [list_sign_sum]
  | cons a t ih =>
    rw [List.reverse_cons, append_formula, ih, List.getLast?_reverse, inversion_count_cons a t,
      List.head?_cons, antisymmetric_order_weight_and_properties (some a) t.head?, show list_sign_sum [a] = 0 from rfl]
    ring

private lemma reverse_preserved {l : List (Fin d)} (h : valuation_compatibility_lattice_reduction_main l) : valuation_compatibility_lattice_reduction_main l.reverse :=
  List.isChain_reverse.2 (h.imp fun _ _ hab => hab.symm)

private lemma sign_via_list_encode (hN : rigidity_property) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) :
    involution_weight (product_eval l) = list_sign_sum l := by
  have hs := Classical.epsilon_spec (p := fun l' => valuation_compatibility_lattice_reduction_main l' ∧ product_eval l' = product_eval l) ⟨l, hl, rfl⟩
  obtain ⟨_, _, huniq⟩ := hN d (product_eval l)
  unfold involution_weight
  rw [(huniq _ hs).trans (huniq l ⟨hl, rfl⟩).symm]

private lemma list_common_prefix_split (l l' : List (Fin d)) :
    ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a := by
  induction l generalizing l' with
  | nil => exact ⟨[], [], l', by simp, by simp, by simp⟩
  | cons a t ih =>
    cases l' with
    | nil => exact ⟨[], a :: t, [], by simp, by simp, by simp⟩
    | cons b t' =>
      by_cases hab : a = b
      · obtain ⟨u, v, w, h1, h2, h3⟩ := ih t'
        exact ⟨a :: u, v, w, by simp [h1], by simp [h2, hab], h3⟩
      · exact ⟨[], a :: t, b :: t', by simp, by simp, by simp [Ne.symm hab]⟩

theorem order_main_result : implies_field_extension_valuation_4 := by
  intro hN d
  refine ⟨fun l hl => sign_via_list_encode hN hl, append_formula, ?_, list_common_prefix_split, ?_⟩
  · intro g
    obtain ⟨l, ⟨hl, rfl⟩, -⟩ := hN d g
    rw [← reverse_inverse, sign_via_list_encode hN (reverse_preserved hl), sign_via_list_encode hN hl, reverse_negation]
  · intro u v w huv huw hvw
    have frame_derivative_formula : valuation_compatibility_lattice_reduction_main v := (List.isChain_append.1 huv).2.1
    have hw : valuation_compatibility_lattice_reduction_main w := (List.isChain_append.1 huw).2.1
    have hvw' : valuation_compatibility_lattice_reduction_main (v.reverse ++ w) := by
      refine List.isChain_append.2 ⟨reverse_preserved frame_derivative_formula, hw, ?_⟩
      intro x hx y hy
      rw [List.getLast?_reverse] at hx
      rintro rfl
      exact hvw x hx hy
    have H_product_rule : (product_eval (u ++ v))⁻¹ * product_eval (u ++ w) = product_eval (v.reverse ++ w) := by
      rw [list_prod_append, list_prod_append, list_prod_append, reverse_inverse]
      group
    unfold group_weight_difference
    rw [H_product_rule, sign_via_list_encode hN huv, sign_via_list_encode hN huw, sign_via_list_encode hN hvw', append_formula, append_formula,
      append_formula, reverse_negation, List.getLast?_reverse]
    ring

end bounded_height_framework.height_bound_conjectures_2.Order
