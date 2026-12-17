import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ}

private theorem gen_is_involution_order_weight_and_properties (i : Fin d) : gen i * gen i = (1 : involution_group d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem gen_inverse_eq_gen (i : Fin d) : (gen i)⁻¹ = (gen i : involution_group d) :=
  inv_eq_of_mul_eq_one_right (gen_is_involution_order_weight_and_properties i)

private theorem list_prod_cons (a : Fin d) (l : List (Fin d)) : product_eval (a :: l) = gen a * product_eval l := by
  simp [product_eval]

private def insert_or_skip_element (a : Fin d) : List (Fin d) → List (Fin d)
  | b :: l => if b = a then l else a :: b :: l
  | [] => [a]

private theorem insert_or_skip_involutive (a : Fin d) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) :
    insert_or_skip_element a (insert_or_skip_element a l) = l := by
  match l, hl with
  | [], _ => simp [insert_or_skip_element]
  | b :: [], _ => by_cases h : b = a <;> simp [insert_or_skip_element, h]
  | b :: c :: l, hl =>
    by_cases h : b = a
    · subst h
      have hbc : b ≠ c := (List.isChain_cons.1 hl).1 c (by simp)
      simp [insert_or_skip_element, Ne.symm hbc]
    · simp [insert_or_skip_element, h]

private theorem insert_preserves_sortedness (a : Fin d) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) : valuation_compatibility_lattice_reduction_main (insert_or_skip_element a l) := by
  match l with
  | [] => exact List.isChain_singleton a
  | b :: l =>
    simp only [insert_or_skip_element]
    split_ifs with h
    · exact List.IsChain.tail (l := b :: l) hl
    · exact List.isChain_cons.2 ⟨by simpa [eq_comm] using h, hl⟩

private theorem insert_scales_product_by_generator (a : Fin d) (l : List (Fin d)) : product_eval (insert_or_skip_element a l) = gen a * product_eval l := by
  match l with
  | [] => simp [insert_or_skip_element, product_eval]
  | b :: l =>
    simp only [insert_or_skip_element]
    split_ifs with h
    · subst h
      rw [list_prod_cons, ← mul_assoc, gen_is_involution_order_weight_and_properties, one_mul]
    · rw [list_prod_cons]

private def bounded_list_permutation (a : Fin d) : Equiv.Perm {l : List (Fin d) // valuation_compatibility_lattice_reduction_main l} where
  toFun l := ⟨insert_or_skip_element a l.1, insert_preserves_sortedness a l.2⟩
  invFun l := ⟨insert_or_skip_element a l.1, insert_preserves_sortedness a l.2⟩
  left_inv l := Subtype.ext (insert_or_skip_involutive a l.2)
  right_inv l := Subtype.ext (insert_or_skip_involutive a l.2)

private def order_to_perm_action : involution_group d →* Equiv.Perm {l : List (Fin d) // valuation_compatibility_lattice_reduction_main l} :=
  PresentedGroup.toGroup (f := bounded_list_permutation) (by
    rintro _ ⟨i, rfl⟩
    ext l : 2
    simp [bounded_list_permutation, insert_or_skip_involutive i l.2])

private theorem bounded_list_action_on_generators (a : Fin d) (l : {l : List (Fin d) // valuation_compatibility_lattice_reduction_main l}) :
    (order_to_perm_action (gen a) l).1 = insert_or_skip_element a l.1 := by
  simp [order_to_perm_action, gen, bounded_list_permutation]

private theorem word_config_reconstruction {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) :
    (order_to_perm_action (product_eval l) ⟨[], List.isChain_nil⟩).1 = l := by
  induction l with
  | nil => simp [product_eval]
  | cons a l ih =>
    have hl' : valuation_compatibility_lattice_reduction_main l := (List.isChain_cons.1 hl).2
    rw [list_prod_cons, map_mul, Equiv.Perm.mul_apply, bounded_list_action_on_generators, ih hl']
    match l, hl with
    | [], _ => rfl
    | b :: l, hl =>
      have hab : a ≠ b := (List.isChain_cons.1 hl).1 b (by simp)
      simp [insert_or_skip_element, Ne.symm hab]

private theorem roundtrip_chain_object_to_chain (g : involution_group d) : product_eval (order_to_perm_action g ⟨[], List.isChain_nil⟩).1 = g := by
  have hg : g ∈ Subgroup.closure (Set.range
      (PresentedGroup.of (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction_left with
  | one => simp [product_eval]
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_mul, Equiv.Perm.mul_apply]
    erw [bounded_list_action_on_generators i, insert_scales_product_by_generator, ih]
    rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    erw [gen_inverse_eq_gen i, map_mul, Equiv.Perm.mul_apply, bounded_list_action_on_generators i, insert_scales_product_by_generator, ih]

theorem vanishing_power_ideal_membership_result : rigidity_property := by
  intro d g
  refine ⟨(order_to_perm_action g ⟨[], List.isChain_nil⟩).1, ⟨(order_to_perm_action g _).2, roundtrip_chain_object_to_chain g⟩, ?_⟩
  rintro l ⟨hl, rfl⟩
  exact (word_config_reconstruction hl).symm

end bounded_height_framework.height_bound_conjectures_2.Order
