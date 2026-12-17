import Proofs.cocycle_artin_hasse

open Equiv

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.palindrome_group_product_properties
open bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms bounded_height_framework.height_bound_conjectures_2.Order

private theorem gen_sq_eq_one {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.involution_group d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.involution_group d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem list_prod_append {d : ℕ} (l l' : List (Fin d)) : product_eval (l ++ l') = product_eval l * product_eval l' := by
  simp [product_eval]

private theorem reverse_inverse {d : ℕ} (l : List (Fin d)) : product_eval l.reverse = (product_eval l)⁻¹ := by
  induction l with
  | nil => simp [product_eval]
  | cons a l ih =>
    rw [List.reverse_cons, list_prod_append, ih]
    have h : product_eval [a] = gen a := by simp [product_eval]
    have h' : product_eval (a :: l) = gen a * product_eval l := by simp [product_eval]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (gen_sq_eq_one a)]

private theorem palindrome_decomposition {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → valuation_compatibility_lattice_reduction_main l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn kernel_nonzero hr hp
    obtain ⟨b, epsilon_index, rfl⟩ := List.exists_cons_of_ne_nil kernel_nonzero
    rcases List.eq_nil_or_concat epsilon_index with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [valuation_compatibility_lattice_reduction_main])
    · have hrk : valuation_compatibility_lattice_reduction_main (e :: k) := by
        unfold valuation_compatibility_lattice_reduction_main at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem no_involutions_under_conditions (hN : rigidity_property) (hW : cocycle_action_axioms) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.involution_group (d + 2))
    (h_deriv_formula : minimal_poly_product ε v g = g) (h_offset_bound : transport_vertex ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.involution_group (d + 2)),
      transport_vertex ε z (g * h) = transport_vertex ε (transport_vertex ε z g) h ∧ minimal_poly_product ε z (g * h) = minimal_poly_product ε z g * minimal_poly_product ε (transport_vertex ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have h_degree_bound_34 : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold valuation_compatibility_lattice_reduction_main at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [reverse_inverse, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have kernel_nonzero : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [product_eval])
  obtain ⟨u, a, hu⟩ := palindrome_decomposition l.length l rfl kernel_nonzero hr h_degree_bound_34
  have hg' : g = product_eval u * gen a * (product_eval u)⁻¹ := by
    rw [← hw, hu, list_prod_append, ← reverse_inverse]
    simp [product_eval, mul_assoc]
  set h := product_eval u
  set w := transport_vertex ε v h
  have hinj : ∀ z z', transport_vertex ε z h⁻¹ = transport_vertex ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : transport_vertex ε (transport_vertex ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : transport_vertex ε (transport_vertex ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have moller_column_decomposition : transport_vertex ε v g = transport_vertex ε (rmk_dual (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have modular_difference_expression_derivative : transport_vertex ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : rmk_dual (ε a) w = w := hinj _ _ (by rw [← moller_column_decomposition, h_offset_bound, modular_difference_expression_derivative])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [rmk_dual, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have diagonal_neg_x : minimal_poly_product ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← h_deriv_formula, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, diagonal_neg_x, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.permutation_cycle_identities.palindrome_group_product_properties
