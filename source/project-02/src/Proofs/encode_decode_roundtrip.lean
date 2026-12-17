import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.encode_decode_roundtrip_and_cocycle
open bounded_height_framework.height_bound_conjectures_2.Order Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

lemma gen_is_involution_order_weight_and_properties (x : Fin d) : gen x * gen x = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of x) * PresentedGroup.mk _ (FreeGroup.of x) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨x, rfl⟩

lemma list_prod_cons (x : Fin d) (l : List (Fin d)) : product_eval (x :: l) = gen x * product_eval l := by
  simp [product_eval]

lemma list_prod_append (l m : List (Fin d)) : product_eval (l ++ m) = product_eval l * product_eval m := by
  simp [product_eval]

lemma roundtrip_inverse (hN : rigidity_property) (g : involution_group d) : valuation_compatibility_lattice_reduction_main (approx_construction g) ∧ product_eval (approx_construction g) = g :=
  Classical.epsilon_spec (hN d g).exists

lemma roundtrip_left_inverse (hN : rigidity_property) {g : involution_group d} {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) (h : product_eval l = g) :
    approx_construction g = l :=
  (hN d g).unique (roundtrip_inverse hN g) ⟨hl, h⟩

lemma encode_identity_is_nil (hN : rigidity_property) : approx_construction (1 : involution_group d) = [] :=
  roundtrip_left_inverse hN List.isChain_nil (by simp [product_eval])

lemma decode_identity_implies_nil (hN : rigidity_property) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) (h : product_eval l = 1) :
    l = [] := by
  rw [← roundtrip_left_inverse hN hl h, encode_identity_is_nil hN]

lemma sign_via_decode_encode (g : involution_group d) : involution_weight g = list_sign_sum (approx_construction g) := rfl

lemma sign_via_list_encode (hN : rigidity_property) {l : List (Fin d)} (hl : valuation_compatibility_lattice_reduction_main l) : involution_weight (product_eval l) = list_sign_sum l := by
  rw [sign_via_decode_encode, roundtrip_left_inverse hN hl rfl]

lemma sym2_map_apply_eq (e : Sym2 V) (σ : Perm V) : rmk_dual (e.map σ) = σ * rmk_dual e * σ⁻¹ := by
  induction e using Sym2.ind with
  | h p q => simp [rmk_dual, Sym2.map_mk, Sym2.lift_mk, swap_apply_apply]

lemma down_down_id (e : Sym2 V) (v : V) : rmk_dual e (rmk_dual e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [rmk_dual, Sym2.lift_mk, swap_apply_self]

lemma swap_of_not_mem {e : Sym2 V} {v : V} (frame_derivative_formula : v ∉ e) : rmk_dual e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at frame_derivative_formula
    simp [rmk_dual, Sym2.lift_mk, swap_apply_of_ne_of_ne frame_derivative_formula.1 frame_derivative_formula.2]

section Laws
variable [Fintype V] (hw : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
include hw

lemma action_compatibility_cocycle_weight_difference (v : V) (g h : Order.involution_group (d + 2)) : transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

lemma cocycle_mul_composition (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

lemma action_identity_is_identity (v : V) : transport_vertex ε v 1 = v := (hw d V ε v).2.1

lemma cocycle_identity_is_one_cocycle_weight_difference (v : V) : minimal_poly_product ε v 1 = 1 := (hw d V ε v).2.2.1

lemma action_of_generator (v : V) (i : Fin (d + 2)) : transport_vertex ε v (gen i) = rmk_dual (ε i) v :=
  ((hw d V ε v).2.2.2.1 i).1

lemma cocycle_of_generator (v : V) (i : Fin (d + 2)) : minimal_poly_product ε v (gen i) = if v ∈ ε i then gen i else 1 :=
  ((hw d V ε v).2.2.2.1 i).2

lemma trivial_cocycle_implies_trivial_action {v : V} {g : Order.involution_group (d + 2)} (h : minimal_poly_product ε v g = 1) : transport_vertex ε v g = v := by
  rw [← ((hw d V ε v).2.2.2.2 g).2.1, h, action_identity_is_identity hw]

lemma cocycle_support_in_finset {S : Finset (Fin (d + 2))} {v : V} {g : Order.involution_group (d + 2)} (hg : g ∈ sub_2 S) :
    minimal_poly_product ε v g ∈ sub_2 S ∧ ∀ i ∈ approx_construction (minimal_poly_product ε v g), i ∈ S := by
  have h1 := (((hw d V ε v).2.2.2.2 g).2.2.2.2.2 S hg).1
  exact ⟨h1, (((hw d V ε v).2.2.2.2 (minimal_poly_product ε v g)).2.2.2.2.2 S h1).2⟩

end Laws

section Swap
variable [Fintype V] {a b : Fin (d + 2)} {φ : MulAut (Order.involution_group (d + 2))} {ε ε' : Fin (d + 2) → Sym2 V}

lemma action_invariant_under_relabeling (hN : rigidity_property) (hw : cocycle_action_axioms) (hφ : adjacent_transvection a b φ) (hb : ε' b = ε a)
    (ha : ε' a = (ε b).map (rmk_dual (ε a))) (ho : ∀ i, i ≠ a → i ≠ b → ε' i = ε i) (v : V)
    (g : Order.involution_group (d + 2)) : transport_vertex ε' v (φ g) = transport_vertex ε v g := by
  have hgen : ∀ (i : Fin (d + 2)) (v : V), transport_vertex ε' v (φ (gen i)) = rmk_dual (ε i) v := by
    intro i v
    by_cases hia : i = a
    · subst hia
      rw [hφ.2.1, action_of_generator hw, hb]
    by_cases hib : i = b
    · subst hib
      rw [hφ.2.2.1, action_compatibility_cocycle_weight_difference hw, action_compatibility_cocycle_weight_difference hw, action_of_generator hw, action_of_generator hw, action_of_generator hw, hb, ha, sym2_map_apply_eq]
      simp [Perm.mul_apply, down_down_id]
    rw [(hφ.2.2.2 i hia hib), action_of_generator hw, ho i hia hib]
  have key : ∀ (l : List (Fin (d + 2))) (v : V), transport_vertex ε' v (φ (product_eval l)) = transport_vertex ε v (product_eval l) := by
    intro l
    induction l with
    | nil => intro v; simp [product_eval, action_identity_is_identity hw]
    | cons i l ih =>
      intro v
      rw [list_prod_cons, map_mul, action_compatibility_cocycle_weight_difference hw, action_compatibility_cocycle_weight_difference hw, hgen, action_of_generator hw, ih]
  rw [← (roundtrip_inverse hN g).2]
  exact key _ v

end Swap

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.encode_decode_roundtrip_and_cocycle
