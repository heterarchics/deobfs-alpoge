import Proofs.cocycle_weight_differences

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open group_cocycle_and_valuation_axioms

section Circular

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma valuation_antisymmetry (hW : Order.weight_axioms W δ) (a b : Γ) : Order.group_weight_difference W b a = -Order.group_weight_difference W a b := by
  have h := hW.inv (a⁻¹ * b)
  rw [mul_inv_rev, inv_inv] at h
  unfold Order.group_weight_difference
  linarith

private lemma valuation_trivial_transitivity (hW : Order.weight_axioms W δ) {a b c : Γ} (hab : Order.group_weight_difference W a b = 1)
    (hbc : Order.group_weight_difference W b c = 1) : Order.group_weight_difference W a c = 1 := by
  have h1 : W 1 = 0 := by
    have h := hW.inv 1
    rw [inv_one] at h
    omega
  have ha : a ≠ 1 := by
    rintro rfl
    simp [Order.group_weight_difference, h1] at hab
  have hb : b ≠ 1 := by
    rintro rfl
    simp [Order.group_weight_difference, h1] at hbc
  have hc : c ≠ 1 := by
    rintro rfl
    simp [Order.group_weight_difference, h1, hW.inv] at hbc
  have hab' : a ≠ b := by
    rintro rfl
    simp [Order.group_weight_difference, h1] at hab
  have hbc' : b ≠ c := by
    rintro rfl
    simp [Order.group_weight_difference, h1] at hbc
  have hac : a ≠ c := by
    rintro rfl
    have := valuation_antisymmetry hW a b
    omega
  have key : Order.group_weight_difference W a c = Order.group_weight_difference W a b + Order.group_weight_difference W b c - Order.group_weight_difference W (a⁻¹ * b) (a⁻¹ * c) := by
    have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
    unfold Order.group_weight_difference
    rw [e]
    ring
  have h2 := hW.unit (a⁻¹ * b) (a⁻¹ * c) (fun e => hab' (inv_mul_eq_one.mp e))
    (fun e => hac (inv_mul_eq_one.mp e)) (fun e => hbc' (mul_left_cancel e))
  have h3 := hW.unit a c ha hc hac
  omega

private lemma valuation_le_transitivity (hW : Order.weight_axioms W δ) {a b c : Γ} (h1 : a = b ∨ Order.group_weight_difference W a b = 1)
    (h2 : b = c ∨ Order.group_weight_difference W b c = 1) : a = c ∨ Order.group_weight_difference W a c = 1 := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr h2
  · exact Or.inr h1
  · exact Or.inr (valuation_trivial_transitivity hW h1 h2)

private lemma valuation_group_aut_product {G : Type} [Group G] (hW : Order.weight_axioms W δ) (f : G → Γ)
    (l : List (MulAut G)) (hl : ∀ ψ ∈ l, ∀ g, f g = f (ψ g) ∨ Order.group_weight_difference W (f g) (f (ψ g)) = 1)
    (g : G) : f g = f (l.prod g) ∨ Order.group_weight_difference W (f g) (f (l.prod g)) = 1 := by
  induction l generalizing g with
  | nil => exact Or.inl (by simp)
  | cons ψ t ih =>
    rw [List.prod_cons, MulAut.mul_apply]
    exact valuation_le_transitivity hW (ih (fun ψ' hψ' => hl ψ' (List.mem_cons_of_mem _ hψ')) g)
      (hl ψ (by simp) (t.prod g))

end Circular

theorem main_result_227 : hypothesis_bundle_implies_factorial_divisibility_fixed := by
  intro feasible_set_def hO d V _ _ ε m col φ l hm hdvd hmono hφ hl hfix i v
  have hC := feasible_set_def.order_weight_prop_6
  have hW := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  have hN := feasible_set_def.prop_chain_to_o_2
  have hF := feasible_set_def.h_cocycle_preservation
  by_contra nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  obtain ⟨h, card_bound_11, hoff⟩ := hO d V ε (transport_object col i) v nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have step : ∀ ψ : MulAut (Order.involution_group (d + 2)), (∃ col', Monotone col' ∧ smooth_bump_function col' m ψ) → ∀ g,
      minimal_poly_product ε v g = minimal_poly_product ε v (ψ g) ∨ Order.group_weight_difference Order.involution_weight (minimal_poly_product ε v g) (minimal_poly_product ε v (ψ g)) = 1 := by
    rintro ψ ⟨col', h_finrank_mono, hψ⟩ g
    rcases (hF d V ε m col' ψ hdvd h_finrank_mono hψ v g).2 with e | e
    · exact Or.inl e.symm
    · exact Or.inr e
  have h_deriv_eq_2 : minimal_poly_product ε v (φ h) = minimal_poly_product ε v h := by
    have e := hfix v h
    rw [MulAut.mul_apply] at e
    rcases step φ ⟨col, hmono, hφ⟩ h with e1 | e1
    · exact e1.symm
    · rcases valuation_group_aut_product (hC d) (minimal_poly_product ε v) l (fun ψ hψ => step ψ (hl ψ hψ)) (φ h) with e2 | e2
      · rw [e] at e2
        exact e2
      · rw [e] at e2
        have := valuation_antisymmetry (hC d) (minimal_poly_product ε v h) (minimal_poly_product ε v (φ h))
        omega
  have hconj : ∀ g ∈ sub_2 (transport_object col i),
      φ g = (Order.involution_of_finset (transport_object col i) ^ m)⁻¹ * g * Order.involution_of_finset (transport_object col i) ^ m := by
    intro g hg
    unfold sub_2 at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      have hb : transport_object col j = transport_object col i := by
        simp only [transport_object, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        ext k
        simp [transport_object, hj]
      rw [hφ j, hb]
    | one => simp
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]; group
    | inv x _ hx => rw [map_inv, hx]; group
  have house_pow_le_pow_house : ∀ (y : Order.involution_group (d + 2)) (n : ℕ), transport_vertex ε v y = v → transport_vertex ε v (y ^ n) = v := by
    intro y n hy
    induction n with
    | zero => simpa using (hW d V ε v).2.1
    | succ n ih => rw [pow_succ, (((hW d V ε v).2.2.2.2 _).1 y).1, ih, hy]
  have hx : transport_vertex ε v (Order.involution_of_finset (transport_object col i) ^ m) = v := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, pow_mul]
    exact house_pow_le_pow_house _ k ((hW d V ε v).2.2.2.2 _).2.2.2.2.1
  have h_finset_poly_bound : ∀ g, minimal_poly_product ε v (Order.involution_of_finset (transport_object col i) ^ m * g) =
      minimal_poly_product ε v (Order.involution_of_finset (transport_object col i) ^ m) * minimal_poly_product ε v g := by
    intro g
    rw [(((hW d V ε v).2.2.2.2 _).1 g).2, hx]
  refine hN d V ε (transport_object col i) v h card_bound_11 hoff m m hm hx ?_
  rw [h_finset_poly_bound, ← h_deriv_eq_2, hconj h card_bound_11, ← h_finset_poly_bound]
  congr 1
  group

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
