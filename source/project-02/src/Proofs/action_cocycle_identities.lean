import Proofs.cocycle_artin_hasse

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.action_cocycle_identities_and_commutators
open bounded_height_framework.height_bound_conjectures_2.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk

variable (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma action_mul_compat_cocycle_weight_difference_3 (v : V) (g h : Order.involution_group (d + 2)) :
    transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

lemma cocycle_identity_cocycle_weight_difference_2 (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

lemma action_identity_left (v : V) : transport_vertex ε v 1 = v := (hW d V ε v).2.1

lemma cocycle_identity_cocycle_weight_difference_3 (v : V) : minimal_poly_product ε v 1 = 1 := (hW d V ε v).2.2.1

lemma action_cocycle_retraction (v : V) (g : Order.involution_group (d + 2)) : transport_vertex ε v (minimal_poly_product ε v g) = transport_vertex ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

lemma action_power_factorial_trivial (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε v (g ^ m) = v := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_mul]
  induction k with
  | zero => simp [action_identity_left hW ε]
  | succ k ih => rw [pow_succ, action_mul_compat_cocycle_weight_difference_3 hW ε, ih, ((hW d V ε v).2.2.2.2 g).2.2.2.2.1]

lemma action_inverse_power_factorial_trivial (m : ℕ) (hm : (Fintype.card V).factorial ∣ m) (v : V)
    (g : Order.involution_group (d + 2)) : transport_vertex ε v (g ^ m)⁻¹ = v := by
  have h := action_mul_compat_cocycle_weight_difference_3 hW ε v (g ^ m)⁻¹ (g ^ m)
  rw [inv_mul_cancel, action_identity_left hW ε, action_power_factorial_trivial hW ε m hm] at h
  exact h.symm

lemma cocycle_stabilizer_substitution (u : V) (z x y w : Order.involution_group (d + 2)) (hz : transport_vertex ε u z = u)
    (h : minimal_poly_product ε u x = minimal_poly_product ε u y) : minimal_poly_product ε u (z * x * w) = minimal_poly_product ε u (z * y * w) := by
  have he : transport_vertex ε u x = transport_vertex ε u y := by
    rw [← action_cocycle_retraction hW ε u x, h, action_cocycle_retraction hW ε u y]
  rw [mul_assoc, mul_assoc, cocycle_identity_cocycle_weight_difference_2 hW ε u z (x * w), cocycle_identity_cocycle_weight_difference_2 hW ε u z (y * w), hz,
    cocycle_identity_cocycle_weight_difference_2 hW ε u x, cocycle_identity_cocycle_weight_difference_2 hW ε u y, h, he]

end Walk

lemma mem_cocycle_weight_difference_2 (S : Finset (Fin (d + 2))) : involution_of_finset S ∈ sub_2 S := by
  unfold involution_of_finset product_eval sub_2
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

section h_section_29

variable (hC : holds_for_generators)
include hC

lemma commutator_nontrivial_implies_nonidentity (a b : Order.involution_group (d + 2)) (h : group_weight_difference involution_weight a b = 1) :
    a ≠ 1 ∧ b ≠ 1 := by
  have h1 : involution_weight (1 : Order.involution_group (d + 2)) = 0 := by
    have := (hC d).inv 1
    rw [inv_one] at this
    omega
  refine ⟨fun ha => ?_, fun hb => ?_⟩
  · subst ha
    simp [group_weight_difference, h1] at h
  · subst hb
    simp only [group_weight_difference, mul_one, h1, (hC d).inv] at h
    omega

end h_section_29

section h_section_36

variable (hC : holds_for_generators)
include hC

lemma commutator_identity_zero : involution_weight (1 : Order.involution_group (d + 2)) = 0 := by
  have h := (hC d).inv 1
  rw [inv_one] at h
  linarith

lemma commutator_antisymmetry (a b : Order.involution_group (d + 2)) : group_weight_difference involution_weight a b = -group_weight_difference involution_weight b a := by
  have h := (hC d).inv (b⁻¹ * a)
  rw [mul_inv_rev, inv_inv] at h
  unfold group_weight_difference
  linarith

lemma cocycle_diagonal_zero (a : Order.involution_group (d + 2)) : group_weight_difference involution_weight a a = 0 := by
  unfold group_weight_difference
  rw [inv_mul_cancel, commutator_identity_zero hC]
  ring

lemma one_left_zero (b : Order.involution_group (d + 2)) : group_weight_difference involution_weight 1 b = 0 := by
  unfold group_weight_difference
  rw [inv_one, one_mul, commutator_identity_zero hC]
  ring

lemma one_right_zero (a : Order.involution_group (d + 2)) : group_weight_difference involution_weight a 1 = 0 := by
  rw [commutator_antisymmetry hC, one_left_zero hC, neg_zero]

lemma commutator_bounded_action_cocycle_identities_and_commutators (a b : Order.involution_group (d + 2)) :
    group_weight_difference involution_weight a b ≤ 1 ∧ -1 ≤ group_weight_difference involution_weight a b := by
  by_cases ha : a = 1
  · subst ha; rw [one_left_zero hC]; omega
  by_cases hb : b = 1
  · subst hb; rw [one_right_zero hC]; omega
  by_cases hab : a = b
  · subst hab; rw [cocycle_diagonal_zero hC]; omega
  rcases (hC d).unit a b ha hb hab with h | h <;> omega

omit hC in
lemma cocycle_cocycle_identity (x y z : Order.involution_group (d + 2)) :
    group_weight_difference involution_weight x y + group_weight_difference involution_weight y z = group_weight_difference involution_weight x z + group_weight_difference involution_weight (x⁻¹ * y) (x⁻¹ * z) := by
  unfold group_weight_difference
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]
  ring

lemma valuation_trivial_transitivity {x y z : Order.involution_group (d + 2)} (h₁ : group_weight_difference involution_weight x y = 1)
    (h₂ : group_weight_difference involution_weight y z = 1) : group_weight_difference involution_weight x z = 1 := by
  have h := cocycle_cocycle_identity x y z
  have b₁ := commutator_bounded_action_cocycle_identities_and_commutators hC x z
  have b₂ := commutator_bounded_action_cocycle_identities_and_commutators hC (x⁻¹ * y) (x⁻¹ * z)
  omega

end h_section_36

section Boundary

variable (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
include hW

lemma action_inv_fixes_stabilizer (u : V) (x : Order.involution_group (d + 2)) (h : transport_vertex ε u x = u) :
    transport_vertex ε u x⁻¹ = u := by
  have := action_mul_compat_cocycle_weight_difference_3 hW ε u x x⁻¹
  rw [mul_inv_cancel, action_identity_left hW ε, h] at this
  exact this.symm

lemma action_preserved_under_power_translation (S : Finset (Fin (d + 2))) (u : V) (j : ℤ) (y : Order.involution_group (d + 2))
    (hz : transport_vertex ε u (involution_of_finset S ^ j) = u) (hy : twisted_all_steps_in_complement ε S u y) : twisted_all_steps_in_complement ε S u (involution_of_finset S ^ j * y) := by
  intro n hn
  apply hy (n - j)
  have hz' := action_inv_fixes_stabilizer hW ε u _ hz
  have := cocycle_stabilizer_substitution hW ε u (involution_of_finset S ^ j)⁻¹ _ _ 1 hz' hn
  rw [mul_one, mul_one, inv_mul_cancel_left, ← zpow_neg, ← zpow_add] at this
  rw [this, neg_add_eq_sub]

lemma action_preserved_under_factorial_power {m : ℕ} (hm : (Fintype.card V).factorial ∣ m) (S : Finset (Fin (d + 2)))
    (u : V) (y : Order.involution_group (d + 2)) (hy : twisted_all_steps_in_complement ε S u y) : twisted_all_steps_in_complement ε S u (y * involution_of_finset S ^ m) := by
  intro n hn
  apply hy (n - m)
  have hE : transport_vertex ε u (y * involution_of_finset S ^ m) = transport_vertex ε u (involution_of_finset S ^ n) := by
    rw [← action_cocycle_retraction hW ε u, hn, action_cocycle_retraction hW ε u]
  have hsplit : involution_of_finset S ^ n = involution_of_finset S ^ (n - m) * involution_of_finset S ^ m := by
    rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
  rw [hsplit, cocycle_identity_cocycle_weight_difference_2 hW ε, cocycle_identity_cocycle_weight_difference_2 hW ε] at hn
  rw [hsplit, action_mul_compat_cocycle_weight_difference_3 hW ε, action_mul_compat_cocycle_weight_difference_3 hW ε, action_power_factorial_trivial hW ε m hm,
    action_power_factorial_trivial hW ε m hm] at hE
  rw [hE] at hn
  exact mul_right_cancel hn

end Boundary

lemma conjugation_cocycle_dichotomy (hC : holds_for_generators) (hW : cocycle_action_axioms) (h_module_ext : chain_of_boxes)
    (ε : Fin (d + 2) → Sym2 V) (m : ℕ) (hm : (Fintype.card V).factorial ∣ m)
    (S : Finset (Fin (d + 2))) (u : V) (r : Order.involution_group (d + 2)) (hr : r ∈ sub_2 S) :
    minimal_poly_product ε u ((involution_of_finset S ^ m)⁻¹ * r * involution_of_finset S ^ m) = minimal_poly_product ε u r ∨
      group_weight_difference involution_weight (minimal_poly_product ε u r) (minimal_poly_product ε u ((involution_of_finset S ^ m)⁻¹ * r * involution_of_finset S ^ m)) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · left
    simp
  have hcu : transport_vertex ε u (involution_of_finset S ^ m) = u := action_power_factorial_trivial hW ε m hm u _
  have inv_pow_action_eq : transport_vertex ε u (involution_of_finset S ^ m)⁻¹ = u := action_inverse_power_factorial_trivial hW ε m hm u _
  have imag_lower_bound : involution_of_finset S ∈ sub_2 S := mem_cocycle_weight_difference_2 S
  have h_mem_filter_5 : ∀ k : ℕ, involution_of_finset S ^ k ∈ sub_2 S := fun k => pow_mem imag_lower_bound k
  by_cases hoff : twisted_all_steps_in_complement ε S u r
  swap
  · left
    simp only [twisted_all_steps_in_complement, not_forall, not_not] at hoff
    obtain ⟨n, hn⟩ := hoff
    rw [cocycle_stabilizer_substitution hW ε u _ _ _ _ inv_pow_action_eq hn]
    have : (involution_of_finset S ^ m)⁻¹ * involution_of_finset S ^ n * involution_of_finset S ^ m = involution_of_finset S ^ n := by
      rw [← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      ring
    rw [this, hn]
  right
  have h_perm_cost_eq_u : transport_vertex ε u (involution_of_finset S ^ (m : ℤ)) = u := by rw [zpow_natCast]; exact hcu
  have h_involution_preserves : ∀ y, twisted_all_steps_in_complement ε S u y → twisted_all_steps_in_complement ε S u (involution_of_finset S ^ m * y) := fun y hy => by
    have := action_preserved_under_power_translation hW ε S u (m : ℤ) y h_perm_cost_eq_u hy
    rwa [zpow_natCast] at this
  have h_twisted_complement : twisted_all_steps_in_complement ε S u (r * involution_of_finset S ^ m) := action_preserved_under_factorial_power hW ε hm S u r hoff
  have tower_growth_result : ∀ k : ℕ, twisted_all_steps_in_complement ε S u (involution_of_finset S ^ (m * k) * r) ∧ involution_of_finset S ^ (m * k) * r ∈ sub_2 S := by
    intro k
    induction k with
    | zero => simpa using ⟨hoff, hr⟩
    | succ k ih =>
      rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
      exact ⟨h_involution_preserves _ ih.1, mul_mem (h_mem_filter_5 m) ih.2⟩
  have hchain := (h_module_ext d V ε S u).2 r hr hoff
  have hconj : ∀ g h, g ∈ sub_2 S → twisted_all_steps_in_complement ε S u g → h ∈ sub_2 S → twisted_all_steps_in_complement ε S u h → ∀ n : ℤ,
      transport_vertex ε u (involution_of_finset S ^ n) = u → group_weight_difference involution_weight (minimal_poly_product ε u (involution_of_finset S ^ n * g))
        (minimal_poly_product ε u (involution_of_finset S ^ n * h)) = group_weight_difference involution_weight (minimal_poly_product ε u g) (minimal_poly_product ε u h) :=
    fun g h hg equiv_left_ne_zero hh h_o_le_h n hn => ((h_module_ext d V ε S u).2 h hh h_o_le_h).2.2.2.2 g hg equiv_left_ne_zero n u hn
  have house_pow_le_pow_house : ∀ k : ℕ, involution_of_finset S ^ (m * (k + 1)) * r = involution_of_finset S ^ (m : ℤ) * (involution_of_finset S ^ (m * k) * r) := by
    intro k
    rw [zpow_natCast, ← mul_assoc, ← pow_add, show m + m * k = m * (k + 1) by ring]
  have reduce_polynomial_identity_to_S : ∀ k : ℕ, group_weight_difference involution_weight (minimal_poly_product ε u (involution_of_finset S ^ (m * k) * r))
      (minimal_poly_product ε u (involution_of_finset S ^ (m * (k + 1)) * r)) = group_weight_difference involution_weight (minimal_poly_product ε u r) (minimal_poly_product ε u (involution_of_finset S ^ m * r)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [house_pow_le_pow_house k, house_pow_le_pow_house (k + 1), hconj _ _ (tower_growth_result k).2 (tower_growth_result k).1 (tower_growth_result (k + 1)).2 (tower_growth_result (k + 1)).1 _ h_perm_cost_eq_u, ih]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hchain.2.2.2.1 r)
  have h_integrable_9 := hN (m * (N + 1)) (by nlinarith)
  have hr1 : minimal_poly_product ε u r ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, cocycle_identity_cocycle_weight_difference_3 hW ε] at this
  have anti_holomorphic_deriv_ne_one : minimal_poly_product ε u (involution_of_finset S ^ m * r) ≠ 1 := by
    have := h_involution_preserves r hoff 0
    rwa [zpow_zero, cocycle_identity_cocycle_weight_difference_3 hW ε] at this
  have h_rk_apply : group_weight_difference involution_weight (minimal_poly_product ε u (involution_of_finset S ^ m * r)) (minimal_poly_product ε u r) = 1 := by
    rcases (commutator_bounded_action_cocycle_identities_and_commutators hC (minimal_poly_product ε u r) (minimal_poly_product ε u (involution_of_finset S ^ m * r))) with ⟨hb1, hb2⟩
    by_cases hs1 : group_weight_difference involution_weight (minimal_poly_product ε u r) (minimal_poly_product ε u (involution_of_finset S ^ m * r)) = 1
    · exfalso
      have cubic_diophantine_bound_for_helper_fn : ∀ k : ℕ, group_weight_difference involution_weight (minimal_poly_product ε u r) (minimal_poly_product ε u (involution_of_finset S ^ (m * (k + 1)) * r)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hs1
        | succ k ih => exact valuation_trivial_transitivity hC ih ((reduce_polynomial_identity_to_S (k + 1)).trans hs1)
      have := cubic_diophantine_bound_for_helper_fn N
      rw [commutator_antisymmetry hC, h_integrable_9] at this
      omega
    by_cases hs0 : group_weight_difference involution_weight (minimal_poly_product ε u r) (minimal_poly_product ε u (involution_of_finset S ^ m * r)) = 0
    · exfalso
      have heq : minimal_poly_product ε u r = minimal_poly_product ε u (involution_of_finset S ^ m * r) := by
        by_contra kernel_nonzero
        rcases (hC d).unit _ _ hr1 anti_holomorphic_deriv_ne_one kernel_nonzero with h | h <;> omega
      have cubic_diophantine_bound_for_helper_fn : ∀ k : ℕ, minimal_poly_product ε u (involution_of_finset S ^ (m * k) * r) = minimal_poly_product ε u r := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show m * (k + 1) = m + m * k by ring, pow_add, mul_assoc]
          have := cocycle_stabilizer_substitution hW ε u (involution_of_finset S ^ m) _ _ 1 hcu ih
          rw [mul_one, mul_one] at this
          rw [this, heq]
      rw [cubic_diophantine_bound_for_helper_fn, cocycle_diagonal_zero hC] at h_integrable_9
      omega
    rw [commutator_antisymmetry hC]
    omega
  have h_remaining_cond := (hchain.2.2.1 m hm0).2
  have h_valuation_filtration := valuation_trivial_transitivity hC h_rk_apply h_remaining_cond
  have hfin := hconj (involution_of_finset S ^ m * r) (r * involution_of_finset S ^ m) (mul_mem (h_mem_filter_5 m) hr) (h_involution_preserves r hoff)
    (mul_mem hr (h_mem_filter_5 m)) h_twisted_complement (-(m : ℤ)) (by rw [zpow_neg, zpow_natCast]; exact inv_pow_action_eq)
  rw [zpow_neg, zpow_natCast, inv_mul_cancel_left, ← mul_assoc] at hfin
  rw [hfin]
  exact h_valuation_filtration

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.action_cocycle_identities_and_commutators
