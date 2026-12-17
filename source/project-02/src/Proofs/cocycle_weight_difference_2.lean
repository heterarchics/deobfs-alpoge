import Proofs.cocycle_weight_differences

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
open bounded_height_framework.height_bound_conjectures_2.Order

local notation "δ" => involution_of_finset Finset.univ

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem cocycle_at_identity_zero (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem cocycle_antisymmetry_cocycle_weight_difference_3 (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    group_weight_difference W h g = -group_weight_difference W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold group_weight_difference
  omega

private theorem cocycle_diagonal_zero (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : group_weight_difference W g g = 0 := by
  unfold group_weight_difference
  rw [inv_mul_cancel, cocycle_at_identity_zero hinv]
  ring

private theorem cocycle_cocycle_identity (g h k : Γ) :
    group_weight_difference W g h + group_weight_difference W h k - group_weight_difference W g k = group_weight_difference W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold group_weight_difference
  rw [e]
  ring

private theorem cocycle_inverse_argument (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    group_weight_difference W a⁻¹ (a⁻¹ * b) = -group_weight_difference W a b := by
  unfold group_weight_difference
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem cocycle_trichotomy {e : Γ} (hC : weight_axioms W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : group_weight_difference W a b = 1 ∨ group_weight_difference W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [cocycle_antisymmetry_cocycle_weight_difference_3 hC.inv]
    omega

private theorem valuation_trivial_transitivity {e : Γ} (hC : weight_axioms W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : group_weight_difference W a b = 1) (hbc : group_weight_difference W b c = 1) : group_weight_difference W a c = 1 := by
  have hcyc := cocycle_cocycle_identity (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [cocycle_antisymmetry_cocycle_weight_difference_3 hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [cocycle_diagonal_zero hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [cocycle_diagonal_zero hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have frame_derivative_formula := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

private theorem action_compatibility_cocycle_weight_difference (hW : cocycle_action_axioms) (v : V) (g h : Order.involution_group (d + 2)) :
    transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem cocycle_mul_composition (hW : cocycle_action_axioms) (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem action_identity_is_identity (hW : cocycle_action_axioms) (v : V) : transport_vertex ε v 1 = v := (hW d V ε v).2.1

private theorem cocycle_identity_is_one_cocycle_weight_difference (hW : cocycle_action_axioms) (v : V) : minimal_poly_product ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem action_idempotent_on_cocycle_image (hW : cocycle_action_axioms) (v : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε v (minimal_poly_product ε v g) = transport_vertex ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem cocycle_idempotent_cocycle_weight_difference (hW : cocycle_action_axioms) (v : V) (g : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (minimal_poly_product ε v g) = minimal_poly_product ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem group_element_in_univ_finset (g : Order.involution_group (d + 2)) : g ∈ sub_2 Finset.univ := by
  unfold sub_2
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.involution_group (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.involution_group (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem action_inverse_cancels_cocycle_weight_difference (hW : cocycle_action_axioms) (u : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε (transport_vertex ε u g) g⁻¹ = u := by
  rw [← action_compatibility_cocycle_weight_difference hW, mul_inv_cancel, action_identity_is_identity hW]

private theorem cocycle_of_action_inverse (hW : cocycle_action_axioms) (u : V) (g : Order.involution_group (d + 2)) :
    minimal_poly_product ε (transport_vertex ε u g) g⁻¹ = (minimal_poly_product ε u g)⁻¹ := by
  have h := cocycle_mul_composition hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, cocycle_identity_is_one_cocycle_weight_difference hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem cocycle_mul_simplification (hW : cocycle_action_axioms) (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (minimal_poly_product ε v g * h) = minimal_poly_product ε v (g * h) := by
  rw [cocycle_mul_composition hW, cocycle_mul_composition hW v g, action_idempotent_on_cocycle_image hW, cocycle_idempotent_cocycle_weight_difference hW]

private theorem cocycle_mul_when_action_fixes_v (hW : cocycle_action_axioms) {v : V} {g : Order.involution_group (d + 2)}
    (hg : transport_vertex ε v g = v) (h : Order.involution_group (d + 2)) : minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε v h := by
  rw [cocycle_mul_composition hW, hg]

private theorem cocycle_insertion_when_action_fixes_v (hW : cocycle_action_axioms) {v : V} {x : Order.involution_group (d + 2)}
    (hx : transport_vertex ε v x = v) (y z : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (x * minimal_poly_product ε v y * z) = minimal_poly_product ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, cocycle_mul_when_action_fixes_v hW hx, cocycle_mul_when_action_fixes_v hW hx, cocycle_mul_simplification hW]

private theorem cocycle_right_cancellation (hW : cocycle_action_axioms) {v : V} {x y g : Order.involution_group (d + 2)}
    (h : minimal_poly_product ε v (x * g) = minimal_poly_product ε v (y * g)) : minimal_poly_product ε v x = minimal_poly_product ε v y := by
  have h1 : transport_vertex ε (transport_vertex ε v x) g = transport_vertex ε (transport_vertex ε v y) g := by
    rw [← action_compatibility_cocycle_weight_difference hW, ← action_compatibility_cocycle_weight_difference hW, ← action_idempotent_on_cocycle_image hW v (x * g), h, action_idempotent_on_cocycle_image hW]
  have hd : transport_vertex ε v x = transport_vertex ε v y :=
    calc transport_vertex ε v x = transport_vertex ε (transport_vertex ε (transport_vertex ε v x) g) g⁻¹ := (action_inverse_cancels_cocycle_weight_difference hW _ g).symm
      _ = transport_vertex ε (transport_vertex ε (transport_vertex ε v y) g) g⁻¹ := by rw [h1]
      _ = transport_vertex ε v y := action_inverse_cancels_cocycle_weight_difference hW _ g
  rw [cocycle_mul_composition hW, cocycle_mul_composition hW, hd] at h
  exact mul_right_cancel h

private theorem membership_equiv_cocycle (hW : cocycle_action_axioms) {v : V} {g : Order.involution_group (d + 2)} :
    twisted_all_steps_in_complement ε .univ v (minimal_poly_product ε v g) ↔ twisted_all_steps_in_complement ε .univ v g := by
  simp only [twisted_all_steps_in_complement, cocycle_idempotent_cocycle_weight_difference hW]

private theorem stabilizer_closed_under_delta_power_right (hW : cocycle_action_axioms) {v : V} {x : Order.involution_group (d + 2)}
    (hx : twisted_all_steps_in_complement ε .univ v x) (m : ℤ) : twisted_all_steps_in_complement ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply cocycle_right_cancellation hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem stabilizer_closed_under_delta_power_left (hW : cocycle_action_axioms) {v : V} {x : Order.involution_group (d + 2)}
    (hx : twisted_all_steps_in_complement ε .univ v x) {m : ℤ} (hm : transport_vertex ε v (δ ^ m) = v) : twisted_all_steps_in_complement ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : minimal_poly_product ε v (δ ^ n) = minimal_poly_product ε v (δ ^ m) * minimal_poly_product ε v (δ ^ (n - m)) := by
    rw [← cocycle_mul_when_action_fixes_v hW hm, ← zpow_add]
    congr 2
    omega
  rw [cocycle_mul_when_action_fixes_v hW hm, e] at hn
  exact mul_left_cancel hn

private theorem action_of_power_when_g_fixes_all (hW : cocycle_action_axioms) {g : Order.involution_group (d + 2)}
    (hg : ∀ u : V, transport_vertex ε u g = u) (m : ℤ) (u : V) : transport_vertex ε u (g ^ m) = u := by
  have h_destruct_2 : transport_vertex ε u g⁻¹ = u := by
    have h := action_inverse_cancels_cocycle_weight_difference hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, action_identity_is_identity hW]
  | succ n ih => rw [zpow_add_one, action_compatibility_cocycle_weight_difference hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, action_compatibility_cocycle_weight_difference hW, ih, h_destruct_2]

private theorem delta_power_card_fixes_element (hW : cocycle_action_axioms) (hR : transitivity_property ε) (u : V) :
    transport_vertex ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => transport_vertex ε w δ
      invFun := fun w => transport_vertex ε w δ⁻¹
      left_inv := fun w => action_inverse_cancels_cocycle_weight_difference hW w _
      right_inv := fun w => by simpa using action_inverse_cancels_cocycle_weight_difference hW (ε := ε) w δ⁻¹ }
  have house_pow_le_pow_house : ∀ (n : ℕ) (w : V), transport_vertex ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, action_identity_is_identity hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.involution_group (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, action_compatibility_cocycle_weight_difference hW, ih, Equiv.Perm.mul_apply]
      rfl
  have h_stability : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, house_pow_le_pow_house]; rfl⟩
  have h_orbit_card : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq h_stability).trans (Equiv.Set.univ V))
  have exists_orthogonal_nilpotent_element : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, h_orbit_card]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [exists_orthogonal_nilpotent_element])
  rw [house_pow_le_pow_house]
  exact h

private theorem pairing_trivial_for_high_power (h_intro_105 : chain_of_boxes) {u : V} {h : Order.involution_group (d + 2)}
    (hh : twisted_all_steps_in_complement ε .univ u h) {m : ℤ} (hm : 0 < m) :
    group_weight_difference involution_weight (minimal_poly_product ε u h) (minimal_poly_product ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((h_intro_105 d V ε Finset.univ u).2 h (group_element_in_univ_finset h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem pairing_eventually_trivial (h_intro_105 : chain_of_boxes) {u : V} {h : Order.involution_group (d + 2)}
    (hh : twisted_all_steps_in_complement ε .univ u h) (g : Order.involution_group (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, group_weight_difference involution_weight (minimal_poly_product ε u (δ ^ n * g)) (minimal_poly_product ε u h) = 1 :=
  ((h_intro_105 d V ε Finset.univ u).2 h (group_element_in_univ_finset h) hh).2.2.2.1 g

private theorem pairing_invariant_under_delta_shift (h_intro_105 : chain_of_boxes) {u : V} {g h : Order.involution_group (d + 2)}
    (hg : twisted_all_steps_in_complement ε .univ u g) (hh : twisted_all_steps_in_complement ε .univ u h) (n : ℤ) {w : V} (hw : transport_vertex ε w (δ ^ n) = u) :
    group_weight_difference involution_weight (minimal_poly_product ε w (δ ^ n * g)) (minimal_poly_product ε w (δ ^ n * h)) =
      group_weight_difference involution_weight (minimal_poly_product ε u g) (minimal_poly_product ε u h) :=
  ((h_intro_105 d V ε Finset.univ u).2 h (group_element_in_univ_finset h) hh).2.2.2.2 g (group_element_in_univ_finset g) hg n w hw

private theorem pairing_invariant_under_delta_k_shift (hW : cocycle_action_axioms) (h_intro_105 : chain_of_boxes)
    (hinv : ∀ g : Order.involution_group (d + 2), involution_weight g⁻¹ = -involution_weight g) {k : ℤ}
    (hk : ∀ u : V, transport_vertex ε u (δ ^ k) = u) {v : V} {a b : Order.involution_group (d + 2)}
    (ha : minimal_poly_product ε v a = a) (hao : twisted_all_steps_in_complement ε .univ v a) (hb : minimal_poly_product ε v b = b)
    (hab : ∀ m : ℤ, b ≠ minimal_poly_product ε v (a * δ ^ m)) :
    group_weight_difference involution_weight (minimal_poly_product ε v (a * δ ^ k)) b = group_weight_difference involution_weight a b := by
  obtain ⟨w, hw⟩ : ∃ w, transport_vertex ε v a = w := ⟨_, rfl⟩
  have hk' : transport_vertex ε w (δ ^ (-k)) = w := by
    have h := action_inverse_cancels_cocycle_weight_difference hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : minimal_poly_product ε w (δ ^ (-k)) = (minimal_poly_product ε w (δ ^ k))⁻¹ := by
    have h := cocycle_of_action_inverse hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have h_val_inv_bound : minimal_poly_product ε w a⁻¹ = a⁻¹ := by rw [← hw, cocycle_of_action_inverse hW, ha]
  have diagonal_neg_x : transport_vertex ε w a⁻¹ = v := by rw [← hw, action_inverse_cancels_cocycle_weight_difference hW]
  have hab' : minimal_poly_product ε w (a⁻¹ * b) = a⁻¹ * b := by rw [cocycle_mul_composition hW, h_val_inv_bound, diagonal_neg_x, hb]
  have e1 : (minimal_poly_product ε v (a * δ ^ k))⁻¹ = minimal_poly_product ε w (δ ^ (-k) * a⁻¹) := by
    rw [cocycle_mul_when_action_fixes_v hW hk', hneg, h_val_inv_bound, cocycle_mul_composition hW, ha, hw, mul_inv_rev]
  have e2 : (minimal_poly_product ε v (a * δ ^ k))⁻¹ * b = minimal_poly_product ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, cocycle_mul_when_action_fixes_v hW hk', cocycle_mul_when_action_fixes_v hW hk', h_val_inv_bound, hab', mul_assoc]
  have h_eq_image : twisted_all_steps_in_complement ε .univ w a⁻¹ := by
    intro n hn
    rw [h_val_inv_bound] at hn
    have hd : transport_vertex ε w (δ ^ n) = v := by rw [← action_idempotent_on_cocycle_image hW w (δ ^ n), ← hn, diagonal_neg_x]
    have h2 := cocycle_of_action_inverse hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have surj_witness_2 : twisted_all_steps_in_complement ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [cocycle_mul_composition hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := pairing_invariant_under_delta_shift h_intro_105 h_eq_image surj_witness_2 (-k) hk'
  rw [h_val_inv_bound, hab', cocycle_inverse_argument hinv] at step
  have h3 := cocycle_inverse_argument hinv (minimal_poly_product ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem pairing_one_preserved_under_delta_power (hW : cocycle_action_axioms) (h_intro_105 : chain_of_boxes) {e : Order.involution_group (d + 2)}
    (hC : weight_axioms involution_weight e) {k : ℤ} (hk : ∀ u : V, transport_vertex ε u (δ ^ k) = u)
    {v : V} {a b : Order.involution_group (d + 2)} (ha : minimal_poly_product ε v a = a) (hao : twisted_all_steps_in_complement ε .univ v a)
    (hb : minimal_poly_product ε v b = b) (hbo : twisted_all_steps_in_complement ε .univ v b) (hab : group_weight_difference involution_weight a b = 1) :
    group_weight_difference involution_weight (minimal_poly_product ε v (a * δ ^ k)) (minimal_poly_product ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = minimal_poly_product ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = minimal_poly_product ε v (b * δ ^ (-m)) := by
          rw [hm, cocycle_mul_simplification hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := pairing_trivial_for_high_power h_intro_105 hbo (neg_pos.mpr h)
        rw [hb, ← hba, cocycle_antisymmetry_cocycle_weight_difference_3 hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [cocycle_diagonal_zero hC.inv] at hab
        omega
      · exact h
    have h4 := pairing_trivial_for_high_power h_intro_105 (stabilizer_closed_under_delta_power_right hW hao k) hm0
    have e : minimal_poly_product ε v (a * δ ^ k * δ ^ m) = minimal_poly_product ε v (b * δ ^ k) := by
      rw [hm, cocycle_mul_simplification hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, minimal_poly_product ε v (b * δ ^ k) ≠ minimal_poly_product ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply cocycle_right_cancellation hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ minimal_poly_product ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, cocycle_mul_simplification hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [pairing_invariant_under_delta_k_shift hW h_intro_105 hC.inv hk ha hao (cocycle_idempotent_cocycle_weight_difference hW v _) h1,
      cocycle_antisymmetry_cocycle_weight_difference_3 hC.inv, pairing_invariant_under_delta_k_shift hW h_intro_105 hC.inv hk hb hbo ha h2,
      cocycle_antisymmetry_cocycle_weight_difference_3 hC.inv, neg_neg, hab]

end Walks

private abbrev stabilizer_subtype {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.involution_group (d + 2) // minimal_poly_product ε v t = t ∧ twisted_all_steps_in_complement ε .univ v t}

theorem curve_properties_axiom_implies_cocycle_existence : curve_properties_imply_cocycle_existence := by
  intro feasible_set_def d V _ _ ε v hR
  have witness_exists_3 := feasible_set_def.order_weight_properties
  have term_xqkbem := feasible_set_def.order_weight_prop_6
  have hW := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  have h_intro_var_25 := feasible_set_def.artin_hasse_axioms
  have h_intro_105 := feasible_set_def.chain
  classical
  have hC : weight_axioms (involution_weight (d := d + 2)) δ := term_xqkbem d
  obtain ⟨k, k_def⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), transport_vertex ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← k_def, zpow_mul, zpow_natCast]
    exact action_of_power_when_g_fixes_all hW (delta_power_card_fixes_element hW hR) m u
  have hk : ∀ u : V, transport_vertex ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, transport_vertex ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have h_k_pos : 0 < k := by
    rw [← k_def]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have kernel_nonzero : ∀ t : stabilizer_subtype ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have strict_total_order : IsStrictTotalOrder (stabilizer_subtype ε v) (fun a b => group_weight_difference involution_weight a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases cocycle_trichotomy hC (kernel_nonzero a) (kernel_nonzero b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [cocycle_diagonal_zero hC.inv] at h
        omega
      trans := fun a b c hab hbc => valuation_trivial_transitivity hC (kernel_nonzero a) (kernel_nonzero c) hab hbc }
  let _ : LinearOrder (stabilizer_subtype ε v) :=
    linearOrderOfSTO (fun a b : stabilizer_subtype ε v => group_weight_difference involution_weight a.1 b.1 = 1)
  have hlt : ∀ a b : stabilizer_subtype ε v, a < b ↔ group_weight_difference involution_weight a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have hz_bound : ∀ t : stabilizer_subtype ε v, twisted_all_steps_in_complement ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact stabilizer_closed_under_delta_power_left hW (stabilizer_closed_under_delta_power_right hW t.2.2 k) (hk' v)
  let generator_map_basis_enumeration_generator_decomposition : stabilizer_subtype ε v → stabilizer_subtype ε v := fun t =>
    ⟨minimal_poly_product ε v (δ ^ (-k) * t.1 * δ ^ k), cocycle_idempotent_cocycle_weight_difference hW _ _, (membership_equiv_cocycle hW).mpr (hz_bound t)⟩
  have h_gen_map_eq : ∀ t, (generator_map_basis_enumeration_generator_decomposition t).1 = minimal_poly_product ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : stabilizer_subtype ε v,
      minimal_poly_product ε v (δ ^ (-k) * t.1 * δ ^ k) = minimal_poly_product ε v (δ ^ (-k) * minimal_poly_product ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, cocycle_mul_when_action_fixes_v hW (hk' v), cocycle_mul_when_action_fixes_v hW (hk' v), cocycle_idempotent_cocycle_weight_difference hW]
  have h_strict_mono_gen_map : StrictMono generator_map_basis_enumeration_generator_decomposition := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [h_gen_map_eq, h_gen_map_eq, hsplit, hsplit, pairing_invariant_under_delta_shift h_intro_105 ((membership_equiv_cocycle hW).mpr (stabilizer_closed_under_delta_power_right hW a.2.2 k))
      ((membership_equiv_cocycle hW).mpr (stabilizer_closed_under_delta_power_right hW b.2.2 k)) (-k) (hk' v), cocycle_idempotent_cocycle_weight_difference hW, cocycle_idempotent_cocycle_weight_difference hW]
    exact pairing_one_preserved_under_delta_power hW h_intro_105 hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have generator_map_surjective : Function.Surjective generator_map_basis_enumeration_generator_decomposition := by
    intro t
    have hoff : twisted_all_steps_in_complement ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact stabilizer_closed_under_delta_power_left hW (stabilizer_closed_under_delta_power_right hW t.2.2 (-k)) (hk v)
    refine ⟨⟨minimal_poly_product ε v (δ ^ k * t.1 * δ ^ (-k)), cocycle_idempotent_cocycle_weight_difference hW _ _, (membership_equiv_cocycle hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show minimal_poly_product ε v (δ ^ (-k) * minimal_poly_product ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [cocycle_insertion_when_action_fixes_v hW (hk' v)]
    have e : (δ : Order.involution_group (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have tower_growth_result : ∀ (n : ℕ) (t : stabilizer_subtype ε v),
      (generator_map_basis_enumeration_generator_decomposition^[n] t).1 = minimal_poly_product ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', h_gen_map_eq, ih, cocycle_insertion_when_action_fixes_v hW (hk' v)]
      congr 1
      push_cast
      group
  have h_product_bound_3 : ∀ s t : stabilizer_subtype ε v, ∃ n : ℕ, t < generator_map_basis_enumeration_generator_decomposition^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (pairing_eventually_trivial h_intro_105 s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : transport_vertex ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : transport_vertex ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have twisted_in_complement : twisted_all_steps_in_complement ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact stabilizer_closed_under_delta_power_left hW (stabilizer_closed_under_delta_power_right hW t.2.2 _) hp
    let t₀ : stabilizer_subtype ε v := ⟨minimal_poly_product ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      cocycle_idempotent_cocycle_weight_difference hW _ _, (membership_equiv_cocycle hW).mpr twisted_in_complement⟩
    let a : stabilizer_subtype ε v := ⟨minimal_poly_product ε v (δ ^ (k * (n : ℤ)) * t.1), cocycle_idempotent_cocycle_weight_difference hW _ _,
      (membership_equiv_cocycle hW).mpr (stabilizer_closed_under_delta_power_left hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos h_k_pos (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := pairing_trivial_for_high_power h_intro_105 ((membership_equiv_cocycle hW).mpr twisted_in_complement) hpos
      rw [cocycle_idempotent_cocycle_weight_difference hW, cocycle_mul_simplification hW] at h4
      have e : minimal_poly_product ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          minimal_poly_product ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.involution_group (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← k_def, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show group_weight_difference involution_weight (minimal_poly_product ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : generator_map_basis_enumeration_generator_decomposition^[n] t₀ = t := by
      apply Subtype.ext
      rw [tower_growth_result]
      show minimal_poly_product ε v (δ ^ (k * -(n : ℤ)) * minimal_poly_product ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [cocycle_insertion_when_action_fixes_v hW hq]
      have e : (δ : Order.involution_group (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (h_strict_mono_gen_map.iterate n) (h1.trans h2)
  let stabilizer_order_iso : stabilizer_subtype ε v ≃o stabilizer_subtype ε v := StrictMono.orderIsoOfSurjective generator_map_basis_enumeration_generator_decomposition h_strict_mono_gen_map generator_map_surjective
  obtain ⟨c, hc, hcz, hcg⟩ := witness_exists_3 (stabilizer_subtype ε v) stabilizer_order_iso h_product_bound_3
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = stabilizer_order_iso t := by
      apply Subtype.ext
      rw [ht]
      show _ = minimal_poly_product ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← k_def, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := (h_intro_var_25 d V ε).2.1 φ ε hφ
    have steps_in_complement : ∀ u : stabilizer_subtype ε v, twisted_all_steps_in_complement ε .univ v (minimal_poly_product ε v (φ u.1)) := fun u =>
      (membership_equiv_cocycle hW).mpr ((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2 v u.1).2.mpr u.2.2)
    let f : stabilizer_subtype ε v → stabilizer_subtype ε v := fun u => ⟨minimal_poly_product ε v (φ u.1), cocycle_idempotent_cocycle_weight_difference hW _ _, steps_in_complement u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show group_weight_difference involution_weight (minimal_poly_product ε v (φ a.1)) (minimal_poly_product ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have h_phi_ne_zero_3 : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (stabilizer_order_iso u) = stabilizer_order_iso (f u) := by
      intro u
      apply Subtype.ext
      show minimal_poly_product ε v (φ (minimal_poly_product ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        minimal_poly_product ε v (δ ^ (-k) * minimal_poly_product ε v (φ u.1) * δ ^ k)
      rw [cocycle_insertion_when_action_fixes_v hW (hk' v),
        ((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.2.2 v (minimal_poly_product ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (cocycle_idempotent_cocycle_weight_difference hW _ _), map_mul, map_mul, h_phi_ne_zero_3, h_phi_ne_zero_3]
    have e_image_finset : s' = f s := Subtype.ext hs
    have cylinder_indicator : t' = f t := Subtype.ext ht
    rw [e_image_finset, cylinder_indicator]
    exact hcg f hf hfz s t

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
