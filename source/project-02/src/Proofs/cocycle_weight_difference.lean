import Proofs.cocycle_artin_hasse

open Filter bounded_height_framework.height_bound_conjectures_2.Order

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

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

private theorem one_left_zero (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : group_weight_difference W 1 g = 0 := by
  unfold group_weight_difference
  rw [inv_one, one_mul, cocycle_at_identity_zero hinv]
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

private theorem cocycle_bounded_by_one {e : Γ} (hC : weight_axioms W e) (a b : Γ) : group_weight_difference W a b ≤ 1 := by
  by_cases ha : a = 1
  · subst ha
    rw [one_left_zero hC.inv]
    omega
  by_cases hb : b = 1
  · subst hb
    unfold group_weight_difference
    rw [mul_one, hC.inv, cocycle_at_identity_zero hC.inv]
    omega
  by_cases hab : a = b
  · subst hab
    rw [cocycle_diagonal_zero hC.inv]
    omega
  rcases hC.unit a b ha hb hab with h | h <;> omega

end Orientation

section hypothesis_bundle_cocycle_weight_difference

variable {d : ℕ}

private theorem list_prod_append (l l' : List (Fin d)) : product_eval (l ++ l') = product_eval l * product_eval l' := by
  simp [product_eval]

private theorem gen_sq_eq_one (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private theorem split_list_product_decomposition (y : List (Fin d)) : ∀ x : List (Fin d), valuation_compatibility_lattice_reduction_main x → valuation_compatibility_lattice_reduction_main y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ valuation_compatibility_lattice_reduction_main (x₁ ++ y₂) ∧
      product_eval (x₁ ++ y₂) = product_eval x * product_eval y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [product_eval]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : valuation_compatibility_lattice_reduction_main y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : valuation_compatibility_lattice_reduction_main x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, list_prod_append, show a :: y = [a] ++ y from rfl, list_prod_append]
      simp only [product_eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), gen_sq_eq_one, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [list_prod_append]⟩
      rw [valuation_compatibility_lattice_reduction_main, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v frame_derivative_formula kernel_nonzero
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at frame_derivative_formula
      subst frame_derivative_formula kernel_nonzero
      exact hl hu

private theorem eventually_cocycle_one (hN : rigidity_property) (hB : tower_solution) (P x : ℕ → Order.involution_group (d + 2))
    (H : Order.involution_group (d + 2)) (L : ℕ) (hP : Function.Injective P)
    (h_height_bound_20 : ∀ n, 0 < n → group_weight_difference involution_weight (P n) H = 1) (hx : ∀ n, (approx_construction (x n)).length ≤ L) :
    ∀ᶠ n in atTop, group_weight_difference involution_weight (P n * x n) H = 1 := by
  have bounded_integer_matrix_span : ∀ g : Order.involution_group (d + 2), valuation_compatibility_lattice_reduction_main (approx_construction g) ∧ product_eval (approx_construction g) = g := fun g =>
    Classical.epsilon_spec (p := fun l => valuation_compatibility_lattice_reduction_main l ∧ product_eval l = g) (hN (d + 2) g).exists
  have hlen : ∀ᶠ n in atTop, (approx_construction H).length + L < (approx_construction (P n)).length := by
    have hinj : Function.Injective fun n => approx_construction (P n) := fun a b e => hP (by
      rw [← (bounded_integer_matrix_span (P a)).2, ← (bounded_integer_matrix_span (P b)).2]
      exact congrArg product_eval e)
    have hfin : {n | (approx_construction (P n)).length ≤ (approx_construction H).length + L}.Finite :=
      (List.finite_length_le (Fin (d + 2)) _).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simp only [not_le] at hn
    exact hn
  filter_upwards [hlen, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨h_has_fderiv_2, hpW⟩ := bounded_integer_matrix_span (P n)
  obtain ⟨h_abs_m_eq, threshold_bound⟩ := bounded_integer_matrix_span H
  obtain ⟨q_ne_zero_x, hqW⟩ := bounded_integer_matrix_span (x n)
  obtain ⟨-, -, -, hsplit, neg_low_s⟩ := hB (d + 2)
  obtain ⟨x₁, x₂, y₂, hx12, hx2, h_main_bound_4, hw⟩ := split_list_product_decomposition (approx_construction (x n)) (approx_construction (P n)) h_has_fderiv_2 q_ne_zero_x
  obtain ⟨u, v', w', hp, hm, hhead⟩ := hsplit (approx_construction (P n)) (approx_construction H)
  have l1 := congrArg List.length hx12
  have q_times_H1_times_exp_le_H1_pi := congrArg List.length hm
  have H1_pi_plus_terms_le_exp_T := congrArg List.length hp
  have hxn := hx n
  simp only [List.length_append] at l1 q_times_H1_times_exp_le_H1_pi H1_pi_plus_terms_le_exp_T
  obtain ⟨a, v'', rfl⟩ : ∃ a v'', v' = a :: v'' := by
    cases v' with
    | nil => simp at H1_pi_plus_terms_le_exp_T; omega
    | cons a v'' => exact ⟨a, v'', rfl⟩
  have hpre : (u ++ [a]) <+: x₁ := by
    apply List.prefix_of_prefix_length_le (l₃ := approx_construction (P n))
    · rw [hp]
      exact ⟨v'', by simp⟩
    · rw [hx12]
      exact List.prefix_append _ _
    · simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨t, ht⟩ := hpre
  have hxy : x₁ ++ y₂ = u ++ a :: (t ++ y₂) := by
    rw [← ht]
    simp
  have e1 := neg_low_s u (a :: v'') w' (hp ▸ h_has_fderiv_2) (hm ▸ h_abs_m_eq) hhead
  have e2 := neg_low_s u (a :: (t ++ y₂)) w' (hxy ▸ h_main_bound_4) (hm ▸ h_abs_m_eq) fun b hb => hhead b (by simpa using hb)
  have hX : product_eval (u ++ a :: (t ++ y₂)) = P n * x n := by
    rw [← hxy, hw, hpW, hqW]
  calc group_weight_difference involution_weight (P n * x n) H = group_weight_difference involution_weight (product_eval (u ++ a :: (t ++ y₂))) (product_eval (u ++ w')) := by
        rw [hX, ← hm, threshold_bound]
    _ = group_weight_difference involution_weight (product_eval (u ++ a :: v'')) (product_eval (u ++ w')) := by
        rw [e2, e1]
        rfl
    _ = group_weight_difference involution_weight (P n) H := by rw [← hp, hpW, ← hm, threshold_bound]
    _ = 1 := h_height_bound_20 n hpos

end hypothesis_bundle_cocycle_weight_difference

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
  {S : Finset (Fin (d + 2))}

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

private theorem group_action_periodicity (hW : cocycle_action_axioms) (v : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε v (g ^ (Fintype.card V).factorial) = v :=
  ((hW d V ε v).2.2.2.2 g).2.2.2.2.1

private theorem action_inverse_cancels_cocycle_weight_difference (hW : cocycle_action_axioms) (u : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε (transport_vertex ε u g) g⁻¹ = u := by
  rw [← action_compatibility_cocycle_weight_difference hW, mul_inv_cancel, action_identity_is_identity hW]

private theorem cocycle_of_action_inverse (hW : cocycle_action_axioms) (u : V) (g : Order.involution_group (d + 2)) :
    minimal_poly_product ε (transport_vertex ε u g) g⁻¹ = (minimal_poly_product ε u g)⁻¹ := by
  have h := cocycle_mul_composition hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, cocycle_identity_is_one_cocycle_weight_difference hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem cocycle_additive_exponent (hW : cocycle_action_axioms) (v : V) (g : Order.involution_group (d + 2)) (m n : ℤ) :
    minimal_poly_product ε v (g ^ (m + n)) = minimal_poly_product ε v (g ^ m) * minimal_poly_product ε (transport_vertex ε v (g ^ m)) (g ^ n) := by
  rw [zpow_add, cocycle_mul_composition hW]

private theorem mem_cocycle_weight_difference_2 (S : Finset (Fin d)) : involution_of_finset S ∈ sub_2 S := by
  unfold involution_of_finset product_eval
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem preserved_under_op (hW : cocycle_action_axioms) {u : V} (hu : ring_like_structure_on_relation ε S u) :
    ring_like_structure_on_relation ε S (transport_vertex ε u (involution_of_finset S)) := by
  obtain ⟨N, hN, h1⟩ := hu
  refine ⟨N, hN, ?_⟩
  have hd : transport_vertex ε u (involution_of_finset S ^ N) = u := by rw [← action_idempotent_on_cocycle_image hW, h1, action_identity_is_identity hW]
  have e : minimal_poly_product ε u (involution_of_finset S) * minimal_poly_product ε (transport_vertex ε u (involution_of_finset S)) (involution_of_finset S ^ N) = minimal_poly_product ε u (involution_of_finset S) * 1 := by
    rw [← cocycle_mul_composition hW, ← pow_succ', pow_succ, cocycle_mul_composition hW, h1, hd, one_mul, mul_one]
  exact mul_left_cancel e

private theorem membership_preserved_under_shift_forward (hW : cocycle_action_axioms) {u : V} (hu : ring_like_structure_on_relation ε S u) (k : ℕ) :
    ring_like_structure_on_relation ε S (transport_vertex ε u (involution_of_finset S ^ k)) := by
  induction k with
  | zero => rwa [pow_zero, action_identity_is_identity hW]
  | succ k ih =>
    rw [pow_succ, action_compatibility_cocycle_weight_difference hW]
    exact preserved_under_op hW ih

private theorem membership_preserved_under_shift_integer (hW : cocycle_action_axioms) {v : V} (m : ℤ)
    (h : ring_like_structure_on_relation ε S (transport_vertex ε v (involution_of_finset S ^ m))) : ring_like_structure_on_relation ε S v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at h
    have hK := Nat.factorial_pos (Fintype.card V)
    have hle : k ≤ k * (Fintype.card V).factorial := Nat.le_mul_of_pos_right k hK
    have e : transport_vertex ε (transport_vertex ε v (involution_of_finset S ^ k)) (involution_of_finset S ^ (k * (Fintype.card V).factorial - k)) = v := by
      rw [← action_compatibility_cocycle_weight_difference hW, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, group_action_periodicity hW]
    have := membership_preserved_under_shift_forward hW h (k * (Fintype.card V).factorial - k)
    rwa [e] at this
  · have e : transport_vertex ε (transport_vertex ε v (involution_of_finset S ^ (-(k : ℤ)))) (involution_of_finset S ^ k) = v := by
      rw [← action_compatibility_cocycle_weight_difference hW, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, action_identity_is_identity hW]
    have := membership_preserved_under_shift_forward hW h k
    rwa [e] at this

private theorem orbit_points_distinct_under_shift (hW : cocycle_action_axioms) {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε S v) {m n : ℤ} (hmn : m < n) :
    minimal_poly_product ε v (involution_of_finset S ^ n) ≠ minimal_poly_product ε v (involution_of_finset S ^ m) := by
  intro h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
  have e : minimal_poly_product ε v (involution_of_finset S ^ m) * minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ k) =
      minimal_poly_product ε v (involution_of_finset S ^ n) := by
    rw [← cocycle_mul_composition hW, ← zpow_natCast, ← hk, ← zpow_add, show m + (n - m) = n by ring]
  apply frame_derivative_formula
  apply membership_preserved_under_shift_integer hW m
  exact ⟨k, by omega, mul_left_cancel (e.trans (h'.trans (mul_one _).symm))⟩

private theorem orbit_points_distinct_natural_exponent (hW : cocycle_action_axioms) {v : V} (frame_derivative_formula : ¬ring_like_structure_on_relation ε S v) {j b : ℕ} (h_j_eq_comp : j < b) :
    minimal_poly_product ε v (involution_of_finset S ^ b) ≠ minimal_poly_product ε v (involution_of_finset S ^ j) := by
  have := orbit_points_distinct_under_shift hW frame_derivative_formula (m := j) (n := b) (by exact_mod_cast h_j_eq_comp)
  rwa [zpow_natCast, zpow_natCast] at this

private theorem pairing_one_for_distinct_orbit_points (hC : holds_for_generators) (hL : height_and_divisor_axioms) (hW : cocycle_action_axioms) {w : V}
    {h : Order.involution_group (d + 2)} (hh : h ∈ sub_2 S) (N : ℕ)
    (kernel_nonzero : ∀ j ≤ N, minimal_poly_product ε w h ≠ minimal_poly_product ε w (involution_of_finset S ^ j)) :
    ∀ n, 0 < n → n ≤ N → group_weight_difference involution_weight (minimal_poly_product ε w (involution_of_finset S ^ n)) (minimal_poly_product ε w h) = 1 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ hnN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
      refine hL d V ε S w h hh ?_ ?_
      · have := kernel_nonzero 0 (by omega)
        rwa [pow_zero, cocycle_identity_is_one_cocycle_weight_difference hW] at this
      · have := kernel_nonzero 1 (by omega)
        rwa [pow_one] at this
    · have ihn := ih hpos (by omega)
      have hB : minimal_poly_product ε w (involution_of_finset S ^ (n + 1)) =
          minimal_poly_product ε w (involution_of_finset S ^ n) * minimal_poly_product ε (transport_vertex ε w (involution_of_finset S ^ n)) (involution_of_finset S) := by
        rw [pow_succ, cocycle_mul_composition hW]
      have hH : minimal_poly_product ε w h =
          minimal_poly_product ε w (involution_of_finset S ^ n) * minimal_poly_product ε (transport_vertex ε w (involution_of_finset S ^ n)) ((involution_of_finset S ^ n)⁻¹ * h) := by
        rw [← cocycle_mul_composition hW, mul_inv_cancel_left]
      have hh' : (involution_of_finset S ^ n)⁻¹ * h ∈ sub_2 S :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (mem_cocycle_weight_difference_2 S) n)) hh
      have h_cover_14 := hL d V ε S (transport_vertex ε w (involution_of_finset S ^ n)) _ hh'
        (fun e => kernel_nonzero n (by omega) (by rw [hH, e, mul_one]))
        (fun e => kernel_nonzero (n + 1) hnN (by rw [hH, hB, e]))
      have h_bound_115 := cocycle_cocycle_identity (W := involution_weight) (minimal_poly_product ε w (involution_of_finset S ^ n))
        (minimal_poly_product ε w (involution_of_finset S ^ (n + 1))) (minimal_poly_product ε w h)
      have e1 : (minimal_poly_product ε w (involution_of_finset S ^ n))⁻¹ * minimal_poly_product ε w (involution_of_finset S ^ (n + 1)) =
          minimal_poly_product ε (transport_vertex ε w (involution_of_finset S ^ n)) (involution_of_finset S) := by
        rw [hB, inv_mul_cancel_left]
      have e2 : (minimal_poly_product ε w (involution_of_finset S ^ n))⁻¹ * minimal_poly_product ε w h =
          minimal_poly_product ε (transport_vertex ε w (involution_of_finset S ^ n)) ((involution_of_finset S ^ n)⁻¹ * h) := by
        rw [← hH.symm, inv_mul_cancel_left]
      rw [e1, e2, h_cover_14, ihn] at h_bound_115
      have h1 := cocycle_bounded_by_one (hC d) (minimal_poly_product ε w (involution_of_finset S ^ n)) (minimal_poly_product ε w (involution_of_finset S ^ (n + 1)))
      have h2 := cocycle_bounded_by_one (hC d) (minimal_poly_product ε w (involution_of_finset S ^ (n + 1))) (minimal_poly_product ε w h)
      omega

private theorem pairing_one_for_positive_shift (hC : holds_for_generators) (hL : height_and_divisor_axioms) (hW : cocycle_action_axioms) {w : V}
    {h : Order.involution_group (d + 2)} (hh : h ∈ sub_2 S) (hoff : twisted_all_steps_in_complement ε S w h) {n : ℕ} (hn : 0 < n) :
    group_weight_difference involution_weight (minimal_poly_product ε w (involution_of_finset S ^ n)) (minimal_poly_product ε w h) = 1 :=
  pairing_one_for_distinct_orbit_points hC hL hW hh n (fun j _ e => hoff j (by rw [e, zpow_natCast])) n hn le_rfl

private theorem pairing_sign_by_integer_shift (hC : holds_for_generators) (hL : height_and_divisor_axioms) (hW : cocycle_action_axioms) {v : V}
    {h : Order.involution_group (d + 2)} (hh : h ∈ sub_2 S) (hoff : twisted_all_steps_in_complement ε S v h) (m : ℤ) :
    group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ m)) (minimal_poly_product ε v h) = if 0 < m then 1 else if m = 0 then 0 else -1 := by
  split_ifs with hm hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [zpow_natCast]
    exact pairing_one_for_positive_shift hC hL hW hh hoff (by omega)
  · subst hm0
    simp [cocycle_identity_is_one_cocycle_weight_difference hW, one_left_zero (hC d).inv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hdu : transport_vertex ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ (-m)) = v := by
      rw [← action_compatibility_cocycle_weight_difference hW, ← zpow_add, add_neg_cancel, zpow_zero, action_identity_is_identity hW]
    have c_maps_into_pair : minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ (-m)) = (minimal_poly_product ε v (involution_of_finset S ^ m))⁻¹ := by
      rw [zpow_neg]
      exact cocycle_of_action_inverse hW v _
    have hh' : involution_of_finset S ^ (-m) * h ∈ sub_2 S :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (mem_cocycle_weight_difference_2 S) _) hh
    have h_deriv_formula : minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ (-m) * h) =
        (minimal_poly_product ε v (involution_of_finset S ^ m))⁻¹ * minimal_poly_product ε v h := by
      rw [cocycle_mul_composition hW, c_maps_into_pair, hdu]
    have h_y_bound_2 : twisted_all_steps_in_complement ε S (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ (-m) * h) := by
      intro j e
      apply hoff (m + j)
      rw [cocycle_additive_exponent hW, ← e, h_deriv_formula, mul_inv_cancel_left]
    have := pairing_one_for_positive_shift hC hL hW hh' h_y_bound_2 (n := k) (by omega)
    rw [h_deriv_formula, ← zpow_natCast, ← hk, c_maps_into_pair, cocycle_inverse_argument (hC d).inv] at this
    omega

private theorem inverse_transform_preserves_offset (hW : cocycle_action_axioms) {v : V} {h : Order.involution_group (d + 2)} (hoff : twisted_all_steps_in_complement ε S v h) :
    twisted_all_steps_in_complement ε S (transport_vertex ε v h) h⁻¹ := by
  intro k e
  have hinv : minimal_poly_product ε (transport_vertex ε v h) h⁻¹ = (minimal_poly_product ε v h)⁻¹ := cocycle_of_action_inverse hW v h
  have hd : transport_vertex ε (transport_vertex ε v h) (involution_of_finset S ^ k) = v := by
    rw [← action_idempotent_on_cocycle_image hW _ (involution_of_finset S ^ k), ← e, action_idempotent_on_cocycle_image hW, action_inverse_cancels_cocycle_weight_difference hW]
  have := cocycle_mul_composition hW (ε := ε) (transport_vertex ε v h) (involution_of_finset S ^ k) (involution_of_finset S ^ (-k))
  rw [← zpow_add, add_neg_cancel, zpow_zero, cocycle_identity_is_one_cocycle_weight_difference hW, hd, ← e, hinv] at this
  exact hoff (-k) (inv_mul_eq_one.mp this.symm)

private theorem pairing_one_for_natural_powers (hC : holds_for_generators) (hL : height_and_divisor_axioms) (hW : cocycle_action_axioms) {w : V}
    (hw : ¬ring_like_structure_on_relation ε S w) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    group_weight_difference involution_weight (minimal_poly_product ε w (involution_of_finset S ^ a)) (minimal_poly_product ε w (involution_of_finset S ^ b)) = 1 :=
  pairing_one_for_distinct_orbit_points hC hL hW (Subgroup.pow_mem _ (mem_cocycle_weight_difference_2 S) b) (b - 1)
    (fun j hj => orbit_points_distinct_natural_exponent hW hw (by omega)) a ha (by omega)

private theorem pairing_one_for_integer_powers (hC : holds_for_generators) (hL : height_and_divisor_axioms) (hW : cocycle_action_axioms) {v : V}
    (frame_derivative_formula : ¬ring_like_structure_on_relation ε S v) {m n : ℤ} (hmn : m < n) (hs : 0 < m ∨ n < 0) :
    group_weight_difference involution_weight (minimal_poly_product ε v (involution_of_finset S ^ m)) (minimal_poly_product ε v (involution_of_finset S ^ n)) = 1 := by
  rcases hs with hm | hn
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (hm.trans hmn).le
    rw [zpow_natCast, zpow_natCast]
    exact pairing_one_for_natural_powers hC hL hW frame_derivative_formula (by omega) (by omega)
  · have hu : ¬ring_like_structure_on_relation ε S (transport_vertex ε v (involution_of_finset S ^ m)) := fun h => frame_derivative_formula (membership_preserved_under_shift_integer hW m h)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have e1 : minimal_poly_product ε v (involution_of_finset S ^ m) * minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ a) =
        minimal_poly_product ε v (involution_of_finset S ^ n) := by
      rw [← cocycle_mul_composition hW, ← zpow_natCast, ← ha, ← zpow_add, show m + (n - m) = n by ring]
    have e2 : minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ b) = (minimal_poly_product ε v (involution_of_finset S ^ m))⁻¹ := by
      rw [← zpow_natCast, ← hb, zpow_neg]
      exact cocycle_of_action_inverse hW v _
    have h1 := pairing_one_for_natural_powers hC hL hW hu (a := a) (b := b) (by omega) (by omega)
    rw [e2] at h1
    have h2 := cocycle_inverse_argument (hC d).inv (minimal_poly_product ε v (involution_of_finset S ^ m))⁻¹
      (minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ a))
    rw [inv_inv, e1] at h2
    have h3 := cocycle_antisymmetry_cocycle_weight_difference_3 (hC d).inv (minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ m)) (involution_of_finset S ^ a))
      (minimal_poly_product ε v (involution_of_finset S ^ m))⁻¹
    omega

end Walks

theorem main_theorem_9 : prop_chain_to_m := by
  intro hN hB hC hW hL d V _ _ ε S v
  refine ⟨fun frame_derivative_formula => ⟨fun m n e => ?_, fun m n hmn hs => pairing_one_for_integer_powers hC hL hW frame_derivative_formula hmn hs⟩,
    fun h hh hoff => ?_⟩
  · by_contra kernel_nonzero
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
    · exact orbit_points_distinct_under_shift hW frame_derivative_formula hlt e.symm
    · exact orbit_points_distinct_under_shift hW frame_derivative_formula hlt e
  have h_inverse_preserves_offset := inverse_transform_preserves_offset hW hoff
  have h_inv_mem_sub : h⁻¹ ∈ sub_2 S := Subgroup.inv_mem _ hh
  have hinv : minimal_poly_product ε (transport_vertex ε v h) h⁻¹ = (minimal_poly_product ε v h)⁻¹ := cocycle_of_action_inverse hW v h
  have frame_derivative_formula : ¬ring_like_structure_on_relation ε S v := by
    rintro ⟨N, valuation_bound_submodule_2, h1⟩
    have := pairing_one_for_positive_shift hC hL hW hh hoff valuation_bound_submodule_2
    rw [h1, one_left_zero (hC d).inv] at this
    omega
  have hright : ∀ n : ℕ, 0 < n → group_weight_difference involution_weight (minimal_poly_product ε v h) (minimal_poly_product ε v (h * involution_of_finset S ^ n)) = 1 := by
    intro n hn
    have h1 := pairing_one_for_positive_shift hC hL hW h_inv_mem_sub h_inverse_preserves_offset hn
    have h2 := cocycle_inverse_argument (hC d).inv (minimal_poly_product ε v h)⁻¹ (minimal_poly_product ε (transport_vertex ε v h) (involution_of_finset S ^ n))
    rw [inv_inv, hinv, cocycle_antisymmetry_cocycle_weight_difference_3 (hC d).inv] at *
    rw [cocycle_mul_composition hW]
    omega
  refine ⟨frame_derivative_formula, ?_, fun n hn => ⟨pairing_one_for_positive_shift hC hL hW hh hoff hn, hright n hn⟩, fun g => ?_,
    fun g hg h_bound_8 n w hw => ?_⟩
  · rintro ⟨N, valuation_bound_submodule_2, h1⟩
    have := pairing_one_for_positive_shift hC hL hW h_inv_mem_sub h_inverse_preserves_offset valuation_bound_submodule_2
    rw [h1, one_left_zero (hC d).inv] at this
    omega
  · have h_injective : Function.Injective fun n : ℕ => minimal_poly_product ε v (involution_of_finset S ^ n) := by
      intro a b e
      by_contra kernel_nonzero
      rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
      · exact orbit_points_distinct_natural_exponent hW frame_derivative_formula hlt e.symm
      · exact orbit_points_distinct_natural_exponent hW frame_derivative_formula hlt e
    have := eventually_cocycle_one hN hB (fun n => minimal_poly_product ε v (involution_of_finset S ^ n))
      (fun n => minimal_poly_product ε (transport_vertex ε v (involution_of_finset S ^ n)) g) (minimal_poly_product ε v h)
      (Finset.univ.sup fun w => (approx_construction (minimal_poly_product ε w g)).length) h_injective
      (fun n hn => pairing_one_for_positive_shift hC hL hW hh hoff hn)
      (fun n => Finset.le_sup (f := fun w => (approx_construction (minimal_poly_product ε w g)).length) (Finset.mem_univ _))
    filter_upwards [this] with n hn
    rwa [cocycle_mul_composition hW]
  · have eg : minimal_poly_product ε w (involution_of_finset S ^ n * g) = minimal_poly_product ε w (involution_of_finset S ^ n) * minimal_poly_product ε v g := by
      rw [cocycle_mul_composition hW, hw]
    have algebra_extension_property_valuation_approximation_main : minimal_poly_product ε w (involution_of_finset S ^ n * h) = minimal_poly_product ε w (involution_of_finset S ^ n) * minimal_poly_product ε v h := by
      rw [cocycle_mul_composition hW, hw]
    have hQ : (minimal_poly_product ε w (involution_of_finset S ^ n))⁻¹ = minimal_poly_product ε v (involution_of_finset S ^ (-n)) := by
      rw [← hw, zpow_neg]
      exact (cocycle_of_action_inverse hW w _).symm
    have h_bound_115 := cocycle_cocycle_identity (W := involution_weight) (minimal_poly_product ε w (involution_of_finset S ^ n))
      (minimal_poly_product ε w (involution_of_finset S ^ n) * minimal_poly_product ε v g) (minimal_poly_product ε w (involution_of_finset S ^ n) * minimal_poly_product ε v h)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at h_bound_115
    have hg' := cocycle_inverse_argument (hC d).inv (minimal_poly_product ε w (involution_of_finset S ^ n))⁻¹ (minimal_poly_product ε v g)
    have hh' := cocycle_inverse_argument (hC d).inv (minimal_poly_product ε w (involution_of_finset S ^ n))⁻¹ (minimal_poly_product ε v h)
    rw [inv_inv, hQ, pairing_sign_by_integer_shift hC hL hW hg h_bound_8] at hg'
    rw [inv_inv, hQ, pairing_sign_by_integer_shift hC hL hW hh hoff] at hh'
    rw [eg, algebra_extension_property_valuation_approximation_main]
    omega

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms
