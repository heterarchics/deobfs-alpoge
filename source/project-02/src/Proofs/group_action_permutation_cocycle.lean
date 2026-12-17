import Proofs.cocycle_artin_hasse

open Equiv Equiv.Perm Function Finset bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

namespace bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.stabilizer_of_fixed_point.group_action_permutation_and_cocycle_identities

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem mul_composition_group_action_permutation_and_cocycle_identities (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.involution_group (d + 2)) :
    transport_vertex ε w (g * h) = transport_vertex ε (transport_vertex ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem action_composition_law_group_action_permutation_and_cocycle_identities (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε w (g * h) = minimal_poly_product ε w g * minimal_poly_product ε (transport_vertex ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem action_identity_fixes_group_action_permutation_and_cocycle_identities (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) : transport_vertex ε w 1 = w := (hW d V ε w).2.1

theorem cocycle_identity_is_one_group_action_permutation_and_cocycle_identities (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) : minimal_poly_product ε w 1 = 1 := (hW d V ε w).2.2.1

theorem cocycle_idempotent_group_action_permutation_and_cocycle_identities (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.involution_group (d + 2)) :
    transport_vertex ε w (minimal_poly_product ε w g) = transport_vertex ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def perm_from_group_action (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) : Perm V where
  toFun w := transport_vertex ε w g
  invFun w := transport_vertex ε w g⁻¹
  left_inv w := by
    show transport_vertex ε (transport_vertex ε w g) g⁻¹ = w
    rw [← mul_composition_group_action_permutation_and_cocycle_identities hW, mul_inv_cancel, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
  right_inv w := by
    show transport_vertex ε (transport_vertex ε w g⁻¹) g = w
    rw [← mul_composition_group_action_permutation_and_cocycle_identities hW, inv_mul_cancel, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]

theorem perm_eval_is_action (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) (w : V) :
    perm_from_group_action hW ε g w = transport_vertex ε w g := rfl

theorem perm_pow_n_eval (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) (n : ℕ) (w : V) :
    (perm_from_group_action hW ε g ^ n) w = transport_vertex ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, perm_eval_is_action, ← mul_composition_group_action_permutation_and_cocycle_identities hW, ← pow_succ']

theorem perm_iterate_n_eval (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) (n : ℕ)
    (w : V) : (perm_from_group_action hW ε g)^[n] w = transport_vertex ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, perm_pow_n_eval]

theorem perm_int_pow_eval (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) (n : ℤ) (w : V) :
    (perm_from_group_action hW ε g ^ n) w = transport_vertex ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, perm_pow_n_eval]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, perm_pow_n_eval, ← mul_composition_group_action_permutation_and_cocycle_identities hW, inv_mul_cancel,
      action_identity_fixes_group_action_permutation_and_cocycle_identities hW]

theorem cocycle_pow_of_fixed_point (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (g : Order.involution_group (d + 2)) (w : V)
    (h : transport_vertex ε w g = w) (n : ℕ) : minimal_poly_product ε w (g ^ n) = minimal_poly_product ε w g ^ n := by
  induction n with
  | zero => simp [cocycle_identity_is_one_group_action_permutation_and_cocycle_identities hW]
  | succ n ih =>
    have hd : transport_vertex ε w (g ^ n) = w := by
      rw [← perm_pow_n_eval hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, action_composition_law_group_action_permutation_and_cocycle_identities hW, ih, hd, pow_succ]

theorem empty_eq_one_group_action_permutation_and_cocycle_identities : involution_of_finset (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [involution_of_finset, product_eval]

theorem pairwise_list_filter_split {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have independent_on_Z : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := independent_on_Z b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem succ_split {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    involution_of_finset ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      involution_of_finset ({j | col j < t} : Finset (Fin (d + 2))) * involution_of_finset ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold involution_of_finset
  rw [pairwise_list_filter_split hcol t _ (List.pairwise_le_finRange _)]
  simp [product_eval]

theorem full_when_bounded {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    involution_of_finset ({j | col j < T} : Finset (Fin (d + 2))) = involution_of_finset univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem card_bound_from_fixed_point (hW : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hr : is_transitive_swap_config ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : transport_vertex ε u (involution_of_finset univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (perm_from_group_action hW ε (involution_of_finset univ)) n u := by
    show _ = _
    rw [perm_iterate_n_eval]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (perm_from_group_action hW ε (involution_of_finset univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, perm_iterate_n_eval, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem no_universal_edge_cover (hW : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hr : is_transitive_swap_config ε) {v : V}
    (frame_derivative_formula : ¬ring_like_structure_on_relation ε univ v) (w : V) : ¬ring_like_structure_on_relation ε univ w := by
  rintro ⟨m, hm, h_deriv_formula⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.involution_group (d + 2) := involution_of_finset univ
  set τ := perm_from_group_action hW ε δ
  have hw : transport_vertex ε (transport_vertex ε v (δ ^ n)) (δ ^ m) = transport_vertex ε v (δ ^ n) := by
    rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h_deriv_formula, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
  have hv' : transport_vertex ε v (δ ^ m) = v := by
    rw [← perm_pow_n_eval hW, ← perm_pow_n_eval hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← perm_pow_n_eval hW]
    exact (τ ^ n).injective hw
  have h1 : minimal_poly_product ε v (δ ^ (n + m)) = minimal_poly_product ε v (δ ^ n) := by
    rw [pow_add, action_composition_law_group_action_permutation_and_cocycle_identities hW, h_deriv_formula, mul_one]
  have h2 : minimal_poly_product ε v (δ ^ (n + m)) = minimal_poly_product ε v (δ ^ m) * minimal_poly_product ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, action_composition_law_group_action_permutation_and_cocycle_identities hW, hv']
  have h3 : minimal_poly_product ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact frame_derivative_formula ⟨m, hm, h3⟩

theorem preserved_under_op (hW : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : ring_like_structure_on_relation ε S w) : ring_like_structure_on_relation ε S (transport_vertex ε w (involution_of_finset S)) := by
  obtain ⟨n, hn, h_deriv_formula⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : transport_vertex ε w (involution_of_finset S ^ n) = w := by rw [← cocycle_idempotent_group_action_permutation_and_cocycle_identities hW, h_deriv_formula, action_identity_fixes_group_action_permutation_and_cocycle_identities hW]
  have h1 : minimal_poly_product ε w (involution_of_finset S ^ (n + 1)) = minimal_poly_product ε w (involution_of_finset S) := by
    rw [pow_succ, action_composition_law_group_action_permutation_and_cocycle_identities hW, h_deriv_formula, hd, one_mul]
  have h2 : minimal_poly_product ε w (involution_of_finset S ^ (n + 1)) = minimal_poly_product ε w (involution_of_finset S) * minimal_poly_product ε (transport_vertex ε w (involution_of_finset S)) (involution_of_finset S ^ n) := by
    rw [pow_succ', action_composition_law_group_action_permutation_and_cocycle_identities hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms.smooth_approximation_tools_2.stabilizer_of_fixed_point.group_action_permutation_and_cocycle_identities
