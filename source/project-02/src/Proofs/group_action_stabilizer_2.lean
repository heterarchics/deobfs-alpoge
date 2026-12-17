import Proofs.cocycle_weight_differences

noncomputable section

open Filter Equiv

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
open bounded_height_framework.height_bound_conjectures_2.Order bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem action_identity_is_identity (v : V) : transport_vertex ε v 1 = v := (hw d V ε v).2.1

private theorem action_compatibility_cocycle_weight_difference (v : V) (g h : Order.involution_group (d + 2)) : transport_vertex ε v (g * h) = transport_vertex ε (transport_vertex ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem cocycle_mul_composition (v : V) (g h : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (g * h) = minimal_poly_product ε v g * minimal_poly_product ε (transport_vertex ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem action_idempotent_on_cocycle_image (v : V) (g : Order.involution_group (d + 2)) : transport_vertex ε v (minimal_poly_product ε v g) = transport_vertex ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem cocycle_idempotent_cocycle_weight_difference (v : V) (g : Order.involution_group (d + 2)) : minimal_poly_product ε v (minimal_poly_product ε v g) = minimal_poly_product ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem action_inv_fixes_stabilizer {v : V} {A : Order.involution_group (d + 2)} (hA : transport_vertex ε v A = v) : transport_vertex ε v A⁻¹ = v := by
  have h := action_compatibility_cocycle_weight_difference hw ε v A A⁻¹
  rwa [mul_inv_cancel, action_identity_is_identity hw, hA, eq_comm] at h

private theorem action_pow_fixes_stabilizer {v : V} {B : Order.involution_group (d + 2)} (hB : transport_vertex ε v B = v) (n : ℤ) :
    transport_vertex ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using action_identity_is_identity hw ε v
  | succ n ih => rw [zpow_add_one, action_compatibility_cocycle_weight_difference hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, action_compatibility_cocycle_weight_difference hw, ih, action_inv_fixes_stabilizer hw ε hB]

private theorem conjugation_simplification_cocycle_weight_difference {v : V} {A : Order.involution_group (d + 2)} (hA : transport_vertex ε v A = v) (x : Order.involution_group (d + 2)) :
    minimal_poly_product ε v (A⁻¹ * minimal_poly_product ε v x * A) = minimal_poly_product ε v (A⁻¹ * x * A) := by
  have hA' := action_inv_fixes_stabilizer hw ε hA
  rw [cocycle_mul_composition hw, cocycle_mul_composition hw, action_compatibility_cocycle_weight_difference hw, hA', cocycle_idempotent_cocycle_weight_difference hw, action_idempotent_on_cocycle_image hw,
    cocycle_mul_composition hw, cocycle_mul_composition hw, action_compatibility_cocycle_weight_difference hw, hA']

end Walk

private theorem action_iterates_of_univ_power (hw : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    transport_vertex ε w (involution_of_finset .univ ^ n) = (fun u => transport_vertex ε u (involution_of_finset .univ))^[n] w := by
  induction n with
  | zero => simpa using action_identity_is_identity hw ε w
  | succ n ih => rw [pow_succ, action_compatibility_cocycle_weight_difference hw, ih, Function.iterate_succ_apply']

private theorem sym2_action_identity (hw : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hε : transitivity_property ε) (w : V) :
    transport_vertex ε w (involution_of_finset .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => transport_vertex ε u (involution_of_finset .univ)
  have is_match_at : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (action_iterates_of_univ_power hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := is_match_at (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := is_match_at w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [action_iterates_of_univ_power hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem sym2_action_power_identity (hw : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hε : transitivity_property ε) (w : V) (n : ℤ) :
    transport_vertex ε w ((involution_of_finset .univ ^ Fintype.card V) ^ n) = w :=
  action_pow_fixes_stabilizer hw ε (sym2_action_identity hw hε w) n

private theorem sym2_conjugation_invariance (hw : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hε : transitivity_property ε) {v : V}
    {y : Order.involution_group (d + 2)} (hy : twisted_all_steps_in_complement ε .univ v y) (n : ℤ) :
    twisted_all_steps_in_complement ε .univ v (((involution_of_finset .univ ^ Fintype.card V) ^ n)⁻¹ * y * (involution_of_finset .univ ^ Fintype.card V) ^ n) := by
  set A := (involution_of_finset (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : transport_vertex ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact sym2_action_power_identity hw hε v (-n)
  have hc : Commute A (involution_of_finset .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := conjugation_simplification_cocycle_weight_difference hw ε hA' (A⁻¹ * y * A)
  have e2 := conjugation_simplification_cocycle_weight_difference hw ε hA' (involution_of_finset .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section h_section_29
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem cocycle_antisymmetry_cocycle_weight_difference_3 (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : group_weight_difference W y x = -group_weight_difference W x y := by
  unfold group_weight_difference
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem cocycle_diagonal_zero (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : group_weight_difference W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold group_weight_difference; rw [inv_mul_cancel, h1]; ring

private theorem cocycle_cocycle_identity (x y z : Γ) :
    group_weight_difference W x z = group_weight_difference W x y + group_weight_difference W y z - group_weight_difference W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold group_weight_difference
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem valuation_trivial_transitivity {δ : Γ} (hW : weight_axioms W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : group_weight_difference W x y = 1) (hyz : group_weight_difference W y z = 1) : group_weight_difference W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [cocycle_diagonal_zero hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | h_mul_cancel
  · rw [cocycle_diagonal_zero hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [cocycle_antisymmetry_cocycle_weight_difference_3 hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => h_mul_cancel (mul_left_cancel e))
    have := cocycle_cocycle_identity (W := W) x y z
    omega

end h_section_29

omit [Fintype V] in
private theorem power_implies_base_property (h_deriv_bound_7 : holds_for_generators) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.involution_group (d + 2))} (hφ : perm_preserves_agreement_sets φ ε ε) {n : ℕ} (hn : 0 < n) (h : is_g_invariant_measurable (φ ^ n) ε) :
    is_g_invariant_measurable φ ε := by
  intro w g
  have hW := h_deriv_bound_7 d
  let x : ℕ → Order.involution_group (d + 2) := fun k => minimal_poly_product ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show minimal_poly_product ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have reduce_polynomial_identity_to_S : ∀ k, group_weight_difference involution_weight (x (k + 1)) (x (k + 2)) = group_weight_difference involution_weight (x k) (x (k + 1)) := by
    intro k
    show group_weight_difference involution_weight (minimal_poly_product ε w ((φ ^ (k + 1)) g)) (minimal_poly_product ε w ((φ ^ (k + 1 + 1)) g)) =
      group_weight_difference involution_weight (minimal_poly_product ε w ((φ ^ k) g)) (minimal_poly_product ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show minimal_poly_product ε w ((φ ^ n) g) = minimal_poly_product ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra kernel_nonzero
  have h1 : x 1 ≠ x 0 := by
    show minimal_poly_product ε w ((φ ^ 1) g) ≠ minimal_poly_product ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((house_one_le_one_house_function_and_theta_polynomials 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((house_one_le_one_house_function_and_theta_polynomials k).1 hk)
  have hconst : ∀ k, group_weight_difference involution_weight (x k) (x (k + 1)) = group_weight_difference involution_weight (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [reduce_polynomial_identity_to_S, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, group_weight_difference involution_weight (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact valuation_trivial_transitivity hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, cocycle_diagonal_zero hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, group_weight_difference involution_weight (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [cocycle_antisymmetry_cocycle_weight_difference_3 hW.inv, hs]; rfl
      | succ k ih =>
        exact valuation_trivial_transitivity hW (hne1 _) (hne1 _) (hne1 0) (by rw [cocycle_antisymmetry_cocycle_weight_difference_3 hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, cocycle_diagonal_zero hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : isomorphism_relation_axioms) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.involution_group (d + 2))}
include hc

private theorem relation_symmetric_inverse (h : perm_preserves_agreement_sets φ ε ε') : perm_preserves_agreement_sets φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem relation_transitive_compose (h : perm_preserves_agreement_sets φ ε ε') (h' : perm_preserves_agreement_sets ψ ε' ε'') : perm_preserves_agreement_sets (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem relation_preserves_equality (h : perm_preserves_agreement_sets φ ε ε') (w : V) (a b : Order.involution_group (d + 2)) :
    minimal_poly_product ε' w (φ a) = minimal_poly_product ε' w (φ b) ↔ minimal_poly_product ε w a = minimal_poly_product ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem relation_preserves_membership_cocycle_weight_difference (h : perm_preserves_agreement_sets φ ε ε') (w : V) (g : Order.involution_group (d + 2)) :
    twisted_all_steps_in_complement ε' .univ w (φ g) ↔ twisted_all_steps_in_complement ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem conjugation_equivalence_cocycle_weight_difference (hβ : perm_preserves_agreement_sets ψ ε' ε) : is_g_invariant_measurable (ψ * (φ * ψ⁻¹)) ε ↔ is_g_invariant_measurable φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (relation_preserves_equality hc hβ w _ _).1 this
  · intro h w x
    have := (relation_preserves_equality hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def automorphism_subgroup_cocycle_weight_difference (hc : isomorphism_relation_axioms) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.involution_group (d + 2))) where
  carrier := {φ | perm_preserves_agreement_sets φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := relation_transitive_compose hc hb ha
  inv_mem' ha := relation_symmetric_inverse hc ha

open Classical in
private def choose_transition (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.involution_group (d + 2)) :=
  if h : ∃ β, perm_preserves_agreement_sets β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem choose_transition_valid {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, perm_preserves_agreement_sets β ε ε₀) :
    perm_preserves_agreement_sets (choose_transition ε₀ ε) ε ε₀ := by
  unfold choose_transition
  split_ifs
  exact h.choose_spec

private theorem conjugate_in_stabilizer (hc : isomorphism_relation_axioms) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.involution_group (d + 2))}
    (h : ∃ β, perm_preserves_agreement_sets β ε ε₀) (hφ : perm_preserves_agreement_sets φ ε ε') :
    choose_transition ε₀ ε' * (φ * (choose_transition ε₀ ε)⁻¹) ∈ automorphism_subgroup_cocycle_weight_difference hc ε₀ :=
  relation_transitive_compose hc (relation_transitive_compose hc (relation_symmetric_inverse hc (choose_transition_valid h)) hφ)
    (choose_transition_valid ⟨_, relation_transitive_compose hc (relation_symmetric_inverse hc hφ) (choose_transition_valid h)⟩)

private abbrev stabilizer_subtype (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.involution_group (d + 2) // minimal_poly_product ε v t = t ∧ twisted_all_steps_in_complement ε .univ v t}

private def lift_to_fiber (hw : cocycle_action_axioms) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.involution_group (d + 2))
    (hg : twisted_all_steps_in_complement ε .univ v g) : stabilizer_subtype ε v :=
  ⟨minimal_poly_product ε v g, cocycle_idempotent_cocycle_weight_difference hw ε v g, fun n => by rw [cocycle_idempotent_cocycle_weight_difference hw]; exact hg n⟩

private def fiber_action (hw : cocycle_action_axioms) (hc : isomorphism_relation_axioms) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : automorphism_subgroup_cocycle_weight_difference hc ε) (t : stabilizer_subtype ε v) : stabilizer_subtype ε v :=
  lift_to_fiber hw ε v (φ.1 t.1) ((relation_preserves_membership_cocycle_weight_difference hc φ.2 v t.1).2 t.2.2)

private theorem fiber_action_compatible (hw : cocycle_action_axioms) (hc : isomorphism_relation_axioms) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : automorphism_subgroup_cocycle_weight_difference hc ε) (t : stabilizer_subtype ε v) :
    fiber_action hw hc ε v (φ * ψ) t = fiber_action hw hc ε v φ (fiber_action hw hc ε v ψ t) := by
  apply Subtype.ext
  show minimal_poly_product ε v ((φ.1 * ψ.1) t.1) = minimal_poly_product ε v (φ.1 (minimal_poly_product ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (relation_preserves_equality hc φ.2 v _ _).2 (cocycle_idempotent_cocycle_weight_difference hw ε v _).symm

private theorem fiber_action_identity (hw : cocycle_action_axioms) (hc : isomorphism_relation_axioms) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : stabilizer_subtype ε v) : fiber_action hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def fiber_permutation_rep (hw : cocycle_action_axioms) (hc : isomorphism_relation_axioms) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    automorphism_subgroup_cocycle_weight_difference hc ε →* Perm (stabilizer_subtype ε v) where
  toFun φ :=
    { toFun := fiber_action hw hc ε v φ
      invFun := fiber_action hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← fiber_action_compatible, inv_mul_cancel, fiber_action_identity]
      right_inv := fun t => by rw [← fiber_action_compatible, mul_inv_cancel, fiber_action_identity] }
  map_one' := Equiv.ext fun t => fiber_action_identity hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => fiber_action_compatible hw hc ε v φ ψ t

private theorem cocycle_shift_formula_cocycle_weight_difference (hw : cocycle_action_axioms) {ε : Fin (d + 2) → Sym2 V} (hε : transitivity_property ε) {v : V}
    {c : stabilizer_subtype ε v → stabilizer_subtype ε v → ℝ}
    (hshift : ∀ s t t' : stabilizer_subtype ε v, t'.1 = minimal_poly_product ε v ((involution_of_finset .univ ^ Fintype.card V)⁻¹ * t.1 *
      involution_of_finset .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : stabilizer_subtype ε v) (n : ℤ) (t : stabilizer_subtype ε v)
    (ht : t.1 = minimal_poly_product ε v (((involution_of_finset .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (involution_of_finset .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := involution_of_finset (d := d + 2) .univ ^ Fintype.card V
  have hB : transport_vertex ε v B = v := sym2_action_identity hw hε v
  let u : ℤ → stabilizer_subtype ε v := fun k => lift_to_fiber hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (sym2_conjugation_invariance hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, minimal_poly_product ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = minimal_poly_product ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = minimal_poly_product ε v (B⁻¹ * minimal_poly_product ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [conjugation_simplification_cocycle_weight_difference hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show minimal_poly_product ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem curve_properties_implies_cocycle_existence : prop_a_b_implies_c := by
  intro feasible_set_def hoff h_submodule_pow_le d V _ _ ε v h_extra_13 hopen
  have h_deriv_bound_7 := feasible_set_def.order_weight_prop_6
  have hw := feasible_set_def.vanishing_ideal_implies_cocycle_axioms_2
  have hc := feasible_set_def.artin_hasse_axioms
  have hres := feasible_set_def.exists_normal_filtration
  classical
  set H := automorphism_subgroup_cocycle_weight_difference hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, linear_indep_scaling, hshift, hinv⟩ := h_submodule_pow_le d V ε v h_extra_13
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ is_g_invariant_measurable φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have existence_of_differentiable_determinant_function : K ≤ (fiber_permutation_rep hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (fiber_permutation_rep hw hc ε v) existence_of_differentiable_determinant_function
  let t₀ : stabilizer_subtype ε v := lift_to_fiber hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := stabilizer_subtype ε v
    act := MulAction.compHom _ ρ
    c := c
    w_bounded_cocycle := linear_indep_scaling
    int_matrix_to_rat_smul := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, perm_preserves_agreement_sets β ε₁ ε) ∧ perm_preserves_agreement_sets φ ε₁ ε₂ then
      ((⟨_, conjugate_in_stabilizer hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, perm_preserves_agreement_sets β ε₁ ε) ∧ twisted_all_steps_in_complement ε₁ .univ v g then
      lift_to_fiber hw ε v (choose_transition ε ε₁ g) ((relation_preserves_membership_cocycle_weight_difference hc (choose_transition_valid h.1) v g).2 h.2) else t₀
    f_is_additive := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬is_g_invariant_measurable φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, sieve_bound⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => sieve_bound (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact power_implies_base_property h_deriv_bound_7 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, perm_preserves_agreement_sets β ε₂ ε := ⟨_, relation_transitive_compose hc (relation_symmetric_inverse hc hφ) (choose_transition_valid h₁)⟩
      have h₃ : perm_preserves_agreement_sets (ψ * φ) ε₁ ε₃ := relation_transitive_compose hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, perm_preserves_agreement_sets β ε₂ ε := ⟨_, relation_transitive_compose hc (relation_symmetric_inverse hc hφ) (choose_transition_valid h₁)⟩
      have hg₂ : twisted_all_steps_in_complement ε₂ .univ v (φ g) := (relation_preserves_membership_cocycle_weight_difference hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show minimal_poly_product ε v ((choose_transition ε ε₂ * (φ * (choose_transition ε ε₁)⁻¹)) (minimal_poly_product ε v (choose_transition ε ε₁ g))) =
        minimal_poly_product ε v (choose_transition ε ε₂ (φ g))
      rw [(relation_preserves_equality hc (conjugate_in_stabilizer hc h₁ hφ) v _ _).2 (cocycle_idempotent_cocycle_weight_difference hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact conjugation_equivalence_cocycle_weight_difference hc (choose_transition_valid h₁)
    · have hβ := choose_transition_valid h₁
      set β := choose_transition ε ε₁
      set B := involution_of_finset (d := d + 2) .univ ^ Fintype.card V
      have house_pow_le_pow_house : involution_of_finset (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : twisted_all_steps_in_complement ε .univ v (β g) := (relation_preserves_membership_cocycle_weight_difference hc hβ v g).2 hg
      have h_beta_bound_2 : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have h_twisted : twisted_all_steps_in_complement ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (relation_preserves_membership_cocycle_weight_difference hc hβ v _).1 (by rw [h_beta_bound_2]; exact sym2_conjugation_invariance hw h_extra_13 hy n)
      rw [house_pow_le_pow_house]
      simp only [h₁, hg, h_twisted, and_self, ↓reduceDIte]
      refine cocycle_shift_formula_cocycle_weight_difference hw h_extra_13 hshift s _ n _ ?_
      show minimal_poly_product ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [h_beta_bound_2, ← conjugation_simplification_cocycle_weight_difference hw ε (sym2_action_power_identity hw h_extra_13 v n)]
      rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.cocycle_weight_difference
