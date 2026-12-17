module

public import Proofs.cyclotomic_pair_symmetry
public import Proofs.equivariant_torus_zeta
import Proofs.zeta_subgroup_relations

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : cost_structure p m} {s q : ZMod (p ^ (m + 1))}

theorem tor_scalar_action_on_fixed {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    units_to_order_iso_sub (n.tor p D t) • y = y :=
  unit_action_trivial_on_full_stabilizer fun a => filtration_pair.stab_of_distinguished (h a) _
theorem tor_inverse_scalar_action_on_fixed {n : filtration_pair Ω} {y : Ω.F} (h : n.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    units_to_order_iso_sub (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv]
  exact tor_scalar_action_on_fixed h D t⁻¹
theorem group_action_commutes_with_tor_inverse (g : transfer_structure_congruence p m) (n : filtration_pair Ω) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (y : Ω.F) :
    X.a g • units_to_order_iso_sub (n.tor p D t)⁻¹ • y = units_to_order_iso_sub ((X.map_submodule_by_action g n).tor p D t)⁻¹ • X.a g • y := by
  simp only [← map_inv, ← mul_smul, X.tor_commute_a]
theorem central_element_commutes_with_tor_inverse {g : transfer_structure_congruence p m} (h : level_set_preservation_module_map_teichmuller g k k) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) (y : Ω.F) :
    X.a g • units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D t)⁻¹ • y = units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D t)⁻¹ • X.a g • y := by
  rw [group_action_commutes_with_tor_inverse, X.equivariance_of_witt_ring_over_predicate_2 h]
theorem central_level_multiplicative {g g' : transfer_structure_congruence p m} (h : level_set_preservation_module_map_teichmuller g k k) (h' : level_set_preservation_module_map_teichmuller g' k k) : level_set_preservation_module_map_teichmuller (g * g') k k :=
  fun w => by rw [admissible_mul_smul, h' w, h w]
abbrev iterate_reduction (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem specific_element_in_central_level (h : four_distinct_indices a b c d) : level_set_preservation_module_map_teichmuller (bilinear_product_of_scaled_basis_elements q a b c d) (iterate_reduction a c) (iterate_reduction a c) :=
  central_level_multiplicative (erase_relation (by simp [Finsupp.single_apply, h.ac, h.ac.symm]) q)
    (erase_relation (by simp [Finsupp.single_apply, h.index_map_fin2_to_fin7, h.quarter_min.symm, h.ad, h.cd]) q)
private theorem commutativity_of_coefficients (h : four_distinct_indices a b c d) :
    (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d) : transfer_structure_congruence p m) = unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d) * unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  simp only [mul_apply_compose, elementary_row_equiv_apply, Finsupp.erase_single_ne h.index_map_fin2_to_fin7, Finsupp.erase_single_ne h.cd,
    Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.single_apply, h.ad.symm, h.quarter_min, if_false, smul_eq_mul, mul_zero,
    add_zero]
  abel

theorem wedge_single_property (h : a ≠ b) (hs : IsUnit s) : X.divisibility_condition_algebra (Finsupp.single a 1) (build_lattice_element i a b s) := by
  obtain ⟨c, d, f⟩ := relation_exists_pair h
  have fg := witt_poly_step_fg 0 c d s
  have h1 := ((((equivariant_zeta_structure.divisibility_condition_algebra.divisibility_condition_intro (X := X) (.inl fg) (single_a_satisfies_property (bounded_by_hyp f.ac f.ad))).add
    (X.finsupp_single_divisibility f.cd hs)).map (specific_element_in_central_level (q := p ^ i) f) (.inl fg)).proj (fg.map _) c).proj
      ((fg.map _).map _) d
  erw [quotient_map_recovery f] at h1
  rwa [iterate_reduction, Finsupp.erase_add, Finsupp.erase_add, Finsupp.erase_single_ne f.ac.symm,
    Finsupp.erase_single, Finsupp.erase_zero, add_zero, Finsupp.erase_single_ne f.ad.symm] at h1
def twisted_zeta_element_torus_twist_zeta_3 (a c : ℕ) (N : cost_structure p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : Ω.F :=
  units_to_order_iso_sub ((X.sum_inr_zero_extension (iterate_reduction a c)).tor p D t)⁻¹ • X.ζ N

theorem equivalence_of_twisted_families (h : four_distinct_indices a b c d) (hs : IsUnit s) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    approx_convergence p (fun D x => twisted_zeta_element_torus_twist_zeta_3 X a c (build_lattice_element i a b s) D (t x)) fun D x => X.cyclotomic_element_construction i a b s D (t x) := by
  have e := single_a_satisfies_property (bounded_by_hyp (i := i) (s := s) h.ac.symm h.quarter_min.symm)
  refine (approx_convergence.of_equality fun D x => ?_).trans ((equivariant_zeta_structure.tor_multiplicative_bound ((wedge_single_property X h.index_map_fin2_to_fin7 hs).flat_case_split ι)
    ((equivariant_zeta_structure.divisibility_condition_algebra.divisibility_condition_intro (.inl (witt_poly_step_fg i a b s)) e).flat_case_split ι) fun x => (t x)⁻¹).trans
      (approx_convergence.of_equality fun D x => ?_))
  · simp only [twisted_zeta_element_torus_twist_zeta_3, map_inv]
  · rw [map_mul, mul_smul, tor_scalar_action_on_fixed (X.unnamed_witt_ring_over_predicate (.inl (witt_poly_step_fg i a b s)) e)]
    simp only [equivariant_zeta_structure.cyclotomic_element_construction, equivariant_zeta_structure.coordinate_cell, map_inv]
theorem scalar_action_simplification_torus_twist_zeta_3 (h : four_distinct_indices a b c d) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d)) • X.cyclotomic_element_construction i a b s D t =
      X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b s D t := by
  have g := erase_relation (a := c) (b := d) (k := Finsupp.single a 1)
    (by simp [Finsupp.single_apply, h.ac, h.ad]) (1 : ZMod (p ^ (m + 1)))
  rw [one_smul] at g
  rw [map_mul, mul_smul, equivariant_zeta_structure.cyclotomic_element_construction, equivariant_zeta_structure.coordinate_cell, central_element_commutes_with_tor_inverse X g, X.zeta_mul_action _ (.inl (witt_poly_step_fg _ _ _ _)),
    erase_scalar_mul_fixes_set_bounded _ (bounded_by_hyp h.ac.symm h.quarter_min.symm)]
abbrev pair_with_membership (p : ℕ) [Fact p.Prime] : Type := {q : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ × (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ // (q.1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) + q.2 = 1}

theorem equivalence_with_scaled_twisted_elements (h : four_distinct_indices a b c d) : approx_convergence p (ι := pair_with_membership p)
    (fun D x => X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d)) •
      twisted_zeta_element_torus_twist_zeta_3 X a c (cyclic_permutation (bilinear_product_of_scaled_basis_elements q a b c d) (build_lattice_element 0 c d (-1))) D x.1.1)
    fun D x => twisted_zeta_element_torus_twist_zeta_3 X a c (cyclic_permutation (bilinear_product_of_scaled_basis_elements q a b c d) (build_lattice_element 0 c d 1)) D x.1.2 := by
  have taylor_coeff_xi_pow_j : ∀ N D t, twisted_zeta_element_torus_twist_zeta_3 X c a N D t = twisted_zeta_element_torus_twist_zeta_3 X a c N D t := fun _ _ _ => by
    simp only [twisted_zeta_element_torus_twist_zeta_3, iterate_reduction, add_comm]
  have e := fun (s : ZMod (p ^ (m + 1))) (hs : IsUnit s) (t : pair_with_membership p → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) =>
    (approx_convergence.of_equality fun D x => taylor_coeff_xi_pow_j _ _ _).symm.trans (equivalence_of_twisted_families X (i := 0) h.symm hs t)
  have r := ((e _ isUnit_one.neg fun x => x.1.1).smul fun _ _ =>
      X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d))).trans ((approx_convergence.of_equality fun D x => by
        rw [commutativity_of_coefficients h]; exact scalar_action_simplification_torus_twist_zeta_3 X h.symm _).trans
          ((X.pair_condition_holds h.cd).trans (e _ isUnit_one fun x => x.1.2).symm))
  refine (approx_convergence.of_equality fun D x => ?_).trans ((r.smul fun _ _ => X.a (bilinear_product_of_scaled_basis_elements q a b c d)).trans
    (approx_convergence.of_equality fun D x => ?_))
  rw [← mul_smul, ← map_mul, ← generator_product_commutes h, map_mul _ _ (bilinear_product_of_scaled_basis_elements q a b c d), mul_smul]
  all_goals simp only [twisted_zeta_element_torus_twist_zeta_3, central_element_commutes_with_tor_inverse X (specific_element_in_central_level h), X.zeta_mul_action _ (.inl (witt_poly_step_fg _ _ _ _))]
theorem twisted_zeta_shift_identity (h : four_distinct_indices a b c d) (hi : i ≤ m) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    twisted_zeta_element_torus_twist_zeta_3 X a c (cyclic_permutation (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (build_lattice_element 0 c d s)) D t ⊞₂
        X.ζ (linear_combination_zmod 1 c d) =
      twisted_zeta_element_torus_twist_zeta_3 X a c (build_lattice_element i a b s) D t ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d) := by
  have fg := witt_poly_step_fg i a b s
  have e := X.f_prime_additive.mod (build_lattice_element i a b s ⊔ linear_combination_zmod (p ^ (m + 1 - i)) c d) (linear_combination_zmod 1 c d) (.inl (fg.sup pair_valuation_sup_fg))
    (.inl pair_valuation_sup_fg)
  rw [sup_assoc, sup_eq_right.2 span_le_unit_span, absorption_join_meet h, X.zeta_join_disjoint (.inl fg) (.inl pair_valuation_sup_fg)
    ((span_is_compl_hyp_inf h.cd).disjoint.symm.mono (le_inf (bounded_by_hyp h.ac.symm h.quarter_min.symm)
      (bounded_by_hyp h.ad.symm h.norm_cone_card_bound.symm)) (span_le_unit_span (q := p ^ (m + 1 - i))))] at e
  have e' := X.f_prime_additive.mod (cyclic_permutation (bilinear_product_of_scaled_basis_elements (p ^ i) a b c d) (build_lattice_element 0 c d s)) (linear_combination_zmod 1 c d)
    (.inl ((witt_poly_step_fg 0 c d s).map _)) (.inl pair_valuation_sup_fg)
  rw [join_shift_pow_eq_join h, meet_shift_pow_eq_pow h hi] at e'
  have := congrArg (units_to_order_iso_sub ((X.sum_inr_zero_extension (iterate_reduction a c)).tor p D t)⁻¹ • ·) (e'.trans e.symm)
  simpa only [twisted_zeta_element_torus_twist_zeta_3, val_preserving_equiv_subgroup.smul_dist_add, tor_inverse_scalar_action_on_fixed (X.unnamed_witt_ring_over_predicate (.inl pair_valuation_sup_fg) (finsupp_eval_on_span _))] using this
theorem scalar_fixes_zeta (h : four_distinct_indices a b c d) :
    X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d)) • X.ζ (linear_combination_zmod q c d) = X.ζ (linear_combination_zmod q c d) := by
  rw [X.zeta_mul_action _ (.inl pair_valuation_sup_fg), admissible_mul_smul, annihilator_span_idempotent h.cd, erase_scalar_mul_fixes_set_bounded _ (span_le_hyp h.ac h.ad)]
theorem equivalence_with_zeta_shifted_families (h : four_distinct_indices a b c d) (hi : i ≤ m) : approx_convergence p (ι := pair_with_membership p)
    (fun D x => X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b (-1) D x.1.1 ⊞₂
      X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d))
    fun D x => X.cyclotomic_element_construction i a b 1 D x.1.2 ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d) := by
  have z := fun q => approx_convergence.norm_self_le (p := p) fun _ (_ : pair_with_membership p) => X.ζ (linear_combination_zmod q c d)
  have s₁ := ((equivalence_of_twisted_families X (i := i) h isUnit_one.neg fun x : pair_with_membership p => x.1.1).smul fun _ _ =>
    X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d))).symm.box (z (p ^ (m + 1 - i))) |>.box (z 1)
  have s₂ := (equivalence_of_twisted_families X (i := i) h isUnit_one fun x : pair_with_membership p => x.1.2).box (z (p ^ (m + 1 - i)))
    |>.box (z 1)
  refine (approx_convergence.of_equality fun D x => ?_).trans (s₁.trans ((approx_convergence.of_equality fun D x => ?_).trans
    (((equivalence_with_scaled_twisted_elements X (q := p ^ i) h).box (z 1)).trans
      ((approx_convergence.of_equality fun D x => twisted_zeta_shift_identity X h hi _).trans s₂))))
  · rw [scalar_action_simplification_torus_twist_zeta_3 X h]
  · have e := congrArg (X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b) * unit_from_truncation c (single_finsupp_probabilistic_independence_bounds d)) • ·)
      (twisted_zeta_shift_identity X h hi (s := -1) (D := D) x.1.1)
    simp only [val_preserving_equiv_subgroup.smul_dist_add, scalar_fixes_zeta X h] at e
    exact e.symm
def membership_in_special_set (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : cost_structure p m) (n : filtration_pair Ω) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧
    n.eval_composed_with_w_nonzero = X.ζ (hyp 1 a) ∧
    x = units_to_order_iso_sub (n.tor p D t)⁻¹ • X.ζ B

theorem in_special_set (h : four_distinct_indices a b c d) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) : membership_in_special_set X a c d (X.cyclotomic_element_construction i a b s D t) :=
  ⟨_, _, X.coordinate_cell a, D, t, ⟨valuation_fg _, le_inf (cross_index_norm_bound (by simp [h.ac])) (cross_index_norm_bound (by simp [h.ad]))⟩,
    ⟨witt_poly_step_fg i a b s, le_inf (bounded_by_hyp h.ac.symm h.quarter_min.symm) (bounded_by_hyp h.ad.symm h.norm_cone_card_bound.symm)⟩,
    X.coordinate_cell_up_is_zeta a, X.single_index_downward_eq_zeta a, rfl⟩
theorem scaled_in_special_set (h : four_distinct_indices a b c d) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    membership_in_special_set X a c d (X.a (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b s D t) := by
  have hm : cyclic_permutation (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) (build_lattice_element i a b s) = build_lattice_element i a b (s + 1) := by
    simpa using annihilator_scalar_shift (i := i) h.index_map_fin2_to_fin7 s 1
  refine ⟨cyclic_permutation (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds a)), build_lattice_element i a b (s + 1), X.map_submodule_by_action (unit_from_truncation a (single_finsupp_probabilistic_independence_bounds b)) (X.coordinate_cell a), D, t,
    ⟨(valuation_fg _).map _, ?_⟩, ⟨witt_poly_step_fg _ _ _ _, le_inf (bounded_by_hyp h.ac.symm h.quarter_min.symm)
      (bounded_by_hyp h.ad.symm h.norm_cone_card_bound.symm)⟩, ?_, ?_, ?_⟩
  · rw [equivariant_torus_zeta_congruence]
    exact le_inf (cross_index_norm_bound (by simp [elementary_row_equiv_apply, Finsupp.erase_apply, h.ac, h.ac.symm, h.quarter_min]))
      (cross_index_norm_bound (by simp [elementary_row_equiv_apply, Finsupp.erase_apply, h.ad, h.ad.symm, h.norm_cone_card_bound]))
  · change X.act.to_module_map _ (X.coordinate_cell a).up = _
    rw [X.coordinate_cell_up_is_zeta, X.r_equivariance_under_sl2z _ _ (.inl (valuation_fg _))]
  · change X.act.to_module_map _ (X.coordinate_cell a).eval_composed_with_w_nonzero = _
    rw [X.single_index_downward_eq_zeta, X.r_equivariance_under_sl2z _ _ (.inr (hyp_satisfies_property 1 a)), erase_scalar_mul_fixes_set_bounded _ le_rfl]
  · rw [equivariant_zeta_structure.cyclotomic_element_construction, group_action_commutes_with_tor_inverse, X.zeta_mul_action _ (.inl (witt_poly_step_fg _ _ _ _)), hm]
variable {X} {x : Ω.F}

theorem inf_hyp_is_valid : eventually_in_submodule (hyp 1 c ⊓ hyp 1 d : cost_structure p m) :=
  (hyp_satisfies_property 1 c).and (hyp_satisfies_property 1 d)
theorem membership_in_special_set.transitive_via (h : four_distinct_indices a b c d) (hx : membership_in_special_set X a c d x) :
    (X.complement_to_torsor pair_valuation_sup_fg inf_hyp_is_valid (span_is_compl_hyp_inf h.cd)).good_matrix_predicate x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, eval_composed_with_w_nonzero, rfl⟩ := hx
  have k := fun N hN e =>
    X.f_prime_additive.tozeta_modular_properties.zeta_triple_ordering_one (pair_valuation_sup_fg (q := 1)) inf_hyp_is_valid (span_is_compl_hyp_inf h.cd) (N := N) hN (.inr e)
  refine filtration_pair.commutes_with_all_tovs.transitive_via (filtration_pair.commutes_with_all_tovs.renaming_inv (filtration_pair.of_filtration_pair_tov_chain_2 (m := n) ?_ ?_ _)) (k _ (.inl hB) hB')
  · rw [up]
    exact k _ (.inl hA) hA'
  · rw [eval_composed_with_w_nonzero]
    exact X.f_prime_additive.tozeta_modular_properties.zeta_triple_ordering_two pair_valuation_sup_fg inf_hyp_is_valid (span_is_compl_hyp_inf h.cd) (.inr (hyp_satisfies_property 1 a))
      (.inl (span_le_hyp h.ac h.ad))
theorem membership_in_special_set.over (h : four_distinct_indices a b c d) (hx : membership_in_special_set X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | condition_at_index 1 l N} x := by
  obtain ⟨A, B, n, D, t, ⟨hA, hA'⟩, ⟨hB, hB'⟩, up, eval_composed_with_w_nonzero, rfl⟩ := hx
  intro l hl
  have hl' : hyp 1 c ⊓ hyp 1 d ≤ (hyp 1 l : cost_structure p m) ∧ l ≠ a := by
    simp at hl
    rcases hl with rfl | rfl <;> simp [h.ac.symm, h.ad.symm]
  refine equivariant_zeta_structure.Over.stdBasis_x (equivariant_zeta_structure.unit_over_predicate.renaming_inv (equivariant_zeta_structure.unit_over_predicate.of_Over_pair (N := n) ?_ ?_ _))
    (equivariant_zeta_structure.Over.zeta (.inl ⟨hB, hB'.trans hl'.1⟩))
  · rw [up]
    exact equivariant_zeta_structure.Over.zeta (.inl ⟨hA, hA'.trans hl'.1⟩)
  · rw [eval_composed_with_w_nonzero]
    exact equivariant_zeta_structure.Over.zeta (.inr ⟨hyp_satisfies_property 1 a, (hyp_one_iff_vanishes (v := single_finsupp_probabilistic_independence_bounds l)).2 (by simp [hl'.2])⟩)
theorem cancel_zeta_shifts_in_equivalence (h : four_distinct_indices a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F}
    (hx : ∀ D l, membership_in_special_set X a c d (x D l))
    (hy : ∀ D l, membership_in_special_set X a c d (y D l))
    (r : approx_convergence p (fun D l => x D l ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d))
      fun D l => y D l ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d)) : approx_convergence p x y := by
  have o := X.zeta_preserves_complement pair_valuation_sup_fg inf_hyp_is_valid (span_is_compl_hyp_inf h.cd)
  have k := X.f_prime_additive.tozeta_modular_properties.zeta_triple_ordering_one pair_valuation_sup_fg inf_hyp_is_valid (span_is_compl_hyp_inf h.cd)
    (N := linear_combination_zmod (p ^ (m + 1 - i)) c d) (.inl pair_valuation_sup_fg) (.inl span_le_unit_span)
  obtain ⟨e, he⟩ := approx_convergence.of_stab o (fun D l => o.between_add_closed ((hx D l).transitive_via h) k)
    (fun D l => o.between_add_closed ((hy D l).transitive_via h) k) r
  refine ⟨e, he.mono fun D hD l => equivariant_zeta_structure.cancel_shifted_coincidence 1 {c, d} (j := fun _ => i)
    (fun _ _ => hi.trans m.le_succ)
    ((hx D l).over h) ((hy D l).over h) ?_⟩
  rw [← span_pow_eq_sup_of_evals]
  exact hD l
variable (X) in
theorem step_bound_from_inequality (hi : i ≤ m) (h : a ≠ b) : X.pair_symmetry_condition i a b := by
  obtain ⟨c, d, f⟩ := relation_exists_pair h
  exact cancel_zeta_shifts_in_equivalence f hi (fun D l => scaled_in_special_set X f _) (fun D l => in_special_set X f _) (equivalence_with_zeta_shifted_families X f hi)
end entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta
