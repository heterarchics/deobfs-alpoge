module

public import Proofs.cyclotomic_pair_symmetry
public import Proofs.teichmuller_elementary_ops
import Proofs.zeta_map_complementary_subgroups

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}
  {a b c d i D : ℕ} {k : ℕ →₀ ℤ} {N : cost_structure p m} {s q : ZMod (p ^ (m + 1))}

theorem tor_scalar_acts_trivially {n : filtration_pair Ω} {y : Ω.F} (h : n.is_orthogonal_all_levels y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : units_to_order_iso (n.tor p D t) • y = y :=
  smul_eq_self_of_stab_all_steps fun a => filtration_pair.stab_lift (h a) _

theorem tor_inverse_scalar_acts_trivially {n : filtration_pair Ω} {y : Ω.F} (h : n.is_orthogonal_all_levels y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : units_to_order_iso (n.tor p D t)⁻¹ • y = y := by
  rw [← map_inv, tor_scalar_acts_trivially h]

theorem tor_scalar_commutes_with_group_action (g : transfer_structure_congruence p m) (n : filtration_pair Ω) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (y : Ω.F) :
    X.a g • units_to_order_iso (n.tor p D t)⁻¹ • y = units_to_order_iso ((X.busemann_linf_action g n).tor p D t)⁻¹ • X.a g • y := by
  rw [← map_inv, ← map_inv, smul_smul, X.tor_action_commute, mul_smul]

theorem tor_scalar_commutes_with_special_element {g : transfer_structure_congruence p m} (h : level_set_preservation_module_map_teichmuller g k k) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) (y : Ω.F) :
    X.a g • units_to_order_iso ((X.cell_as_element_of_omega k).tor p D t)⁻¹ • y = units_to_order_iso ((X.cell_as_element_of_omega k).tor p D t)⁻¹ • X.a g • y := by
  rw [tor_scalar_commutes_with_group_action, X.action_maps_single_index h]

theorem product_preserves_level {g g' : transfer_structure_congruence p m} (h : level_set_preservation_module_map_teichmuller g k k) (h' : level_set_preservation_module_map_teichmuller g' k k) : level_set_preservation_module_map_teichmuller (g * g') k k := fun w => by
  rw [mul_smul_2, h' w, h w]

abbrev pair_satisfies (a c : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single c 1

theorem element_at_two_point_level (h : four_distinct_indices a b c d) : level_set_preservation_module_map_teichmuller (bilinear_product_of_scaled_basis_elements q a b c d) (pair_satisfies a c) (pair_satisfies a c) :=
  product_preserves_level (witt_vector_add_eq (by simp [h.ac, h.ac.symm]) q)
    (witt_vector_add_eq (by simp [h.index_map_fin2_to_fin7.symm, h.span_2, h.ad.symm, h.cd.symm]) q)

theorem zeta_element_is_unit (h : a ≠ b) (hs : IsUnit s) : X.divisibility_condition_algebra (Finsupp.single a 1) (lattice_elem_from_scalars i a b s) := by
  obtain ⟨c, d, h⟩ := exists_four_distinct_indices h
  have f₀ : X.divisibility_condition_algebra (pair_satisfies a c) (lattice_elem_from_scalars 0 c d s) := .add
    (.divisibility_condition_intro (.inl (witt_poly_step_fg _ _ _ _)) (ghost_component_bound_single (witt_poly_step_le_hyp h.ac h.ad))) (X.single_finsupp_vanishing h.cd hs)
  have f₁ := f₀.map (element_at_two_point_level (q := (p : ZMod (p ^ (m + 1))) ^ i) h) (.inl (witt_poly_step_fg _ _ _ _))
  have fg := (map_preserves_fg (g := bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d)).2 (witt_poly_step_fg 0 c d s)
  have f₂ := (f₁.proj fg c).proj (fg.map _) d
  have e : ((pair_satisfies a c).erase c).erase d = Finsupp.single a 1 := by simp [h.ac.symm, h.ad.symm]
  rwa [quotient_map_eq_target h, e] at f₂

def twisted_zeta_element_torus_twist_zeta_2 (a c : ℕ) (N : cost_structure p m) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : Ω.F := units_to_order_iso ((X.cell_as_element_of_omega (pair_satisfies a c)).tor p D t)⁻¹ • X.ζ N

theorem twisted_zeta_congruence (h : four_distinct_indices a b c d) (hs : IsUnit s) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    approx_convergence p (fun D x => twisted_zeta_element_torus_twist_zeta_2 X a c (lattice_elem_from_scalars i a b s) D (t x)) fun D x => X.cyclotomic_element_construction i a b s D (t x) := by
  have k : (X.cell_as_element_of_omega (Finsupp.single c 1)).is_orthogonal_all_levels (X.ζ (lattice_elem_from_scalars i a b s)) :=
    X.single_index_compatible_with_zeta (.inl (witt_poly_step_fg _ _ _ _)) (ghost_component_bound_single (witt_poly_step_le_hyp h.ac.symm h.span_2.symm))
  have := equivariant_zeta_structure.additive_index_combines_scalars ((zeta_element_is_unit X (i := i) h.index_map_fin2_to_fin7 hs).flat_case_split ι) (uniformly_bounded_sequence.norm_at_zero_bound fun _ _ => k) fun x => (t x)⁻¹
  simp only [map_mul, mul_smul, tor_scalar_acts_trivially k] at this
  simp only [map_inv (filtration_pair.tor _ _ _)] at this
  exact this

theorem scalar_action_simplification_torus_twist_zeta_2 (h : four_distinct_indices a b c d) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d)) • X.cyclotomic_element_construction i a b s D t = X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b s D t := by
  have g : level_set_preservation_module_map_teichmuller (elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d : finsupp_zmod_p_pow p m)) (Finsupp.single a 1) (Finsupp.single a 1) := by
    simpa using witt_vector_add_eq (k := Finsupp.single a 1) (a := c) (b := d) (by simp [h.ac.symm, h.ad.symm])
      (1 : ZMod (p ^ (m + 1)))
  rw [map_mul, mul_smul, equivariant_zeta_structure.cyclotomic_element_construction, equivariant_zeta_structure.coordinate_cell, tor_scalar_commutes_with_special_element X g, X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg _ _ _ _)),
    elementary_op_preserves_subspace _ (witt_poly_step_le_hyp h.ac.symm h.span_2.symm)]

abbrev height_data_structure_ultrafilter_limit_independence (p : ℕ) [Fact p.Prime] : Type := {q : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ × (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ // (q.1 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) + q.2 = 1}

theorem unit_pair_congruence (h : four_distinct_indices a b c d) : approx_convergence p (ι := height_data_structure_ultrafilter_limit_independence p)
    (fun D x => X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d)) • twisted_zeta_element_torus_twist_zeta_2 X a c (map_scalar_mult (bilinear_product_of_scaled_basis_elements q a b c d) (lattice_elem_from_scalars 0 c d (-1))) D x.1.1)
    fun D x => twisted_zeta_element_torus_twist_zeta_2 X a c (map_scalar_mult (bilinear_product_of_scaled_basis_elements q a b c d) (lattice_elem_from_scalars 0 c d 1)) D x.1.2 := by
  have comm : elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d) = elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d) * elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b : finsupp_zmod_p_pow p m) := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    simp only [mul_apply_compose, elementary_row_equiv_apply, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.erase_ne h.ac, Finsupp.erase_ne h.ac.symm, Finsupp.single_eq_of_ne h.ad,
      Finsupp.single_eq_of_ne h.span_2.symm, smul_eq_mul, mul_zero, add_zero]
    abel
  have base : approx_convergence p (ι := height_data_structure_ultrafilter_limit_independence p)
      (fun D x => X.a (elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d) * elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • twisted_zeta_element_torus_twist_zeta_2 X c a (lattice_elem_from_scalars 0 c d (-1)) D x.1.1)
      fun D x => twisted_zeta_element_torus_twist_zeta_2 X c a (lattice_elem_from_scalars 0 c d 1) D x.1.2 := by
    refine ((twisted_zeta_congruence X h.symm isUnit_one.neg _).smul _).trans ?_
    simp only [scalar_action_simplification_torus_twist_zeta_2 X h.symm]
    exact (X.pair_condition_holds h.cd).trans (twisted_zeta_congruence X h.symm isUnit_one _).symm
  have move : ∀ s D t, twisted_zeta_element_torus_twist_zeta_2 X a c (map_scalar_mult (bilinear_product_of_scaled_basis_elements q a b c d) (lattice_elem_from_scalars 0 c d s)) D t =
      X.a (bilinear_product_of_scaled_basis_elements q a b c d) • twisted_zeta_element_torus_twist_zeta_2 X c a (lattice_elem_from_scalars 0 c d s) D t := fun s D t => by
    rw [twisted_zeta_element_torus_twist_zeta_2, twisted_zeta_element_torus_twist_zeta_2, show pair_satisfies c a = pair_satisfies a c from add_comm _ _, tor_scalar_commutes_with_special_element X (element_at_two_point_level h),
      X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg _ _ _ _))]
  simp only [move, smul_smul, ← map_mul, bilinear_product_commutes h]
  simp only [map_mul X.a (bilinear_product_of_scaled_basis_elements q a b c d), mul_smul, comm]
  exact base.smul fun _ _ => X.a (bilinear_product_of_scaled_basis_elements q a b c d)

theorem zeta_shift_identity (h : four_distinct_indices a b c d) (hi : i ≤ m) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    twisted_zeta_element_torus_twist_zeta_2 X a c (map_scalar_mult (bilinear_product_of_scaled_basis_elements ((p : ZMod (p ^ (m + 1))) ^ i) a b c d) (lattice_elem_from_scalars 0 c d s)) D t ⊞₂ X.ζ (linear_combination_zmod 1 c d) =
      twisted_zeta_element_torus_twist_zeta_2 X a c (lattice_elem_from_scalars i a b s) D t ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d) := by
  have fix : ∀ q, units_to_order_iso ((X.cell_as_element_of_omega (pair_satisfies a c)).tor p D t)⁻¹ • X.ζ (linear_combination_zmod q c d) = X.ζ (linear_combination_zmod q c d) := fun q =>
    tor_inverse_scalar_acts_trivially (X.single_index_compatible_with_zeta (.inl pair_valuation_sup_fg) (ghost_component_bound_pair_valuation _)) D t
  have and_subspace_intersection_trivial : Disjoint (lattice_elem_from_scalars i a b s) (linear_combination_zmod ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) c d) :=
    (is_compl_unit_span_meet h.cd).disjoint.symm.mono
      (le_inf (witt_poly_step_le_hyp h.ac.symm h.span_2.symm) (witt_poly_step_le_hyp h.ad.symm h.build_step_result.symm)) span_le_unit_span
  rw [← fix 1, ← fix (p ^ (m + 1 - i)), twisted_zeta_element_torus_twist_zeta_2, twisted_zeta_element_torus_twist_zeta_2, ← val_preserving_equiv_subgroup.smul_sup_x, ← val_preserving_equiv_subgroup.smul_sup_x, ← val_preserving_equiv_subgroup.smul_sup_x,
    ← X.zeta_of_disjoint_join (.inl (witt_poly_step_fg _ _ _ _)) (.inl pair_valuation_sup_fg) and_subspace_intersection_trivial,
    X.f_is_additive.mod _ _ (.inl (map_preserves_fg.2 (witt_poly_step_fg _ _ _ _))) (.inl pair_valuation_sup_fg),
    X.f_is_additive.mod (_ ⊔ _) _ (.inl ((witt_poly_step_fg _ _ _ _).sup pair_valuation_sup_fg)) (.inl pair_valuation_sup_fg), quotient_span_join_eq_target_join h, lattice_meet_pow_identity h hi, lattice_join_meet_simplify h,
    sup_assoc, sup_eq_right.2 span_le_unit_span]

theorem scalar_acts_trivially_on_zeta_torus_twist_zeta (h : four_distinct_indices a b c d) : X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d)) • X.ζ (linear_combination_zmod q c d) = X.ζ (linear_combination_zmod q c d) := by
  rw [X.action_on_zeta_equiv _ (.inl pair_valuation_sup_fg), mul_smul_2, annihilator_mul_span_eq_span h.cd, elementary_op_preserves_subspace _ (pair_valuation_le_hyp h.ac h.ad)]

theorem unit_pair_congruence_shifted (h : four_distinct_indices a b c d) (hi : i ≤ m) : approx_convergence p (ι := height_data_structure_ultrafilter_limit_independence p)
    (fun D x => X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b (-1) D x.1.1 ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d))
    fun D x => X.cyclotomic_element_construction i a b 1 D x.1.2 ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d) := by
  have r := (unit_pair_congruence X (q := p ^ i) h).box (approx_convergence.Le_refl fun _ _ => X.ζ (linear_combination_zmod 1 c d))
  conv at r => enter [2, D, x]; rw [← scalar_acts_trivially_on_zeta_torus_twist_zeta X h, ← val_preserving_equiv_subgroup.smul_sup_x]
  simp only [zeta_shift_identity X h hi, val_preserving_equiv_subgroup.smul_sup_x, scalar_acts_trivially_on_zeta_torus_twist_zeta X h] at r
  have l := (twisted_zeta_congruence X (i := i) h isUnit_one.neg fun x : height_data_structure_ultrafilter_limit_independence p => x.1.1).smul
    fun _ _ => X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b) * elementary_row_equiv c (single_finsupp_probabilistic_independence_bounds d))
  simp only [scalar_action_simplification_torus_twist_zeta_2 X h] at l
  exact ((l.symm.box (.Le_refl _)).box (.Le_refl _)).trans
    (r.trans (((twisted_zeta_congruence X h isUnit_one _).box (.Le_refl _)).box (.Le_refl _)))

def is_torus_twist_of_zeta (a c d : ℕ) (x : Ω.F) : Prop := ∃ (A B : cost_structure p m) (n : filtration_pair Ω) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ),
  (A.FG ∧ A ≤ hyp 1 c ⊓ hyp 1 d) ∧ (B.FG ∧ B ≤ hyp 1 c ⊓ hyp 1 d) ∧ n.up = X.ζ A ∧ n.eval_composed_with_w_nonzero = X.ζ (hyp 1 a) ∧
    x = units_to_order_iso (n.tor p D t)⁻¹ • X.ζ B

theorem is_torus_twist (h : four_distinct_indices a b c d) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : is_torus_twist_of_zeta X a c d (X.cyclotomic_element_construction i a b s D t) :=
  ⟨_, _, X.coordinate_cell a, D, t, ⟨valuation_fg _, le_inf (cross_coefficient_bound (by simp [h.ac.symm])) (cross_coefficient_bound (by simp [h.ad.symm]))⟩,
    ⟨witt_poly_step_fg _ _ _ _, le_inf (witt_poly_step_le_hyp h.ac.symm h.span_2.symm) (witt_poly_step_le_hyp h.ad.symm h.build_step_result.symm)⟩,
    X.coordinate_cell_up_is_zeta a, X.single_index_downward_eq_zeta a, rfl⟩

theorem scalar_is_torus_twist (h : four_distinct_indices a b c d) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : is_torus_twist_of_zeta X a c d (X.a (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) • X.cyclotomic_element_construction i a b s D t) := by
  refine ⟨map_scalar_mult (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) (to_subspace_family (single_finsupp_probabilistic_independence_bounds a)), lattice_elem_from_scalars i a b (s + 1), X.busemann_linf_action (elementary_row_equiv a (single_finsupp_probabilistic_independence_bounds b)) (X.coordinate_cell a), D, t,
    ⟨map_preserves_fg.2 (valuation_fg _), ?_⟩,
    ⟨witt_poly_step_fg _ _ _ _, le_inf (witt_poly_step_le_hyp h.ac.symm h.span_2.symm) (witt_poly_step_le_hyp h.ad.symm h.build_step_result.symm)⟩, ?_, ?_, ?_⟩
  · rw [equiv_map_commute, elementary_row_equiv_apply]
    exact le_inf (cross_coefficient_bound (by simp [h.ac.symm, h.span_2.symm]))
      (cross_coefficient_bound (by simp [h.ad.symm, h.build_step_result.symm]))
  · rw [← X.action_on_zeta_equiv _ (.inl (valuation_fg _)), ← X.coordinate_cell_up_is_zeta]; rfl
  · rw [← elementary_op_preserves_subspace (single_finsupp_probabilistic_independence_bounds b) (le_refl (hyp 1 a)), ← X.action_on_zeta_equiv _ (.inr (hyp_preserves_fg _ _)), ← X.single_index_downward_eq_zeta]; rfl
  · rw [equivariant_zeta_structure.cyclotomic_element_construction, tor_scalar_commutes_with_group_action, X.action_on_zeta_equiv _ (.inl (witt_poly_step_fg _ _ _ _)), ← witt_poly_shift_additivity h.index_map_fin2_to_fin7, one_smul]

variable {X} {x : Ω.F}

theorem hyp_inf_is_well_formed : eventually_in_submodule (hyp 1 c ⊓ hyp 1 d : cost_structure p m) := (hyp_preserves_fg _ _).combine_x (hyp_preserves_fg _ _)

theorem is_torus_twist_of_zeta.step_bound_transfer (h : four_distinct_indices a b c d) (hx : is_torus_twist_of_zeta X a c d x) :
    (X.complement_implies_zeta_complement pair_valuation_sup_fg hyp_inf_is_well_formed (is_compl_unit_span_meet h.cd)).is_orthogonal_all_levels x := by
  obtain ⟨A, B, n, D, t, hA, hB, up, eval_composed_with_w_nonzero, rfl⟩ := hx
  have le := fun {N} => X.f_is_additive.tozeta_modular_properties.zeta_map_compl_le_sup (N := N) pair_valuation_sup_fg hyp_inf_is_well_formed (is_compl_unit_span_meet h.cd)
  refine filtration_pair.commutes_with_all_tovs.step_bound_transfer (filtration_pair.commutes_with_all_tovs.mem_inv_x (filtration_pair.mem_of_stab_up_down_and_function ?_ ?_ _)) (le (.inl hB.1) (.inr hB.2))
  · exact up ▸ le (.inl hA.1) (.inr hA.2)
  · exact eval_composed_with_w_nonzero ▸ X.f_is_additive.tozeta_modular_properties.zeta_map_compl_dual pair_valuation_sup_fg hyp_inf_is_well_formed (is_compl_unit_span_meet h.cd) (.inr (hyp_preserves_fg _ _))
      (.inl (pair_valuation_le_hyp h.ac h.ad))

theorem is_torus_twist_of_zeta.over (h : four_distinct_indices a b c d) (hx : is_torus_twist_of_zeta X a c d x) :
    ∀ l ∈ ({c, d} : Finset ℕ), X.Over {N | condition_at_index 1 l N} x := fun l hl => by
  obtain ⟨A, B, n, D, t, hA, hB, up, eval_composed_with_w_nonzero, rfl⟩ := hx
  obtain ⟨le, ne⟩ : (hyp 1 c ⊓ hyp 1 d : cost_structure p m) ≤ hyp 1 l ∧ a ≠ l := by
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact ⟨inf_le_left, h.ac⟩
    · obtain rfl := Finset.mem_singleton.1 hl
      exact ⟨inf_le_right, h.ad⟩
  refine .stdBasis_2 (.mem_inv_x (.over_of_apply ?_ ?_ _)) (.zeta (.inl ⟨hB.1, hB.2.trans le⟩))
  · exact up ▸ .zeta (.inl ⟨hA.1, hA.2.trans le⟩)
  · exact eval_composed_with_w_nonzero ▸ .zeta (.inr ⟨hyp_preserves_fg _ _, hyperbolic_fixed_point.2 (Finsupp.single_eq_of_ne ne)⟩)

theorem cancel_zeta_shift_congruence (h : four_distinct_indices a b c d) (hi : i ≤ m) {x y : ℕ → ι → Ω.F} (hx : ∀ D l, is_torus_twist_of_zeta X a c d (x D l))
    (hy : ∀ D l, is_torus_twist_of_zeta X a c d (y D l))
    (r : approx_convergence p (fun D l => x D l ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d))
      fun D l => y D l ⊞₂ X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d) ⊞₂ X.ζ (linear_combination_zmod 1 c d)) : approx_convergence p x y := by
  let n := X.complement_implies_zeta_complement pair_valuation_sup_fg hyp_inf_is_well_formed (is_compl_unit_span_meet h.cd)
  have z : n.is_orthogonal_all_levels (X.ζ (linear_combination_zmod (p ^ (m + 1 - i)) c d)) :=
    X.f_is_additive.tozeta_modular_properties.zeta_map_compl_le_sup pair_valuation_sup_fg hyp_inf_is_well_formed (is_compl_unit_span_meet h.cd) (.inl pair_valuation_sup_fg) (.inl span_le_unit_span)
  obtain ⟨e, he⟩ := approx_convergence.relation_descend n.H_dominates_image (fun D l => n.H_dominates_image.mirror_add ((hx D l).step_bound_transfer h) z)
    (fun D l => n.H_dominates_image.mirror_add ((hy D l).step_bound_transfer h) z) r
  refine ⟨e, he.mono fun D hD l => ?_⟩
  refine equivariant_zeta_structure.relation_downgrade_finset 1 {c, d} (j := fun _ => i) (fun _ _ => hi.trans m.le_succ) ((hx D l).over h) ((hy D l).over h) ?_
  exact span_pow_eq_iSup (p := p) (m := m) c d i ▸ hD l

variable (X) in
theorem pair_symmetry_from_inequality (hi : i ≤ m) (h : a ≠ b) : X.pair_symmetry_condition i a b := by
  obtain ⟨c, d, h⟩ := exists_four_distinct_indices h
  exact cancel_zeta_shift_congruence h hi (fun _ _ => scalar_is_torus_twist X h _) (fun _ _ => is_torus_twist X h _) (unit_pair_congruence_shifted X h hi)

end entropy_decomposition_determinant.module_map_teichmuller.torus_twist_zeta
