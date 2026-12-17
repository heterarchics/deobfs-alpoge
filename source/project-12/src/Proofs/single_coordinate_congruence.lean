module

public import Proofs.witt_vector_ideal_powers

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.torus_zeta_congruence
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem mem_single_coordinate_iff {k : ℕ →₀ ℤ} {c : ℤ} {v : finsupp_zmod_p_pow p m} : v ∈ level_set_submodule p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem add_single_coordinate_preserves_membership {k : ℕ →₀ ℤ} {a : ℕ} {u : finsupp_zmod_p_pow p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : finsupp_zmod_p_pow p m}
    (boolean_component_weight : v ∈ level_set_submodule p m k c) : elementary_row_map a u v ∈ level_set_submodule p m k c := by
  rw [mem_single_coordinate_iff] at boolean_component_weight ⊢
  intro l hl
  rw [elementary_row_map_apply, Finsupp.add_apply, Finsupp.smul_apply, boolean_component_weight l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [boolean_component_weight a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem witt_vector_add_eq {k : ℕ →₀ ℤ} {a : ℕ} {u : finsupp_zmod_p_pow p m} (hu : ∀ l, k l ≠ k a → u l = 0) : level_set_preservation_module_map_teichmuller (elementary_row_equiv a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v boolean_component_weight => add_single_coordinate_preserves_membership hu boolean_component_weight) fun v boolean_component_weight => ?_
  refine ⟨elementary_row_map a (-u) v, add_single_coordinate_preserves_membership (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) boolean_component_weight, ?_⟩
  have := elementary_row_map_involutive a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem dual_map_satisfies_property (v : finsupp_zmod_p_pow p m) : fg_or_eventually (to_subspace_family v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem equiv_map_commute (g : transfer_structure_congruence p m) (v : finsupp_zmod_p_pow p m) : map_scalar_mult g (to_subspace_family v) = to_subspace_family (g.1 v) := by
  rw [map_scalar_mult, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem single_in_image_of_vanishing {a : ℕ} {v : finsupp_zmod_p_pow p m} (boolean_component_weight : v a = 0) : diophantine_approximation_main_5 (Finsupp.single a 1) (to_subspace_family v) := by
  have h : to_subspace_family v ≤ level_set_submodule p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, mem_single_coordinate_iff]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem approx_congruence_split_by_predicate {L : Type*} [valued_complete_lattice L] {q : ℕ} {x y : ℕ → ι → step_function_structure_entropy_decomposition_determinant L} (P : ι → Prop)
    (h : equiv_valuation_valuation_equivalence_properties q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : equiv_valuation_valuation_equivalence_properties q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : equiv_valuation_valuation_equivalence_properties q x y := by
  refine equiv_valuation_valuation_equivalence_properties.via_predicate_support P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem conjugation_congruence_transfer {L : Type*} [valued_complete_lattice L] {q : ℕ} {x x' : ℕ → ι → step_function_structure_entropy_decomposition_determinant L} {T S U : ℕ → ι → val_preserving_equiv_subgroup L} {E : val_preserving_equiv_subgroup L}
    (A : equiv_valuation_valuation_equivalence_properties q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : equiv_valuation_valuation_equivalence_properties q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    equiv_valuation_valuation_equivalence_properties q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem zeta_product_congruence {a : ℕ} {v : ι → finsupp_zmod_p_pow p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    uniformly_bounded_sequence (X.coordinate_cell a) p fun _ i => X.ζ (to_subspace_family (v i)) := by
  have := fin.to_subtype
  refine uniformly_bounded_sequence.via_predicate_support (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (to_subspace_family (v i))) =
      fun _ _ => X.ζ (to_subspace_family (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.finsupp_single_eval_eq_one_module_map_teichmuller (h i₀)).flat_case_split _

theorem tor_smul_fixes_invariant {N : filtration_pair Ω} {y : Ω.F} (h : N.is_orthogonal_all_levels y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) : units_to_order_iso (N.tor p D t) • y = y :=
  smul_eq_self_of_stab_all_steps fun a => filtration_pair.stab_lift (h a) _

theorem a_commutes_with_tor {g : transfer_structure_congruence p m} {k : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k k) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) :
    Commute (X.a g) (units_to_order_iso ((X.cell_as_element_of_omega k).tor p D t)) := by
  rw [commute_iff_eq, X.tor_action_commute, X.action_maps_single_index h]

theorem le_ack_bound {a : ℕ} (ha : a ≠ 0) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)ˣ) {s : ℕ → ι → (weighted_family Ω)ˣ} {v : ι → finsupp_zmod_p_pow p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.coordinate_cell 0).commutes_with_all_tovs (s D i).1) (property_B_monotone_in_R : ∀ D i, (X.coordinate_cell a).commutes_with_all_tovs (s D i).1)
    (weight_function_algebraic_independence_transformed_family : ∀ D i, Commute (X.a (elementary_row_equiv 0 (single_finsupp_probabilistic_independence_bounds a))) (units_to_order_iso (s D i))) :
    equiv_valuation_valuation_equivalence_properties p (fun D i => (units_to_order_iso ((X.coordinate_cell 0).tor p D (t i))⁻¹ * X.a (elementary_row_equiv 0 (single_finsupp_probabilistic_independence_bounds a)) * units_to_order_iso ((X.coordinate_cell 0).tor p D (t i))) •
                                                     units_to_order_iso (s D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + v i)))
      fun D i => units_to_order_iso ((X.coordinate_cell a).tor p D (t i) * s D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i))) := by
  have ackermann_13 : uniformly_bounded_sequence (X.coordinate_cell 0) p fun D i => units_to_order_iso (s D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + v i)) :=
    (zeta_product_congruence X (v := fun i => single_finsupp_probabilistic_independence_bounds 0 + v i)
      ((fin.image (single_finsupp_probabilistic_independence_bounds 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).stdBasis_x s0
  have unitary_condition : ∀ D i, (X.coordinate_cell a).is_orthogonal_all_levels (units_to_order_iso (s D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + v i))) := fun D i =>
    (property_B_monotone_in_R D i).step_bound_transfer (X.single_index_compatible_with_zeta (dual_map_satisfies_property _) (single_in_image_of_vanishing (by simp [va, ha])))
  have iterate_set_finite : (Set.range fun i => single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i)).Finite :=
    (fin.image fun w => single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have quaternion_complex_linear_matrix := (zeta_product_congruence X (a := 0) iterate_set_finite fun i => by simp [v0, ha]).stdBasis_x s0
  have interpolation := (zeta_product_congruence X (a := a) iterate_set_finite fun i => by simp [va, ha]).stdBasis_x property_B_monotone_in_R
  have hE : ∀ D i, X.a (elementary_row_equiv 0 (single_finsupp_probabilistic_independence_bounds a)) • units_to_order_iso (s D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + v i)) =
      units_to_order_iso (s D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i))) := fun D i => by
    rw [← mul_smul, (weight_function_algebraic_independence_transformed_family D i).eq, mul_smul, X.action_on_zeta_equiv _ (dual_map_satisfies_property _), equiv_map_commute, elementary_row_equiv_apply]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (elementary_row_equiv 0 (single_finsupp_probabilistic_independence_bounds a)))
      (units_to_order_iso ((X.cell_as_element_of_omega (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine a_commutes_with_tor X (witt_vector_add_eq fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := equivariant_zeta_structure.additive_index_combines_scalars ackermann_13 (uniformly_bounded_sequence.norm_at_zero_bound unitary_condition) t
  have B := equivariant_zeta_structure.additive_index_combines_scalars quaternion_complex_linear_matrix interpolation t
  simp only [map_mul, map_inv] at A B ⊢
  exact (conjugation_congruence_transfer A B (fun D i => tor_smul_fixes_invariant (unitary_condition D i) D (t i)) hE fun D i => hT D (t i)).trans
    (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def unit_product_from_list (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (D : ℕ) (i : ι) : (weighted_family Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordinate_cell l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def one_point_coords (m : ℕ) (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (i : ι) : finsupp_zmod_p_pow p m := (𝔞.map fun l => if l.2 i = 0 then 0 else single_finsupp_probabilistic_independence_bounds l.1).sum
def rhs (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (D : ℕ) (i : ι) : Ω.F := units_to_order_iso (unit_product_from_list X 𝔞 D i) • X.ζ (to_subspace_family (single_finsupp_probabilistic_independence_bounds 0 + one_point_coords m 𝔞 i))

variable {𝔞 h_approx_extension : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))} {l : ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {i : ι}
theorem unit_product_cons_zero (h : l.2 i = 0) (D : ℕ) : unit_product_from_list X (l :: 𝔞) D i = unit_product_from_list X 𝔞 D i := by simp [unit_product_from_list, h]
theorem unit_product_cons_nonzero (h : l.2 i ≠ 0) (D : ℕ) :
    unit_product_from_list X (l :: 𝔞) D i = (X.coordinate_cell l.1).tor p D (Units.mk0 _ h) * unit_product_from_list X 𝔞 D i := by simp [unit_product_from_list, h]
theorem degree_sum_cons_zero (h : l.2 i = 0) : one_point_coords m (l :: 𝔞) i = one_point_coords m 𝔞 i := by simp [one_point_coords, h]
theorem degree_sum_cons_nonzero (h : l.2 i ≠ 0) : one_point_coords m (l :: 𝔞) i = single_finsupp_probabilistic_independence_bounds l.1 + one_point_coords m 𝔞 i := by simp [one_point_coords, h]

theorem degree_sum_range_finite (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) : (Set.range (one_point_coords m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (single_finsupp_probabilistic_independence_bounds l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (degree_sum_cons_zero h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (degree_sum_cons_nonzero h).symm⟩

theorem vanishes_when_index_not_in_a {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : one_point_coords m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [degree_sum_cons_zero hl]
    · rw [degree_sum_cons_nonzero hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem induction_on_units_x {P : (weighted_family Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.coordinate_cell l.1).tor p D t)) (i : ι) : P (unit_product_from_list X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem holds_for_torus_zeta_congruence (a D : ℕ) (i : ι) : (X.coordinate_cell a).commutes_with_all_tovs (unit_product_from_list X 𝔞 D i).1 :=
  induction_on_units_x X (P := fun u => (X.coordinate_cell a).commutes_with_all_tovs u.1) (fun _ => Commute.one_right _) (fun _ _ => filtration_pair.commutes_with_all_tovs.mul)
    (fun _ _ _ => X.single_index_compatible_with_action _ _ _) i

theorem commute_with_torus_zeta_congruence {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (elementary_row_equiv 0 (single_finsupp_probabilistic_independence_bounds a))) (units_to_order_iso (unit_product_from_list X 𝔞 D i)) := by
  refine induction_on_units_x X (P := fun u => Commute (X.a (elementary_row_equiv 0 (single_finsupp_probabilistic_independence_bounds a))) (units_to_order_iso u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine a_commutes_with_tor X (witt_vector_add_eq fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem for_zero_element (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : uniformly_bounded_sequence (X.coordinate_cell 0) p (rhs X 𝔞) :=
  (zeta_product_congruence X (v := fun i => single_finsupp_probabilistic_independence_bounds 0 + one_point_coords m 𝔞 i)
    (((degree_sum_range_finite 𝔞).image (single_finsupp_probabilistic_independence_bounds 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [vanishes_when_index_not_in_a h0]).stdBasis_x fun D i => holds_for_torus_zeta_congruence X 0 D i

theorem rhs_invariant_under_perm (h : 𝔞.Perm h_approx_extension) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_approx_extension D i := by
  have boolean_component_weight : one_point_coords m 𝔞 i = one_point_coords m h_approx_extension i := (h.map _).sum_eq
  have ht : unit_product_from_list X 𝔞 D i = unit_product_from_list X h_approx_extension D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.single_index_compatible_with_action _ _ _ _)
  rw [rhs, rhs, boolean_component_weight, ht]

theorem cons_extension (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    equiv_valuation_valuation_equivalence_properties p (fun D i => X.weight_function_sum_of_ratios 0 (single_finsupp_probabilistic_independence_bounds l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have k_nonneg : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine approx_congruence_split_by_predicate (fun i => l.2 i = 0) (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_) ?_
  · rw [rhs, rhs, unit_product_cons_zero X i.2, degree_sum_cons_zero i.2, i.2, X.conjugation_element_zero_t, one_smul]
  · have S := le_ack_bound X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => unit_product_from_list X 𝔞 D i) (v := fun i => one_point_coords m 𝔞 i)
      ((degree_sum_range_finite 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => vanishes_when_index_not_in_a k_nonneg _)
      (fun i => vanishes_when_index_not_in_a ha _) (fun D i => holds_for_torus_zeta_congruence X _ D _) (fun D i => holds_for_torus_zeta_congruence X _ D _)
      fun D i => commute_with_torus_zeta_congruence X k_nonneg ha D _
    refine (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_).trans (S.trans (equiv_valuation_valuation_equivalence_properties.approx_eq_gamma fun D i => ?_))
    · rw [equivariant_zeta_structure.weight_function_sum_of_ratios, dite_eq_right i.2, rhs]
    · rw [rhs, unit_product_cons_nonzero X i.2, degree_sum_cons_nonzero i.2]
end Right

end entropy_decomposition_determinant.module_map_teichmuller.torus_zeta_congruence
