module

public import Proofs.witt_ideal_properties
import Proofs.equiv_group_action_support

@[expose] public section

open Filter
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.torus_zeta_congruence
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem erase_relation {k : ℕ →₀ ℤ} {a : ℕ} {u : finsupp_zmod_p_pow p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    level_set_preservation_module_map_teichmuller (unit_from_truncation a u) k k :=
  module_map_teichmuller.erase_relation (mem_single_support_iff.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem satisfies_torus_zeta_congruence (v : finsupp_zmod_p_pow p m) : fg_or_eventually (q0_pow_2b_minus_1 v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem equivariant_torus_zeta_congruence (g : transfer_structure_congruence p m) (v : finsupp_zmod_p_pow p m) : cyclic_permutation g (q0_pow_2b_minus_1 v) = q0_pow_2b_minus_1 (g.1 v) := module_map_teichmuller.equivariant_torus_zeta_congruence g v

omit [Fact p.Prime] in
theorem scalar_vector_satisfies_property {a : ℕ} {v : finsupp_zmod_p_pow p m} (boolean_component_weight : v a = 0) : diophantine_approximation_main_4 (Finsupp.single a 1) (q0_pow_2b_minus_1 v) :=
  bounded_by_delta_implies_property (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| mem_single_support_iff.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact boolean_component_weight
    · simp [Finsupp.single_apply, h.symm] at hl

theorem split_by_predicate_torus_zeta_congruence {L : Type*} [valued_complete_lattice L] {q : ℕ} {x y : ℕ → ι → step_function_structure_entropy_decomposition_determinant L} (P : ι → Prop)
    (h : approx_convergence q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : approx_convergence q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : approx_convergence q x y :=
  approx_convergence.of_finite_fibers_x P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem conjugate_scalar_swap {L : Type*} [valued_complete_lattice L] {q : ℕ} {x x' : ℕ → ι → step_function_structure_entropy_decomposition_determinant L}
    {T S U : ℕ → ι → val_preserving_equiv_subgroup L} {E : val_preserving_equiv_subgroup L}
    (A : approx_convergence q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : approx_convergence q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    approx_convergence q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (approx_convergence.of_equality fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (approx_convergence.of_equality fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    approx_convergence.of_equality fun D i => by rw [mul_smul, inv_smul_smul]

theorem zeta_product_over_finite_family {a : ℕ} {v : ι → finsupp_zmod_p_pow p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    eventually_bounded_family (X.coordinate_cell a) p fun _ i => X.ζ (q0_pow_2b_minus_1 (v i)) := by
  have := fin.to_subtype
  refine eventually_bounded_family.of_finite_fibers_x (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.unit_entry_implies_divisibility (h i₀)).flat_case_split _

theorem tor_scaling_formula {N : filtration_pair Ω} {y : Ω.F} (h : N.good_matrix_predicate y) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    units_to_order_iso_sub (N.tor p D t) • y = y :=
  unit_action_trivial_on_full_stabilizer fun c => filtration_pair.stab_of_distinguished (h c) _

theorem commute_a_with_torus_element {g : transfer_structure_congruence p m} {k : ℕ →₀ ℤ} (h : level_set_preservation_module_map_teichmuller g k k) (D : ℕ) (t : (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) :
    Commute (X.a g) (units_to_order_iso_sub ((X.sum_inr_zero_extension k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.tor_commute_a, X.equivariance_of_witt_ring_over_predicate_2 h]

theorem nat_cast_shift {a : ℕ} (ha : a ≠ 0) (t : ι → (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)ˣ) {s : ℕ → ι → (weighted_family Ω)ˣ} {v : ι → finsupp_zmod_p_pow p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.coordinate_cell 0).commutes_with_all_tovs (s D i).1) (property_B_monotone_in_R : ∀ D i, (X.coordinate_cell a).commutes_with_all_tovs (s D i).1)
    (weight_function_algebraic_independence_transformed_family : ∀ D i, Commute (X.a (unit_from_truncation 0 (single_finsupp_probabilistic_independence_bounds a))) (units_to_order_iso_sub (s D i))) :
    approx_convergence p (fun D i => (units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (t i))⁻¹ * X.a (unit_from_truncation 0 (single_finsupp_probabilistic_independence_bounds a)) *
                       units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (t i))) • units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + v i)))
      fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (t i) * s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i))) := by
  have iterate_set_finite : ∀ f : finsupp_zmod_p_pow p m → finsupp_zmod_p_pow p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (single_finsupp_probabilistic_independence_bounds 0 + v i : finsupp_zmod_p_pow p m) 0 = 1 := fun i => by simp [v0]
  have idempotent_commutes_with_a : ∀ i, (single_finsupp_probabilistic_independence_bounds 0 + v i : finsupp_zmod_p_pow p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have h_nsmul_succ : ∀ i, (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i) : finsupp_zmod_p_pow p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i) : finsupp_zmod_p_pow p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have bounding_sequence : ∀ D i, (X.coordinate_cell a).good_matrix_predicate (units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + v i))) := fun D i =>
    (property_B_monotone_in_R D i).transitive_via (X.unnamed_witt_ring_over_predicate (satisfies_torus_zeta_congruence _) (scalar_vector_satisfies_property (idempotent_commutes_with_a i)))
  have x0 : eventually_bounded_family (X.coordinate_cell 0) p fun D i => units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + v i)) :=
    (zeta_product_over_finite_family X (iterate_set_finite (single_finsupp_probabilistic_independence_bounds 0 + ·)) e0).stdBasis_x s0
  have residual_vector : eventually_bounded_family (X.coordinate_cell 0) p fun D i => units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i))) :=
    (zeta_product_over_finite_family X (iterate_set_finite fun w => single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + w)) h_nsmul_succ).stdBasis_x s0
  have def_delta_applied_term : eventually_bounded_family (X.coordinate_cell a) p fun D i => units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i))) :=
    (zeta_product_over_finite_family X (iterate_set_finite fun w => single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + w)) ea').stdBasis_x property_B_monotone_in_R
  have A := equivariant_zeta_structure.tor_multiplicative_bound (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (eventually_bounded_family.zero_base_norm_bound_properties bounding_sequence) t
  have B := equivariant_zeta_structure.tor_multiplicative_bound (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) residual_vector def_delta_applied_term t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (unit_from_truncation 0 (single_finsupp_probabilistic_independence_bounds a)) • units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + v i)) =
      units_to_order_iso_sub (s D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + (single_finsupp_probabilistic_independence_bounds a + v i))) := fun D i => by
    rw [← mul_smul, (weight_function_algebraic_independence_transformed_family D i).eq, mul_smul, X.zeta_mul_action _ (satisfies_torus_zeta_congruence _), equivariant_torus_zeta_congruence, elementary_row_equiv_apply, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (unit_from_truncation 0 (single_finsupp_probabilistic_independence_bounds a)))
      (units_to_order_iso_sub ((X.sum_inr_zero_extension (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => commute_a_with_torus_element X (erase_relation fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (approx_convergence.of_equality fun D i => by rw [map_inv]).trans <|
    (conjugate_scalar_swap (T := fun D i => units_to_order_iso_sub ((X.coordinate_cell 0).tor p D (t i)))
      (S := fun D i => units_to_order_iso_sub ((X.coordinate_cell a).tor p D (t i))) A B
      (fun D i => tor_scaling_formula (bounding_sequence D i) D (t i)) hE hU).trans <|
    approx_convergence.of_equality fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def unit_product_from_list (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (D : ℕ) (i : ι) : (weighted_family Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.coordinate_cell l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def one_point_coords (m : ℕ) (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (i : ι) : finsupp_zmod_p_pow p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else single_finsupp_probabilistic_independence_bounds l.1).sum
def rhs (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) (D : ℕ) (i : ι) : Ω.F :=
  units_to_order_iso_sub (unit_product_from_list X 𝔞 D i) • X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + one_point_coords m 𝔞 i))

variable {𝔞 h_approx_extension : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))} {l : ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {i : ι}
theorem cons_coeff_zero_eq_rest (h : l.2 i = 0) (D : ℕ) : unit_product_from_list X (l :: 𝔞) D i = unit_product_from_list X 𝔞 D i := by
  simp [unit_product_from_list, h]
theorem cons_coeff_nonzero_eq_tor_mul_rest (h : l.2 i ≠ 0) (D : ℕ) :
    unit_product_from_list X (l :: 𝔞) D i = (X.coordinate_cell l.1).tor p D (Units.mk0 _ h) * unit_product_from_list X 𝔞 D i := by
  simp [unit_product_from_list, h]
theorem cons_valuation_zero_eq_rest (h : l.2 i = 0) : one_point_coords m (l :: 𝔞) i = one_point_coords m 𝔞 i := by
  simp [one_point_coords, h]
theorem cons_valuation_nonzero_add (h : l.2 i ≠ 0) : one_point_coords m (l :: 𝔞) i = single_finsupp_probabilistic_independence_bounds l.1 + one_point_coords m 𝔞 i := by
  simp [one_point_coords, h]

theorem valuation_range_finite (𝔞 : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p))) : (Set.range (one_point_coords m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [one_point_coords])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (single_finsupp_probabilistic_independence_bounds l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (cons_valuation_zero_eq_rest h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (cons_valuation_nonzero_add h).symm⟩

theorem valuation_zero_for_absent_exponent {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : one_point_coords m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [one_point_coords]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [cons_valuation_zero_eq_rest hl, ih]
    · rw [cons_valuation_nonzero_add hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem coeff_property_by_induction {P : (weighted_family Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.coordinate_cell l.1).tor p D t)) (i : ι) : P (unit_product_from_list X 𝔞 D i) := by
  unfold unit_product_from_list
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem coeff_numerator_divisibility (a D : ℕ) (i : ι) : (X.coordinate_cell a).commutes_with_all_tovs (unit_product_from_list X 𝔞 D i).1 :=
  coeff_property_by_induction X (P := fun u => (X.coordinate_cell a).commutes_with_all_tovs u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.single_index_compatible_with_action _ _ _) i

theorem commute_coeff_with_element {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (unit_from_truncation 0 (single_finsupp_probabilistic_independence_bounds a))) (units_to_order_iso_sub (unit_product_from_list X 𝔞 D i)) :=
  coeff_property_by_induction X (P := fun u => Commute (X.a (unit_from_truncation 0 (single_finsupp_probabilistic_independence_bounds a))) (units_to_order_iso_sub u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => commute_a_with_torus_element X (k := Finsupp.single l.1 1) (erase_relation fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem rhs_divisibility_by_zero_poly (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : eventually_bounded_family (X.coordinate_cell 0) p (rhs X 𝔞) :=
  (zeta_product_over_finite_family X (v := fun i => single_finsupp_probabilistic_independence_bounds 0 + one_point_coords m 𝔞 i)
    (((valuation_range_finite 𝔞).image (single_finsupp_probabilistic_independence_bounds 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [valuation_zero_for_absent_exponent h0]).stdBasis_x fun D i => coeff_numerator_divisibility X 0 D i

theorem rhs_perm_invariant (h : 𝔞.Perm h_approx_extension) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X h_approx_extension D i := by
  have boolean_component_weight : one_point_coords m 𝔞 i = one_point_coords m h_approx_extension i := by
    unfold one_point_coords
    exact (h.map _).sum_eq
  have ht : unit_product_from_list X 𝔞 D i = unit_product_from_list X h_approx_extension D i := by
    unfold unit_product_from_list
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.single_index_compatible_with_action _ _ _ _)
  unfold rhs
  rw [boolean_component_weight, ht]

theorem cons_rhs_recurrence (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    approx_convergence p (fun D i => X.combined_subspace 0 (single_finsupp_probabilistic_independence_bounds l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have k_nonneg : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine split_by_predicate_torus_zeta_congruence (fun i => l.2 i = 0) (approx_convergence.of_equality fun D i => ?_) ?_
  · rw [i.2, X.zero_exponent, one_smul, rhs, rhs, cons_coeff_zero_eq_rest X i.2, cons_valuation_zero_eq_rest i.2]
  · have S := nat_cast_shift X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => unit_product_from_list X 𝔞 D i.1) (v := fun i => one_point_coords m 𝔞 i.1)
      ((valuation_range_finite 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => valuation_zero_for_absent_exponent k_nonneg i.1) (fun i => valuation_zero_for_absent_exponent ha i.1) (fun D i => coeff_numerator_divisibility X 0 D i.1)
      (fun D i => coeff_numerator_divisibility X l.1 D i.1) (fun D i => commute_coeff_with_element X k_nonneg ha D i.1)
    refine (approx_convergence.of_equality fun D i => ?_).trans (S.trans (approx_convergence.of_equality fun D i => ?_))
    · rw [equivariant_zeta_structure.combined_subspace, dite_eq_right i.2]
      rfl
    · rw [rhs, cons_coeff_nonzero_eq_tor_mul_rest X i.2, cons_valuation_nonzero_add i.2]
end Right

end entropy_decomposition_determinant.module_map_teichmuller.torus_zeta_congruence
