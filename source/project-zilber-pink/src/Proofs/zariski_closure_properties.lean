import Proofs.approximation_lift_submodule
import Proofs.analytic_continuation_proof
import Proofs.group_action_co_equivariance

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
open Matrix Complex Filter Topology Metric almost_complex_lattice_automorphic.E.p_adic_complete_regular almost_complex_lattice_automorphic.Z.OpSubgroupStructure almost_complex_lattice_automorphic.galois_descent_framework.K
open almost_complex_lattice_automorphic.L (gl_int_to_matrix_R gl_int_to_matrix_R_mul gl_int_to_matrix_R_inv gl_int_to_matrix_R_one lie_algebra_property_instance lie_instance field_property_instance f_property)
open almost_complex_lattice_automorphic.E (submodule_extension_structure approx_pair_polynomial_approximation_bounds_2 theta_linear_map)
open almost_complex_lattice_automorphic.frobenius_lift_framework (map_int_to_rat is_clearable_by_scaling)
open almost_complex_lattice_automorphic.H (map_submodule_by_linear)
open almost_complex_lattice_automorphic.transfer_structure_congruence (action_inv_right compatible_subring_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (image_density_property uniformly_expressible_family)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition action_composition_group_action_height_bounds_2 gl_rep_one)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open matrix_quadratic_form_bounds.F (theta_specialization)
variable {l M N N' : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {α β : sq_matrix D.n ℚ} {γ γ' : gl_int D.n} {B T W : Set (vec_2 D.n ℝ)} {g : sq_matrix D.n ℝ} {U : nat_le_mul_class D.n}
  {b y : vec_2 D.n ℝ}

theorem one_point_case_split_teichmuller_lift_aggregation (ir : D.irreducible_set_property B) (m : b ∈ B) (left_gap_positive_part_langlands_T_sequence_bounds : B ⊆ D.X) {𝒞 : Set (Set (vec_2 D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions Y) (h : ∀ f ∈ D.tempered_analytic_functions, (∀ x ∈ ⋃₀ 𝒞, f x = 0) → ∀ x ∈ B, f x = 0) :
    ∃ Y ∈ 𝒞, B ⊆ Y := by
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact absurd (h 1 (symplectic_family_condition D).one_mem (by simp) b m) one_ne_zero
  | @insert Y 𝒞 _ _ ih =>
    by_cases s : B ⊆ Y
    · exact ⟨Y, Set.mem_insert _ _, s⟩
    obtain ⟨x, p, q⟩ := Set.not_subset.1 s
    obtain ⟨f', a, c, d⟩ := (separation_property_iff.1 (cl Y (Set.mem_insert _ _))).2 x (left_gap_positive_part_langlands_T_sequence_bounds p) q
    exact (ih (fun Z u => cl Z (Set.mem_insert_of_mem _ u)) fun f u v => (ir f' f a.1 u.1 (h _ ((symplectic_family_condition D).mul_mem a u) fun x w =>
      mul_eq_zero.2 (((Set.sUnion_insert _ _).le w).imp (c x) (v x)))).resolve_left fun z => d (z x p)).imp
        fun Z u => ⟨Set.mem_insert_of_mem _ u.1, u.2⟩
def vanishing_set_closure (T : Set (vec_2 D.n ℝ)) : Set (vec_2 D.n ℝ) := {x ∈ D.X | ∀ f ∈ {f ∈ D.tempered_analytic_functions | ∀ y ∈ T, f y = 0}, f x = 0}
theorem subset_vanishing_set_closure (h : y ∈ D.X) (m : y ∈ T) : y ∈ vanishing_set_closure T := ⟨h, fun _ a => a.2 y m⟩
theorem cardinality_alg_closure_bound (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W) (s : T ⊆ W) : vanishing_set_closure T ⊆ W := fun x m => by_contra fun n =>
  let ⟨f, a, b, c⟩ := (separation_property_iff.1 h).2 x m.1 n; c (m.2 f ⟨a, fun y u => b y (s u)⟩)
theorem noetherian_condition_from_finite_generation (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X {f | ∃ k, D.symplectic_change_of_basis N k f} W) : compatible_subring_structure D N W := by
  obtain ⟨a, c⟩ := separation_property_iff.1 h
  refine ⟨separation_property_iff.2 ⟨a, fun y m n => (c y m n).imp fun f e => ⟨e.1.choose_spec.1, e.2⟩⟩, Set.Subset.antisymm ?_ fun _ => element_in_closure⟩
  rintro _ ⟨γ, u, y, m, rfl⟩
  by_contra n
  obtain ⟨f, ⟨k, p⟩, q, r⟩ := c _ (scaled_sum_in_lattice u (a m)) n
  exact r (vanishing_extends_to_saturation (Γ := D.tag_of N) p a q _ ⟨γ, u, y, m, rfl⟩)
theorem span_singleton_in_BX (h : B ⊆ D.X) : jet_universe_contains_special_set (D.tag_of N) B ⊆ D.X := by rintro _ ⟨γ, u, y, m, rfl⟩; exact scaled_sum_in_lattice u (h m)
theorem conjugate_solution_transfer (u : γ ∈ D.tag_of N) (m : y ∈ jet_universe_contains_special_set (D.tag_of N) B) : multiplicative_action_instance γ y ∈ jet_universe_contains_special_set (D.tag_of N) B :=
  let ⟨δ, v, x, p, e⟩ := m; ⟨γ * δ, mul_mem u v, x, p, by rw [e, action_composition_group_action_height_bounds_2]⟩
theorem inverse_product_formula : (int_vec_to_rat γ * α * int_vec_to_rat γ')⁻¹ = int_vec_to_rat γ'⁻¹ * α⁻¹ * int_vec_to_rat γ⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, show (int_vec_to_rat γ)⁻¹ = int_vec_to_rat γ⁻¹ from inv_eq_right_inv (gl_int_to_matrix_R_inv γ).1,
    show (int_vec_to_rat γ')⁻¹ = int_vec_to_rat γ'⁻¹ from inv_eq_right_inv (gl_int_to_matrix_R_inv γ').1]
theorem conjugate_preserves_property_zariski_closure_group_action (γ γ' : gl_int D.n) (h : is_clearable_by_scaling N α) : is_clearable_by_scaling N (int_vec_to_rat γ * α * int_vec_to_rat γ') := by
  obtain ⟨triangular_action_conditions, d, A, A', a, a'⟩ := h
  have k : ∀ (γ γ' : gl_int D.n) {A α}, map_int_to_rat A = (N : ℚ) • α → map_int_to_rat (γ.1 * A * γ'.1) = (N : ℚ) • (int_vec_to_rat γ * α * int_vec_to_rat γ') := fun γ γ' A α e => by
    rw [← smul_mul_assoc, ← mul_smul_comm, ← e]
    exact (map_mul (matrix_int_cast _) _ _).trans (congrArg (· * _) (map_mul (matrix_int_cast _) _ _))
  have z : ∀ γ : gl_int D.n, (int_vec_to_rat γ).det ≠ 0 := fun γ => (isUnit_det_of_right_inverse (gl_int_to_matrix_R_inv γ).1).ne_zero
  exact ⟨triangular_action_conditions, by rw [det_mul, det_mul]; exact mul_ne_zero (mul_ne_zero (z γ) d) (z γ'), _, _, k γ γ' a,
    (k γ'⁻¹ γ⁻¹ a').trans (congrArg _ inverse_product_formula.symm)⟩
theorem linear_map_inverse_roundtrip (i : D.matroid_isomorphism D α) (U : nat_le_mul_class D.n) : (U.map α⁻¹.mulVecLin).map α.mulVecLin = U ∧
    (U.map α.mulVecLin).map α⁻¹.mulVecLin = U := by
  simp only [← Submodule.map_comp, ← mulVecLin_mul, mul_nonsing_inv _ (det_unit_of i), nonsing_inv_mul _ (det_unit_of i),
    mulVecLin_one, Submodule.map_id, and_self]
theorem map_nonzero_of_leading_coeff_nonzero (i : D.matroid_isomorphism D α) : (U.map α.mulVecLin = ⊥ → U = ⊥) ∧ (U.map α.mulVecLin = ⊤ → U = ⊤) :=
  ⟨fun e => by rw [← (linear_map_inverse_roundtrip i U).2, e, Submodule.map_bot], fun e => top_unique (by
    rw [← (linear_map_inverse_roundtrip i U).2, e]; exact (linear_map_inverse_roundtrip i ⊤).2.ge.trans (Submodule.map_mono le_top))⟩
section
variable [Fact l.Prime] {ε : sq_matrix D.n ℚ_[l]} {j : ℕ}
theorem property_transfer_via_conjugation {A A' : Set (sq_matrix D.n ℚ)} (h : specialized_witness_weighted_valuation_3 (l := l) A') (k : ∀ α ∈ A, ∃ γ γ', int_vec_to_rat γ * α * int_vec_to_rat γ' ∈ A') : specialized_witness_weighted_valuation_3 (l := l) A :=
  h.imp fun j a α m => by
    obtain ⟨γ, γ', e⟩ := k α m
    have := conjugate_preserves_property_zariski_closure_group_action γ⁻¹ γ'⁻¹ (a _ e)
    rwa [mul_assoc, mul_assoc _ (int_vec_to_rat γ'), show int_vec_to_rat γ' * int_vec_to_rat γ'⁻¹ = 1 from (gl_int_to_matrix_R_inv γ').1, mul_one, ← mul_assoc,
      show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, one_mul] at this
theorem congruence_norm_bound (h : γ ∈ D.tag_of (M * l ^ j)) : ‖le_pow_base_bound ℚ_[l] (int_vec_to_rat γ) - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j ∧ ‖le_pow_base_bound ℚ_[l] (int_vec_to_rat γ)‖ ≤ 1 := by
  have z : ∀ A : sq_matrix D.n ℤ, ‖le_pow_base_bound ℚ_[l] (matrix_int_cast _ A)‖ ≤ 1 := fun A => (nat_le_pow_T zero_le_one).2 fun p q =>
    (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  obtain ⟨_, ⟨S, rfl⟩, e⟩ := relation_group_action_transfer (transfer_structure_congruence.approx_cong_of_dvd (dvd_mul_left _ M) (unit_in_set_implies_coprime h))
  refine ⟨?_, z _⟩
  rw [show int_vec_to_rat γ = _ from e, map_add, map_one, add_sub_cancel_left, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Nat.cast_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (z S)
theorem conjugate_stays_in_set (h : γ ∈ D.tag_of (M * l ^ j)) (h' : γ' ∈ D.tag_of (M * l ^ j)) (a : α ∈ submodule_extension_structure D l M) : int_vec_to_rat γ * α * int_vec_to_rat γ' ∈ submodule_extension_structure D l M :=
  product_closed_in (product_closed_in (integral_matrix_maps_to_congruence_group (Fact.out : l.Prime).pos (transfer_structure_congruence.set_antitone_in_M (dvd_mul_right _ _) h)) a)
    (integral_matrix_maps_to_congruence_group (Fact.out : l.Prime).pos (transfer_structure_congruence.set_antitone_in_M (dvd_mul_right _ _) h'))
theorem product_in_admissible_set (p : transcendental_witness D ε) (h : γ ∈ D.tag_of (M * l ^ (j + 1))) (h' : γ' ∈ D.tag_of (M * l ^ (j + 1))) (a : α ∈ unitary_set_from_matrix D M ε) :
    int_vec_to_rat γ * α * int_vec_to_rat γ' ∈ unitary_set_from_matrix D M ε := by
  have e1 := (nat_le_pow_T zero_le_one).2 p.2
  have k : ∀ γ ∈ D.tag_of (M * l ^ (j + 1)), ∀ γ' ∈ D.tag_of (M * l ^ (j + 1)), ∀ α, abs_val_le_pow 1 (ε + (1 - ε) * theta_linear_map α) →
      abs_val_le_pow 1 (ε + (1 - ε) * theta_linear_map (int_vec_to_rat γ * α * int_vec_to_rat γ')) := fun γ h γ' h' α a => by
    obtain ⟨n1, shift_two⟩ := congruence_norm_bound h
    obtain ⟨degree_triple, square_cubic_bound⟩ := congruence_norm_bound (inv_mem h)
    have i : le_pow_base_bound ℚ_[l] (int_vec_to_rat γ) * le_pow_base_bound ℚ_[l] (int_vec_to_rat γ⁻¹) = 1 := by rw [← map_mul, show int_vec_to_rat γ * int_vec_to_rat γ⁻¹ = 1 from (gl_int_to_matrix_R_inv γ).1, map_one]
    have hm : L.parabolic_automorphism_structure D.L (le_pow_base_bound ℚ_[l] (int_vec_to_rat γ)) := matrix_set_preserved_under_ring_hom _ (group_element_gives_hom h).2.2.1
    change abs_val_le_pow 1 (ε + (1 - ε) * le_pow_base_bound ℚ_[l] _)
    rw [map_mul, map_mul]
    generalize le_pow_base_bound ℚ_[l] (int_vec_to_rat γ) = G, le_pow_base_bound ℚ_[l] (int_vec_to_rat γ⁻¹) = G' at n1 shift_two degree_triple square_cubic_bound i hm
    have i' := mul_eq_one_comm.1 i
    have c := galois_descent_framework.adjoint_action_invariant_subspace.is_idempotent_adjoint_compatible.special_perm_commutes_with_product (D := D) (S := ε) (T := G' * ε * G) (fun x => (p.1.2.1 x).symm) fun x => by
      rw [mul_assoc (G' * ε), hm x, ← mul_assoc (G' * ε), mul_assoc G' ε (ad _ _ _), p.1.2.1, ← mul_assoc G', hm.action_preserves_membership i,
        mulVec_mulVec, i', one_mulVec]
      simp only [mul_assoc]
    have s : G' * ε * G * (G' * ε * G) = G' * ε * G := by
      rw [mul_assoc _ G, ← mul_assoc G, ← mul_assoc G, i, one_mul, ← mul_assoc, mul_assoc G', p.1.1]
    have d : ‖ε - G' * ε * G‖ < 1 := by
      rw [show ε - G' * ε * G = -((G' - 1) * ε + G' * (ε * (G - 1))) by noncomm_ring, norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt ((max_le ((fiber_norm_scaling e1 _).trans degree_triple) ((coordinate_cell square_cubic_bound _).trans
        ((coordinate_cell e1 _).trans n1))).trans_lt (pow_lt_one₀ (norm_nonneg _) height_one_real j.succ_ne_zero))
    have z : ε = G' * ε * G := by
      generalize G' * ε * G = ε' at c s d
      have := norm_lower_bound_small_perturbation (w := -((ε - ε') * (ε - ε'))) (by rw [norm_neg]; exact (coordinate_cell d.le _).trans_lt d) (ε - ε')
      rw [show (ε - ε') * (ε - ε') = ε - ε * ε' - ε * ε' + ε' by rw [mul_sub, sub_mul, sub_mul, p.1.1, s, ← c]; abel,
        show -(ε - ε * ε' - ε * ε' + ε') * (ε - ε') = -(ε - ε') by
          simp only [neg_mul, mul_sub, sub_mul, add_mul, mul_assoc, p.1.1, s, ← c]
          rw [← mul_assoc, p.1.1]; abel, add_neg_cancel, norm_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have z' : ε * G = G * ε := (congrArg (G * ·) z).symm ▸ by
      beta_reduce
      rw [← mul_assoc, ← mul_assoc, i, one_mul]
    rw [show (1 - ε) * (G * le_pow_base_bound ℚ_[l] α * le_pow_base_bound ℚ_[l] (int_vec_to_rat γ')) = G * ((ε + (1 - ε) * le_pow_base_bound ℚ_[l] α + -ε) * le_pow_base_bound ℚ_[l] (int_vec_to_rat γ')) by
      rw [add_neg_cancel_comm]; simp only [← mul_assoc, sub_mul, mul_sub, one_mul, mul_one, z']]
    exact (nat_le_pow_T zero_le_one).1 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le e1 ((coordinate_cell shift_two _).trans ((fiber_norm_scaling (congruence_norm_bound h').2 _).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((nat_le_pow_T zero_le_one).2 a) ((norm_neg _).trans_le e1)))))))
  exact ⟨conjugate_stays_in_set h h' a.1, k γ h γ' h' α a.2.1, by rw [inverse_product_formula]; exact k _ (inv_mem h') _ (inv_mem h) _ a.2.2⟩
theorem action_preserves_admissibility (p : transcendental_witness D ε) (h : γ ∈ D.tag_of (M * l ^ (j + 1))) (m : y ∈ D.X) (a : field_data D M ε (multiplicative_action_instance γ y)) : field_data D M ε y :=
  ⟨m, property_transfer_via_conjugation a.2.1 fun α u => ⟨γ, γ⁻¹, product_in_admissible_set p h (inv_mem h) u.1, show map_submodule_by_linear D _ _ = _ by
    rw [transitivity_of, transitivity_of, of_scalar_gamma, of_scalar_gamma, action_inv_right, show map_submodule_by_linear D α y = y from u.2]⟩, fun U t n n' => property_transfer_via_conjugation (a.2.2 _
      (of_scalar_gamma γ y ▸ (f_property D D _ U y (group_element_gives_hom h) t.1).2.2.2.2 t) (mt (map_nonzero_of_leading_coeff_nonzero (group_element_gives_hom h)).1 n) (mt (map_nonzero_of_leading_coeff_nonzero (group_element_gives_hom h)).2 n'))
    fun α u => ⟨γ, γ⁻¹, product_in_admissible_set p h (inv_mem h) u.1, by
      rw [← Submodule.map_comp, ← mulVecLin_mul, mul_assoc, show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, mul_one, mulVecLin_mul,
        Submodule.map_comp, u.2]⟩⟩
theorem stabilization_of_walnut_sets (c : M.Coprime l) (M0 : 0 < M) (block_matrix_type : 3 ∣ M * l ^ j) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ
    {A | ∃ γ, (γ ∈ D.tag_of (M * l ^ j) ∧ ∀ y ∈ B, multiplicative_action_instance γ y ∈ B) ∧ A = map_int_to_rat γ.1 - 1}) :
    ∃ j₀, ∀ i, jet_universe_contains_special_set (D.tag_of (M * l ^ (j + j₀))) B ⊆ jet_universe_contains_special_set (D.tag_of (M * l ^ i)) B := by
  have le : Subgroup.closure {γ ∈ D.tag_of (M * l ^ j) | ∀ y ∈ B, multiplicative_action_instance γ y ∈ B} ≤ D.tag_of (M * l ^ j) :=
    (Subgroup.closure_le _).2 fun _ a => a.1
  obtain ⟨ε, e, H⟩ := E.mod_three_cancellation_stabilizer.cocycle_ray_open D l _ (le.trans (transfer_structure_congruence.set_antitone_in_M block_matrix_type)) fun x => Submodule.span_mono
    (fun A => Exists.imp fun γ => And.imp_left fun a => Subgroup.subset_closure a) (s x)
  obtain ⟨j₀, h0⟩ := (reversed_projection (l := l) (‖(l : ℚ_[l])‖ ^ j) e).exists
  refine ⟨j₀, fun i => ?_⟩
  haveI : NeZero (M * l ^ i) := ⟨mul_ne_zero M0.ne' (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)⟩
  have st : ∀ γ ∈ Subgroup.closure {γ ∈ D.tag_of (M * l ^ j) | ∀ y ∈ B, multiplicative_action_instance γ y ∈ B}, ∀ y ∈ jet_universe_contains_special_set (D.tag_of (M * l ^ i)) B,
      multiplicative_action_instance γ y ∈ jet_universe_contains_special_set (D.tag_of (M * l ^ i)) B := fun γ a => by
    induction a using Subgroup.closure_induction with
    | mem γ a =>
      rintro _ ⟨δ, u, y, m, rfl⟩
      exact ⟨_, conjugate_stays_in_group a.1 u, _, a.2 y m, by rw [← action_composition_group_action_height_bounds_2, ← action_composition_group_action_height_bounds_2, inv_mul_cancel_right]⟩
    | one => exact fun y m => by rwa [gl_rep_one]
    | mul γ δ _ _ p q => exact fun y m => by rw [action_composition_group_action_height_bounds_2]; exact p _ (q y m)
    | inv γ a p =>
      obtain ⟨r, height_zero_real, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite
        (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom γ))
      rw [← map_pow, ← map_one (Units.map (Int.castRingHom (ZMod (M * l ^ i))).mapMatrix.toMonoidHom)] at hr
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero height_zero_real.ne'
      intro y m
      rw [show γ⁻¹ = (γ ^ (r + 1))⁻¹ * γ ^ r by group, action_composition_group_action_height_bounds_2]
      refine conjugate_solution_transfer (inv_mem (coprime_with_N_implies_in_set (pow_mem (le a) _) (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.2 (congrArg Units.val hr)))) ?_
      clear hr height_zero_real
      induction r with
      | zero => rwa [pow_zero, gl_rep_one]
      | succ r ih => rw [pow_succ', action_composition_group_action_height_bounds_2]; exact p _ ih
  rintro _ ⟨δ, u, y, m, rfl⟩
  obtain ⟨γ, a, d⟩ := H (le_pow_base_bound ℚ_[l] (int_vec_to_rat δ)) ⟨(δ.isUnit.map (matrix_int_cast _)).map _, matrix_set_preserved_under_ring_hom _ (group_element_gives_hom u).2.2.1⟩ ((matrix_norm_lt_iff_entries_lt e).1
    ((congruence_norm_bound u).1.trans_lt (by rwa [pow_add, mul_comm]))) _ (pow_pos (height_zero_real (l := l)) i)
  rw [← inv_mul_cancel_right δ γ, action_composition_group_action_height_bounds_2]
  refine conjugate_solution_transfer ((mem_set_iff_norm_and_coprime (membership_in_trivial_construction u) (membership_in_trivial_construction (le a))).2 (transfer_structure_congruence.relation_M_symmetric fun p q => ?_)) (st γ a y (element_in_closure m))
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (Nat.isCoprime_iff_coprime.2 c).pow_right.mul_dvd (transfer_structure_congruence.relation_M_transitive (transfer_structure_congruence.approx_cong_of_dvd (dvd_mul_right _ _) (unit_in_set_implies_coprime (le a)))
    (transfer_structure_congruence.relation_M_symmetric (transfer_structure_congruence.approx_cong_of_dvd (dvd_mul_right _ _) (unit_in_set_implies_coprime u))) p q) (dvd_map (le_of_eq_of_le (congrArg norm ((Int.cast_sub _ _).trans
      (congrArg₂ _ (Rat.cast_intCast _).symm (Rat.cast_intCast _).symm))) (d p q).le))
end

variable (cn : image_density_property) (c : chart_data_structure D)
include c
theorem fiber_well_defined_on_X (a : uniformly_expressible_family D g) (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions {x ∈ D.X | g *ᵥ x ∈ W} :=
  separation_property_iff.2 ⟨fun _ m => m.1, fun y m n => let ⟨_, p, q, r⟩ := (separation_property_iff.1 h).2 _ (a.2 y m) fun z => n ⟨m, z⟩
    ⟨_, action_preserves_function_space lie_algebra_property_instance lie_instance c a p, fun x u => q _ u.2, r⟩⟩
theorem action_maps_tangent_set {T' : Set (vec_2 D.n ℝ)} (a : uniformly_expressible_family D g) (h : ∀ y ∈ T, g *ᵥ y ∈ vanishing_set_closure T') (m : y ∈ vanishing_set_closure T) : g *ᵥ y ∈ vanishing_set_closure T' :=
  ⟨a.2 y m.1, fun f p => m.2 _ ⟨action_preserves_function_space lie_algebra_property_instance lie_instance c a p.1, fun x u => (h x u).2 f p⟩⟩
include cn
theorem walnut_of_walnut_is_walnut (h : B ⊆ D.X) : compatible_subring_structure D N (vanishing_set_closure (jet_universe_contains_special_set (D.tag_of N) B)) := ⟨⟨_, fun _ a => a.1, rfl⟩, Set.Subset.antisymm (by
  rintro _ ⟨γ, u, y, m, rfl⟩
  exact action_maps_tangent_set c (congruence_element_maps_to_group cn u) (fun x v => subset_vanishing_set_closure (scaled_sum_in_lattice u (span_singleton_in_BX h v)) (conjugate_solution_transfer u v)) m) fun _ => element_in_closure⟩
theorem fiber_on_orbit_subset (le_H_plus_one_times_pi : F.gram_matrix_determinant) (h : D.compatible_tau_lie U y) : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions (D.shifted_set U y) := separation_property_iff.2 ⟨fun _ m => m.1, fun x m n => by
  have e := (le_H_plus_one_times_pi D U y h).2.2.2.2.2.1
  obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem (mt (e x m).2 n)
  refine ⟨fun x => φ (D.co y x), ?_, fun x u => q ((e x u.1).1 u), p⟩
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.ultraproduct_germs_and_hyperfilter.exists_inverse_pair_acting_on_y0 h.1
  obtain ⟨C, _, extract_witness_from_existential_bounded_field_degree_framework, -⟩ := (cn D).2.2.2.2
  obtain ⟨μ, hμ⟩ : ∃ μ : vec_2 D.n ℂ →L[ℂ] ℂ, ∀ v, μ v = φ (a.map ofReal *ᵥ v) :=
    ⟨(φ ∘ₗ (a.map ofReal).mulVecLin).toContinuousLinearMap, fun _ => rfl⟩
  exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.membership_preserved_on_X (action_preserves_function_space lie_algebra_property_instance lie_instance c r' (f := fun x => μ (D.co D.y₀ x)) ⟨⟨μ, μ.differentiableOn, fun _ _ => rfl⟩,
    ‖μ‖ * C, 0, fun x m => by rw [pow_zero, mul_one]; exact μ.le_opNorm_of_le (extract_witness_from_existential_bounded_field_degree_framework x m).2.2.2.2⟩) fun x m => by
      beta_reduce
      rw [hμ, ← transcendence_flatness_framework.Q.co_equivariance_under_fixed_point r.1, mulVec_mulVec x, u, one_mulVec]⟩
theorem existence_of_group_element_for_bounded_action (triangular_action_conditions : 0 < N') (ir : D.irreducible_set_property B) (m : b ∈ B) (left_gap_positive_part_langlands_T_sequence_bounds : B ⊆ D.X) (a : uniformly_expressible_family D g) (cl : compatible_subring_structure D N' W)
    (h : ∀ x ∈ B, g *ᵥ x ∈ vanishing_set_closure (jet_universe_contains_special_set (D.tag_of N) W)) : ∃ γ ∈ D.tag_of N, ∀ x ∈ B, multiplicative_action_instance γ (g *ᵥ x) ∈ W := by
  obtain ⟨Q, _, r, r1, r2, -⟩ := exists_separated_finite_subset triangular_action_conditions le_rfl (le_refl (D.tag_of N))
  have a' := ((cn D).2.1 g a).1
  obtain ⟨_, ⟨q, rfl⟩, s⟩ := one_point_case_split_teichmuller_lift_aggregation ir m left_gap_positive_part_langlands_T_sequence_bounds (Set.finite_range fun q => {x ∈ D.X | g *ᵥ x ∈ {x ∈ D.X | gl_int_to_matrix_R ℝ (r q) *ᵥ x ∈ W}})
    (Set.forall_mem_range.2 fun q => fiber_well_defined_on_X c a (fiber_well_defined_on_X c (congruence_element_maps_to_group cn (r1 q)) cl.1)) fun f p z x u => by
      have := (h x u).2 _ ⟨action_preserves_function_space lie_algebra_property_instance lie_instance c a' p, fun y v => z _ (by
        have Y_main := span_singleton_in_BX (separation_property_iff.1 cl.1).1 v
        obtain ⟨δ, d, w, complement_wrt_subalgebra_sup, rfl⟩ := v
        obtain ⟨q, e⟩ := r2 _ (inv_mem d)
        refine ⟨_, ⟨q, rfl⟩, a'.2 _ Y_main, ?_⟩
        rw [mulVec_mulVec, mul_nonsing_inv _ a.1.1, one_mulVec]
        exact ⟨Y_main, cl.2.le ⟨_, inv_mem e, w, complement_wrt_subalgebra_sup, (action_composition_group_action_height_bounds_2 _ _ _).symm.trans (congrArg (multiplicative_action_instance · w) (by group))⟩⟩)⟩
      beta_reduce at this
      rwa [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec] at this
  exact ⟨r q, r1 q, fun x u => (s u).2.2⟩
omit c

theorem bounded_on (ch : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (main_bounded_result : approximate_eigenvector_condition) (al : master_axioms) (partial_sum_mul_element : bounded_lattice_approximation) (successor_x : H.analytic_continuation_smooth_submodule.analytic_continuation_property_analytic_continuation_smooth_submodule) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (field_descent_valuation_3 : F.field_descent_valuation)
    (derive_transcendence_axioms_from_chain : F.axiom_compact_finiteness) (extract_witness_from_existential_bounded_field_degree_framework : galois_descent_framework.special_submodule_idempotent.orbit_boundedness) (ta : main_approximation_property_padic_exponential_subring_norm) (bu : traceless_submonoid_bounded) (id : lie_ideal_nerette_bound) : refinement_generator_step := by
  intro D l _ M ε s block_matrix_type cp d pl y j W ge e2_matrix_product my w_field_2
  obtain ⟨c, -⟩ := ch D
  have M0 : 0 < M := by omega
  have triangular_action_conditions : ∀ i, 0 < M * l ^ i := fun i => mul_pos M0 (pow_pos (Fact.out : l.Prime).pos i)
  have projective_three_points := d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))
  obtain ⟨_, θ, 𝒯, hB⟩ := mul_e2_eq_self D _ (triangular_action_conditions _) projective_three_points
  obtain ⟨K, G⟩ := existence_of_k_zero_for_base hB
  have main_bounded_result := main_bounded_result D _ _ θ 𝒯 (triangular_action_conditions _) projective_three_points hB
  have W_divisibility_four := noetherian_condition_from_finite_generation e2_matrix_product.1
  have h_approx_bound_25 := (separation_property_iff.1 W_divisibility_four.1).1
  have up : ∀ Y, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) Y → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X {f | ∃ k, D.symplectic_change_of_basis (M * l ^ (j + 1)) k f} Y := fun Y =>
    Exists.imp fun T => And.imp_left fun a f m => by
      obtain ⟨k, P, p, -, rfl⟩ := a m
      exact ⟨_, poly_eval_comp G.to_onnf_abbrev G.product_height.2.2 p⟩
  have hW : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (theta_specialization θ) W := ⟨(main_bounded_result W).2 W_divisibility_four, e2_matrix_product.2.1, fun Y Z p q => e2_matrix_product.2.2 Y Z (up Y p) (up Z q)⟩
  have block_to_move_alt : ∀ h ∈ theta_specialization θ, (∃ y ∈ W, h y ≠ 0) → ∀ Z, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) Z → (∀ y ∈ W, h y ≠ 0 → y ∈ Z) → W ⊆ Z :=
    fun h p ⟨y, q, r⟩ Z u v => (hW.2.2 Z {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} u ⟨_, Set.singleton_subset_iff.2 p, rfl⟩
      fun x m => (ne_or_eq (h x) 0).imp (v x m) fun k => ⟨h_approx_bound_25 m, fun f e => e ▸ k⟩).resolve_right fun k => r ((k q).2 h rfl)
  have om : ∀ {B T : Set (vec_2 D.n ℝ)} {N}, B ⊆ T → jet_universe_contains_special_set (D.tag_of N) B ⊆ jet_universe_contains_special_set (D.tag_of N) T := fun e x ⟨γ, p, y, q, r⟩ => ⟨γ, p, y, e q, r⟩
  have step : ∀ B b, D.irreducible_set_property B → b ∈ B → B ⊆ W → ∀ α : sq_matrix D.n ℚ, (∃ j' W', vector_weight_support D (M * l ^ (j + 1 + j')) W' ∧
      jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1))) W' = W ∧ map_submodule_by_linear D α '' W' ⊆ W) → ∃ γ ∈ D.tag_of (M * l ^ (j + 1)), ∀ x ∈ B, map_submodule_by_linear D (α * int_vec_to_rat γ) x ∈ W :=
    fun B b ir m le α ⟨j', W', p, q, r⟩ => (existence_of_group_element_for_bounded_action cn c (triangular_action_conditions _) ir m (le.trans h_approx_bound_25) (rational_matrix_to_real_group identity_satisfies_predicate) (noetherian_condition_from_finite_generation p.1) fun x u =>
      Set.mem_of_eq_of_mem (one_one_id x) (subset_vanishing_set_closure (h_approx_bound_25 (le u)) (q.ge (le u)))).imp fun γ e => ⟨e.1, fun x u =>
        r ⟨_, e.2 x u, by rw [transitivity_of, of_scalar_gamma, show map_to_real_x 1 *ᵥ x = x from one_one_id x]⟩⟩
  obtain ⟨B, h, U, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, ir, poly_struct_invariance, Γ, -, 𝓡, st, predicate_from_base_condition, level_c_preservation⟩ := successor_x D _ _ θ 𝒯 (triangular_action_conditions _) projective_three_points hB W hW
  obtain ⟨-, -, b, graded_alg_hom_iterated, -⟩ := block_matrix_assembly _ card_le_two_pow_T.choose_spec.1 card_le_two_pow_T.choose_spec.2
  obtain ⟨t, sub, lc⟩ := poly_struct_invariance b graded_alg_hom_iterated
  have left_gap_positive_part_langlands_T_sequence_bounds := bound_iterated.trans h_approx_bound_25
  have least : ∀ U' y', B ⊆ D.shifted_set U' y' → D.shifted_set U b ⊆ D.shifted_set U' y' := fun U' y' le x m => ⟨m.1, by_contra fun n => by
    obtain ⟨φ, p, q⟩ := Submodule.exists_le_ker_of_notMem n
    obtain ⟨z, u, e⟩ := H.analytic_continuation_smooth_submodule.orbit_decomposition_via_ad_exp galois_gl_finite_fiber_3 t.1 m
    have := level_c_preservation (fun x => (φ (x - y') : ℝ)) (Set.mem_of_eq_of_mem (funext fun x => by
        rw [LinearMap.pi_apply_eq_sum_univ]; simp [unit_conjugate]) (sum_mem fun i (_ : i ∈ Finset.univ) => mul_mem (sub_mem (predicate_from_base_condition i)
      (𝓡.algebraMap_mem (y' i))) (𝓡.algebraMap_mem (φ fun j => if i = j then 1 else 0 : ℝ)))) b
      (fun γ v => ofReal_eq_zero.2 (q (le (st γ v b graded_alg_hom_iterated)).2)) b graded_alg_hom_iterated z u 1 (one_mem _)
    rw [gl_rep_one, ← e] at this
    exact p (ofReal_eq_zero.1 this)⟩
  have one : ∀ α U' y', D.matroid_isomorphism D α → D.compatible_tau_lie U' y' → (∀ x ∈ B, map_submodule_by_linear D α x ∈ jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1))) (D.shifted_set U' y')) →
      ∃ γ ∈ D.tag_of (M * l ^ (j + 1)), D.shifted_set U b ⊆ map_submodule_by_linear D (int_vec_to_rat γ * α)⁻¹ '' D.shifted_set U' y' ∧ U ≤ U'.map (int_vec_to_rat γ * α)⁻¹.mulVecLin :=
    fun α U' y' i n e => by
    obtain ⟨_, ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩, le⟩ := one_point_case_split_teichmuller_lift_aggregation ir graded_alg_hom_iterated left_gap_positive_part_langlands_T_sequence_bounds ((((derive_transcendence_axioms_from_chain D U' y' n).1 _ Set.inter_subset_right
      ((isCompact_closedBall (map_submodule_by_linear D α b) 1).inter_right (lie_algebra_property_instance _ _ _ D.mem).2.2.2.1)).subset (Set.sep_subset _ fun Y =>
        ∃ γ ∈ D.tag_of (M * l ^ (j + 1)), Y = multiplicative_action_instance γ '' D.shifted_set U' y')).image fun Y => {x ∈ D.X | map_to_real_x α *ᵥ x ∈ Y}) (by
      rintro _ ⟨_, ⟨-, γ, u, rfl⟩, rfl⟩
      obtain ⟨_, p, q⟩ := iterated_power_tower_bounded_height_finiteness u n
      exact fiber_well_defined_on_X c (rational_matrix_to_real_group i) (q ▸ fiber_on_orbit_subset cn c le_H_plus_one_times_pi p)) fun f p z => lc f p.1 (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((continuous_const.matrix_mulVec continuous_id :
        Continuous (map_submodule_by_linear D α)).continuousAt.preimage_mem_nhds (closedBall_mem_nhds (map_submodule_by_linear D α b) one_pos))] with x p q
      obtain ⟨γ, u, w, complement_wrt_subalgebra_sup, r⟩ := e x p
      exact z x ⟨_, ⟨_, ⟨⟨⟨γ, (((field_property_instance D _).1 γ).1 u).1, rfl⟩, _, ⟨w, complement_wrt_subalgebra_sup, r.symm⟩, q, matvec_mem_S i (left_gap_positive_part_langlands_T_sequence_bounds p)⟩, γ, u, rfl⟩, rfl⟩,
        left_gap_positive_part_langlands_T_sequence_bounds p, w, complement_wrt_subalgebra_sup, r.symm⟩)
    have i' := unit_mul_closed (group_element_gives_hom (inv_mem u)) i
    obtain ⟨p, q, -⟩ := f_property D D _ U' y' (inv_unit_closed i') n
    have k := least _ _ fun x v => q.le (let ⟨w, complement_wrt_subalgebra_sup, r⟩ := (le v).2; ⟨w, complement_wrt_subalgebra_sup, show map_submodule_by_linear D _ w = x by
      rw [← action_inv_right γ w, r, ← of_scalar_gamma, show map_to_real_x α *ᵥ x = map_submodule_by_linear D α x from rfl, ← transitivity_of, ← transitivity_of, mul_assoc,
        nonsing_inv_mul _ (det_unit_of i'), one_one_id]⟩)
    exact ⟨γ⁻¹, inv_mem u, k.trans q.ge, ((field_descent_valuation_3 D U b).2 t).2.2 _ _ p k⟩
  by_cases top : U = ⊤
  · obtain ⟨B₁, h₁, U₁, c1, c2, abs_le_one_cases, main_result_step_three, partial_sum_bound, main_result_final, monomial_to_poly⟩ := partial_sum_mul_element D _ _ θ 𝒯 (triangular_action_conditions _) projective_three_points hB W hW
    obtain ⟨-, -, b₁, m₁, -⟩ := main_result_step_three _ abs_le_one_cases.choose_spec.1 abs_le_one_cases.choose_spec.2
    obtain ⟨γ, u, -, le⟩ := one 1 U₁ b₁ identity_satisfies_predicate (main_result_final _ m₁).1.1 fun x v => Set.mem_of_eq_of_mem (one_one_id x) (block_to_move_alt _ c2 abs_le_one_cases _
      (al D _ _ θ 𝒯 (triangular_action_conditions _) projective_three_points hB _ _ (main_result_final _ m₁).1.1).1.1 (fun y p q => om (main_result_final _ m₁).2 (main_result_step_three y p q)) (bound_iterated v))
    obtain rfl := (map_nonzero_of_leading_coeff_nonzero (inv_unit_closed (unit_mul_closed (group_element_gives_hom u) identity_satisfies_predicate))).2 (top_unique (top.ge.trans le))
    obtain ⟨j₀, dp⟩ := stabilization_of_walnut_sets (B := B₁) cp M0 projective_three_points fun x => by
      obtain ⟨m, a, γ, p, e⟩ := monomial_to_poly x trivial
      rw [e]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, p i, rfl⟩)
    have x1 := c1.trans h_approx_bound_25
    have cl := walnut_of_walnut_is_walnut cn c (N := M * l ^ (j + 1 + j₀)) x1
    have s1 : ∀ x ∈ B₁, x ∈ vanishing_set_closure (jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1 + j₀))) B₁) := fun x v => subset_vanishing_set_closure (x1 v) (element_in_closure v)
    refine property_transfer_via_conjugation (invariant_subset_is extract_witness_from_existential_bounded_field_degree_framework ta bu id s M0 cp (projective_three_points.trans (mul_dvd_mul_left M (pow_dvd_pow l (Nat.le_add_right _ _)))) cl
      ⟨_, s1 _ m₁⟩ fun e => w_field_2 (h_approx_bound_25.antisymm (e.ge.trans (cardinality_alg_closure_bound W_divisibility_four.1 ((dp _).trans ((om c1).trans W_divisibility_four.2.le)))))) fun α m => ?_
    obtain ⟨γ, u, e⟩ := step B₁ b₁ partial_sum_bound m₁ c1 α m.2
    obtain ⟨γ', u', e'⟩ := existence_of_group_element_for_bounded_action cn c (triangular_action_conditions _) partial_sum_bound m₁ x1 (rational_matrix_to_real_group (unit_mul_closed (member_implies_condition m.1.1) (group_element_gives_hom u))) cl fun x v => block_to_move_alt _ c2 abs_le_one_cases _
      ((main_bounded_result _).2 (walnut_of_walnut_is_walnut cn c (separation_property_iff.1 cl.1).1)) (fun y p q => subset_vanishing_set_closure (h_approx_bound_25 p) (om s1 (main_result_step_three y p q))) (e x v)
    have un := conjugate_stays_in_set u' u m.1.1
    replace e' : ∀ x ∈ B₁, map_submodule_by_linear D (int_vec_to_rat γ' * α * int_vec_to_rat γ) x ∈ vanishing_set_closure (jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1 + j₀))) B₁) := fun x v => by
      rw [mul_assoc, transitivity_of, of_scalar_gamma]; exact e' x v
    refine ⟨γ', γ, un, Set.image_subset_iff.2 fun x v => action_maps_tangent_set c (rational_matrix_to_real_group (member_implies_condition un)) (fun y p => ?_) v⟩
    generalize int_vec_to_rat γ' * α * int_vec_to_rat γ = β at un e'
    obtain ⟨i, hi⟩ := (reversed_projection (l := l) (‖le_pow_base_bound ℚ_[l] β‖ * ‖le_pow_base_bound ℚ_[l] β⁻¹‖) (pow_pos (height_zero_real (l := l)) (j + 1 + j₀))).exists
    obtain ⟨δ, o, w, complement_wrt_subalgebra_sup, rfl⟩ := dp i p
    have uβ := det_unit_of (member_implies_condition un)
    obtain ⟨δ', o', e1⟩ := approximation_lift_zariski_closure_group_action cp (product_closed_in (product_closed_in un (show int_vec_to_rat δ ∈ submodule_extension_structure D l M from integral_matrix_maps_to_congruence_group (Fact.out : l.Prime).pos
        (transfer_structure_congruence.set_antitone_in_M (dvd_mul_right _ _) o))) (inverse_closed_in un)) (j := j + 1 + j₀) (by
      rw [show le_pow_base_bound ℚ_[l] (β * int_vec_to_rat δ * β⁻¹) - 1 = le_pow_base_bound ℚ_[l] β * ((le_pow_base_bound ℚ_[l] (int_vec_to_rat δ) - 1) * le_pow_base_bound ℚ_[l] β⁻¹) by
        rw [sub_mul, mul_sub, one_mul, ← map_mul _ β β⁻¹, mul_nonsing_inv _ uβ, map_one, map_mul, map_mul, mul_assoc]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (congruence_norm_bound o).1 (norm_nonneg _))) (norm_nonneg _)).trans ((mul_left_comm _ _ _).trans_le hi.le)))
    exact cl.2.le ⟨δ', o', _, e' w complement_wrt_subalgebra_sup, show map_submodule_by_linear D β _ = _ by
      rw [← of_scalar_gamma, ← of_scalar_gamma, ← transitivity_of, ← transitivity_of, e1, nonsing_inv_mul_cancel_right _ _ uβ]⟩
  have w_not_in_s := block_to_move_alt _ k_leq_R_bound card_le_two_pow_T _ (al D _ _ θ 𝒯 (triangular_action_conditions _) projective_three_points hB _ _ t.1).1.1 fun y p q => om sub (block_matrix_assembly y p q)
  obtain ⟨γ₀, u₀, y₀, m₀, rfl⟩ := w_not_in_s my
  replace ge := action_preserves_admissibility pl u₀ m₀.1 ge
  have key : ∀ α ∈ unitary_set_from_matrix D M ε, (∃ j' W', vector_weight_support D (M * l ^ (j + 1 + j')) W' ∧ jet_universe_contains_special_set (D.tag_of (M * l ^ (j + 1))) W' = W ∧
      map_submodule_by_linear D α '' W' ⊆ W) → ∃ γ' γ, int_vec_to_rat γ' * α * int_vec_to_rat γ ∈ unitary_set_from_matrix D M ε ∧ map_submodule_by_linear D (int_vec_to_rat γ' * α * int_vec_to_rat γ) y₀ ∈ D.shifted_set U b ∧
        U.map (int_vec_to_rat γ' * α * int_vec_to_rat γ).mulVecLin = U := fun α m a => by
    obtain ⟨γ, u, e⟩ := step B b ir graded_alg_hom_iterated bound_iterated α a
    obtain ⟨γ', u', p, q⟩ := one _ U b (unit_mul_closed (member_implies_condition m.1) (group_element_gives_hom u)) t.1 fun x v => w_not_in_s (e x v)
    have i := member_implies_condition (conjugate_stays_in_set u' u m.1)
    rw [← mul_assoc] at p q
    obtain ⟨w, complement_wrt_subalgebra_sup, e⟩ := p m₀
    exact ⟨γ', γ, product_in_admissible_set pl u' u m, by rwa [← e, ← transitivity_of, mul_nonsing_inv _ (det_unit_of i), one_one_id],
      (congrArg _ (Submodule.eq_of_le_of_finrank_le q (Submodule.finrank_map_le _ _))).trans (linear_map_inverse_roundtrip i U).1⟩
  by_cases bot : U = ⊥
  · have e : ∀ x ∈ D.shifted_set U b, x = b := fun x v => sub_eq_zero.1 ((L.real_span_le_iff (W := ⊥)).2 (fun a p => by
      rw [show a = 0 from bot.le p]; exact funext fun _ => Rat.cast_zero) v.2)
    exact property_transfer_via_conjugation ge.2.1 fun α m => (key α m.1 m.2).imp fun _ => Exists.imp fun _ a => ⟨a.1, (e _ a.2.1).trans (e _ m₀).symm⟩
  · exact property_transfer_via_conjugation (ge.2.2 U (((field_descent_valuation_3 D U b).2 t).1 _ m₀) bot top) fun α m => (key α m.1 m.2).imp fun _ =>
      Exists.imp fun _ a => ⟨a.1, a.2.2⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.etale_subring_valuation
