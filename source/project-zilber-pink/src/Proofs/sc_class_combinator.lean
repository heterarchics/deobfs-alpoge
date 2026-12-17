import Proofs.separation_bound_negation
import Proofs.valuation_property_template
import Proofs.partition_unity_conjugation

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open fast_growing_bounds_algebraic.X
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
open Matrix Finset almost_complex_lattice_automorphic.L pure_shimura_bounds_composite_structure valuation_filtration_and_conjugate_bounds
theorem abstract_property_combination_with_sc_class [fast_growing_bounds_algebraic.T.Sc] (de : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.step_5_property) (surjectivity_onto_X : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.unipotent_surjection_statement) (diag_weight_shift : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.axiom_set_for_main_theorem) : almost_complex_lattice_automorphic.weight_decomposition_proximity.T.separation_bound := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨is_idempotent_adjoint_compatible, exists_scaling_witness⟩ := conjugation_and_level_preservation surjectivity_onto_X c
  obtain ⟨congruent_mod_n, existence_of_partition_of_unity_graded_operator_exponential_and_filtration⟩ := partition_of_unity_idempotent diag_weight_shift c
  refine ⟨C₀ + 2 * (is_idempotent_adjoint_compatible + congruent_mod_n + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨is_idempotent_adjoint_compatible + C + 4 + congruent_mod_n, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨matrix_conjugate, exists_scaling_witness⟩ := exists_scaling_witness d.ok.1
  obtain ⟨π, p1, p2⟩ := existence_of_partition_of_unity_graded_operator_exponential_and_filtration d
  obtain ⟨s, j₀, e1, e2⟩ := exists_scaled_unit_entry (p_adic_val l) d.ty.1.mem.2.2.2.2.2
  have symmetric_pair_matrix : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have poly_map_2 := (wt L d.h 0).smul_mem s d.ty.1.level_c_preservation.2.2.2.1
  have A_succ2_E1 := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 symmetric_pair_matrix poly_map_2 A_succ2_E1
  obtain ⟨X, hX⟩ := theta_proportionality (nonzero_weight_implies_nilpotent_ad d.ty.1.level_c_preservation.2.1 A_succ2_E1 one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ one_le_pow_2 1
  have index_three : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, transition_from_sum_type⟩ := d.extract_witness_from_existential_bounded_field_degree_framework
  have K' : ∀ g ∈ base_case_prop L l, g ∈ of_lb_and d.h' → g ∈ d.K' := fun g m f => ⟨m, weight_preservation_under_centralizer (norm_nonneg _) m f⟩
  have adjoint_kernel_and_exponential_coordinate_bounds : ∀ j : ℕ, X (j * l ^ (is_idempotent_adjoint_compatible * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, bound_g_by_beta_J⟩ := eigenvalue_membership_conditions d (hX (j * l ^ (is_idempotent_adjoint_compatible * β + C * β))).1 (by rw [mulVec_smul, symmetric_pair_matrix])
    have := exists_scaling_witness _ _ (C * β) (hX (j * l ^ (is_idempotent_adjoint_compatible * β + C * β))).1 (mul_one ((l : ℝ) ^ (is_idempotent_adjoint_compatible * β + C * β))⁻¹ ▸ ball_smul_mul_radius (by
      rw [map_mul, ← zpow_natCast, coordinate_cell, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (nat_valuation_le_one_weight_decomposition_proximity_2 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, weight_preservation_under_centralizer (by positivity) this (bound_g_by_beta_J (Submodule.smul_mem _ _ poly_map_2)).1⟩, weight_preservation_under_centralizer (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have exp_decay_factor : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := weight_space_iff_ad_eigenvalue.2 (by
    rw [mulVec_mulVec, ← idempotent_commutes_with_ad, ← mulVec_mulVec, ad_self_zero, mulVec_zero, Int.cast_zero, zero_smul])
  have h_vector_identity : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_mulVec, (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 E symmetric_pair_matrix).1, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, weight_space_iff_ad_eigenvalue.1 A_succ2_E1, Int.cast_one, one_smul,
        mulVec_neg, symmetric_pair_matrix, smul_neg]
    rw [ad_squared_zero_identity (hX s).1 (by rw [this, mulVec_neg, ad_self_zero, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (is_idempotent_adjoint_compatible + C + 4 + congruent_mod_n) * β)), ∀ j' ∈ range (l ^ (a - (is_idempotent_adjoint_compatible + C + 4 + congruent_mod_n) * β)), ∀ g : degree_bound_transfer n l,
      g.1 * d.e = d.e → (X (j' * l ^ (is_idempotent_adjoint_compatible * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (is_idempotent_adjoint_compatible * β + C * β)) * t) ∈ base_case_prop L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (mul_closed_in (mul_closed_in transition_from_sum_type ((group_membership_valuation_characterization (norm_nonneg _)).1 k).2.1 index_three one_pos.le) ⟨transition_from_sum_type.2, transition_from_sum_type.1⟩ (by positivity) index_three).1.fin_enum_to_poly_ring
      (be.fin_enum_to_poly_ring (hb d.x (by simp)) index_three index_three) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : degree_bound_transfer n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [h_vector_identity, ← symmetric_pair_matrix, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, h_vector_identity,
      mulVec_sub, mulVec_smul, t0_action_on_weight d x0, t0_action_on_weight d A_succ2_E1, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (ball_mono_radius (be.fin_enum_to_poly_ring (hb d.x (by simp)) index_three index_three) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact one_le_pow_2 _))).add (ball_neg this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), coordinate_cell, coordinate_cell, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact padic_norm_separation (mem_range.1 m) (mem_range.1 m') (p := (is_idempotent_adjoint_compatible + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : sq_matrix n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ (2 * a) * l ^ (congruent_mod_n * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine sum_bounded_by _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from eigenvector_separation fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact ball_smul_mul_radius (x := π q i) (by rw [coordinate_cell, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have join_span_pair_torus_invariant := galois_elem_in_meet d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (is_idempotent_adjoint_compatible + C + 4 + congruent_mod_n) * β), ⟨⟨inf_le_left, fun g m => unit_shift_lemma d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨unit_shift_lemma d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, ball_subset_of_nonneg_radius (by positivity)
      (filtration_monotone_in_rank (by positivity) (inv_pow_anti_mono (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : degree_bound_transfer n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (galois_elem_in_meet d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (is_idempotent_adjoint_compatible * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨adjoint_kernel_and_exponential_coordinate_bounds j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := mul_closed_in (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => t0_action_on_weight d⟩ transition_from_sum_type (by positivity) index_three
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact p_adic_norm_denominator_and_twist_reduction.bound_mono_real this (pow_le_pow_of_le_graded_operator_exponential_and_filtration (by nlinarith only [Nat.zero_le ((is_idempotent_adjoint_compatible + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, matrix_right_inverse⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, one_le_y_x⟩, y2, h_zero_set_cover⟩ := hs g q
    rw [neg_neg] at one_le_y_x
    change d.e *ᵥ y ∈ _ at one_le_y_x
    have eval_mv_poly_map : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (unit_shift_lemma d le_rfl (exists_scaling_witness _ _ β (matrix_conjugate _ g t d.tt.1.1 h_zero_set_cover) (by
      have : OpSubgroupStructure (p_adic_val l) (1 * (l ^ (congruent_mod_n * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine sum_bounded_by _ (by positivity) fun q _ => ?_
        rw [t0_action_on_weight d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact ball_smul_mul_radius (by rw [coordinate_cell]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.fin_enum_to_poly_ring y2 (by positivity) (by positivity)) i
        · rw [← eval_mv_poly_map, prop_holds_on_sup_weight_spaces (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.scale_factor _ j q (r2 (eval_mv_poly_map y)) (minimum_exponential_sum_implies_zero_derivative j (intertwiner_preserves_weight_space (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) one_le_y_x]
          simp; positivity
      have := transition_from_sum_type.2.fin_enum_to_poly_ring this index_three (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine ball_mono_radius this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_of_le_graded_operator_exponential_and_filtration (by nlinarith only [Nat.mul_le_mul_right β (by omega : is_idempotent_adjoint_compatible + congruent_mod_n + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem join_span_pair_torus_invariant.2) (eigenvalue_membership_conditions d h_zero_set_cover (eval_mv_poly_map y)).2.2.1) join_span_pair_torus_invariant.2)
    simpa using this
  have := mul_mem this matrix_right_inverse
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
