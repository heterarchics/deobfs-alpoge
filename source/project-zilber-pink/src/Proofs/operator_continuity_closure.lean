import Proofs.trace_posdef_geodesic
import Proofs.lie_algebra_closure_action
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties
open Matrix Filter Topology almost_complex_lattice_automorphic.L NormedSpace
variable {D : data_bundle_almost_complex_lattice_automorphic} {x y : vec_2 D.n ℝ} {r : ℝ}
theorem continuity_of_L_on_real_domain (x : vec_2 D.n ℝ) : Continuous (upper_tail_sup D.L x) := (N.matrix_exponential_convergence.matrix_exp_properties_hold.2 D).1.matrix_mulVec continuous_const
theorem rational_positivity_result : Continuous (left_mult_conjugation (R := ℝ) D.L) := continuous_const.add (((N.matrix_exponential_convergence.ad_equivariance D).pow 2).const_smul (2 : ℝ))
theorem continuity_of_dual_L_on_real_domain (x : vec_2 D.n ℝ) : Continuous (inverse_shifted_imag_sq_is_order_1_smooth D.L x) := (continuous_const.mul rational_positivity_result).matrix_trace
theorem rational_element_satisfies_condition {g : sq_matrix D.n ℚ} (m : g ∈ h_main_conjunction D) : degree_bound_transfer D g := by
  have k : ∀ {g : sq_matrix D.n ℚ}, g.rank = D.n ↔ IsUnit g := fun {g} => ⟨fun e => mulVec_surjective_iff_isUnit.1
    (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range g.mulVecLin)
      (e.trans (Module.finrank_fin_fun ℚ).symm))), fun u => (rank_of_isUnit g u).trans (Fintype.card_fin _)⟩
  induction m using Submonoid.closure_induction with
  | mem g m => exact m.elim fun _ m => m.elim fun _ m => m.1
  | one => exact ⟨⟨k.2 isUnit_one, rfl, fun x => by rw [one_mulVec, one_mul, mul_one], fun y hy =>
      ((congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)).symm ▸ hy⟩, fun x _ => one_mulVec x⟩
  | mul a b _ _ p q => exact ⟨⟨k.2 ((k.1 p.1.1).mul (k.1 q.1.1)), rfl, parabolic_automorphism_structure.mul p.1.2.2.1 q.1.2.2.1, fun y hy =>
      ((congrArg (· *ᵥ y) (rat_det_mul a b)).trans (mulVec_mulVec y _ _).symm).symm ▸ p.1.2.2.2 _ (q.1.2.2.2 y hy)⟩,
      fun x h => by rw [← mulVec_mulVec, q.2 x h, p.2 x h]⟩
def density_of_submonoid_orbit : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → exp (ad D.L ℝ (Real.pi • y)) ∈ closure (map_to_real_x '' {a | degree_bound_transfer D a})
theorem matrix_eval_at_one (e : preconnected_orbit_closure) : density_of_submonoid_orbit := fun D y m => (e D y m).2.elim fun _ k =>
  closure_mono (Set.image_mono fun _ i => rational_element_satisfies_condition (k.1 i)) (k.2.2.2.1 _)
variable (h : x ∈ D.X)
include h
theorem limit_point_in_closure_of_image (sp : density_of_submonoid_orbit) : left_mult_conjugation D.L x ∈ closure (map_to_real_x '' {a | degree_bound_transfer D a}) := closure_closure.le (map_mem_closure rational_positivity_result
  ((f_property_from_hypotheses lie_algebra_property_instance lie_instance D).2.2 ⊤ x ⟨h, fun _ _ _ _ => trivial, mem_real_span_top⟩) fun y m =>
    mulVec_injective (funext (exp_ad_action_identity (X_mem_domain_of_L m.2.1))) ▸ sp D y m.2)
theorem block_diag_membership_component : y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D x r ↔ y ∈ D.X ∧ inverse_shifted_imag_sq_is_order_1_smooth D.L x y < r := by
  rw [inverse_shifted_imag_sq_is_order_1_smooth, ← nonsing_inv_mul_cancel_left _ (left_mult_conjugation D.L x * left_mult_conjugation D.L y) (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L h)).det_pos.ne'.isUnit, imag_det_def (X_mem_domain_of_L h)]
  rfl
theorem to_mvpolynomial (hy : y ∈ D.X) : ∃ Y, eigenvector_equation D.L x Y ∧ y = upper_tail_sup D.L x Y := by
  obtain ⟨b, q, rfl⟩ := (complexify_cone_eq_image (X_mem_domain_of_L h)).1.le (on_X_is_X h ▸ hy)
  exact (exp_map_from_set_membership (X_mem_domain_of_L h) q).imp fun _ k => ⟨k.1, k.2.1⟩
theorem compact_sublevel_set_in_tangent_space (r : ℝ) : IsCompact {Y | eigenvector_equation D.L x Y ∧ inverse_shifted_imag_sq_is_order_1_smooth D.L x (upper_tail_sup D.L x Y) ≤ r} :=
  annihilator_is_zero (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L h)) (r - D.n) ((isClosed_eq (by fun_prop) continuous_neg).inter
    (isClosed_le ((continuity_of_dual_L_on_real_domain x).comp (continuity_of_L_on_real_domain x)) continuous_const)) fun _ m => le_sub_iff_add_le'.2 ((low (X_mem_domain_of_L h) m.1).trans m.2)
theorem compact_closed_ball (r : ℝ) : IsCompact {y ∈ D.X | inverse_shifted_imag_sq_is_order_1_smooth D.L x y ≤ r} := by
  convert (compact_sublevel_set_in_tangent_space h r).image (continuity_of_L_on_real_domain x) using 1
  refine Set.ext fun y => ⟨fun m => ?_, ?_⟩
  · obtain ⟨Y, p, rfl⟩ := to_mvpolynomial h m.1
    exact ⟨Y, ⟨p, m.2⟩, rfl⟩
  · rintro ⟨Y, m, rfl⟩
    exact ⟨exp_ad_preserves_set Y h, m.2⟩
theorem derivation_image {S : Set (vec_2 D.n ℝ)} (a : S ⊆ D.X) (b : x ∈ S)
    (c : ∀ Y, eigenvector_equation D.L x Y → upper_tail_sup D.L x Y ∈ S → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → upper_tail_sup D.L x (t • Y) ∈ S) : ContractibleSpace S := by
  have h0 := X_mem_domain_of_L h
  have c1 : Continuous fun Y : D.pp x => upper_tail_sup D.L x Y := (continuity_of_L_on_real_domain x).comp continuous_subtype_val
  have e : IsClosedEmbedding fun Y : D.pp x => upper_tail_sup D.L x Y := .of_continuous_injective_isClosedMap c1
    (fun Y Y' e => Subtype.ext (inj h0 ((pp_membership_iff h0).1 Y.2) ((pp_membership_iff h0).1 Y'.2) e))
    (isProperMap_iff_isCompact_preimage.2 ⟨c1, fun K hK => by
      obtain ⟨r, hr⟩ := (hK.image (continuity_of_dual_L_on_real_domain x)).bddAbove
      exact ((D.pp x).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage
        (compact_sublevel_set_in_tangent_space h r)).of_isClosed_subset (hK.isClosed.preimage c1) fun Y m => ⟨(pp_membership_iff h0).1 Y.2, hr ⟨_, m, rfl⟩⟩⟩).isClosedMap
  have := (starConvex_zero_iff.2 fun Y m t t0 t1 => c _ ((pp_membership_iff h0).1 Y.2) m t t0 t1 :
    StarConvex ℝ 0 ((fun Y : D.pp x => upper_tail_sup D.L x Y) ⁻¹' S)).contractibleSpace ⟨0, show upper_tail_sup D.L x 0 ∈ S from geodesic_at_zero_is_identity.symm ▸ b⟩
  exact (e.isEmbedding.homeomorphOfSubsetRange fun y m => (to_mvpolynomial h (a m)).elim fun Y k =>
    ⟨⟨Y, (pp_membership_iff h0).2 k.1⟩, k.2.symm⟩).symm.contractibleSpace
theorem den (sp : density_of_submonoid_orbit) (hy : y ∈ D.X) : y ∈ closure ((fun a => map_to_real_x a *ᵥ x) '' {a | degree_bound_transfer D a}) := by
  obtain ⟨Y, p, rfl⟩ := to_mvpolynomial h hy
  have q := (geodesic_direction_scalar_closed p 2⁻¹).ex (X_mem_domain_of_L h)
  have := map_mem_closure (f := (· *ᵥ x)) (t := (fun a => map_to_real_x a *ᵥ x) '' {a | degree_bound_transfer D a}) (by fun_prop)
    (limit_point_in_closure_of_image (exp_ad_preserves_set ((2⁻¹ : ℝ) • Y) h) sp) (by
      rintro _ ⟨a, m, rfl⟩
      exact ⟨a, m, rfl⟩)
  beta_reduce at this
  rwa [q.1.left_mult_conjugation (exp_neg_exp_identity _), mul_assoc, ← q.2.1, ← mul_assoc, ← mulVec_mulVec, left_inverse_on_vector,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_additive_adjoint_structure_constants, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num,
    one_smul] at this
theorem ball_is_contractible (l : D.n < r) : ContractibleSpace (reindex_family_via_equiv_structure_transfer_via_reindexing D x r) :=
  have k := (self_distance_is_n (X_mem_domain_of_L h)).trans_lt l
  derivation_image h (fun _ m => m.1) ((block_diag_membership_component h).2 ⟨h, k⟩) fun _ p m _ t0 t1 =>
    (block_diag_membership_component h).2 ⟨exp_ad_preserves_set _ h, conv (X_mem_domain_of_L h) p (X_mem_domain_of_L h) k ((block_diag_membership_component h).1 m).2 t0 t1⟩
omit h
theorem ramsey_countable_set_all (sp : density_of_submonoid_orbit) : contractible_trace_balls_covering := fun D c h => by
  have h0 := X_mem_domain_of_L h
  refine ⟨fun r l => ball_is_contractible h (by exact_mod_cast l),
    derivation_image h le_rfl h fun Y _ _ _ _ _ => exp_ad_preserves_set _ h, fun c' h' r => isPreconnected_of_forall_pair fun x m y m' => ?_,
    fun U hU => ?_⟩
  · obtain ⟨Y, p, rfl⟩ := to_mvpolynomial m.1.1 m'.1.1
    have k : ∀ {c}, c ∈ D.X → x ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c r → upper_tail_sup D.L x Y ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c r → ∀ t ∈ Set.Icc (0 : ℝ) 1, upper_tail_sup D.L x (t • Y) ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c r :=
      fun h a b t i => (block_diag_membership_component h).2 ⟨exp_ad_preserves_set _ a.1, conv (X_mem_domain_of_L a.1) p (X_mem_domain_of_L h) ((block_diag_membership_component h).1 a).2 ((block_diag_membership_component h).1 b).2 i.1 i.2⟩
    exact ⟨(fun t : ℝ => upper_tail_sup D.L x (t • Y)) '' Set.Icc 0 1, Set.image_subset_iff.2 fun t i => ⟨k h m.1 m'.1 t i, k h' m.2 m'.2 t i⟩,
      ⟨0, Set.left_mem_Icc.2 zero_le_one, (congrArg _ (zero_smul _ _)).trans geodesic_at_zero_is_identity⟩,
      ⟨1, Set.right_mem_Icc.2 zero_le_one, congrArg _ (one_smul _ _)⟩,
      isPreconnected_Icc.image _ ((continuity_of_L_on_real_domain x).comp (by fun_prop)).continuousOn⟩
  obtain ⟨r₀, p_adic_prime_nonzero, sub⟩ : ∃ r₀ : ℝ, D.n < r₀ ∧ reindex_family_via_equiv_structure_transfer_via_reindexing D c r₀ ⊆ U := by
    obtain ⟨V, o, m, sub⟩ := mem_nhdsWithin.1 hU
    obtain ⟨r, l, k⟩ := ((compact_closed_ball h (D.n + 1)).diff o).exists_forall_le' (continuity_of_dual_L_on_real_domain c).continuousOn (a := D.n) fun y i => by
      obtain ⟨Y, p, rfl⟩ := to_mvpolynomial h i.1.1
      exact (lt_add_of_pos_right _ ((posDef_simultaneous_diagonalization_lie h0).dotProduct_mulVec_pos fun e => i.2 (by rwa [e, geodesic_at_zero_is_identity]))).trans_le (low h0 p)
    refine ⟨min r (D.n + 1), lt_min l (lt_add_one _), fun y i => sub ⟨by_contra fun j => ?_, i.1⟩⟩
    have := lt_min_iff.1 ((block_diag_membership_component h).1 i).2
    exact this.1.not_ge (k y ⟨⟨i.1, this.2.le⟩, j⟩)
  obtain ⟨r₁, l1, choice_q_H_pi_bound⟩ := exists_between p_adic_prime_nonzero
  obtain ⟨l, m_divisible_by_three, choice_cp_log_q_bound⟩ : ∃ l : ℝ, l ^ 2 * D.n < r₁ ∧ 1 < l :=
    ((((by fun_prop : Continuous fun l : ℝ => l ^ 2 * D.n).tendsto' 1 D.n (by simp)).eventually_lt_const l1).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 1))).exists
  have int_to_rat_coe : Continuous (neg_j_times_tau D.L) := (continuous_const.mul rational_positivity_result).neg
  have k : ∀ x ∈ {y ∈ D.X | inverse_shifted_imag_sq_is_order_1_smooth D.L c y ≤ r₁}, ∃ a, (degree_bound_transfer D a ∧ map_to_real_x a *ᵥ c ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D c r₀) ∧
      ∀ᶠ z in 𝓝 x, z ∈ D.X → (l • neg_j_times_tau D.L z - neg_j_times_tau D.L (map_to_real_x a *ᵥ c)).PosDef := fun x m => by
    have he : ∀ {z w}, z ∈ D.X → w ∈ D.X → (l • neg_j_times_tau D.L z - neg_j_times_tau D.L w).IsHermitian := fun a b =>
      ((posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L a)).smul (zero_lt_one.trans choice_cp_log_q_bound)).1.sub (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L b)).1
    obtain ⟨_, ⟨a, q, rfl⟩, a1, a2⟩ := ((mem_closure_iff_frequently.1 (den h sp m.1)).and_eventually
      ((((continuity_of_dual_L_on_real_domain c).tendsto x).eventually_lt_const (m.2.trans_lt choice_q_H_pi_bound)).and (posdef_is_open_geodesic_trace_ball_properties (M := fun w => l • neg_j_times_tau D.L x - neg_j_times_tau D.L w)
        (continuous_const.sub int_to_rat_coe) (by
          convert (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L m.1)).smul (sub_pos.2 choice_cp_log_q_bound) using 1
          rw [sub_smul, one_smul])))).exists
    have a3 := q.1.2.2.2 c h
    exact ⟨a, ⟨q, (block_diag_membership_component h).2 ⟨a3, a1⟩⟩, (posdef_is_open_geodesic_trace_ball_properties (M := fun z => l • neg_j_times_tau D.L z - neg_j_times_tau D.L (map_to_real_x a *ᵥ c))
      ((int_to_rat_coe.const_smul l).sub continuous_const) (a2 (he m.1 a3))).mono fun z i j => i (he j a3)⟩
  choose! a a1 a2 using k
  obtain ⟨t, t1, t2⟩ := (compact_closed_ball h r₁).elim_nhds_subcover _ a2
  refine ⟨r₀, l, p_adic_prime_nonzero, choice_cp_log_q_bound, sub, insert 1 (a '' t), (t.finite_toSet.image _).insert _, Set.mem_insert _ _, ?_, fun r hr y m => ?_⟩
  · rintro _ (rfl | ⟨x, m, rfl⟩)
    exacts [⟨rational_element_satisfies_condition (one_mem _), by rw [coe_matrix_one, one_mulVec]; exact (block_diag_membership_component h).2 ⟨h, (self_distance_is_n h0).trans_lt p_adic_prime_nonzero⟩⟩, a1 x (t1 x m)]
  obtain ⟨hy, m⟩ := (block_diag_membership_component h).1 m
  rcases lt_or_ge (inverse_shifted_imag_sq_is_order_1_smooth D.L c y) r with i | i
  · exact Set.mem_biUnion (Set.mem_insert _ _) ⟨y, (block_diag_membership_component h).2 ⟨hy, i⟩, by rw [coe_matrix_one, one_mulVec]⟩
  obtain ⟨z, hz, integer_matrix_one, total_scale⟩ : ∃ z ∈ D.X, inverse_shifted_imag_sq_is_order_1_smooth D.L c z = r₁ ∧ r₁ * inverse_shifted_imag_sq_is_order_1_smooth D.L z y ≤ D.n * inverse_shifted_imag_sq_is_order_1_smooth D.L c y := by
    obtain ⟨Y, p, rfl⟩ := to_mvpolynomial h hy
    obtain ⟨s, j, e⟩ := intermediate_value_Icc zero_le_one (f := fun s : ℝ => inverse_shifted_imag_sq_is_order_1_smooth D.L c (upper_tail_sup D.L c (s • Y)))
      ((continuity_of_dual_L_on_real_domain c).comp ((continuity_of_L_on_real_domain c).comp (by fun_prop))).continuousOn (show r₁ ∈ _ by
        simp only [zero_smul, one_smul, geodesic_at_zero_is_identity, self_distance_is_n h0]
        exact ⟨l1.le, by linarith⟩)
    exact ⟨_, exp_ad_preserves_set _ h, e, e ▸ submultiplicativity_on_geodesic h0 p j.1 j.2⟩
  obtain ⟨x, j, e⟩ := Set.mem_iUnion₂.1 (t2 ⟨hz, integer_matrix_one.le⟩)
  have q := (a1 x (t1 x j)).1.1
  obtain ⟨w, hw, rfl⟩ := (equiv_implies_bijective_and_image_containment q).2 hy
  refine Set.mem_biUnion (Set.mem_insert_of_mem _ ⟨x, j, rfl⟩) ⟨w, (block_diag_membership_component h).2 ⟨hw, ?_⟩, rfl⟩
  obtain ⟨g, u⟩ := (mulVec_injective_iff_isUnit.1 (equiv_implies_bijective_and_image_containment q).1.1).exists_right_inv
  have h1 := trace_nonneg_from_posdef (posDef_simultaneous_diagonalization_lie (X_mem_domain_of_L hy)) (T := l • (left_mult_conjugation D.L (map_to_real_x (a x) *ᵥ w) * left_mult_conjugation D.L z) -
    left_mult_conjugation D.L (map_to_real_x (a x) *ᵥ w) * left_mult_conjugation D.L (map_to_real_x (a x) *ᵥ c)) (by
      rw [mul_sub, mul_smul_comm, imag_det_def (X_mem_domain_of_L hy), imag_det_def (X_mem_domain_of_L hy)]
      exact (e hz).posSemidef)
  have h2 : (left_mult_conjugation D.L (map_to_real_x (a x) *ᵥ w) * left_mult_conjugation D.L (map_to_real_x (a x) *ᵥ c)).trace = inverse_shifted_imag_sq_is_order_1_smooth D.L c w := by
    rw [parabolic_automorphism_structure.left_mult_conjugation (hom_equivariance_of_ad q.2.2) u, parabolic_automorphism_structure.left_mult_conjugation (hom_equivariance_of_ad q.2.2) u, mul_assoc, ← mul_assoc g, ← mul_assoc g, mul_eq_one_comm.1 u,
      one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 u, one_mul, trace_mul_comm, inverse_shifted_imag_sq_is_order_1_smooth]
  rw [trace_sub, trace_smul, h2, trace_mul_comm, smul_eq_mul, ← inverse_shifted_imag_sq_is_order_1_smooth, sub_nonneg] at h1
  have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
  have le_H_plus_one_times_pi := zero_le_one.trans choice_cp_log_q_bound.le
  refine lt_of_mul_lt_mul_left (a := r₁) ?_ (n0.trans l1.le)
  linarith [mul_le_mul_of_nonneg_left h1 (n0.trans l1.le), mul_le_mul_of_nonneg_left total_scale le_H_plus_one_times_pi,
    mul_le_mul_of_nonneg_left m.le (mul_nonneg le_H_plus_one_times_pi n0), mul_lt_mul_of_pos_right m_divisible_by_three (n0.trans_lt (p_adic_prime_nonzero.trans_le hr))]
end almost_complex_lattice_automorphic.galois_descent_framework.geodesic_trace_ball_properties
