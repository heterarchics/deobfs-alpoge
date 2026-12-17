import Proofs.lie_exp_nilpotent_group

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
open Matrix Finset almost_complex_lattice_automorphic.L pure_shimura_bounds_composite_structure valuation_filtration_and_conjugate_bounds
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {h y z : vec_2 n K} {g : GL (Fin n) K} {i j : ℤ}
theorem lo_monotone_in_index (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => wt_subset_lo (p.trans o)
theorem ad_action_preserves_lo (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  prop_holds_on_sup_weight_spaces (ad L K · *ᵥ z ∈ _) (by simp [ad_zero_simultaneous_diagonalization_lie]) (fun x y p q => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    prop_holds_on_sup_weight_spaces (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => wt_subset_lo (add_le_add a b) (ad_eigenspace_add p q)) q) p
theorem ex_properties [CharZero K] (e : root_system_parameters L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => lo_monotone_in_index (by omega) (ad_action_preserves_lo p m)
  simpa [sub_add] using add_mem (submodule_closure_under_ad_joint e _ k (k _ (ad_action_preserves_lo p q))) (ad_action_preserves_lo p q)
end
theorem torsion_element_finite_order {n l : ℕ} [Fact l.Prime] (g : degree_bound_transfer n l) : ∃ i : ℕ, shift_le_out (p_adic_val l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem star_preserves_lie_bracket (surjectivity_onto_X : unipotent_surjection_statement) (diag_weight_shift : axiom_set_for_main_theorem) (finsupp_of_tuple : finite_covering_gl_condition_weight_decomposition_proximity_2) : galois_orbit_coverage := by
  intro c
  obtain ⟨is_idempotent_adjoint_compatible, exists_scaling_witness⟩ := conjugation_and_level_bound surjectivity_onto_X c
  obtain ⟨_, existence_of_partition_of_unity_graded_operator_exponential_and_filtration⟩ := existence_of_partition_of_unity_graded_operator_exponential_and_filtration diag_weight_shift c
  obtain ⟨congruent_mod_n, diag_weight_shift⟩ := diag_weight_shift c
  refine ⟨0, fun C _ => ⟨is_idempotent_adjoint_compatible + 3 + 2 * congruent_mod_n, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨matrix_conjugate, exists_scaling_witness⟩ := exists_scaling_witness d.ok.1
  obtain ⟨π, p1, p2⟩ := existence_of_partition_of_unity_graded_operator_exponential_and_filtration d
  obtain ⟨-, -, zmod_two, arithmetical_definability, m, hm⟩ := d.ty.1.two hB
  have sc_inv_lam_pow_c : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (t0_action_on_weight d m)
  have join_span_pair_torus_invariant := galois_elem_in_meet d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ one_le_pow_2 1
  have prime_bound : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 y p).1, ← mulVec_mulVec, p']
  have units_map_matrix : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    prop_holds_on_sup_weight_spaces (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := intertwiner_preserves_weight_space (d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have ad_orthogonality : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(units_map_matrix y' p' q').2 ((hm _ _ (prime_bound y y' q q') (ad_eigenspace_add (units_map_matrix y p q).1 (units_map_matrix y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ OpSubgroupStructure (p_adic_val l) 1 y ∧ root_system_parameters L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ OpSubgroupStructure (p_adic_val l) 1 y ∧ root_system_parameters L y u)
      (fun _ _ ⟨y, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ ⟨y', bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ => ⟨_, add_mem a1 bound_iterated, by rw [mulVec_add, a2, k_leq_R_bound], a3.add card_le_two_pow_T,
        exp_addition_formula a_le_t_minus_invR_times_J_with_Q block_matrix_assembly (ad_orthogonality y a1 y' bound_iterated a2 k_leq_R_bound)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, exp_of_zero⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, one_le_y_x⟩, y2, h_zero_set_cover⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ one_le_y_x, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.auxiliary_implication_spectral_bounds_and_nilpotency.1),
        ball_mono_radius y2 (inv_le_one_of_one_le₀ (one_le_pow_2 _)), h_zero_set_cover⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (degree_bound_transfer n l) (↑(u * t) : degree_bound_transfer n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ s ∈ S, shift_le_out (p_adic_val l) (l ^ (2 * congruent_mod_n * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 minimum_exponential_sum_implies_zero_derivative using fun k => diag_weight_shift _ L _ _ _ d.ok.1 d.h d.ty.1.level_c_preservation.1 (d.extract_witness_from_existential_bounded_field_degree_framework.1 _ (by simp)) {k}
    have û := matrix_conjugate y u t d.tt.1.1 def_delta_weighted_term
    have ŷ := intertwiner_preserves_lower_space (centralizer_commutes_adjoint (inv_mem d.tt.1.1) (inv_mem join_span_pair_torus_invariant.1)) one_le_y_x
    obtain ⟨X, hX⟩ := theta_proportionality û.1
    have hx_zero_one := (hX (0 - 1)).1
    rw [← (hX 0).2, ex_eq_ad_exp (hX 0).1 (g' := 1) (by rw [zero_smul]; exact exp_of_zero), ex_eq_ad_exp (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at hx_zero_one
    have : ∀ s ∈ S, lifting_condition_integrality_embedding_bounded (p_adic_val l) (l ^ (2 * congruent_mod_n * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := centralizer_commutes_adjoint (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem join_span_pair_torus_invariant.1) (galois_elem_in_meet d k.1.1 k.1.2).1) join_span_pair_torus_invariant.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from c_vertex_element d.ty.1.level_c_preservation.1 fun i o v p => by
        have q := intertwiner_preserves_lower_space f (ex_properties û ŷ (by omega) (wt_subset_lo le_rfl p))
        have q' := add_mem (ex_properties hx_zero_one (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (lo_monotone_in_index (by omega) q)
          (wt_subset_lo le_rfl (intertwiner_preserves_weight_space f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := prop_holds_on_sup_weight_spaces (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (minimum_exponential_sum_implies_zero_derivative i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (minimum_exponential_sum_implies_zero_derivative i i _ (intertwiner_preserves_weight_space f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (minimum_exponential_sum_implies_zero_derivative k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (minimum_exponential_sum_implies_zero_derivative i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact sum_bounded_by _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => p_adic_norm_denominator_and_twist_reduction.bound_mono_real (extract_witness_from_existential_bounded_field_degree_framework s k) (pow_le_pow_of_le_graded_operator_exponential_and_filtration (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := exists_scaled_unit_entry (p_adic_val l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := weight_space_iff_ad_eigenvalue.1 (d.ty.1.two hB).2.1
    rw [← arithmetical_definability, z, mulVec_zero, ad_zero_simultaneous_diagonalization_lie, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have derivation_map : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have h_finite_cover := (wt L d.h 0).smul_mem s d.ty.1.level_c_preservation.2.2.2.2
  replace zmod_two := (wt L d.x (-2)).smul_mem s zmod_two
  generalize s • d.F = F at e1 e2 derivation_map h_finite_cover zmod_two
  obtain ⟨X, hX⟩ := theta_proportionality (nonzero_weight_implies_nilpotent_ad d.ty.1.level_c_preservation.2.1 zmod_two (by omega))
  have descent_data_centralizer_adjoin_approximation : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(units_map_matrix y one_le_y_x y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.scale_factor _ _ _ (r2 y2) (minimum_exponential_sum_implies_zero_derivative _ (units_map_matrix y one_le_y_x y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.scale_factor _ _ _ (prime_bound _ _ derivation_map (r2 y2)) (ad_eigenspace_add h_finite_cover (minimum_exponential_sum_implies_zero_derivative _ (units_map_matrix y one_le_y_x y2).1)) (ad_eigenspace_add zmod_two r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ ad_eigenspace_add zmod_two r1
  obtain ⟨Y, hY⟩ := theta_proportionality (nonzero_weight_implies_nilpotent_ad d.ty.1.level_c_preservation.2.1 descent_data_centralizer_adjoin_approximation (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((is_idempotent_adjoint_compatible * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have p_adic_prime_nonzero : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have large_bound_formula : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → OpSubgroupStructure (p_adic_val l) 1 z → root_system_parameters L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := unit_shift_lemma d le_rfl (exists_scaling_witness _ _ β (matrix_conjugate _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, sc_inv_lam_pow_c p, smul_smul, hσ, mul_assoc, ← zpow_add₀ p_adic_prime_nonzero, ← mul_one (_⁻¹ : ℝ)]
      refine ball_smul_mul_radius ?_ r
      rw [map_mul, coordinate_cell, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (nat_valuation_le_one_weight_decomposition_proximity_2 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, weight_preservation_under_centralizer (norm_nonneg _) this (mul_mem (mul_mem (inv_mem join_span_pair_torus_invariant.2) (eigenvalue_membership_conditions d e (by rw [mulVec_smul, q])).2.2.1) join_span_pair_torus_invariant.2)⟩
  have almost_complex_lattice_automorphic : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := matrix_conjugate y u _ (inv_mem (exp_maps_into_group e)) def_delta_weighted_term
    rw [inv_inv, ad_squared_zero_identity e (by
      rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_mulVec, mulVec_smul, weight_zero_below_threshold d.ty.1.level_c_preservation.2.1 (ad_eigenspace_add zmod_two descent_data_centralizer_adjoin_approximation) (by norm_num), smul_zero, smul_zero]),
      ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec] at k
    have := ex_eq_ad_exp k (exp_addition_formula def_delta_weighted_term (hY (j * σ)).1 (by
      rw [mulVec_smul, ad_orthogonality y one_le_y_x _ (zero_add (-1 : ℤ) ▸ ad_action_preserves_lo (wt_subset_lo le_rfl h_finite_cover) one_le_y_x) y2 (prime_bound _ _ derivation_map y2), smul_zero]))
    refine ⟨⟨exp_maps_into_group e, ((eigenvalue_membership_conditions d e (by rw [mulVec_smul, derivation_map])).2.2.2 (Submodule.smul_mem _ _ h_finite_cover)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (large_bound_formula j _ _ _ le_rfl descent_data_centralizer_adjoin_approximation (prime_bound _ _ derivation_map y2) (one_mul (1 : ℝ) ▸ (ad_mem_ball_of_mem_ball _ L one_pos.le e2).fin_enum_to_poly_ring h_zero_set_cover
      one_pos.le one_pos.le) (hY _).1) (large_bound_formula j _ _ _ (by omega) zmod_two derivation_map e2 e)
  obtain ⟨i, hi⟩ := torsion_element_finite_order t
  obtain ⟨T, -, hT⟩ := finsupp_of_tuple _ L l (i + 2 * congruent_mod_n * β + i) β
  have : Finite (S ⧸ (base_case_prop L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (property_R_monotone_with_params S.subtype (base_case_prop L l) T fun s => (hT s s.2.1.1 (by
    have := mul_closed_in (mul_closed_in hi (extract_witness_from_existential_bounded_field_degree_framework s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, unit_shift_lemma d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (is_idempotent_adjoint_compatible + 3 + 2 * congruent_mod_n) * β)) =>
    ((⟨_, almost_complex_lattice_automorphic j⟩ : S) : S ⧸ (base_case_prop L l).subgroupOf S)) fun j' j e => Fin.ext (padic_norm_separation j.2 j'.2 (p := (is_idempotent_adjoint_compatible + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ base_case_prop L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (base_case_prop L l).subgroupOf S) (a := ⟨_, almost_complex_lattice_automorphic j'⟩) (b := ⟨_, almost_complex_lattice_automorphic j⟩)).1 e)
  have weighted_assignment_eval := d.extract_witness_from_existential_bounded_field_degree_framework.1 d.x (by simp)
  have symplectic_structure : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie, weight_space_iff_ad_eigenvalue.1 zmod_two, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (ball_neg weighted_assignment_eval).add (one_mul ((l : ℝ) ^ β) ▸ ((group_membership_valuation_characterization (norm_nonneg _)).1 k).2.1.1.fin_enum_to_poly_ring weighted_assignment_eval one_pos.le (by positivity)) j₀
  rw [ad_squared_zero_identity (hX _).1 (by rw [symplectic_structure, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, ad_self_zero, smul_zero, smul_zero]), neg_add_cancel_left, symplectic_structure,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, coordinate_cell, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (one_le_pow_2 k)
  have := (mul_le_mul_of_nonneg_left (degree_triple d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((p_adic_val l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (pow_le_pow_of_le_graded_operator_exponential_and_filtration (by linarith))

end almost_complex_lattice_automorphic.weight_decomposition_proximity.graded_operator_exponential_and_filtration
