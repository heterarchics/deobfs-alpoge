import Mathlib
import Proofs.nonarchimedean_matrix_bounds
import Proofs.valuation_factorial_bounds
import Proofs.valuation_projection_bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix

section
variable {n : ℕ} (L : structure_alt_jac n) {K : Type} [Field K] [CharZero K] (v : Val K)

theorem matrix_vector_sum_distributivity {ι : Type} (A : sq_matrix n K) (s : Finset ι) (x : ι → vec_2 n K) :
    A *ᵥ (∑ i ∈ s, x i) = ∑ i ∈ s, A *ᵥ x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mulVec_add, ih]

theorem ad_mulvec_sub_smul_mem_lo_decr {H x : vec_2 n K} {j : ℤ} (hx : x ∈ lo L H j) : ad L K H *ᵥ x - (j : K) • x ∈ lo L H (j - 1) := by
  have key : lo L H j ≤ (lo L H (j - 1)).comap ((ad L K H).mulVecLin - (j : K) • LinearMap.id) := by
    refine iSup₂_le fun k hk y hy => ?_
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.mulVecLin_apply]
    rw [(weight_space_eigenvalue_characterization L).1 hy, ← sub_smul]
    rcases hk.lt_or_eq with hk | hk
    · exact (lo L H (j - 1)).smul_mem _ (lo_monotone L H (by omega) (wt_le_lo L H k hy))
    · subst hk; simp
  have := key hx
  simpa using this

theorem mulvec_weight_space_equivariance {g : sq_matrix n K} (hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g) {H x : vec_2 n K} {j : ℤ} (hx : x ∈ wt L H j) :
    g *ᵥ x ∈ wt L (g *ᵥ H) j := by
  rw [weight_space_eigenvalue_characterization] at *
  rw [mulVec_mulVec, ← hg H, ← mulVec_mulVec, hx, mulVec_smul]

theorem lo_comap_inequality {g : sq_matrix n K} (hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g) (H : vec_2 n K) (i : ℤ) :
    lo L H i ≤ (lo L (g *ᵥ H) i).comap g.mulVecLin :=
  iSup₂_le fun k hk y hy => lo_monotone L _ hk (wt_le_lo L _ k (mulvec_weight_space_equivariance L hg hy))

theorem lo_map_eq_conjugated {g : GL (Fin n) K} (hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g.1) (H : vec_2 n K) (i : ℤ) :
    lo L (g.1 *ᵥ H) i = (lo L H i).map g.1.mulVecLin := by
  refine le_antisymm (fun x hx => ?_) (Submodule.map_le_iff_le_comap.2 (lo_comap_inequality L hg H i))
  have hg' : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (g⁻¹).1 := hg.action_preserves_membership (Units.mul_inv g)
  have := lo_comap_inequality L hg' (g.1 *ᵥ H) i hx
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec] at this
  exact Submodule.mem_map.2 ⟨_, this, by simp [mulVec_mulVec]⟩

theorem proj_weight_k_mem_weight_space {c : ℕ} {h : vec_2 n K} {π : sq_matrix n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hz : bounded_representation_data L c h) (x : vec_2 n K) : π *ᵥ x ∈ wt L h k := by
  have key : (⊤ : Submodule K (vec_2 n K)) ≤ (wt L h k).comap π.mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j _ y hy => ?_)
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    by_cases hj : j = k
    · subst hj; rw [(hπ j y hy).1 rfl]; exact hy
    · rw [(hπ j y hy).2 hj]; exact Submodule.zero_mem _
  exact key Submodule.mem_top

theorem proj_acts_zero_on_lower {h : vec_2 n K} {π : sq_matrix n K} {k : ℤ}
    (hπ : ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    {l : ℤ} (hl : l < k) {x : vec_2 n K} (hx : x ∈ lo L h l) : π *ᵥ x = 0 := by
  have key : lo L h l ≤ LinearMap.ker π.mulVecLin :=
    iSup₂_le fun j hj y hy => by
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact (hπ j y hy).2 (by simp only [Set.mem_singleton_iff]; omega)
  simpa using key hx

theorem sum_projections_equals_identity {c : ℕ} {h : vec_2 n K} {h_witness_33 : ℤ → sq_matrix n K}
    (hπ : ∀ k, ∀ j, ∀ y ∈ wt L h j, (j ∈ ({k} : Set ℤ) → h_witness_33 k *ᵥ y = y) ∧ (j ∉ ({k} : Set ℤ) → h_witness_33 k *ᵥ y = 0))
    (hz : bounded_representation_data L c h) (x : vec_2 n K) : ∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_witness_33 k *ᵥ x = x := by
  have key : (⊤ : Submodule K (vec_2 n K)) ≤ LinearMap.ker ((∑ k ∈ Finset.Icc (-(c : ℤ)) c, h_witness_33 k) - 1).mulVecLin := by
    refine hz.symm.le.trans (iSup₂_le fun j hj y hy => ?_)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, one_mulVec, matrix_sum_mul_vec_distrib, sub_eq_zero]
    rw [Finset.sum_eq_single j (fun k _ hk => (hπ k j y hy).2 (by simpa using Ne.symm hk))
      (fun hj' => absurd (Finset.mem_Icc.2 hj) hj'), (hπ j j y hy).1 rfl]
  have := key (Submodule.mem_top (x := x))
  simpa [sub_mulVec, matrix_sum_mul_vec_distrib, sub_eq_zero] using this

theorem proj_ad_commute_weight_j {c : ℕ} {h : vec_2 n K} {π π' : sq_matrix n K} {j k : ℤ}
    (hπ : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({k} : Set ℤ) → π *ᵥ y = y) ∧ (i ∉ ({k} : Set ℤ) → π *ᵥ y = 0))
    (hπ' : ∀ i, ∀ y ∈ wt L h i, (i ∈ ({j + k} : Set ℤ) → π' *ᵥ y = y) ∧ (i ∉ ({j + k} : Set ℤ) → π' *ᵥ y = 0))
    (hz : bounded_representation_data L c h) {y : vec_2 n K} (hy : y ∈ wt L h j) (d : vec_2 n K) :
    π' *ᵥ (ad L K d *ᵥ y) = ad L K (π *ᵥ d) *ᵥ y := by
  let T : vec_2 n K →ₗ[K] vec_2 n K := π'.mulVecLin ∘ₗ ad_mul_vec_linear_map L y - ad_mul_vec_linear_map L y ∘ₗ π.mulVecLin
  have key : (⊤ : Submodule K (vec_2 n K)) ≤ LinearMap.ker T := by
    refine hz.symm.le.trans (iSup₂_le fun l _ x hx => ?_)
    simp only [T, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply, ad_mul_vec_linear_map,
      LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]
    have hb := wt_mul_vec_mem_wt L hx hy
    by_cases hl : l = k
    · subst hl; rw [(hπ' _ _ hb).1 (by simp; ring), (hπ l x hx).1 rfl]
    · rw [(hπ' _ _ hb).2 (by simp; omega), (hπ l x hx).2 hl, almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  have := key (Submodule.mem_top (x := d))
  simpa [T, ad_mul_vec_linear_map, sub_eq_zero] using this
end

theorem main_result_with_hypotheses_weight_decomposition_proximity_2 (hG : axiom_set_for_main_theorem) (hE : unipotent_surjection_statement) (hU : filtered_lifting_statement) (hF : lie_ideal_chart_cover_axioms_bundle) : frobenius_lift_theta_axioms_bundle := by
  intro c
  obtain ⟨shifted_distance_log_sum_bound, h_obtained_16⟩ := hG c
  obtain ⟨extend_graph_with_multiplicities, hCE⟩ := hE c
  obtain ⟨closure_weighted_set, h_approx_9⟩ := hU c
  obtain ⟨complex_valued_function, hCF⟩ := hF c
  refine ⟨(closure_weighted_set + complex_valued_function + 2) * (closure_weighted_set + 1) + shifted_distance_log_sum_bound, ?_⟩
  intro n L K _ _ v b h_theta_param V h h' r s hz hh hV h_not_in_ideal_2 h0 hrs quadratic_form_bound_by_rank
  have hb := bound_at_least_one_weight_decomposition_proximity L v h_theta_param
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have h_extend_scalars : ∀ k ≤ (closure_weighted_set + complex_valued_function + 2) * (closure_weighted_set + 1) + shifted_distance_log_sum_bound, b ^ k * r ≤ b ^ ((closure_weighted_set + complex_valued_function + 2) * (closure_weighted_set + 1) + shifted_distance_log_sum_bound) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨h_unipotent_radical_subgroup, -, -⟩ := hCE n L K v b h_theta_param
  have hz' := bounded_by_neg L hz
  have neg_mem_2 : -h ∈ V := V.neg_mem h_not_in_ideal_2
  have hs0 : 0 ≤ s := h0.trans hrs
  have subgroup_index_finite : ∀ g : GL (Fin n) K, g ∈ unipotent_radical_subgroup L K → almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (h_unipotent_radical_subgroup hg).1).1
  constructor
  · intro hcf hz2 h_cf hs P_holds_for_algebra_map box_extension_bound
    have h_analytic_5 := hCF n L K v b h_theta_param V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV h_not_in_ideal_2 h0
      (lt_of_le_of_lt (h_extend_scalars complex_valued_function (by nlinarith)) P_holds_for_algebra_map) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using lo_mul_vec_mem_lo L hx.2 hy.2⟩,
        (box_extension_bound i).1, (box_extension_bound i).2⟩)
    obtain ⟨u, hu, u_q_eq_n_plus_one⟩ := h_analytic_5
    have hr1 : b ^ complex_valued_function * r < 1 := lt_of_le_of_lt (h_extend_scalars complex_valued_function (by nlinarith)) P_holds_for_algebra_map
    have hB := (h_approx_9 n L K v b h_theta_param V h (b ^ complex_valued_function * r) hz hh hV h_not_in_ideal_2 (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, u_inv_in_o, -, -, -⟩ := hB u hu
    obtain ⟨-, h_eventually_ne, -, -, -, -⟩ := hB u⁻¹ u_inv_in_o
    have hδ : b ^ closure_weighted_set * (b ^ complex_valued_function * r) = b ^ (closure_weighted_set + complex_valued_function) * r := by ring
    have hδ1 : b ^ closure_weighted_set * (b ^ complex_valued_function * r) ≤ 1 := by
      rw [hδ]; linarith [h_extend_scalars (closure_weighted_set + complex_valued_function) (by nlinarith)]
    have h_lifting_condition : lifting_condition_integrality_embedding_bounded v 1 (u⁻¹).1 := unit_bound_trivial v h_eventually_ne hδ1
    have h_mu_bound_2 : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (u⁻¹).1 := subgroup_index_finite _ ((unipotent_radical_subgroup L K).inv_mem huG)
    have h_remaining_cond : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← u_q_eq_n_plus_one i trivial]; exact Submodule.mem_map_of_mem hy
    have h_rk_apply : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← u_q_eq_n_plus_one i trivial] at hw
      obtain ⟨z, coordinate_satisfies_H, rfl⟩ := hw
      simpa [mulVec_mulVec] using coordinate_satisfies_H
    obtain ⟨h2, h_infimum⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have h_in_meet : h' ∈ V ⊓ lo L h' 0 :=
      ⟨h_cf, wt_le_lo L h' 0 ((weight_space_eigenvalue_characterization L).2 (by rw [almost_complex_lattice_automorphic.L.ad_self_zero]; simp))⟩
    have h_in_range : h2 ∈ V := by rw [h_infimum]; exact (h_rk_apply 0 h' h_in_meet).1
    have h_derivative : h2 - h ∈ V := V.sub_mem h_in_range h_not_in_ideal_2
    have fourier_parity : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := h_remaining_cond j y ⟨hy, wt_le_lo L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' h_cf _ huy.1) (V.smul_mem _ huy.1), ad_mulvec_sub_smul_mem_lo_decr L huy.2⟩
      have := (h_rk_apply (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, h_mu_bound_2 h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, h_infimum]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [almost_complex_lattice_automorphic.L.ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, (weight_space_eigenvalue_characterization L).1 hyw]
      exact this
    have holo_deriv_eq := h_obtained_16 n L K v b h_theta_param h hz hh
    choose h_witness_33 h_poly_forall h_monic_poly h_quotient_eq_2 using fun k : ℤ => holo_deriv_eq {k}
    have h_ad_stable : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h h_not_in_ideal_2 x hx
    have center_eq_comap : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (h_witness_33 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← sum_projections_equals_identity L h_quotient_eq_2 hz y, matrix_vector_sum_distributivity]
      refine Finset.sum_eq_zero fun j _ => ?_
      have in_submodule : h_witness_33 j *ᵥ y ∈ V := adjoin_preserves_submodule h_ad_stable (h_poly_forall j) hy
      have h_proj_weight_mem : h_witness_33 j *ᵥ y ∈ wt L h j := proj_weight_k_mem_weight_space L (h_quotient_eq_2 j) hz y
      rw [← proj_ad_commute_weight_j L (h_quotient_eq_2 k) (h_quotient_eq_2 (j + k)) hz h_proj_weight_mem]
      exact proj_acts_zero_on_lower L (h_quotient_eq_2 (j + k)) (by omega : j - 1 < j + k) (fourier_parity j _ in_submodule h_proj_weight_mem)
    have transition_matrix_existence : ∀ k : ℤ, 0 ≤ k → h_witness_33 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (adjoin_preserves_submodule h_ad_stable (h_poly_forall k) h_derivative) (center_eq_comap k hk)
    have h_card_bound_34 : h2 - h ∈ lo L h (-1) := by
      rw [← sum_projections_equals_identity L h_quotient_eq_2 hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [transition_matrix_existence k hk]; exact Submodule.zero_mem _
      · exact lo_monotone L h (by omega) (wt_le_lo L h k (proj_weight_k_mem_weight_space L (h_quotient_eq_2 k) hz _))
    set multiplicative_theta_operator_algebra := b ^ (closure_weighted_set + complex_valued_function + 1) * s with hrm
    have h_pow_nonneg_2 : 0 ≤ multiplicative_theta_operator_algebra := mul_nonneg (hp0 _) hs0
    have hdb : OpSubgroupStructure v multiplicative_theta_operator_algebra (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [h_infimum, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine OpSubgroupStructure.add (vec_val_monotone_radius v (h_lifting_condition.fin_enum_to_poly_ring hs zero_le_one hs0) ?_)
        (vec_val_monotone_radius v (h_eventually_ne.fin_enum_to_poly_ring hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (closure_weighted_set + complex_valued_function + 1)]
      · rw [hδ, hrm]
        calc b ^ (closure_weighted_set + complex_valued_function) * r * b ≤ b ^ (closure_weighted_set + complex_valued_function) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (closure_weighted_set + complex_valued_function + 1) * s := by ring
    set b' := b ^ (closure_weighted_set + complex_valued_function + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have h_theta_bounds : base_change_data L v c b' := ⟨h_theta_param.1, le_trans h_theta_param.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have h_mult_invariant_le : multiplicative_theta_operator_algebra ≤ b' := by
      rw [hrm, hb']
      calc b ^ (closure_weighted_set + complex_valued_function + 1) * s ≤ b ^ (closure_weighted_set + complex_valued_function + 1) * b := mul_le_mul_of_nonneg_left quadratic_form_bound_by_rank (hp0 _)
        _ = b ^ (closure_weighted_set + complex_valued_function + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem h_derivative, (lo L h (-1)).neg_mem h_card_bound_34⟩
    obtain ⟨u', hu', h_remainder_7⟩ := (h_approx_9 n L K v b' h_theta_bounds V (-h) multiplicative_theta_operator_algebra hz' (vec_val_monotone_radius v (bound_neg_weight_decomposition_proximity v hh) hbb') hV neg_mem_2
      h_pow_nonneg_2 h_mult_invariant_le).1 _ hmem (bound_neg_weight_decomposition_proximity v hdb)
    refine ⟨u, u', bound_monotone_in_radius_weight_decomposition_proximity L v hu (h_extend_scalars complex_valued_function (by nlinarith)), bound_monotone_in_radius_weight_decomposition_proximity L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg h_remainder_7
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, h_infimum, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases h_det_norm_lower_bound : 1 ≤ b ^ ((closure_weighted_set + complex_valued_function + 2) * (closure_weighted_set + 1) + shifted_distance_log_sum_bound) * r
    · have triv : ∀ P Q : Submodule K (vec_2 n K), witt_congruence_pair v (b ^ ((closure_weighted_set + complex_valued_function + 2) * (closure_weighted_set + 1) + shifted_distance_log_sum_bound) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at h_det_norm_lower_bound
    have log_height_bound_10 := (h_approx_9 n L K v b h_theta_param V h r hz hh hV h_not_in_ideal_2 h0 (hrs.trans quadratic_form_bound_by_rank)).2
    have hBs := (h_approx_9 n L K v b h_theta_param V (-h) s hz' (bound_neg_weight_decomposition_proximity v hh) hV neg_mem_2 hs0 quadratic_form_bound_by_rank).2
    obtain ⟨huG, select_local_pick_structure, u_inv_in_o, -, -, -⟩ := log_height_bound_10 u hu
    obtain ⟨-, h_eventually_ne, -, -, -, -⟩ := log_height_bound_10 u⁻¹ u_inv_in_o
    obtain ⟨h_u_in_gal, -, h_aux_3, -, h_stabilizer_fixed_4, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, h_bs, -⟩ := hBs u'⁻¹ h_aux_3
    simp only [neg_neg] at h_stabilizer_fixed_4 h_bs
    have hcu : b ^ closure_weighted_set * r ≤ b ^ ((closure_weighted_set + complex_valued_function + 2) * (closure_weighted_set + 1) + shifted_distance_log_sum_bound) * r := h_extend_scalars closure_weighted_set (by nlinarith)
    have h_b_pow_r_nonneg : 0 ≤ b ^ closure_weighted_set * r := mul_nonneg (hp0 _) h0
    have hu1 : lifting_condition_integrality_embedding_bounded v 1 u.1 := unit_bound_trivial v select_local_pick_structure (by linarith)
    have unit_factorization_cond : lifting_condition_integrality_embedding_bounded v 1 (u⁻¹).1 := unit_bound_trivial v h_eventually_ne (by linarith)
    have hg : almost_complex_lattice_automorphic.L.parabolic_automorphism_structure L (u * u').1 := subgroup_index_finite _ ((unipotent_radical_subgroup L K).mul_mem huG h_u_in_gal)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact lo_map_eq_conjugated L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (lo_monotone L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' h_stabilizer_fixed_4 z' hz', ?_, ?_⟩
      · have := unit_factorization_cond.fin_enum_to_poly_ring ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : OpSubgroupStructure v t (u'.1 *ᵥ z') := by
          have := unit_factorization_cond.fin_enum_to_poly_ring ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact vec_val_monotone_radius v (select_local_pick_structure.fin_enum_to_poly_ring hzt h_b_pow_r_nonneg t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ h_bs x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.fin_enum_to_poly_ring ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact bound_neg_weight_decomposition_proximity v (vec_val_monotone_radius v (select_local_pick_structure.fin_enum_to_poly_ring ht h_b_pow_r_nonneg t0) (mul_le_mul_of_nonneg_right hcu t0))

theorem frobenius_lift_solution_unconditional : frobenius_lift_theta_axioms_bundle := main_result_with_hypotheses_weight_decomposition_proximity_2 spectral_projection_statement_weight_decomposition_proximity_3 unipotent_surjection_statement_holds unconditional_filtered_lifting unconditional_composite_bundle_result

end almost_complex_lattice_automorphic.weight_decomposition_proximity
