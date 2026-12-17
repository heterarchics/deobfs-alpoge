import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem loc_instance_or_proof : loc_prop_7 := by
  intro T hb hI hD hT L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht left_kernel_of_one_minus_eps h1 μ hμ
  have valuation_int_part := hT L Ω F t₀ hB X b S M hM hS β hβ hl k t ht left_kernel_of_one_minus_eps h1
  have hC := T.extended_scheme_structure_instance.def_X
  have hR := T.extended_scheme_structure_instance.combined_axioms.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.extended_scheme_structure_instance.bounded_module_condition L Ω F b.1 S M.tovaluation_reduction_data_reduced_basis_valuation (T.extended_scheme_structure_instance.valuation_residue_field_2 L Ω t₀ hB b) hM.tocompatible_valuation_axioms
  have full_step_window_sub := T.extended_scheme_structure_instance.form.gen_val_props L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have go := T.loc.cond_reduced_basis_2 L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, pair_four_eq_and⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  have g_at_base : ∀ γ, M.gen X γ ≠ 0 := fun γ h => (T.m_condition_existence_2 L Ω F t₀ hB X b S M hM).1.1.ne γ (by simp [h])
  have poly_f : construct_germ X M k (S.tail_span β) t ≠ 0 := fun h => by simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h1
  have v1 := (hM.red_ne_zero_iff_val_eq_one (hO (S.tail_span β)).2.1).mpr poly_f
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have valuation_subring_integral : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (g_at_base γ))
  have x0 : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using (co γ).2.2.1
  have sg : ∀ γ ∈ S.count_in_N, ∀ δ, M.lift_to_pair_construction Ω δ (t * M.gen X (S.H_dominates_image γ) ^ k) = M.lift_to_pair_construction Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(go γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.matrix_mul_2x2_entry _ _ _ ((map_ne_zero _).mpr c0) (valuation_subring_integral γ), K.has_valuation_shift_embedding _ _ c0, zero_add]
  have haar_measure_def : ∀ γ, (M.lift_to_pair_construction Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.count_in_N then M.lift_to_pair_construction Ω (S.H_dominates_image γ) (t * M.gen X γ ^ k) else 0) = 0 →
      ∀ x, M.Over x γ → x.to_fin_conversion (t * M.gen X γ ^ k) = 0 := fun γ h =>
    (M.multiplicity_eq_zero_iff hC (valuation_subring_integral γ) (hO γ).1).mp ((hM.fiber_weight_equals_sum hC hR hm.group γ (valuation_subring_integral γ)).trans h)
  have h_coeff_eq_15 : (S.tail_span β).2.to_fin_conversion (M.red (S.tail_span β).1 (t * M.gen X (S.tail_span β) ^ k)) = 1 := h1
  have ne : S.H_dominates_image (S.tail_span β) ≠ S.H_dominates_image β := fun h => f2 (S.conjugation_injective h)
  have derivation_pair_in_closure := haar_measure_def (S.tail_span β) (by
    rw [if_pos f1, K.eq_adjoined_ideal_of_homogeneous_agreement _ _ 1 (by rwa [one_smul]), one_smul, h_coeff_eq_15, ← sg _ f1, valuation_int_part _ tt, if_neg ne, if_pos rfl]
    rfl)
  have relative_measure_of_cell_submodule := ((co _).2.2.2 f1).1
  have μb : b.1 μ ≠ 0 := fun h => by simp [hμ, h, valuation_zero_eq_zero_reduced_basis_valuation] at relative_measure_of_cell_submodule
  have mu_is_nonzero : μ ≠ 0 := (map_ne_zero _).mp μb
  have μ1 : b.1 μ < 1 := (valuation_pos_iff_lt_one_reduced_basis_valuation μb).mp (hμ ▸ relative_measure_of_cell_submodule)
  have q_one_identity_bound : M.minimal_bound_implies_main X k (S.H_dominates_image β).1 t = b.1 μ := by
    have color_branch_selection := T.loc.slope_bound_cond L Ω F t₀ hB X b S M hM _ f1
    have a1 := (color_branch_selection _ (hO _).1 v1).1
    have a2 := (color_branch_selection _ (fun x hx => x.integral_inv_of_unit_residue hC (valuation_subring_integral _) (derivation_pair_in_closure x hx)) (by rw [map_inv₀, v1, inv_one])).1
    rw [hM.red_inv_val_eq_one v1, valuation_subring_data_reduced_basis_valuation.valuation_inv_negates _ hC.valuation_log_index_multiplicative_height_valuation_decompositio ((hM.red_ne_zero_iff_val_eq_one v1.le).mp v1), h_coeff_eq_15, map_inv₀, valuation_inv_reduced_basis_valuation] at a2
    rw [h_coeff_eq_15] at a1
    have kronecker_delta_index : M.v (S.H_dominates_image (S.tail_span β)).1 (t * M.gen X (S.tail_span β) ^ k) ≠ 0 := (map_ne_zero _).mpr (valuation_subring_integral _)
    rw [← tt, ← (full_step_window_sub _ k t).2.1, zpow_natCast]
    push_cast at a1 a2
    exact le_antisymm ((valuation_antitone_reduced_basis_valuation_3 μb kronecker_delta_index).mp (by linarith)) ((valuation_antitone_reduced_basis_valuation_3 kronecker_delta_index μb).mp (by linarith))
  have monomial_weight : ∀ γ, (∀ x, M.Over x γ → x.to_fin_conversion (t * M.gen X γ ^ k) = 0) → b.1 μ ≤ M.minimal_bound_implies_main X k γ.1 t →
      b.1 μ ≤ M.minimal_bound_implies_main X k (S.H_dominates_image γ).1 t → ∃ u ∈ M.computable_with_exp_bound γ, algebraMap Ω F μ = t * M.gen X γ ^ k * u := fun γ a1 a2 a3 => by
    rw [← (full_step_window_sub γ k t).1, zpow_natCast] at a2
    rw [← (full_step_window_sub γ k t).2.1, zpow_natCast] at a3
    refine ⟨algebraMap Ω F μ * (t * M.gen X γ ^ k)⁻¹, ⟨fun x hx => ?_, ?_, ?_⟩, by field_simp [g_at_base γ]⟩
    · simpa only [add_zero] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base μ) (x.integral_inv_of_unit_residue hC (valuation_subring_integral γ) (a1 x hx))
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a2 zero_le
    · rw [map_mul, map_inv₀, hM.ext]
      exact div_le_one_of_le₀ a3 zero_le
  refine ⟨fun γ hγ kernel_nonzero => ?_, ?_⟩
  · by_cases a2 : γ = S.H_dominates_image (S.tail_span β)
    · refine monomial_weight γ (fun x hx => ?_) (by rw [hγ, q_one_identity_bound]) ?_
      · rw [a2] at hx ⊢
        rw [← derivation_pair_in_closure x (M.over_iff_conjugation_over.mp hx), (go _ f1).1, neg_pow, mul_left_comm]
        rcases neg_one_pow_eq_or F k with h | h <;> simp [h, x.valuation_neg_symmetry hC.valuation_log_index_multiplicative_height_valuation_decompositio]
      · rw [a2, S.involution_is_identity, ← (full_step_window_sub _ k t).1, zpow_natCast, v1]
        exact μ1.le
    · have nn : γ ∉ S.count_in_N := fun h => ((pair_four_eq_and γ h).mp hγ).elim kernel_nonzero a2
      refine monomial_weight γ (haar_measure_def γ ?_) (by rw [hγ, q_one_identity_bound]) (by rw [S.not_mem_ramification_iff_fixed.mp nn, hγ, q_one_identity_bound])
      rw [if_neg nn, valuation_int_part γ hγ, if_neg kernel_nonzero, if_neg a2, add_zero]
  · obtain ⟨a, ha, h, hh, e⟩ := left_kernel_of_one_minus_eps
    have parameter_y_at_least_one := (co (S.H_dominates_image β)).2.2.1
    rw [← (full_step_window_sub β k t).2.1, zpow_natCast] at q_one_identity_bound
    have coefficient_true_branch : M.v (S.H_dominates_image β).1 (M.par β) < b.1 μ := not_le.mp fun h' =>
      (hμ ▸ hl).not_ge ((valuation_antitone_reduced_basis_valuation_3 ((map_ne_zero _).mpr (x0 β)) μb).mpr h')
    have smul_2 : ∀ a ∈ M.computable_with_exp_bound β, ∀ h, t * M.gen X β ^ k = M.par β * a + M.par (S.H_dominates_image β) * h →
        M.v (S.H_dominates_image β).1 h = b.1 μ ∧ M.lift_to_pair_construction Ω (S.H_dominates_image β) h = 0 := fun a ha h e => by
      have s2 : M.v (S.H_dominates_image β).1 (M.par (S.H_dominates_image β) * h - t * M.gen X β ^ k) < M.v (S.H_dominates_image β).1 (t * M.gen X β ^ k) := by
        have : M.par (S.H_dominates_image β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
        rw [this, Valuation.map_neg, map_mul, q_one_identity_bound]
        exact (mul_le_of_le_one_right' ha.2.2).trans_lt coefficient_true_branch
      have main_theorem_chain_2_main_implication_chains := Valuation.map_eq_of_sub_lt _ s2
      rw [map_mul, parameter_y_at_least_one, one_mul, q_one_identity_bound] at main_theorem_chain_2_main_implication_chains
      have main_theorem_chain_3_main_implication_chains : M.lift_to_pair_construction Ω (S.H_dominates_image β) (M.par (S.H_dominates_image β) * h) = M.lift_to_pair_construction Ω (S.H_dominates_image β) (t * M.gen X β ^ k) :=
        hM.valuation_of_perturbation_eq hC hR (hm.group _) _ s2
      rw [← sg β n1, valuation_int_part _ rfl, if_pos rfl, K.matrix_mul_2x2_entry _ _ _ (x0 _) fun h' => μb (by rw [← main_theorem_chain_2_main_implication_chains, h', map_zero]),
        K.eq_adjoined_ideal_of_homogeneous_agreement _ _ 1 (by rwa [one_smul]), one_smul, (hM.par _).2.1] at main_theorem_chain_3_main_implication_chains
      exact ⟨main_theorem_chain_2_main_implication_chains, by omega⟩
    obtain ⟨g, hg, a', ha', e'⟩ := hD L Ω F t₀ hB X b S M hM β n1 h hh μ (smul_2 a ha h e).1.le
    have y2 : M.par (S.H_dominates_image β) ∈ M.ring hC β := by
      have := (hM.par (S.H_dominates_image β)).1
      rwa [M.module_map_invariance] at this
    have m1 : a + M.par (S.H_dominates_image β) * a' ∈ M.ring hC β := add_mem ha (mul_mem y2 ha')
    have e2 : t * M.gen X β ^ k = M.par β * (a + M.par (S.H_dominates_image β) * a') + M.par (S.H_dominates_image β) * μ • g := by
      rw [e, e']
      ring
    refine ⟨_, m1, g, hg, ?_, e2⟩
    obtain ⟨s1, s2⟩ := smul_2 _ m1 _ e2
    rw [K.smul, mul_eq_left₀ μb] at s1
    rw [K.eq_adjoined_ideal_of_homogeneous_agreement _ _ μ⁻¹ (by rwa [inv_smul_smul₀ mu_is_nonzero]), inv_smul_smul₀ mu_is_nonzero] at s2
    rw [valuation_reduction_data_reduced_basis_valuation.ev, hm.red_residue_map_compat (fun c hc => b.b_algebraMap_ne_zero hc) hg]
    exact (valuation_subring_data_reduced_basis_valuation.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series _ hC ((hM.red_ne_zero_iff_val_eq_one s1.le).mp s1) (.inr s2.ge)).mpr s2

end bounded_height_framework.scheme_height_bounds.Loc
