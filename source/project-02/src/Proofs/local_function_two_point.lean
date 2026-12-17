import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

theorem local_function_determined_by_two_points {ι : Type} {Pl : ι → Type} (o o' : Σ i, Pl i) (ho : o'.1 = o.1) (kernel_nonzero : o' ≠ o) (f : (Σ i, Pl i) → ℤ)
    (fin : {P | f ⟨o.1, P⟩ ≠ 0}.Finite) (sum : ∑ᶠ P, f ⟨o.1, P⟩ = 0)
    (lo : ∀ γ, γ.1 = o.1 → (if γ = o then 1 else if γ = o' then -1 else 0) ≤ f γ) :
    ∀ γ, γ.1 = o.1 → f γ = if γ = o then 1 else if γ = o' then -1 else 0 := by
  obtain ⟨i, Q⟩ := o
  obtain ⟨_, Q'⟩ := o'
  obtain rfl := ho
  rintro ⟨_, P⟩ rfl
  have hq : Q' ≠ Q := fun h => kernel_nonzero (h ▸ rfl)
  let s := fin.toFinset ∪ {Q, Q', P}
  rw [finsum_eq_sum_of_support_subset (s := s) _ fun x hx => by simp [s, Function.mem_support.mp hx]] at sum
  refine ((Finset.sum_eq_sum_iff_of_le (s := s) fun x _ => lo ⟨_, x⟩ rfl).mp ?_ P (by simp [s])).symm
  have : ∀ x, (if x = Q then 1 else if x = Q' then -1 else 0 : ℤ) =
      (if x = Q then 1 else 0) - if x = Q' then 1 else 0 := fun x => by
    by_cases h : x = Q
    · simp [h, hq.symm]
    · simp only [h, if_false]
      split_ifs <;> rfl
  simp only [sum, Sigma.mk.injEq, heq_eq_eq, true_and, this, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [s]

theorem loc_prop_6_holds : loc_prop_6 := by
  intro T hb hI L Ω F _ _ _ _ _ _ t₀ hB X b S M hM hS β hβ hl k t ht left_kernel_of_one_minus_eps h1
  have hC := T.extended_scheme_structure_instance.def_X
  have hR := T.extended_scheme_structure_instance.combined_axioms.mean L Ω t₀ hB
  have hm := T.loc.fill L Ω F t₀ hB X b S M hM
  have K := T.extended_scheme_structure_instance.bounded_module_condition L Ω F b.1 S M.tovaluation_reduction_data_reduced_basis_valuation (T.extended_scheme_structure_instance.valuation_residue_field_2 L Ω t₀ hB b) hM.tocompatible_valuation_axioms
  have full_step_window_sub := T.extended_scheme_structure_instance.form.gen_val_props L Ω F t₀ hB X b S M hM
  have co := T.loc.coord L Ω F t₀ hB X b S M hM
  have color_branch_selection := T.loc.slope_bound_cond L Ω F t₀ hB X b S M hM
  have sk := T.loc.skel L S
  obtain ⟨n1, d1⟩ := Finset.mem_filter.mp hβ
  obtain ⟨f1, f2, -, pair_four_eq_and⟩ := sk.2.2.2.1 β n1 ((sk.2.2.2.2.1 hS β n1).2 hβ).1
  have tt := (pair_four_eq_and _ (S.action_membership_equiv.mpr f1)).mpr (.inr rfl)
  have d0 : S.d (S.H_dominates_image β).1 = 0 := (hS.2 _ (S.action_membership_equiv.mpr n1)).mpr (by rwa [S.involution_is_identity])
  have hO := ((hb L Ω F t₀ hB X b S M hM k).1 t).mp ht
  obtain ⟨⟨forcing_extension_product, -, G2⟩, -⟩ := T.m_condition_existence_2 L Ω F t₀ hB X b S M hM
  have g_at_base : ∀ γ, M.gen X γ ≠ 0 := fun γ h => forcing_extension_product.ne γ (by simp [h])
  have poly_f : construct_germ X M k (S.tail_span β) t ≠ 0 := fun h => by simp [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h1
  have v1 := (hM.red_ne_zero_iff_val_eq_one (hO (S.tail_span β)).2.1).mpr poly_f
  have t0 : t ≠ 0 := fun h => by simp [h] at v1
  have valuation_subring_integral : ∀ γ, t * M.gen X γ ^ k ≠ 0 := fun γ => mul_ne_zero t0 (pow_ne_zero _ (g_at_base γ))
  have haar_measure_def : ∀ γ, 0 ≤ M.lift_to_pair_construction Ω γ (t * M.gen X γ ^ k) +
      if γ ∈ S.count_in_N then M.lift_to_pair_construction Ω (S.H_dominates_image γ) (t * M.gen X γ ^ k) else 0 := fun γ =>
    (M.multiplicity_nonneg hC (valuation_subring_integral γ) (hO γ).1).trans_eq (hM.fiber_weight_equals_sum hC hR hm.group γ (valuation_subring_integral γ))
  have sg : ∀ γ ∈ S.count_in_N, ∀ δ, M.lift_to_pair_construction Ω δ (t * M.gen X (S.H_dominates_image γ) ^ k) = M.lift_to_pair_construction Ω δ (t * M.gen X γ ^ k) :=
    fun γ hγ δ => by
    have c0 : ((-1) ^ k : Ω) ≠ 0 := pow_ne_zero _ (by simp)
    rw [(T.loc.cond_reduced_basis_2 L Ω F t₀ hB X b S M hM γ hγ).1, neg_pow, mul_left_comm, show ((-1) ^ k : F) =
      algebraMap Ω F ((-1) ^ k) by simp, K.matrix_mul_2x2_entry _ _ _ ((map_ne_zero _).mpr c0) (valuation_subring_integral γ), K.has_valuation_shift_embedding _ _ c0, zero_add]
  obtain ⟨valuation_power_algebraic, -, form_preservation_diophantine⟩ := ((T.mul L Ω F t₀ hB X b S M hM).2 _ forcing_extension_product).1 k
  have dg := (T.deg L Ω F t₀ hB X b S M hM _ valuation_power_algebraic).2.1 t t0 (S.H_dominates_image β).1
  simp only [Pi.pow_apply, Pi.inv_apply, zpow_natCast, inv_pow, div_inv_eq_mul] at dg
  refine local_function_determined_by_two_points _ _ tt (fun h => f2 (S.conjugation_injective h)) (fun γ : S.dependent_pair_type => M.lift_to_pair_construction Ω γ (t * M.gen X γ ^ k)) dg.1
    (dg.2.trans ?_) fun γ hγ => ?_
  · have := (form_preservation_diophantine (S.H_dominates_image β).1).2.1
    rw [(G2 _).1, d0, mul_zero] at this
    simpa using this
  split_ifs with a1 a2
  · rw [a1, sg β n1]
    obtain ⟨a, ha, h, hh, e⟩ := left_kernel_of_one_minus_eps
    have s1 := (color_branch_selection _ f1 _ (hO _).1 v1).1
    rw [show (S.tail_span β).2.to_fin_conversion (M.red (S.tail_span β).1 (t * M.gen X (S.tail_span β) ^ k)) = 1 from h1, Int.cast_one, one_mul,
      ← zpow_natCast, (full_step_window_sub _ k t).2.1, tt, ← (full_step_window_sub β k t).2.1, zpow_natCast] at s1
    have x0 : M.par β ≠ 0 := fun h => by simpa [h] using (co β).2.2.1
    have parameter_y_at_least_one := (co (S.H_dominates_image β)).2.2.1
    have h_prime_order : M.v (S.H_dominates_image β).1 (t * M.gen X β ^ k) ≠ 0 := (map_ne_zero _).mpr (valuation_subring_integral β)
    have s2 : M.v (S.H_dominates_image β).1 (M.par (S.H_dominates_image β) * h - t * M.gen X β ^ k) < M.v (S.H_dominates_image β).1 (t * M.gen X β ^ k) := by
      have : M.par (S.H_dominates_image β) * h - t * M.gen X β ^ k = -(M.par β * a) := by rw [e]; ring
      rw [this, Valuation.map_neg, map_mul]
      refine (mul_le_of_le_one_right' ha.2.2).trans_lt (not_le.mp fun h' => ?_)
      exact (s1.trans_lt hl).not_ge ((valuation_antitone_reduced_basis_valuation_3 ((map_ne_zero _).mpr x0) h_prime_order).mpr h')
    have main_theorem_chain_2_main_implication_chains := Valuation.map_eq_of_sub_lt _ s2
    rw [map_mul, parameter_y_at_least_one, one_mul] at main_theorem_chain_2_main_implication_chains
    have h0 : h ≠ 0 := fun h' => h_prime_order (by rw [← main_theorem_chain_2_main_implication_chains, h', map_zero])
    have main_theorem_chain_3_main_implication_chains : M.lift_to_pair_construction Ω (S.H_dominates_image β) (M.par (S.H_dominates_image β) * h) = M.lift_to_pair_construction Ω (S.H_dominates_image β) (t * M.gen X β ^ k) :=
      hM.valuation_of_perturbation_eq hC hR (hm.group _) _ s2
    obtain ⟨c, hc⟩ := K.scale (S.H_dominates_image β).1 h h0
    rw [← main_theorem_chain_3_main_implication_chains, K.matrix_mul_2x2_entry _ _ _ (fun h' => by simp [h'] at parameter_y_at_least_one) h0, K.eq_adjoined_ideal_of_homogeneous_agreement _ _ 1 (by rwa [one_smul]), one_smul,
      (hM.par _).2.1, K.eq_adjoined_ideal_of_homogeneous_agreement _ _ c hc]
    have hypotheses_implication_chain := (color_branch_selection _ (S.action_membership_equiv.mpr n1) (c • h) (fun x hx => by
      rw [Algebra.smul_def]
      simpa using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base c) (hh.1 x (M.over_iff_conjugation_over.mp hx))) hc).1
    rw [K.smul, main_theorem_chain_2_main_implication_chains] at hc
    have c0 : b.1 c ≠ 0 := left_ne_zero_of_mul_eq_one hc
    have e6_weight_finset := congrArg neg_log hc
    have kronecker_delta_index : M.v β.1 h ≠ 0 := (map_ne_zero _).mpr h0
    have e7_weight_finset := (valuation_antitone_reduced_basis_valuation_3 one_ne_zero kronecker_delta_index).mpr hh.2.1
    rw [log_mul_nonneg c0 h_prime_order, valuation_one_eq_zero_reduced_basis_valuation] at e6_weight_finset
    rw [S.involution_is_identity, K.smul, log_mul_nonneg c0 kronecker_delta_index, ((co β).2.2.2 n1).2] at hypotheses_implication_chain
    rw [valuation_one_eq_zero_reduced_basis_valuation] at e7_weight_finset
    have relative_measure_of_cell_submodule := ((co β).2.2.2 n1).1
    have : ((-1 : ℤ) : ℝ) < (S.H_dominates_image β).2.to_fin_conversion (M.red (S.H_dominates_image β).1 (c • h)) :=
      lt_of_mul_lt_mul_right (by push_cast; linarith) relative_measure_of_cell_submodule.le
    have := Int.cast_lt.mp this
    omega
  · have := haar_measure_def (S.tail_span β)
    rw [if_pos f1, K.eq_adjoined_ideal_of_homogeneous_agreement _ _ 1 (by rwa [one_smul]), one_smul,
      show (S.tail_span β).2.to_fin_conversion (M.red (S.tail_span β).1 (t * M.gen X (S.tail_span β) ^ k)) = 1 from h1] at this
    rw [a2, sg _ f1]
    omega
  · have := haar_measure_def γ
    rwa [if_neg fun h => ((pair_four_eq_and γ h).mp hγ).elim a1 a2, add_zero] at this

end bounded_height_framework.scheme_height_bounds.Loc
