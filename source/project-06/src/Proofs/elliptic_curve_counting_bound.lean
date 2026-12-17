module
public import Proofs.nonsquare_prime_counting
public import Proofs.elliptic_modular_j_invariant

@[expose] public section

open valuation_height_bounds_3 UpperHalfPlane Matrix Module Real
open scoped MatrixGroups Classical

namespace modular_forms_core.H
noncomputable section

variable {p : ℕ} [Fact p.Prime] {φ : mat2_zmod_p p}

theorem eigenvalue_trace_condition {h : mat2_zmod_p p} {t : ZMod p} (tr : φ.trace = 0) (d : h.det ≠ 0) (e : h * φ = t • φ) : almost_commutes_with_matrix φ h := by
  have a : φ.adjugate = -φ := by
    rw [trace_fin_two] at tr
    simp [matrix_eq_iff_entrywise_eq, adjugate_fin_two, eq_neg_of_add_eq_zero_left tr]
  have b := congrArg (adjugate · * h) e
  simp only [adjugate_mul_distrib, adjugate_smul, a, mul_assoc, adjugate_mul, Fintype.card_fin, mul_smul_one,
    smul_mul_assoc, neg_mul, smul_neg, neg_inj, Nat.add_one_sub_one, pow_one] at b
  exact ⟨t / h.det * t, by rw [mul_smul, ← b, smul_smul, div_mul_cancel₀ _ d, e]⟩

theorem elliptic_curve_invariant_comparison {P Q Q' : dual_pair_separation} {σ σ' : ℂ ≃+* ℂ} {M M' : mat2_zmod_p p} {X X' : int_matrix_2x2} (cm : no_nontrivial_self_pairs P.τ) (n0 : φ ≠ 0)
    (tr : φ.trace = 0) (c : squarefree_det_condition p P.τ) (r : uniform_shift_bound_section_bundle_quotient σ P Q p M) (r' : uniform_shift_bound_section_bundle_quotient σ' P Q' p M') (a : primitive X) (a' : primitive X')
    (b : perm_preserves_agreement_sets X P.τ Q.τ) (b' : perm_preserves_agreement_sets X' P.τ Q'.τ) (t : def_det_divisibility_condition φ (M⁻¹ * subgroup_map p X) X.det)
    (t' : def_det_divisibility_condition φ (M'⁻¹ * subgroup_map p X') X'.det) (e : X'.det = X.det) :
    modular_j_invariant_ratio Q'.τ = modular_j_invariant_ratio Q.τ ∧ (Q'.c₄ = Q.c₄ → Q'.c₆ = Q.c₆ → is_g_invariant_measurable (σ'.trans σ.symm) P.τ φ ∧
      σ'.trans σ.symm P.c₄ = P.c₄ ∧ σ'.trans σ.symm P.c₆ = P.c₆) := by
  have hp := (Fact.out : p.Prime)
  have u := r.2.2.1
  have u' := r'.2.2.1
  rw [e] at t'
  obtain ⟨g, g1, g2⟩ := pair_satisfies hp c (t := ![Q.τ, P.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨σ, sigma_tau_consistency r⟩,
    Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, σ', sigma_tau_consistency r'⟩⟩) (D.adjugate_preserves a) a' (relation_adjugate_swap b) b' (e.trans D.adjugate_det_eq_det_elliptic_equivalence_adjugate.symm) (by
      rw [D.adjugate_det_eq_det_elliptic_equivalence_adjugate]
      rcases t with t | ⟨z, d, d2, k, hk⟩
      · exact .inl t.1
      obtain ⟨-, -, -, k', hk'⟩ := t'.resolve_left (·.1 d)
      refine .inr ⟨d2, ?_⟩
      rw [cast_zmod_mul, reduction_mod_N_preserves_adjugate, ← mul_nonsing_inv_cancel_left M (subgroup_map p X) u, ← mul_nonsing_inv_cancel_left M' (subgroup_map p X') u',
        hk, hk', adjugate_mul_distrib, adjugate_smul, mul_assoc, ← mul_assoc (k' • φ), smul_mul_smul_comm,
        mul_adjugate, z]
      simp)
  replace g2 : Q'.τ = g • Q.τ := g2
  refine ⟨(D.j_invariant_cubed_formula (g2 ▸ sl2z_action_maps_tau g Q.τ) g.2).symm, fun h4 reduction_coordinate_height_dichotomy => ?_⟩
  have x : X' = g.1 * X := smul_right_injective _ b.1.ne' (by
    have := congrArg (· * X) g1
    simpa only [mul_assoc, adjugate_mul, mul_smul_one, D.adjugate_det_eq_det_elliptic_equivalence_adjugate, smul_mul_assoc] using this)
  obtain ⟨R, local_term_lattice_bound, homogeneous_system_transfer, invariant_polynomial_analytic_extension, hR⟩ := exists_equivalent_curve_same_j hp.one_lt r' g2
  obtain rfl := period_pair_extensionality (D.preservation_of_property_under_equivalence cm b) local_term_lattice_bound (homogeneous_system_transfer.trans h4) (invariant_polynomial_analytic_extension.trans reduction_coordinate_height_dichotomy)
  have k := isomorphism_composition (hR p M' hp.one_lt r') (isomorphism_symm r)
  have y : M⁻¹ * (subgroup_map p g.1.adjugate * M') * (M'⁻¹ * subgroup_map p X') = M⁻¹ * subgroup_map p X := by
    rw [mul_assoc, mul_assoc, mul_nonsing_inv_cancel_left _ _ u', ← cast_zmod_mul, x, ← mul_assoc, adjugate_mul, g.2,
      one_smul, one_mul]
  have n : M'⁻¹ * subgroup_map p X' ≠ 0 := fun z => D.implies_mod_l_nonzero (l := p) a' (by
    rw [← mul_nonsing_inv_cancel_left M' (subgroup_map p X') u', z, mul_zero])
  have dt : (M'⁻¹ * subgroup_map p X').det = M'⁻¹.det * X.det := by rw [det_mul, reduction_mod_N_preserves_det, e]
  generalize M⁻¹ * (subgroup_map p g.1.adjugate * M') = h at k y
  generalize M'⁻¹ * subgroup_map p X' = A' at y n dt t'
  obtain ⟨s, hs⟩ : almost_commutes_with_matrix φ h := by
    rcases t with t | ⟨z, d, d2, l, hl⟩
    · have d : A'.det ≠ 0 := dt ▸ mul_ne_zero (isUnit_nonsing_inv_det _ u').ne_zero
        (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 t.1)
      have := t.2.mul ((t'.resolve_right (t.1 ·.2.1)).2.adjugate_2 n0 d)
      rw [← y, mul_assoc, mul_adjugate, mul_smul_one] at this
      exact this.approx_scalar_family d
    · obtain ⟨-, -, -, l', rfl⟩ := t'.resolve_left (·.1 d)
      refine eigenvalue_trace_condition (t := l'⁻¹ * l) tr k.2.2.1.ne_zero ?_
      rw [mul_smul, ← hl, ← y, mul_smul_comm, inv_smul_smul₀ (left_ne_zero_of_smul n)]
  exact ⟨⟨P, P, h, s, rfl, rfl, k, hs⟩, k.1, k.2.1⟩

theorem counting_bound_elliptic (I : pair_compatibility_modular_forms_core) (galois_height_and_weighted_combinations : sum_inverse_fourth_power_bound) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ} {P : dual_pair_separation} {j : K}
    (hj : ι j = modular_j_invariant_ratio P.τ) (st : good_ordinary_point ι P.τ φ) (c : squarefree_det_condition p P.τ) (hd : finrank ℚ K ≤ p)
    (hf : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ is_g_invariant_measurable σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆)
    (σ : (K →+* ℂ) → ℂ ≃+* ℂ) (Q : (K →+* ℂ) → dual_pair_separation) (M : (K →+* ℂ) → mat2_zmod_p p) (X : (K →+* ℂ) → int_matrix_2x2)
    (hσ : ∀ e x, σ e (ι x) = e x) (hr : ∀ e, uniform_shift_bound_section_bundle_quotient (σ e) P (Q e) p (M e))
    (hX : ∀ e, (∀ Y, ¬perm_preserves_agreement_sets Y P.τ (Q e).τ) ∨ primitive (X e) ∧ perm_preserves_agreement_sets (X e) P.τ (Q e).τ) :
    ∑ e, (if perm_preserves_agreement_sets (X e) P.τ (Q e).τ ∧ def_det_divisibility_condition φ ((M e)⁻¹ * subgroup_map p (X e)) (X e).det then
      (sup_value p (X e) : ℝ) ^ (-1 / 4 : ℝ) else 0) ≤ 12 * exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) := by
  have pr : ∀ e Y, perm_preserves_agreement_sets Y P.τ (Q e).τ → primitive (X e) ∧ perm_preserves_agreement_sets (X e) P.τ (Q e).τ := fun e Y h =>
    (hX e).resolve_left (· Y h)
  have j_sigma_mul_epsilon_sigma : ∀ e, modular_j_invariant_ratio (Q e).τ = e j := fun e => by rw [← sigma_tau_consistency (hr e), ← hj, hσ]
  let s := (Finset.univ.filter fun e => perm_preserves_agreement_sets (X e) P.τ (Q e).τ).image fun e => sup_value p (X e)
  have derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden : ∀ Y : int_matrix_2x2, sup_value p Y.adjugate = sup_value p Y := fun Y => by rw [sup_value, sup_value, D.adjugate_det_eq_det_elliptic_equivalence_adjugate]
  have cl : ∀ e e', perm_preserves_agreement_sets (X e) P.τ (Q e).τ → perm_preserves_agreement_sets (X e') P.τ (Q e').τ → Squarefree (sup_value p (X e)) ∧
      sup_value p (X e) * sup_value p (X e') / (sup_value p (X e)).gcd (sup_value p (X e')) ^ 2 ∈ s := fun e e' b b' => by
    obtain ⟨Z, derivation_pair_in_closure, total_scale⟩ := D.exists_relation_with (relation_trans_composition b' (relation_adjugate_swap b))
    obtain ⟨q_bracket_bound, pm_identity⟩ := c ![(Q e).τ, P.τ, (Q e').τ] _ _ Z (Fin.forall_fin_succ.2 ⟨⟨_, sigma_tau_consistency (hr e)⟩,
      Fin.forall_fin_two.2 ⟨⟨.refl _, rfl⟩, _, sigma_tau_consistency (hr e')⟩⟩) (D.adjugate_preserves (pr e _ b).1) (pr e' _ b').1 derivation_pair_in_closure
      (relation_adjugate_swap b) b' total_scale
    rw [derivation_of_cross_ratio_formula_derivation_elliptic_curve_iden] at q_bracket_bound pm_identity
    refine ⟨q_bracket_bound, ?_⟩
    rw [← pm_identity, Nat.mul_div_cancel _ (pow_pos (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero q_bracket_bound.ne_zero)) 2)]
    obtain ⟨Y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := D.move (σ := (σ e).symm) (t' := (Q ((σ e).symm.toRingHom.comp e')).τ) I
      (D.preservation_of_property_under_equivalence st.cm b) total_scale (sigma_tau_consistency (isomorphism_symm (hr e))) (by rw [j_sigma_mul_epsilon_sigma, j_sigma_mul_epsilon_sigma]; rfl)
    obtain ⟨x1, C0prime_lower_bound⟩ := pr _ _ parameter_y_at_least_one
    refine Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, C0prime_lower_bound⟩, ?_⟩
    rw [sup_value, sup_value, ← y2, Int.dvd_antisymm C0prime_lower_bound.1.le parameter_y_at_least_one.1.le (D.det_divisibility_under_equivalence st.cm x1 C0prime_lower_bound parameter_y_at_least_one) (D.det_divisibility_under_equivalence st.cm (h_zero_set_cover derivation_pair_in_closure) parameter_y_at_least_one C0prime_lower_bound)]
  have h1 := galois_height_and_weighted_combinations s (Finset.forall_mem_image.2 fun e he => ⟨(cl e e (Finset.mem_filter.1 he).2
    (Finset.mem_filter.1 he).2).1, Finset.forall_mem_image.2 fun e' coroot_commutes_with_other_e =>
      (cl e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 coroot_commutes_with_other_e).2).2⟩)
  have h2 : s.card ≤ p := Finset.card_image_le.trans ((Finset.card_le_univ _).trans
    ((NumberField.Embeddings.card K ℂ).trans_le hd))
  have h3 : log s.card ≤ log p := by
    rcases Nat.eq_zero_or_pos s.card with z | z
    · simpa [z] using log_natCast_nonneg p
    · exact log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 h2)
  have base_case_implies_step : ∀ (F : Finset (K →+* ℂ)) (D : ℤ), (∀ e ∈ F, (perm_preserves_agreement_sets (X e) P.τ (Q e).τ ∧
      def_det_divisibility_condition φ ((M e)⁻¹ * subgroup_map p (X e)) (X e).det) ∧ (X e).det = D) → F.card ≤ 6 := fun F D h => by
    have k := fun e (he : e ∈ F) e' (coroot_commutes_with_other_e : e' ∈ F) => elliptic_curve_invariant_comparison st.cm st.ne st.tr c (hr e) (hr e')
      (pr _ _ (h e he).1.1).1 (pr _ _ (h e' coroot_commutes_with_other_e).1.1).1 (h e he).1.1 (h e' coroot_commutes_with_other_e).1.1 (h e he).1.2 (h e' coroot_commutes_with_other_e).1.2
      ((h e' coroot_commutes_with_other_e).2.trans (h e he).2.symm)
    rcases F.eq_empty_or_nonempty with rfl | ⟨e₀, h0⟩
    · simp
    refine (Finset.card_le_card_of_injOn (t := (Polynomial.nthRoots 3 (modular_j_invariant_ratio (Q e₀).τ)).toFinset ×ˢ
      (Polynomial.nthRoots 2 (modular_j_invariant_ratio (Q e₀).τ - 1728)).toFinset) (fun e => ((Q e).c₄, (Q e).c₆))
      (fun e he => ?_) fun e' coroot_commutes_with_other_e e he w => ?_).trans ?_
    · rw [← (k e₀ h0 e he).1]
      simp [← j_invariant_cubed_formula, ← j_invariant_minus_1728_formula_sl2z_counting_bounds]
    · ext x
      have := (hf _).2 ((k e he e' coroot_commutes_with_other_e).2 (Prod.ext_iff.1 w).1 (Prod.ext_iff.1 w).2) x
      rwa [RingEquiv.trans_apply, RingEquiv.symm_apply_eq, hσ, hσ] at this
    · rw [Finset.card_product]
      exact Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 _))
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 2 _))
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (t := s) (g := fun e => sup_value p (X e)) fun e he =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2.1⟩)]
  refine (Finset.sum_le_sum (g := fun a : ℕ => 12 * (a : ℝ) ^ (-1 / 4 : ℝ)) fun a _ => ?_).trans ?_
  · rw [Finset.sum_congr rfl (g := fun _ => (a : ℝ) ^ (-1 / 4 : ℝ)) fun e he => by rw [(Finset.mem_filter.1 he).2],
      Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← Finset.card_filter_add_card_filter_not fun e => (p : ℤ) ∣ (X e).det]
    refine mod_cast Nat.add_le_add (base_case_implies_step _ (p * a) fun e he => ?_) (base_case_implies_step _ a fun e he => ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he <;>
      refine ⟨he.1.1, (he.1.1.2.det he.1.1.1.1).trans ?_⟩ <;> simp [he.2, he.1.2]
  · rw [← Finset.mul_sum]
    have := log_natCast_nonneg s.card
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by norm_num)
    gcongr

end
end modular_forms_core.H
