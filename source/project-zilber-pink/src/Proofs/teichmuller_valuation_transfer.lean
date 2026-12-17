import Proofs.valuation_ring_residue_field

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation MvPowerSeries IsLocalRing Matrix
open scoped Classical
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {y y' : T.X} {p : ℕ}

theorem char_p_coefficient_vanishing {F κ : Type} [Field F] [Field κ] (φ : F →+* κ) (q : p.Prime) [CharP κ p] {y : κ} (a : y ^ p ∈ φ.range) (n : y ∉ φ.range)
    (c : Fin p → F) (e : ∑ i, φ (c i) * y ^ i.1 = 0) (i : Fin p) : c i = 0 := by
  let _ := φ.toAlgebra
  have := Fact.mk q
  obtain ⟨b, a⟩ := a
  have d := minpoly.eq_of_irreducible_of_monic (x := y) (X_pow_sub_C_irreducible_of_prime q (a := b) fun z o => n ⟨z, frobenius_inj κ p
    ((map_pow φ z p).symm.trans ((congrArg φ o).trans a))⟩) (by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]; exact a.symm) (Polynomial.monic_X_pow_sub_C b q.ne_zero)
  have l := linearIndependent_pow (K := F) y
  rw [← d, Polynomial.natDegree_X_pow_sub_C] at l
  exact Fintype.linearIndependent_iff.1 l c e i
theorem valuation_close_teichmuller_existence (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (h : m.triplet_structure V y) (h' : m.triplet_structure V y') (e : ∀ a ∈ m.A V ⊤, V.valuation (T.ev y a - T.ev y' a) < 1) :
    ∃ I τ τ', bounded_spectrum_degree m V y I τ ∧ bounded_spectrum_degree m V y' I τ' ∧ ∀ a ∈ m.A V ⊤, theta_function_properties_trace_identities_and_valuation_bounds V (τ a - τ' a) := by
  obtain ⟨I, τ, matrix_entry_bound_conjTranspose⟩ := (nat_log_eval T m V p G y).1 h
  obtain ⟨c, d, u⟩ := matrix_entry_bound_conjTranspose.2.1
  have u' := (V.valuation.map_eq_of_sub_lt (((Valuation.map_sub_swap _ _ _).trans_lt (e _ (monomial_element_in_adic_topology G c I))).trans_eq u.symm)).trans u
  obtain ⟨Θ, t⟩ := coefficient_true_branch T m V p G c d I (kernel_nonzero u).2
  obtain ⟨τ', k, k'⟩ := t.ev y' (kernel_nonzero u').1
  have h_val_ideal_2 : bounded_spectrum_degree m V y' I τ' := ⟨h', ⟨c, d, u'⟩, k⟩
  refine ⟨I, τ, τ', matrix_entry_bound_conjTranspose, h_val_ideal_2, fun a q μ => ?_⟩
  obtain ⟨N, g, r, s⟩ := t.reg a μ
  have := V.valuation.map_sub_lt (e g (s q)) (valuation_mul_lt_one_of_le_lt_valuation_group_identities (e _ (pow_mem (monomial_element_in_adic_topology G c I) N)) (((nat_log_eval T m V p G y').2 I τ' h_val_ideal_2 ⟨a, q⟩).1 μ))
  rwa [← ev_coeff_compat G d (kernel_nonzero u).1 t matrix_entry_bound_conjTranspose.2.2 a μ _ g r, ← k' a μ _ g r, sub_mul, sub_sub_sub_cancel_right, ← mul_sub, map_mul, map_pow, map_pow,
    u, one_pow, one_mul, ← map_sub] at this
theorem denominator_clearing_transfer_structure_and_integral_closure {κ ι : Type} [Field κ] [Fintype ι] {r : m.A V ⊤ →+* κ} (h : divisibility_structure r) (b : ι → κ) :
    ∃ d, r d ≠ 0 ∧ ∀ i, ∃ a, b i * r d = r a := by
  choose a d z e using fun i => uniform_ratio_holds h (b i)
  exact ⟨∏ i, d i, (map_prod r _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => z i), fun i =>
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).elim fun c q => ⟨a i * c, by rw [q, map_mul, ← mul_assoc, e, map_mul]⟩⟩
theorem integral_sum {σ ι : Type} {s : Finset ι} {F : ι → MvPowerSeries σ ℂ} (h : ∀ i ∈ s, theta_function_properties_trace_identities_and_valuation_bounds V (F i)) : theta_function_properties_trace_identities_and_valuation_bounds V (∑ i ∈ s, F i) := fun μ => by
  rw [map_sum]; exact V.valuation.map_sum_lt one_ne_zero fun i q => h i q μ

theorem log_ratio_expr (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (etale_and_subring : subgroup_homomorphism_uniqueness) (gp : existence_of_special_element_valuation_frobenius_approximation) (cn : jacobian_criterion_2) : local_approximation_and_group_action := by
  intro T m _ V p κ _ _ _ r _ G _ R _ cp s g Φ φ A y y' pf fintype_index l e fiber_norm_scaling r1 _ cg h1 h2
  have ad_orthogonality := m.integral_closure_top_le_B (V := V) l.2.1
  have l' : m.OpSubgroupStructure A := ⟨l.1, l.2.1, l.2.2⟩
  obtain ⟨I, τ, τ', c1, c2, u⟩ := valuation_close_teichmuller_existence nat_log_eval G cg.1 cg.2.1 fun a q => cg.2.2 a (ad_orthogonality q)
  obtain ⟨e1, e2⟩ := etale_and_subring T m V p G A l.1 l.2.1 e
  have m1 := ring_hom_compatibility_transfer_structure_and_integral_closure pf c1 h1
  have double_poly_map := ring_hom_compatibility_transfer_structure_and_integral_closure pf c2 h2
  have i_two_ge_one := (nat_log_eval T m V p G y).2 I τ c1
  have matrix_intertwining : ∀ {y τ}, bounded_spectrum_degree m V y I τ → m.triplet_structure V (s • g • y) → ∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ (Φ f)) := fun {y τ} c h f q =>
    ((nat_log_eval T m V p G _).1 h).elim fun I' ⟨τ', c'⟩ => (error_bound_for_injective_evaluation G pf.pb c.2.2.1 c' (fun j => (ring_hom_compatibility_transfer_structure_and_integral_closure pf c h (one_point_measure_def m V j)).1) f).1 (e1 _ _ _ c' f q)
  have h_prob_indep_16 : ∀ f ∈ m.B V A, theta_function_properties_trace_identities_and_valuation_bounds V (τ f - τ' f) := fun f q => by
    let a := fun y τ (c : bounded_spectrum_degree m V y I τ) => ((τ : T.R →+* analytic_path_structure T ℂ).comp (m.B V A).subtype).codRestrict (iterated_lift_data V _)
      fun f => integral_iff_mem_range_map.1 (e1 y I τ c f.1 f.2)
    have k : ∀ F : iterated_lift_data V (Fin (T.n + 1)), IsUnit (residue_ring_hom_on_subring V F) ↔ ¬ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [residue_hom_computes_on_lifted_element, isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      exact ((residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)).not
    have := e2 _ (maximalIdeal _) ((residue_ring_hom_on_subring V).comp (a y τ c1)) ((residue_ring_hom_on_subring V).comp (a y' τ' c2)) (maximalIdeal.isMaximal _).ne_top
      (fun f q => sub_eq_zero.1 ((map_sub (residue_ring_hom_on_subring V) (a y τ c1 f) (a y' τ' c2 f)).symm.trans
        ((iff_exists_scaled (a y τ c1 f - a y' τ' c2 f)).1 (u f.1 q)))) (cg.1.2.imp fun c o => ⟨o.1, fun f z =>
        (k (a y τ c1 f)).2 ((congrArg V.valuation ((c1.2.2.1 f.1).trans (congrArg (T.ev y) z))).trans o.2).not_lt⟩) fun f o => (k (a y τ c1 f - a y' τ' c2 f)).1
          ((congrArg IsUnit (map_sub (residue_ring_hom_on_subring V) _ _)).mpr o) ((congrArg V.valuation ((map_sub constantCoeff (τ f.1) (τ' f.1)).trans
            (congrArg₂ (· - ·) (c1.2.2.1 _) (c2.2.2.1 _)))).trans_lt (cg.2.2 _ f.2))
    exact (iff_exists_scaled (a y τ c1 ⟨f, q⟩ - a y' τ' c2 ⟨f, q⟩)).2 ((map_sub _ _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun this _)))
  have h_cost_structure_4 : ∀ c : m.A V ⊤, theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ c.1) - τ' (Φ c.1)) := fun c => by
    obtain ⟨a, b, z, q⟩ := uniform_ratio_holds R (φ (r c))
    refine ((strong_pred_mul_iff (subst_preserves_integrality (m1 c).1 (double_poly_map c).1) (i_two_ge_one b).1).1 ?_).resolve_right fun o => z ((R.1 b).2 ((i_two_ge_one b).2.1 o))
    convert strong_pred_sub (strong_pred_add (strong_pred_sub ((m1 c).2 a b q) ((double_poly_map c).2 a b q)) (u _ a.2)) (strong_pred_mul_left (u _ b.2) (double_poly_map c).1) using 1
    simp only [map_sub, map_mul]
    ring
  obtain ⟨K, π, t, relation_monotone_zero_level, h_mu_property⟩ := G.2
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := gp T m V p G y I τ c1
  have st : ∀ f ∈ m.B V A, theta_function_properties_trace_identities_and_valuation_bounds V (τ f) → ∀ γ ∈ m.Γ, theta_function_properties_trace_identities_and_valuation_bounds V (τ (T.ρ γ f)) := fun f q o γ a => (w_of_WEx_identity _ (e1 _ _ _ c1 _ (l'.lift_matrix_invariance V a q))).2.1
    (ext_iota_commutes (T.ρ γ).toRingEquiv f ▸ (cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one w _ _).1 (cn T m V K π t p G.1 relation_monotone_zero_level h_mu_property cp A l.1 l.2.1 e w _ w_of_EE_identity (w_of_EE_identity.preimage_2 a) f q
      ((w_of_WEx_identity f (e1 _ _ _ c1 f q)).2.2 o)))
  have := m.quotient_Galois_finite l.1
  have := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  have := (CharP.charP_iff_prime_eq_zero G.1).2 ((map_natCast r p).symm.trans ((R.1 _).2 h_mu_property.p_in))
  obtain ⟨ε, s1, s2, cancellation_mod_three⟩ := existence_unit_valuation_one G l e cg.1 r1
  obtain ⟨a₀, n⟩ : ∃ a, r a ∉ φ.range := not_forall.1 fun o => pf.ins.2 fun b => (R.2 b).elim fun a ⟨a', q⟩ =>
    q ▸ φ.fieldRange.div_mem (o a) (o a')
  obtain ⟨x, hx⟩ : ∃ x : m.quotient_Galois_by_subgroup A × Fin p → T.R, ∀ j, x j = a₀.1 ^ j.2.1 * T.ρ j.1.out.1 ε := ⟨_, fun _ => rfl⟩
  have hx_lower_bound : ∀ j, x j ∈ m.B V A := fun j => hx j ▸ mul_mem (pow_mem (ad_orthogonality a₀.2) _) (l'.lift_matrix_invariance V j.1.out.2 s1)
  have ind : ∀ c : m.quotient_Galois_by_subgroup A × Fin p → m.A V ⊤, theta_function_properties_trace_identities_and_valuation_bounds V (τ (∑ j, Φ (c j).1 * x j)) → ∀ j, c j ∈ m.closure_transfer_across_spans V ⊤ := fun c o j => by
    obtain ⟨b, z, q⟩ := denominator_clearing_transfer_structure_and_integral_closure R fun j => φ (r (c j))
    choose a q using q
    have o : theta_function_properties_trace_identities_and_valuation_bounds V (τ (∑ j, (a j).1 * x j)) := by
      convert strong_pred_sub (strong_pred_mul_left o (i_two_ge_one b).1) (integral_sum fun j (_ : j ∈ Finset.univ) => strong_pred_mul_left ((m1 _).2 _ b (q j)) (e1 _ _ _ c1 _ (hx_lower_bound j))) using 1
      simp only [map_sum, map_mul, map_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    let M : Matrix (m.quotient_Galois_by_subgroup A) (m.quotient_Galois_by_subgroup A) (iterated_lift_data V _) := fun i j => ⟨_, integral_iff_mem_range_map.1 (e1 _ _ _ c1 _ (l'.lift_matrix_invariance V (i.out⁻¹ * j.out).2 s1))⟩
    let d : m.quotient_Galois_by_subgroup A → iterated_lift_data V _ := fun j => ⟨_, integral_iff_mem_range_map.1 (i_two_ge_one (∑ i, a (j, i) * a₀ ^ i.1)).1⟩
    have k : ∀ F : iterated_lift_data V (Fin (T.n + 1)), constantCoeff (residue_ring_hom_on_subring V F) = 0 ↔ V.valuation (constantCoeff F.1) < 1 := by
      rintro ⟨_, F, rfl⟩
      rw [residue_hom_computes_on_lifted_element]
      exact (residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
    have := congrFun (eq_zero_of_mulVec_eq_zero (M := M.map (residue_ring_hom_on_subring V)) (v := residue_ring_hom_on_subring V ∘ d) (fun z => by
      have := congrArg constantCoeff z
      rw [RingHom.map_det, ← IsDiag.diagonal_diag (A := RingHom.mapMatrix _ _) fun i j n => (k (M i j)).2 (c1.2.2.1 _ ▸ cancellation_mod_three _
        (i.out⁻¹ * j.out).2 fun o => n (Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 o))), det_diagonal, map_zero] at this
      obtain ⟨i, -, o⟩ := Finset.prod_eq_zero_iff.1 this
      exact ((k (M i i)).1 o).ne (by simpa [M, c1.2.2.1] using s2)) (funext fun i => ((residue_ring_hom_on_subring V).map_mulVec M d i).symm.trans ((iff_exists_scaled _).1 (by
        convert st _ (sum_mem fun j _ => mul_mem (ad_orthogonality (a j).2) (hx_lower_bound j)) o _ i.out⁻¹.2 using 1
        simp only [mulVec, dotProduct, M, d, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Fintype.sum_prod_type,
          map_sum, map_mul, map_pow, hx, m.integral_closure_K_mem_Galois (a _).2 _ i.out⁻¹.2, m.integral_closure_K_mem_Galois a₀.2 _ i.out⁻¹.2, Finset.mul_sum, AlgEquiv.mul_apply]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring)))) j.1
    have := (R.1 _).2 ((i_two_ge_one _).2.1 ((iff_exists_scaled (d j.1)).2 this))
    simp only [map_sum, map_mul, map_pow, ← q, mul_right_comm _ (r b), ← Finset.sum_mul] at this
    exact (R.1 _).1 (char_p_coefficient_vanishing φ G.1 (pf.ins.1 _) n (fun i => r (c (j.1, i))) ((mul_eq_zero.1 this).resolve_right z) j.2)
  refine ⟨h1, h2, fun f q => by_contra fun ne => ?_⟩
  have fx : ∀ j, Φ.symm (x j) ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g⁻¹ A) := fun j a o => Φ.injective (by
    rw [rho_equivariance pf.pb, Φ.apply_symm_apply, (m.mem_B_iff_mem_Galois_and_integral.1 (hx_lower_bound j)).1 _ (by simpa using o.2)])
  have n0 := m.op.2 A l.1
  obtain ⟨c, z, j, o⟩ := linear_dependence_low_rel_index G ((T.up _ m.op.1).2.1 _ ((T.up _ ((T.up _ l.1).2.2 g)).1 (matrix_conjugate g⁻¹ A) (by
    rintro _ ⟨a, o, rfl⟩; simpa [mul_assoc] using o))) (Sum.elim (fun j => Φ.symm (x j)) fun j => Φ.symm (x j) * f)
    (Sum.rec fx fun j => (symplectic_structure _).mul_mem (fx j) fun a o => (m.mem_B_iff_mem_Galois_and_integral.1 q).1 a (by
      simpa [mul_assoc] using fiber_norm_scaling _ o.2 (by simpa [mul_assoc] using o.1))) (by
    have k : (matrix_conjugate g⁻¹ A).relIndex (matrix_conjugate g⁻¹ m.Γ) = A.relIndex m.Γ := by
      rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective (MulEquiv.surjective _)]
    rw [Subgroup.inf_relIndex_left, ← inf_of_le_left (show matrix_conjugate g⁻¹ A ≤ matrix_conjugate g⁻¹ m.Γ from Subgroup.comap_mono l.2.1), ← Subgroup.relIndex_inf_mul_relIndex,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← mul_add]
    exact (Nat.mul_le_mul ((Subgroup.relIndex_le_of_le_right inf_le_left (k.trans_ne n0)).trans k.le) fintype_index).trans_lt
      (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left G.1.one_lt p) (Nat.pos_of_ne_zero n0)))
  have z := congrArg Φ z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_mul, Φ.apply_symm_apply, map_zero, ← mul_assoc,
    ← Finset.sum_mul] at z
  have k : ∀ c : m.quotient_Galois_by_subgroup A × Fin p → m.A V ⊤, lifting_data_pade_approximation_main V (τ (∑ j, Φ (c j).1 * x j)) ∧ theta_function_properties_trace_identities_and_valuation_bounds V (τ (∑ j, Φ (c j).1 * x j) - τ' (∑ j, Φ (c j).1 * x j)) :=
    fun c => by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib]
      exact ⟨integral_iff_mem_range_map.2 (sum_mem fun j _ => integral_iff_mem_range_map.1 (valuation_subring_mul_closed (m1 _).1 (e1 _ _ _ c1 _ (hx_lower_bound j)))), integral_sum fun j _ => by
        convert strong_pred_add (strong_pred_mul_left (h_cost_structure_4 (c j)) (e1 _ _ _ c1 _ (hx_lower_bound j))) (strong_pred_mul_left (h_prob_indep_16 _ (hx_lower_bound j)) (double_poly_map (c j)).1) using 1
        ring⟩
  obtain ⟨-, matrix_right_inverse⟩ := k fun j => c (.inl j)
  obtain ⟨matrix_left_inverse, unit_shift_lemma⟩ := k fun j => c (.inr j)
  have inv_gamma_mul_eq_one := ind fun j => c (.inl j)
  have iterate_three_eq_compose := ind fun j => c (.inr j)
  rw [eq_neg_of_add_eq_zero_left z, ← mul_neg, ← map_neg] at matrix_right_inverse inv_gamma_mul_eq_one
  generalize ∑ j, Φ (c (.inr j)).1 * x j = Q at matrix_right_inverse matrix_left_inverse unit_shift_lemma inv_gamma_mul_eq_one iterate_three_eq_compose
  have := ((strong_pred_mul_iff matrix_left_inverse (subst_preserves_integrality (matrix_intertwining c2 h2 f q) (matrix_intertwining c1 h1 f q))).1 (by
    convert strong_pred_add matrix_right_inverse (strong_pred_mul_left unit_shift_lemma (matrix_intertwining c2 h2 f q)) using 1
    simp only [map_mul, map_neg]
    ring)).resolve_right fun o => ne (by
      rw [Valuation.map_sub_swap, ← pf.pb, ← pf.pb, ← c1.2.2.1, ← c2.2.2.1]; exact o 0)
  exact o (Sum.rec (inv_gamma_mul_eq_one ((map_mul τ _ _).symm ▸ strong_pred_mul_left this (matrix_intertwining c1 h1 _ (neg_mem q)))) (iterate_three_eq_compose this) j)

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
