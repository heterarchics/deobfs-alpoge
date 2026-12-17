import Proofs.transcendental_derivation_valuation
import Proofs.minimal_regular_valuation
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 IntermediateField
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ]
  [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] [Field L] [Algebra k L] [transcendental_extension_class_derivation_conductor_valuation k L]

theorem exists_linear_form_nonvanishing [Algebra E L] [IsScalarTower k E L] : ∃ T : L →ₗ[E] E, ∀ (v : surjective_valuation_structure k L) (w : L), w ≠ 0 → v.to_fin_conversion w = 0 →
    (∀ v', v' ≠ v → project_2 (IsScalarTower.toAlgHom k E L) v' = project_2 (IsScalarTower.toAlgHom k E L) v → v'.valuation_bound_by_exp w 1) →
      T w ≠ 0 ∧ v.to_fin_conversion (algebraMap E L (T w)) = 0 := by
  classical
  have e0 : Module.finrank E L = rank_in_subset (IsScalarTower.toAlgHom k E L) := Algebra.finrank_eq_of_equiv_equiv
    (IsScalarTower.toAlgHom k E L).equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ conductor_positive_derivation_conductor_valuation _)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  haveI : IsGalois E M := {}
  haveI : transcendental_extension_class_derivation_conductor_valuation k M := by
    obtain ⟨t, h1, -⟩ := transcendental_extension_class_derivation_conductor_valuation.out (k := k) (Φ := E)
    have := (essfinite_type_trdeg_le_one (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, transcendental_degree_one_finite_dim ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact essfinite_type_trdeg_le_one.2
  let ψ : (M ≃ₐ[E] M) → (L →ₐ[k] M) := fun σ =>
    ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k
  have p2 : ∀ σ, (ψ σ).comp (IsScalarTower.toAlgHom k E L) = IsScalarTower.toAlgHom k E M := fun σ =>
    AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes
  refine ⟨Algebra.trace E M ∘ₗ (IsScalarTower.toAlgHom E L M).toLinearMap, fun v w kronecker_delta_index h0 h => ?_⟩
  obtain ⟨c, hc⟩ := v.valuation_shift_to_positive ((regular_iff_valuation_bound v le_rfl).2 h0.ge)
  have c0 : c ≠ 0 := fun e => by
    rw [e, map_zero, sub_zero, v.le_valuation_iff_int kronecker_delta_index] at hc
    omega
  obtain ⟨W, rfl⟩ := valuation_pullback_surjective (ψ 1) v
  have h1 := surjective_valuation_structure.valuation_bound_by_exp.growth_bound_finset_sum (v := W) (s := Finset.univ) (n := 1) (u := fun σ => ψ σ (w - algebraMap k L
      (if project_2 (ψ σ) W = project_2 (ψ 1) W then c else 0))) fun σ _ => (valuation_unit_equiv _ _ _).2 (by
    split_ifs with e
    · rwa [e]
    · rw [map_zero, sub_zero]
      exact h _ e (by rw [← valuation_pullback_comp, ← valuation_pullback_comp, p2, p2]))
  have h2 : ∑ σ, ψ σ w = ψ 1 (algebraMap E L (Algebra.trace E M (algebraMap L M w))) :=
    (trace_eq_sum_automorphisms (K := E) (algebraMap L M w)).symm.trans (AlgHom.congr_fun (p2 1) _).symm
  simp only [map_sub, AlgHom.commutes, Finset.sum_sub_distrib] at h1
  rw [h2, ← map_sum, ← (ψ 1).commutes, ← map_sub, valuation_unit_equiv, ← Finset.sum_filter, Finset.sum_const] at h1
  have h3 : (Finset.univ.filter fun σ => project_2 (ψ σ) W = project_2 (ψ 1) W).card • c ≠ 0 :=
    smul_ne_zero (Finset.card_ne_zero.2 ⟨1, by simp⟩) c0
  change Algebra.trace E M (algebraMap L M w) ≠ 0 ∧ surjective_valuation_structure.to_fin_conversion _ (algebraMap E L (Algebra.trace E M (algebraMap L M w))) = 0
  generalize Algebra.trace E M (algebraMap L M w) = t at h1
  have h4 : ¬ (project_2 (ψ 1) W).valuation_bound_by_exp (algebraMap E L t) 1 := fun e => 
    h3 ((project_2 (ψ 1) W).algebraMap_val_ge_one_iff_eq_zero.1 (by simpa only [sub_sub_cancel] using e.sub_2 h1))
  have h5 := (regular_iff_valuation_bound _ le_rfl).1 (transcendental_derivation_valuation_2.valuation_shift_implies_zero_valuation h1)
  rw [surjective_valuation_structure.le_valuation_iff_general, not_or] at h4
  exact ⟨fun e => h4.1 (by rw [e, map_zero]), by omega⟩

variable {O : surjective_valuation_structure k Φ} {a b x : Φ}
theorem valuation_reduced_set (hb : b ≠ 0) (h : O.valuation_bound_by_exp a (O.to_fin_conversion b)) : ∃ c : k, O.valuation_bound_by_exp (a - c • b) (O.to_fin_conversion b + 1) := by
  obtain ⟨α, hα⟩ := O.valuation_shift_to_positive (u := a * b⁻¹) (by simpa using h.mul (O.at_valuation b⁻¹))
  have h2 := hα.mul (O.at_valuation b)
  rw [sub_mul, inv_mul_cancel_right₀ hb, ← Algebra.smul_def, add_comm] at h2
  exact ⟨α, h2⟩
theorem is_regular_at_valuation_homogeneous_polynomials_3.le (h : is_regular_at_valuation_homogeneous_polynomials_3 O a) : O.to_fin_conversion a ≤ 0 := by_contra fun n => by
  obtain ⟨c, rfl⟩ := h.const (not_le.1 n).le
  simp at n
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem is_regular_at_valuation_homogeneous_polynomials_3.mul (h : is_regular_at_valuation_homogeneous_polynomials_3 O a) (h' : is_regular_at_valuation_homogeneous_polynomials_3 O b) : is_regular_at_valuation_homogeneous_polynomials_3 O (a * b) := fun v fatou_component => (h v fatou_component).mul (h' v fatou_component)
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem is_regular_at_valuation_homogeneous_polynomials_3.pow (h : is_regular_at_valuation_homogeneous_polynomials_3 O a) (n : ℕ) : is_regular_at_valuation_homogeneous_polynomials_3 O (a ^ n) := fun v fatou_component => by simpa using (h v fatou_component).pow n
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k Φ] in
theorem is_minimal_regular_neg.sub_2 (h : is_minimal_regular_neg O x) (c : k) : is_minimal_regular_neg O (x - algebraMap k Φ c) ∧ O.to_fin_conversion (x - algebraMap k Φ c) = O.to_fin_conversion x ∧
    x - algebraMap k Φ c ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.regular_add_scalar one_ne_zero (-c)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  exact ⟨h1, h2, fun e => by simpa [e] using h1.neg⟩
theorem is_minimal_regular_neg.clear (h : is_minimal_regular_neg O x) (u : Φ) : ∃ p, p ≠ 0 ∧ is_regular_at_valuation_homogeneous_polynomials_3 O p ∧ is_regular_at_valuation_homogeneous_polynomials_3 O (p * u) ∧ O.to_fin_conversion x ∣ O.to_fin_conversion p := by
  classical
  choose! c hc using fun v (fatou_component : v ≠ O) => v.valuation_shift_to_positive (h.reg v fatou_component)
  have drop_first_var_aeval := fun v => pow_ne_zero (-v.to_fin_conversion u).toNat (h.sub_2 (c v)).2.2
  have large_exponent_constant : ∀ (s : Finset (surjective_valuation_structure k Φ)), is_regular_at_valuation_homogeneous_polynomials_3 O (∏ v ∈ s, (x - algebraMap k Φ (c v)) ^ (-v.to_fin_conversion u).toNat) := fun s v fatou_component => by
    simpa using surjective_valuation_structure.valuation_bound_by_exp.finset_prod_x (s := s) (n := fun _ => 0) fun w _ => (h.sub_2 (c w)).1.reg.pow _ v fatou_component
  refine ⟨_, Finset.prod_ne_zero_iff.2 fun v _ => drop_first_var_aeval v, large_exponent_constant (nonzero_valuation_set_finite u).toFinset, fun v fatou_component => ?_, ?_⟩
  · by_cases e : v.to_fin_conversion u = 0
    · exact (large_exponent_constant _ v fatou_component).mul ((regular_iff_valuation_bound v le_rfl).2 e.ge)
    rw [← Finset.mul_prod_erase _ _ ((nonzero_valuation_set_finite u).mem_toFinset.2 e)]
    exact ((((hc v fatou_component).pow _).mul (large_exponent_constant _ v fatou_component)).mul (v.at_valuation u)).mono (by omega)
  · rw [O.valuation_finset_prod_eq_sum _ _ fun v _ => drop_first_var_aeval v]
    exact Finset.dvd_sum fun v _ => by rw [O.order_of_power_lower_bound, (h.sub_2 _).2.1]; exact dvd_mul_left _ _
theorem is_minimal_regular_neg.fraction_ring_exists (h : is_minimal_regular_neg O x) {v : surjective_valuation_structure k Φ} (fatou_component : v ≠ O) {u : Φ} (hu : v.valuation_bound_by_exp u 0) :
    ∃ s, s ≠ 0 ∧ v.to_fin_conversion s = 0 ∧ is_regular_at_valuation_homogeneous_polynomials_3 O s ∧ is_regular_at_valuation_homogeneous_polynomials_3 O (u * s) := by
  obtain ⟨b, s, h1, h2, h3, rfl⟩ := v.valuation_fraction_decomposition (O.valuation_nonzero_implies_transcendental h.neg.ne) (h.reg v fatou_component) hu
  have h4 : is_regular_at_valuation_homogeneous_polynomials_3 O s := fun w hw => w.integral_element_preserves_valuation_support (h.reg w hw) h2
  have h5 : ¬ v.valuation_bound_by_exp s 1 := fun e => by simpa [surjective_valuation_structure.le_valuation_iff_general] using e.sub_2 h3
  have reduction_coordinate_height_dichotomy := (regular_iff_valuation_bound v le_rfl).1 (h4 v fatou_component)
  rw [surjective_valuation_structure.le_valuation_iff_general, not_or] at h5
  exact ⟨s, h5.1, by omega, h4, fun w hw => w.integral_element_preserves_valuation_support (h.reg w hw) h1⟩
theorem is_minimal_regular_neg.valuation_prescribed_value_existence (h : is_minimal_regular_neg O x) {v : surjective_valuation_structure k Φ} (fatou_component : v ≠ O) (n : ℕ) (u : Φ) (s : Finset (surjective_valuation_structure k Φ)) :
    ∃ b, b ≠ 0 ∧ is_regular_at_valuation_homogeneous_polynomials_3 O b ∧ v.to_fin_conversion b = n ∧ ∀ w ∈ s, w ≠ O → w ≠ v → w.valuation_bound_by_exp (u * b) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨s, a1, a2, -, a3⟩ := h.fraction_ring_exists fatou_component ((v.at_valuation v.pair_AD_satisfies).mono (by simp))
    exact ⟨_, pow_ne_zero n (mul_ne_zero v.preimage_of_exp_neg_one_ne_zero a1), a3.pow n,
      by simp [v.valuation_mul_eq_add_valuation_log_properties v.preimage_of_exp_neg_one_ne_zero a1, a2], by simp⟩
  | insert w s _ ih =>
    obtain ⟨b, index_three, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := ih
    by_cases e : w ≠ O ∧ w ≠ v
    swap
    · exact ⟨b, index_three, box_power, box_scalar_multiple, Finset.forall_mem_insert _ _ _ |>.2 ⟨fun p q => absurd ⟨p, q⟩ e, card_le_two_pow_threshold⟩⟩
    obtain ⟨t, t1, t2⟩ : ∃ t, v.valuation_bound_by_exp t 0 ∧ ¬ w.valuation_bound_by_exp t 0 := by_contra fun n =>
      e.2 (surjective_valuation_structure.eq_of_le_and_rev_le fun t a => by_contra fun b => n ⟨t, a, b⟩).symm
    obtain ⟨r, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h.fraction_ring_exists fatou_component t1
    have ackermann_bound_by_A : w.valuation_bound_by_exp r 1 := surjective_valuation_structure.valuation_bound_by_exp.val_mul_cancel (m := -1) (a_le_t_minus_invR_times_J_with_Q w e.1) t2
    refine ⟨_, mul_ne_zero index_three (pow_ne_zero (-w.to_fin_conversion (u * b)).toNat a1), box_power.mul (a3.pow _),
      by rw [v.valuation_mul_eq_add_valuation_log_properties index_three (pow_ne_zero _ a1), v.order_of_power_lower_bound, a2, box_scalar_multiple, mul_zero, add_zero], fun z hz p q => ?_⟩
    rw [← mul_assoc]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ((z.at_valuation _).mul (ackermann_bound_by_A.pow _)).mono (by omega)
    · exact (card_le_two_pow_threshold z hz p q).mul (a3.pow _ z p)

theorem is_minimal_regular_neg.derivation_from_valuation (h : is_minimal_regular_neg O x) : ∃ D : Derivation k Φ Φ, D ≠ 0 ∧ O.derivation_from_valuation D = 1 - O.to_fin_conversion x ∧
    ∀ (v : surjective_valuation_structure k Φ) (c : k), v.valuation_bound_by_exp (x - algebraMap k Φ c) 1 → v.derivation_from_valuation D = 1 - v.to_fin_conversion (x - algebraMap k Φ c) := by
  obtain ⟨D, d0, d1⟩ := transcendental_derivation_valuation_2.exists_derivation_normalizing_transcendental (O.valuation_nonzero_implies_transcendental h.neg.ne)
  refine ⟨D, d0, ?_, fun v c e => ?_⟩
  · have := (O.valuation_of_nonzero_derivation_exact d0 h.neg.ne).2
    rw [d1, O.valuation_zero_eq_zero_valuation_log_properties] at this
    omega
  · rw [v.le_valuation_iff_int (h.sub_2 c).2.2] at e
    have := (v.valuation_of_nonzero_derivation_exact d0 (u := x - algebraMap k Φ c) (by omega)).2
    rw [map_sub, d1, D.map_algebraMap, sub_zero, v.valuation_zero_eq_zero_valuation_log_properties] at this
    omega

theorem distance_p1X_2L (h : is_minimal_regular_neg O x) {l : ℕ} (hl : ∀ a, a ≠ 0 → is_regular_at_valuation_homogeneous_polynomials_3 O a → O.to_fin_conversion a ≠ -l) : alg_hom_eval k Φ ≤ 1 - l := by
  classical
  have commutator_defect_with_ab := O.valuation_nonzero_implies_transcendental h.neg.ne
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  haveI := transcendental_extension_finite_dimensional commutator_defect_with_ab
  haveI : transcendental_extension_class_derivation_conductor_valuation k k⟮x⟯ := transcendental_generates_whole_ring (t := AdjoinSimple.gen k x)
    ((transcendental_algebraMap_iff (algebraMap k⟮x⟯ Φ).injective).1 commutator_defect_with_ab) (lift_injective _ (by
      rw [lift_adjoin_simple, lift_top]; rfl))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, O.to_fin_conversion x = -m := ⟨(-O.to_fin_conversion x).toNat, by have := h.neg; omega⟩
  have m0 : 0 < m := by have := h.neg; omega
  haveI : NeZero m := ⟨m0.ne'⟩
  have fr : Module.finrank k⟮x⟯ Φ = m := by
    have := h.reg.frame_sum_formula
    unfold max_fiber_cardinality at this
    omega
  obtain ⟨T, hT⟩ := exists_linear_form_nonvanishing (k := k) (E := k⟮x⟯) (L := Φ)
  obtain ⟨g, hg⟩ : ∃ g : k⟮x⟯, algebraMap _ Φ g = x := ⟨AdjoinSimple.gen k x, rfl⟩
  generalize k⟮x⟯ = F at *
  have ap : ∀ j : ZMod m, ∃ ω, (ω ≠ 0 ∧ is_regular_at_valuation_homogeneous_polynomials_3 O ω ∧ ((O.to_fin_conversion ω : ℤ) : ZMod m) = j) ∧
      ∀ a, a ≠ 0 ∧ is_regular_at_valuation_homogeneous_polynomials_3 O a ∧ ((O.to_fin_conversion a : ℤ) : ZMod m) = j → O.to_fin_conversion a ≤ O.to_fin_conversion ω := fun j => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective j
    obtain ⟨p, p0, -, p1, q, p2⟩ := h.clear (O.pair_AD_satisfies ^ n)
    have u0 := zpow_ne_zero n O.preimage_of_exp_neg_one_ne_zero
    obtain ⟨_, ⟨ω, a, rfl⟩, b⟩ := Int.exists_greatest_of_bdd
      (P := fun r => ∃ a, (a ≠ 0 ∧ is_regular_at_valuation_homogeneous_polynomials_3 O a ∧ ((O.to_fin_conversion a : ℤ) : ZMod m) = n) ∧ O.to_fin_conversion a = r)
      ⟨0, fun _ ⟨_, a, e⟩ => e ▸ a.2.1.le⟩ ⟨_, _, ⟨mul_ne_zero p0 u0, p1, by simp [O.valuation_mul_eq_add_valuation_log_properties p0 u0, p2, hm]⟩, rfl⟩
    exact ⟨ω, a, fun c d => b _ ⟨c, d, rfl⟩⟩
  choose ω period_matrix_col0 period_matrix_col1 using ap
  have sh : ∀ (n : ℤ) j, (n : ZMod m) = j → n ≤ O.to_fin_conversion (ω j) → ∃ r : ℕ, O.to_fin_conversion (x ^ r * ω j) = n := fun n j e le => by
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (e.trans (period_matrix_col0 j).2.2.symm)
    obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (nonneg_of_mul_nonneg_right (hq ▸ sub_nonneg.2 le) (Nat.cast_pos.2 m0))
    exact ⟨r, by rw [O.valuation_mul_eq_add_valuation_log_properties (pow_ne_zero _ x0) (period_matrix_col0 j).1, O.order_of_power_lower_bound, hm]; linarith⟩
  have t1 : ∀ w, w ≠ 0 → ((O.to_fin_conversion w : ℤ) : ZMod m) = 0 → T w ≠ 0 ∧ O.to_fin_conversion (algebraMap F Φ (T w)) = O.to_fin_conversion w := by
    intro w kronecker_delta_index e
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).1 e
    have z0 := zpow_ne_zero r x0
    obtain ⟨a1, a2⟩ := hT O (g ^ r • w) (by rw [Algebra.smul_def, map_zpow₀, hg]; exact mul_ne_zero z0 kronecker_delta_index)
      (by rw [Algebra.smul_def, map_zpow₀, hg, O.valuation_mul_eq_add_valuation_log_properties z0 kronecker_delta_index, O.valuation_pow_int_valuation_log_properties, hm, hr]; ring) fun v fatou_component e => by
        have a := (valuation_composition_at_zero_iff (IsScalarTower.toAlgHom k F Φ) v g).1 (hg.symm ▸ h.reg v fatou_component :  v.valuation_bound_by_exp (algebraMap F Φ g) 0)
        rw [e, ← valuation_composition_at_zero_iff, regular_iff_valuation_bound _ le_rfl] at a
        exact absurd (hg ▸ a : 0 ≤ O.to_fin_conversion x) h.neg.not_ge
    rw [map_smul, smul_eq_mul] at a1 a2
    have a3 := right_ne_zero_of_mul a1
    rw [map_mul, map_zpow₀, hg, O.valuation_mul_eq_add_valuation_log_properties z0 ((map_ne_zero _).2 a3), O.valuation_pow_int_valuation_log_properties, hm] at a2
    exact ⟨a3, by linarith⟩
  obtain ⟨i, hi⟩ : ∃ i, i = ((-l : ℤ) : ZMod m) := ⟨_, rfl⟩
  have key : ∀ u, u ≠ 0 → (∀ j, j ≠ i → T (u * ω j) = 0) →
      T (u * ω i) ≠ 0 ∧ O.to_fin_conversion (algebraMap F Φ (T (u * ω i))) = O.to_fin_conversion u + O.to_fin_conversion (ω i) := fun u u0 e => by
    have a := t1 (u * ω (-(O.to_fin_conversion u : ℤ))) (mul_ne_zero u0 (period_matrix_col0 _).1) (by simp [O.valuation_mul_eq_add_valuation_log_properties u0 (period_matrix_col0 _).1, (period_matrix_col0 _).2.2])
    rwa [O.valuation_mul_eq_add_valuation_log_properties u0 (period_matrix_col0 _).1, show -((O.to_fin_conversion u : ℤ) : ZMod m) = i from by_contra fun n => a.1 (e _ n)] at a
  obtain ⟨u, u0, u1, primrec_snd_unpair⟩ : ∃ u, u ≠ 0 ∧ (∀ j, j ≠ i → T (u * ω j) = 0) ∧ T (u * ω i) = 1 := by
    obtain ⟨u, a, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j : {j // j ≠ i} => T ∘ₗ LinearMap.mulRight F (ω j)) (by simp [fr, m0]))
    have b : ∀ j, j ≠ i → T (u * ω j) = 0 := fun j n => congrFun a ⟨j, n⟩
    have c := (key u u0 b).1
    exact ⟨(T (u * ω i))⁻¹ • u, smul_ne_zero (inv_ne_zero c) u0, fun j n => by rw [smul_mul_assoc, map_smul, b j n, smul_zero],
      by rw [smul_mul_assoc, map_smul, smul_eq_mul, inv_mul_cancel₀ c]⟩
  have witt_vector_generator_root_height_bounds_3_2 := (key u u0 u1).2
  rw [primrec_snd_unpair, map_one, O.valuation_zero_eq_zero_valuation_log_properties] at witt_vector_generator_root_height_bounds_3_2
  have u4 : O.to_fin_conversion (ω i) ≤ -l - m := by
    have a : O.to_fin_conversion (ω i) < -l := by_contra fun n =>
      let ⟨r, e⟩ := sh _ i hi.symm (not_lt.1 n)
      hl _ (mul_ne_zero (pow_ne_zero r x0) (period_matrix_col0 i).1) ((h.reg.pow r).mul (period_matrix_col0 i).2.1) e
    have := Int.le_of_dvd (sub_pos.2 a) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 ((period_matrix_col0 i).2.2.trans hi))
    omega
  have sp : ∀ (N : ℕ) b, is_regular_at_valuation_homogeneous_polynomials_3 O b → O.valuation_bound_by_exp b (1 - N) → is_regular_at_valuation_homogeneous_polynomials_3 O (algebraMap F Φ (T (u * b))) := by
    intro N
    induction N with
    | zero =>
      intro b r e
      rw [(O.le_valuation_iff_general.1 e).resolve_right (by have := r.le; omega), mul_zero, map_zero, map_zero]
      exact fun v _ => v.zero_all _
    | succ N ih =>
      intro b r e
      by_cases e' : O.valuation_bound_by_exp b (1 - N)
      · exact ih b r e'
      rw [surjective_valuation_structure.le_valuation_iff_general, not_or] at e'
      obtain ⟨n, hn⟩ := sh _ _ rfl (period_matrix_col1 _ b ⟨e'.1, r, rfl⟩)
      generalize ((O.to_fin_conversion b : ℤ) : ZMod m) = j at hn
      obtain ⟨c, hc⟩ := valuation_reduced_set (mul_ne_zero (pow_ne_zero n x0) (period_matrix_col0 j).1) (hn ▸ O.at_valuation b)
      have a := ih _ (fun v fatou_component => (r v fatou_component).sub_2 (((h.reg.pow n).mul (period_matrix_col0 j).2.1 v fatou_component).smul c))
        (hc.mono (by rw [O.le_valuation_iff_int e'.1] at e; omega))
      have q : u * b = u * (b - c • (x ^ n * ω j)) + (algebraMap k F c * g ^ n) • (u * ω j) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, hg, ← IsScalarTower.algebraMap_apply]; ring
      rw [q, map_add, map_smul, map_add, smul_eq_mul, map_mul (algebraMap F Φ), map_mul (algebraMap F Φ), map_pow, hg,
        ← IsScalarTower.algebraMap_apply]
      refine fun v fatou_component => (a v fatou_component).add (((v.algebraMap_val_nonneg c).mul (h.reg.pow n v fatou_component)).mul (n := 0) ?_)
      by_cases left_cancel_J_mul_Jprime : j = i
      · rw [left_cancel_J_mul_Jprime, primrec_snd_unpair, map_one]; exact v.one_val_nonneg
      · rw [u1 j left_cancel_J_mul_Jprime, map_zero]; exact v.zero_all _
  obtain ⟨D, d0, d1, d2⟩ := h.derivation_from_valuation
  have loc : ∀ v, v ≠ O → v.derivation_from_valuation D ≤ v.to_fin_conversion u := fun v fatou_component => by_contra fun n => by
    obtain ⟨c, hc⟩ := v.valuation_shift_to_positive (h.reg v fatou_component)
    have p0 := (h.sub_2 c).2.2
    have e : algebraMap F Φ (g - algebraMap k F c) = x - algebraMap k Φ c := by
      rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
    obtain ⟨b, index_three, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := h.valuation_prescribed_value_existence fatou_component (-v.to_fin_conversion (x - algebraMap k Φ c) - v.to_fin_conversion u).toNat u (nonzero_valuation_set_finite u).toFinset
    rw [d2 v c hc] at n
    obtain ⟨a1, a2⟩ := hT v ((g - algebraMap k F c) • (u * b))
      (by rw [Algebra.smul_def, e]; exact mul_ne_zero p0 (mul_ne_zero u0 index_three))
      (by rw [Algebra.smul_def, e, v.valuation_mul_eq_add_valuation_log_properties p0 (mul_ne_zero u0 index_three), v.valuation_mul_eq_add_valuation_log_properties u0 index_three, box_scalar_multiple]; omega) fun w hw q => by
        have a := (valuation_unit_equiv (IsScalarTower.toAlgHom k F Φ) v _).1 (e.symm ▸ hc : v.valuation_bound_by_exp (algebraMap F Φ _) 1)
        rw [← q, ← valuation_unit_equiv] at a
        have a' : w.valuation_bound_by_exp (x - algebraMap k Φ c) 1 := e ▸ a
        have h_world : w ≠ O := fun z => by
          rw [z, O.le_valuation_iff_int p0, (h.sub_2 c).2.1] at a'
          omega
        rw [Algebra.smul_def, e]
        refine a'.mul (n := 0) ?_
        by_cases z : w.to_fin_conversion u = 0
        · exact ((regular_iff_valuation_bound w le_rfl).2 z.ge).mul (box_power w h_world)
        · exact card_le_two_pow_threshold w ((nonzero_valuation_set_finite u).mem_toFinset.2 z) h_world hw
    have a3 := hc.mul (sp (1 - O.to_fin_conversion b).toNat b box_power ((O.at_valuation b).mono (by omega)) v fatou_component)
    rw [← e, ← map_mul, ← smul_eq_mul, ← map_smul T, v.le_valuation_iff_int ((map_ne_zero _).2 a1)] at a3
    omega
  have f1 : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => v.to_fin_conversion u := nonzero_valuation_set_finite u
  have f2 : Function.HasFiniteSupport fun v : surjective_valuation_structure k Φ => if v = O then 1 - (l : ℤ) else 0 :=
    (Set.finite_singleton O).subset fun v fatou_component => by_contra fun n => fatou_component (if_neg n)
  rw [conductor_as_sum_of_valuations d0]
  refine (finsum_le_finsum' (finite_nonzero_derivations_on_valuations D) (f1.add f2) fun v => ?_).trans (le_of_eq ?_)
  · change _ ≤ v.to_fin_conversion u + ite _ _ _
    split_ifs with e
    · rw [e]; omega
    · simpa using loc v e
  · exact (finsum_add_distrib f1 f2).trans (by rw [finsum_val_eq_zero, zero_add, finsum_eq_single _ O fun v fatou_component => if_neg fatou_component, if_pos rfl])

theorem transcendence_degree_equals_two (h : is_minimal_regular_neg O x) (h1 : O.to_fin_conversion x = -1) : alg_hom_eval k Φ = 2 := by
  obtain ⟨D, d0, d1, d2⟩ := h.derivation_from_valuation
  rw [conductor_as_sum_of_valuations d0, finsum_eq_single _ O fun v fatou_component => ?_, d1, h1]
  · rfl
  obtain ⟨c, hc⟩ := v.valuation_shift_to_positive (h.reg v fatou_component)
  obtain ⟨T, t1, t2⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) (x - algebraMap k Φ c)
  rw [(h.sub_2 c).1.reg.frame_sum_formula, (h.sub_2 c).2.1, h1] at t2
  rw [d2 v c hc]
  rw [v.le_valuation_iff_int (h.sub_2 c).2.2] at hc
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 hc)
  omega

end
end height_chain_conjectures.C
