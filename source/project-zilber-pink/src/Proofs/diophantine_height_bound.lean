import Proofs.ramification_valuation_bound
import Proofs.sato_tate_height_bound

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
open NumberField IsDedekindDomain WithZero matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence theta_series_lie_algebra.height_bounds_and_theta_series_approximation theta_series_lie_algebra.height_bounds_and_theta_series_approximation.uniformizer_structure

lemma low {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L))
    (F : Type) [Field F] [NumberField F] [Algebra F L] {p : ℕ} (hp : p.Prime) (pu : (p : 𝓞 L) ∈ u.asIdeal) :
    ∃ f : ℕ, Nat.card (monotone_predicate_le u) ≤ (f + 1) * product_sum_eval u F ∧ (u.under (𝓞 F)).asIdeal ^ f ∣ differentIdeal ℤ (𝓞 F) := by
  have combined_index_type_admissible_pair_data_bundle : Ideal.span {(p : 𝓞 F)} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hp.ne_zero
  have fin := FiniteMultiplicity.of_prime_left (u.under (𝓞 F)).prime combined_index_type_admissible_pair_data_bundle
  have h1 := teichmuller_downward u F _ (fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _))
  have h2 := up u ℚ 1 (I := Ideal.span {(p : 𝓞 ℚ)}) (by
    rw [pow_one, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_comap.2 (by simpa using pu))
  rw [Ideal.map_span, Set.image_singleton, map_natCast] at h1 h2
  have h3 := (le_emultiplicity_of_pow_dvd h2).trans h1
  have : product_sum_eval u ℚ = Nat.card (monotone_predicate_le u) := Nat.card_congr ⟨fun g => ⟨g.1, g.2.1⟩, fun g => ⟨g.1, g.2, g.1.commutes⟩,
    fun _ => rfl, fun _ => rfl⟩
  rw [one_mul, this, Nat.cast_le] at h3
  have : (Ideal.span {(p : ℤ)}).IsMaximal := ((Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hp)).isMaximal (by simpa using hp.ne_zero)
  refine ⟨_ - 1, h3.trans (Nat.mul_le_mul_right _ le_tsub_add), pow_sub_one_dvd_differentIdeal (p := Ideal.span {(p : ℤ)}) ℤ _ _
    (by simpa using hp.ne_zero) ?_⟩
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact pow_multiplicity_dvd _ _

theorem global_height_bound_from_element (A : matrix_quadratic_form_bounds.F.structural_axioms) : global_height_bound_automorphic_transfer_framework := by
  classical
  refine ⟨Real.log 4, fun K k _ _ κ _ ξ T lam hk hT hW => ?_⟩
  obtain ⟨L, _, _, lqlam_eq_j⟩ := exists_galois_extension_of_number_field k
  have : NumberField L := NumberField.of_module_finite ℚ L
  have h_witness_69 : ∀ i, ξ i ∈ k := fun i => hk ▸ le_sup_right (a := K) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have kappa_abs_sum : K ≤ k := hk ▸ le_sup_left
  have image_in_domain : ∀ t, t ∈ T ↔ t ∈ compatible_data K ξ ∧ t ≠ ξ := fun t => by rw [← Finset.mem_coe, hT]; rfl
  let F : T → vector_field_and_frame_conditions := fun t => k ⊔ IntermediateField.adjoin ℚ (Set.range t.1)
  have q_parameter : ∀ t : T, ∀ i, t.1 i ∈ F t := fun t i => le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have symplectic_orbit_axioms_bundle : ∀ t, F t ≤ L := fun t => sup_le lqlam_eq_j (IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨σ, -, e⟩ := ((image_in_domain t).1 t.2).1
    have := (σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes L ⟨ξ i, lqlam_eq_j (h_witness_69 i)⟩
    have e' : t.1 i = _ := (congrFun e i).trans this.symm
    rw [e']; exact Subtype.prop _))
  letI ack_monotone_add : Algebra k L := (IntermediateField.inclusion lqlam_eq_j).toRingHom.toAlgebra
  letI k_le_pred_submodule : Algebra K L := (IntermediateField.inclusion (kappa_abs_sum.trans lqlam_eq_j)).toRingHom.toAlgebra
  letI bound_A_by_F : ∀ t, Algebra (F t) L := fun t => (IntermediateField.inclusion (symplectic_orbit_axioms_bundle t)).toRingHom.toAlgebra
  have h_finite_place_log : ∀ t, NumberField (F t) := fun t =>
    have := FiniteDimensional.of_injective (IntermediateField.inclusion (symplectic_orbit_axioms_bundle t)).toLinearMap 
      (IntermediateField.inclusion_injective (symplectic_orbit_axioms_bundle t))
    NumberField.of_module_finite ℚ _
  have fix : ∀ (g : L ≃ₐ[ℚ] L) (E : vector_field_and_frame_conditions) (s : κ → ℂ) (h : E ⊔ IntermediateField.adjoin ℚ (Set.range s) ≤ L),
      (∀ y : L, y.1 ∈ E → g y = y) → (∀ y : L, y.1 ∈ Set.range s → g y = y) →
      ∀ y : L, y.1 ∈ E ⊔ IntermediateField.adjoin ℚ (Set.range s) → g y = y := fun g E s h h1 h2 y hy => by
    have m : ∀ y : L, y.1 ∈ IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers g)) ↔ g y = y := fun y => by
      rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      exact ⟨fun c => c g (Subgroup.mem_zpowers g), fun c f hf =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ y)).2 c hf⟩
    refine (m y).1 ((sup_le (fun x hx => (m ⟨x, h (le_sup_left (a := E) hx)⟩).2 (h1 _ hx))
      (IntermediateField.adjoin_le_iff.2 fun x hx => (m ⟨x, h (le_sup_right (a := E)
        (IntermediateField.subset_adjoin _ _ hx))⟩).2 (h2 _ hx)) : _ ≤ IntermediateField.lift _) hy)
  choose O hO using fun u : HeightOneSpectrum (𝓞 L) => valuation_subring_comap_exists_valuation_gauss_sum_transcendence (algebraMap L ℂ) (u.valuation L).valuationSubring
  have p_henselian_extension_completeness : ∀ u : HeightOneSpectrum (𝓞 L), (u.valuation L).IsEquiv ((O u).comap (algebraMap L ℂ)).valuation :=
    fun u => hO u ▸ Valuation.isEquiv_valuation_valuationSubring _
  have lt : ∀ (u : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L), (O u).valuation ((x : L) : ℂ) < 1 ↔ x ∈ u.asIdeal := fun u x => by
    rw [← u.valuation_lt_one_iff_mem (K := L), (p_henselian_extension_completeness u).lt_one_iff_lt_one, valuation_lt_one_comap_iff]; rfl
  set D := (differentIdeal ℤ (𝓞 k)).map (algebraMap (𝓞 k) (𝓞 L)) with hD
  have zero_pos_def : D ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  let U := (Ideal.finite_factors zero_pos_def).toFinset
  let S : ∀ t : T, Finset (HeightOneSpectrum (𝓞 (F t))) := fun t =>
    (U.filter fun u => inner_derivation_mod ξ t.1 (O u)).image fun u => u.under (𝓞 (F t))
  set d := Module.finrank ℚ k with hd
  set m := primorial d with hm
  have eval_homogeneous_division_equivalence : D ∣ (Ideal.span {(m : 𝓞 k)} ^ d).map (algebraMap (𝓞 k) (𝓞 L)) *
      ((differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)) * ∏ t : T, (∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L))) := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le zero_pos_def]
    intro e7_structure h_t_2
    by_cases h_divides_2 : e7_structure ∣ D
    swap
    · rw [emultiplicity_eq_zero.mpr h_divides_2]; exact zero_le
    let u : HeightOneSpectrum (𝓞 L) := ⟨e7_structure, (Ideal.prime_iff_isPrime h_t_2.ne_zero).1 h_t_2, h_t_2.ne_zero⟩
    change emultiplicity u.asIdeal _ ≤ emultiplicity u.asIdeal _
    obtain ⟨p, hp, hpP, -⟩ := local_ring_discriminant.P.prime_ideal_contains_rational_prime _ (u.under (𝓞 k)).prime
    by_cases pm : p ∣ m
    · obtain ⟨e, -, h1, h2⟩ := local_ring_discriminant.P.diff_ideal_count_lt_span_count _ (u.under (𝓞 k)).prime p hp hpP
      refine (teichmuller_downward u k (e * d) fun c => h2 ((pow_dvd_pow _ (Nat.le_succ _)).trans c)).trans
        (le_emultiplicity_of_pow_dvd ((up u k _ ?_).mul_right _))
      rw [pow_mul]
      refine pow_dvd_pow_of_dvd (h1.trans ?_) d
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast pm
    have dp : d < p := not_le.1 fun c => pm
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩))
    have pu : (p : 𝓞 L) ∈ u.asIdeal := by simpa using (Ideal.mem_comap.1 hpP : algebraMap (𝓞 k) (𝓞 L) p ∈ u.asIdeal)
    have vp : (O u).valuation (p : ℂ) < 1 := by simpa using (lt u p).2 pu
    obtain ⟨e, h1, h2⟩ := to_witness _ (u.under (𝓞 k)).prime p hp hpP dp
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h2)
    have p_lifts_to_ring := lift (unit_norm_lift A) L u (O u) (p_henselian_extension_completeness u) hp.ne_zero vp
    let symplectic_structure : (L ≃ₐ[ℚ] L) → Prop := fun g => ∀ y : L, y.1 ∈ K → g y = y
    let x : κ → L := fun i => ⟨ξ i, lqlam_eq_j (h_witness_69 i)⟩
    have rho_commutes_with_smul : ∀ g, symplectic_structure g → (∀ i, g (x i) = x i) → ∀ y : L, y.1 ∈ k → g y = y := fun g hg h y hy =>
      fix g K ξ (hk ▸ lqlam_eq_j) hg (by rintro ⟨_, _⟩ ⟨i, rfl⟩; exact h i) y (hk ▸ hy)
    let φ : (L ≃ₐ[ℚ] L) → κ → ℂ := fun g i => g (x i)
    let T' := Finset.univ.filter fun t : T => inner_derivation_mod ξ t.1 (O u)
    have finsupp_of_tuple : product_sum_eval u K ≤ product_sum_eval u k + ∑ t ∈ T', product_sum_eval u (F t) := by
      have sub : (Finset.univ.filter fun g => g ∈ monotone_predicate_le u ∧ ∀ y : K, g (algebraMap K L y) = algebraMap K L y) ⊆
          (Finset.univ.filter fun g => (g ∈ monotone_predicate_le u ∧ symplectic_structure g) ∧ φ g = ξ) ∪
          T'.biUnion fun t => Finset.univ.filter fun g => (g ∈ monotone_predicate_le u ∧ symplectic_structure g) ∧ φ g = t.1 := fun g hg => by
        have hg : g ∈ monotone_predicate_le u ∧ symplectic_structure g := ⟨(Finset.mem_filter.1 hg).2.1, fun y hy => (Finset.mem_filter.1 hg).2.2 ⟨y.1, hy⟩⟩
        by_cases c : φ g = ξ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, c⟩)
        obtain ⟨σ, s1, s2⟩ := p_lifts_to_ring g hg.1
        have e : φ g = fun i => σ (ξ i) := funext fun i => (s2 (x i)).symm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨⟨φ g, (image_in_domain _).2 ⟨⟨σ, fun a ha => (s2 ⟨a, lqlam_eq_j (kappa_abs_sum ha)⟩).trans
          (congrArg Subtype.val (hg.2 _ ha)), e⟩, c⟩⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, σ, s1, e⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg, rfl⟩⟩)
      rw [product_sum_eval, Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (add_le_add ?_
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_))))
      · rw [product_sum_eval, Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_le_card (Finset.monotone_filter_right _ fun g _ h => ⟨h.1.1, fun y =>
          rho_commutes_with_smul g h.1.2 (fun i => Subtype.ext (congrFun h.2 i)) _ y.2⟩)
      rw [product_sum_eval, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rcases (Finset.univ.filter fun g => (g ∈ monotone_predicate_le u ∧ symplectic_structure g) ∧ φ g = t.1).eq_empty_or_nonempty with c | ⟨b, hb⟩
      · rw [c, Finset.card_empty]; exact Nat.zero_le _
      obtain ⟨-, ⟨vanishing_ideal_sum, witt_frobenius_correction_poly⟩, hb⟩ := Finset.mem_filter.1 hb
      refine Finset.card_le_card_of_injOn (fun g => b⁻¹ * g) (fun g hg => ?_) fun _ _ _ _ h => mul_left_cancel h
      obtain ⟨-, ⟨h_nat_sum_eq, unit_inverse_in_group⟩, hg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hg)
      have aI := mul_mem (inv_mem vanishing_ideal_sum) h_nat_sum_eq
      have k_le_pred_submodule : symplectic_structure (b⁻¹ * g) := fun y hy => by
        rw [AlgEquiv.mul_apply, unit_inverse_in_group y hy]; exact (AlgEquiv.symm_apply_eq b).2 (witt_frobenius_correction_poly y hy).symm
      have embed_single_coord : ∀ i, (b⁻¹ * g) (x i) = x i := fun i => by
        rw [AlgEquiv.mul_apply, (Subtype.ext ((congrFun hg i).trans (congrFun hb i).symm) : g (x i) = b (x i)),
          ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, aI, fun y => fix _ k t.1 (symplectic_orbit_axioms_bundle t) (rho_commutes_with_smul _ k_le_pred_submodule embed_single_coord) ?_ _ y.2⟩)
      rintro y ⟨i, hi⟩
      obtain ⟨n, hn⟩ := commutator_is_torsion u hp (by simpa using (u.valuation_lt_one_iff_mem (K := L) p).2 pu) aI vanishing_ideal_sum
      have w : _ = x i := galois_fixes_small_degree_subfield k hp dp hn ⟨ξ i, h_witness_69 i⟩
      have e : y = b (x i) := Subtype.ext (hi.symm.trans (congrFun hb i).symm)
      have w' := congrArg (b * (b⁻¹ * g)) w
      rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply b, embed_single_coord] at w'
      rw [e]; exact w'
    have r := ramification_index_bound u k hp _ h1
    refine (teichmuller_downward u k e h2).trans (le_emultiplicity_of_pow_dvd (Dvd.dvd.mul_left ?_ _))
    obtain ⟨f, f1, f2⟩ := low u K hp pu
    refine (pow_dvd_pow _ (show _ ≤ f * product_sum_eval u K + ∑ t ∈ T', product_sum_eval u (F t) by rw [add_mul] at r f1; omega)).trans ?_
    rw [pow_add]
    refine mul_dvd_mul (up u K f f2) ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun t ht => ?_).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ T'))
    have := up u (F t) 1 (I := ∏ v ∈ S t, v.asIdeal) (by
      rw [pow_one]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 h_divides_2, (Finset.mem_filter.1 ht).2⟩)))
    rwa [one_mul] at this
  have m0 : 0 < m := primorial_pos d
  have nz : ∀ {F : Type} [Field F] [NumberField F] [Algebra F L] {I : Ideal (𝓞 F)}, I ≠ ⊥ →
      (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) : ℝ) ≠ 0 := fun h => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 (Ideal.map_ne_bot_of_ne_bot h)
  have integer_matrix_one : Ideal.span {(m : 𝓞 k)} ^ d ≠ ⊥ := pow_ne_zero _ (Ideal.span_singleton_eq_bot.not.2 (by exact_mod_cast m0.ne'))
  have total_scale : ∀ t, (∏ v ∈ S t, v.asIdeal) ≠ ⊥ := fun t => Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have h1 := map_dvd Ideal.absNorm eval_homogeneous_division_equivalence
  rw [map_mul, map_mul, map_prod] at h1
  have z0 := nz (F := K) (differentIdeal_ne_bot (A := ℤ))
  have power_p_minus_one_in_closure := Finset.prod_ne_zero_iff.2 fun t (_ : t ∈ Finset.univ) => nz (total_scale t)
  have h2 := Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) (nz differentIdeal_ne_bot).symm) (Nat.cast_le.2 (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (mul_ne_zero (by exact_mod_cast nz integer_matrix_one) (mul_ne_zero (by exact_mod_cast z0) (by exact_mod_cast power_p_minus_one_in_closure)))) h1))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Real.log_mul (nz integer_matrix_one) (mul_ne_zero z0 power_p_minus_one_in_closure), Real.log_mul z0 power_p_minus_one_in_closure,
    Real.log_prod fun t _ => nz (total_scale t)] at h2
  have n0 : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have e1 := log_abs_norm_degree_ratio k L (differentIdeal ℤ (𝓞 k))
  rw [NumberField.absNorm_differentIdeal k (𝓞 k), Nat.cast_natAbs, Int.cast_abs] at e1
  have e0 := log_abs_norm_degree_ratio K L (differentIdeal ℤ (𝓞 K))
  rw [NumberField.absNorm_differentIdeal K (𝓞 K), Nat.cast_natAbs, Int.cast_abs] at e0
  have h_nsmul_succ : Real.log (Ideal.absNorm ((differentIdeal ℤ (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 L)))) = normalized_log_discriminant_height_bounds_and_theta_series_approximation K * Module.finrank ℚ L := by
    rw [normalized_log_discriminant_height_bounds_and_theta_series_approximation, div_mul_eq_mul_div, ← e0, mul_div_cancel_right₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne']
  have e2 := log_abs_norm_degree_ratio k L (Ideal.span {(m : 𝓞 k)} ^ d)
  rw [map_pow Ideal.absNorm, Ideal.absNorm_span_singleton, show (m : 𝓞 k) = algebraMap ℤ (𝓞 k) m by simp,
    Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow, map_natCast, ← hd] at e2
  have g_inverse_lipschitz : ∀ t : T, Real.log (Ideal.absNorm ((∏ v ∈ S t, v.asIdeal).map (algebraMap (𝓞 (F t)) (𝓞 L)))) ≤
      lam t * Module.finrank ℚ L := fun t => by
    have w := hW t t.2 (F t) le_sup_left (q_parameter t) (S t) fun v boolean_component_weight => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 boolean_component_weight
      exact ⟨O u, (Finset.mem_filter.1 hu).2, fun a => lt u (algebraMap (𝓞 (F t)) (𝓞 L) a)⟩
    have e := log_abs_norm_degree_ratio (F t) L (∏ v ∈ S t, v.asIdeal)
    rw [map_prod Ideal.absNorm, Nat.cast_prod, Real.log_prod fun v _ => by
      exact_mod_cast Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot] at e
    refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := F t)))
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right w n0.le
  have eventually_property_c_at_top := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => g_inverse_lipschitz t
  rw [← Finset.sum_mul, Finset.sum_coe_sort T lam] at eventually_property_c_at_top
  have lm : Real.log m ≤ Real.log 4 * d := by
    have : (m : ℝ) ≤ 4 ^ d := by exact_mod_cast primorial_le_four_pow d
    have := Real.log_le_log (Nat.cast_pos.2 m0) this
    rwa [Real.log_pow, mul_comm] at this
  rw [h_nsmul_succ] at h2
  rw [normalized_log_discriminant_height_bounds_and_theta_series_approximation, div_le_iff₀ (by linarith)]
  refine le_of_mul_le_mul_right ?_ n0
  rw [← e1, ← hd]
  have := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl (add_le_add le_rfl eventually_property_c_at_top))) (show (0 : ℝ) ≤ d by linarith)
  rw [add_mul, e2] at this
  nlinarith [mul_le_mul_of_nonneg_left lm (show (0 : ℝ) ≤ d * d * Module.finrank ℚ L by positivity)]
end automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
