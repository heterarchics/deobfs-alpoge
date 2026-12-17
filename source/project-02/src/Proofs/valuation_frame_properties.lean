import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace prop_chain_to_result

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem valuation_alt_zero_maps_to_zero (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 0 = 0 := by
  have h : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
    unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [valuation_subring_data_reduced_basis_valuation.to_fin_conversion, P.R.zero_mem, h]

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem val_mono_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k F} {m n : ℤ} {a : F} (h : P.upper_tail_sup n a) (hmn : m ≤ n) : P.upper_tail_sup m a :=
  h.imp_right fun h => hmn.trans h

theorem val_neg_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {a : F} (h : P.upper_tail_sup n a) : P.upper_tail_sup n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (by simp) ha, L.trivial_on_base k F P (-1) (by norm_num)]
  simpa using h

theorem val_sub_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {a b : F} (ha : P.upper_tail_sup n a) (hb : P.upper_tail_sup n b) :
    P.upper_tail_sup n (a - b) := by
  rw [sub_eq_add_neg]; exact L.multiplicative_to_additive_valuation k F P n a (-b) ha (val_neg_valuation_algebraic_properties_3 L hb)

theorem zero_algebraMap (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) (c : k) : P.upper_tail_sup 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.trivial_on_base k F P c hc]

theorem val_one_eq (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} {c : k}
    (h : P.upper_tail_sup 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.upper_tail_sup 0 a := by
    have := L.multiplicative_to_additive_valuation k F P 0 _ _ (val_mono_valuation_algebraic_properties_3 h (by norm_num)) (zero_algebraMap L P c)
    simpa using this
  have h2 := val_sub_valuation_algebraic_properties_3 L h (L.val_residue_approx k F P a h0)
  by_contra kernel_nonzero
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr kernel_nonzero
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.trivial_on_base k F P _ hd] at h2; norm_num at h2

theorem valuation_inv_negates (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) : P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := L.valuation_log_index_multiplicative_height_valuation_decompositio k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.to_fin_conversion (1 : F) = 0 := by simpa using L.trivial_on_base k F P 1 one_ne_zero
  omega

theorem frame_D_nonzero_transcendental (L : conjecture_bundle_reduced_basis_valuation) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.exists_derivation_unit k F t ht
  intro h0
  have e := L.derivation_scaling_value k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem valuation_one_implies_transcendental (L : conjecture_bundle_reduced_basis_valuation) {P : valuation_subring_data_reduced_basis_valuation k F} {t : F} (ht : P.to_fin_conversion t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [valuation_alt_zero_maps_to_zero] at ht
  · rw [L.trivial_on_base k F P c hc] at ht; norm_num at ht

theorem higher_order_vanishing (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {t : F} (ht : P.to_fin_conversion t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.basis_enum t i 1 = 0 := by
  have h := (L.partial_sum_coeff_recovery k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem frame_K_nonzero (L : conjecture_bundle_reduced_basis_valuation) (Φ : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.to_fin_conversion (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : alg_closed_char_zero_with_transcendental_ext k F).char_zero_k
  set w := Φ.x - algebraMap k F c with h_w_def_2
  have h_denominator_bound : Φ.D w = 1 := by simp [h_w_def_2, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at h_denominator_bound; simp at h_denominator_bound
  obtain ⟨t, ht⟩ := L.h_val_surjective k F P
  rw [L.frame_k_formula k F Φ P t ht, neg_ne_zero]
  intro h_diff_det
  have h_di_zero := frame_D_nonzero_transcendental L Φ (valuation_one_implies_transcendental L ht)
  have c1 := (L.coeff_nonvanishing k F P t (Φ.D t) ht h_di_zero).2
  rw [h_diff_det] at c1
  have c2 := (L.coeff_nonvanishing k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.h_derivation_coeff_formula k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [h_denominator_bound, h_diff_det, hw, higher_order_vanishing L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have coroot_commutes_with_other_e : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 coroot_commutes_with_other_e) c2 hE.symm

end Key

theorem perm_avoiding_finset_bound (T : Finset dual_algebraic_closure_Q) : ∃ m : ℤ, (m : dual_algebraic_closure_Q) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : dual_algebraic_closure_Q))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem rootSet_mem_map_roots (β : dual_algebraic_closure_Q) : β ∈ ((minpoly ℚ β).aroots dual_algebraic_closure_Q).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem nonzero_beta_nonzero_root {β a : dual_algebraic_closure_Q} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots dual_algebraic_closure_Q).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := dual_algebraic_closure_Q) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ dual_algebraic_closure_Q).injective (by simpa using this)

theorem automorphism_commutes_with_map_hahn_series_coefficient_bounds {β a : dual_algebraic_closure_Q} (F : Type) [Field F] [Algebra F dual_algebraic_closure_Q] (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q)
    (ha : a ∈ ((minpoly ℚ β).aroots dual_algebraic_closure_Q).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots dual_algebraic_closure_Q).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end prop_chain_to_result

theorem prop_chain_to_result : prop_chain_to_diophantine_approximation_main_8_4 := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, coeff_complex_height_bound, hzρ⟩ : ∃ z : K, (∀ c : dual_algebraic_closure_Q, z ≠ algebraMap dual_algebraic_closure_Q K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have cubic_diophantine_bound_for_helper_fn : ∀ i, C.z i ∈ (⊥ : IntermediateField dual_algebraic_closure_Q K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField dual_algebraic_closure_Q K) ≤ ⊥ := by
      rw [← C.half_module.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact cubic_diophantine_bound_for_helper_fn i)
    obtain ⟨x, hx, _⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K).finite_type_integral_finitely_generated
    have hm : x ∈ (⊥ : IntermediateField dual_algebraic_closure_Q K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨norm_quotient_bound, hD0⟩ := L.exists_derivation_unit dual_algebraic_closure_Q K z coeff_complex_height_bound
  let equiv_lift_commute : Frame dual_algebraic_closure_Q K := ⟨z, norm_quotient_bound, hD0⟩
  obtain ⟨lam, is_homogeneous_2⟩ := prop_chain_to_result.perm_avoiding_finset_bound (equiv_lift_commute.K.support.image fun P => P.val z)
  obtain ⟨w, h_w_def_2⟩ : ∃ w : K, w = z - algebraMap dual_algebraic_closure_Q K (lam : dual_algebraic_closure_Q) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => coeff_complex_height_bound lam (sub_eq_zero.mp (h_w_def_2 ▸ h))
  have degree_bound_eq_2 : ∀ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, P.upper_tail_sup (-1) w⁻¹ := by
    intro P
    right
    rw [prop_chain_to_result.valuation_inv_negates L P hw0]
    by_contra h
    have h2 : 2 ≤ P.to_fin_conversion w := by omega
    have hK := prop_chain_to_result.frame_K_nonzero L equiv_lift_commute P (lam : dual_algebraic_closure_Q) h2 (by rw [h_w_def_2])
    apply is_homogeneous_2
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, prop_chain_to_result.val_one_eq L (Or.inr ?_)⟩
    rw [← h_w_def_2]; omega
  have inv_ne_algebra_map : ∀ c : dual_algebraic_closure_Q, w⁻¹ ≠ algebraMap dual_algebraic_closure_Q K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply coeff_complex_height_bound (c⁻¹ + lam)
    have e : w = algebraMap dual_algebraic_closure_Q K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, h_w_def_2]; ring
  obtain ⟨D1, hD1⟩ := L.exists_derivation_unit dual_algebraic_closure_Q K w⁻¹ inv_ne_algebra_map
  let f_power_series : Frame dual_algebraic_closure_Q K := ⟨w⁻¹, D1, hD1⟩
  let T := f_power_series.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, h_mu_bound_2⟩ := prop_chain_to_result.perm_avoiding_finset_bound (T.image Neg.neg)
  let x : K := algebraMap dual_algebraic_closure_Q K (mu : dual_algebraic_closure_Q) + w⁻¹
  have rep_zero_witness : D1 x = 1 := by simp [x, hD1]
  let X : Frame dual_algebraic_closure_Q K := ⟨x, D1, rep_zero_witness⟩
  let B := T.image fun t => (mu : dual_algebraic_closure_Q) + t
  let S : Finset dual_algebraic_closure_Q := B.biUnion (fun β => ((minpoly ℚ β).aroots dual_algebraic_closure_Q).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_add_pow_bound⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine prop_chain_to_result.nonzero_beta_nonzero_root ?_ h_add_pow_bound
      intro h0
      exact h_mu_bound_2 (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have gal_stable : ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_add_pow_bound⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, prop_chain_to_result.automorphism_commutes_with_map_hahn_series_coefficient_bounds F γ h_add_pow_bound⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset dual_algebraic_closure_Q).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → dual_algebraic_closure_Q := fun i => (S.equivFin.symm i : dual_algebraic_closure_Q)
  have b_injective : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have h_lin_indep_9 : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have h_exists_bound : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, degree_2 X + S.card, b,
    ⟨⟨b_injective, hS2, ?_, ?_⟩, ⟨b_injective, fun i => hS0 _ (h_lin_indep_9 i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy y_hyp
    refine h_exists_bound _ ?_
    have h1 : y.upper_tail_sup 0 w⁻¹ := by
      have := prop_chain_to_result.val_sub_valuation_algebraic_properties_3 L hy (prop_chain_to_result.zero_algebraMap L y (mu : dual_algebraic_closure_Q))
      simpa [X, x] using this
    have frame_derivative_formula : y.val X.x = (mu : dual_algebraic_closure_Q) + y.val w⁻¹ := by
      apply prop_chain_to_result.val_one_eq L
      have := L.val_residue_approx dual_algebraic_closure_Q K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr y_hyp, rfl⟩
    rw [frame_derivative_formula]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, prop_chain_to_result.rootSet_mem_map_roots _⟩)
  · intro y
    exact L.multiplicative_to_additive_valuation dual_algebraic_closure_Q K y (-1) _ _
      (prop_chain_to_result.val_mono_valuation_algebraic_properties_3 (prop_chain_to_result.zero_algebraMap L y _) (by norm_num)) (degree_bound_eq_2 y)
  · intro γ i
    obtain ⟨j, hj⟩ := h_exists_bound _ (gal_stable γ _ (h_lin_indep_9 i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, h_w_def_2, map_add, map_sub, map_inv₀, hzρ]

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
