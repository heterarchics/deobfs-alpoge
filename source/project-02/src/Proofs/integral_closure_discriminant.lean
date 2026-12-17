import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_result_prop_implication_l

open Polynomial IntermediateField

theorem discr_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    {h : R[X]} (hh : h.Monic) : (h.map φ).discr = φ h.discr := by
  by_cases h0 : h.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hh h0, Polynomial.map_one,
      show (1 : S[X]) = C 1 from C_1.symm, show (1 : R[X]) = C 1 from C_1.symm, discr_C,
      discr_C, map_one]
  · have hpos : 0 < h.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)
    have total_coeff_degree : (h.map φ).natDegree = h.natDegree := hh.natDegree_map φ
    have h_diag_im_lower_bound : 0 < (h.map φ).degree := natDegree_pos_iff_degree_pos.mp (by omega)
    have e1 := resultant_deriv hpos
    have e2 := resultant_deriv h_diag_im_lower_bound
    rw [derivative_map, total_coeff_degree, resultant_map_map, e1, (hh.map φ).leadingCoeff,
      hh.leadingCoeff] at e2
    simp only [map_mul, map_pow, map_neg, map_one, mul_one] at e2
    have hu : IsUnit ((-1 : S) ^ (h.natDegree * (h.natDegree - 1) / 2)) :=
      isUnit_one.neg.pow _
    exact (hu.mul_left_cancel e2).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem monic_divisibility_preserved_under_map (O : ValuationSubring F) {h p : O[X]} (hh : h.Monic) :
    h ∣ p ↔ h.map (algebraMap O F) ∣ p.map (algebraMap O F) := by
  rw [← modByMonic_eq_zero_iff_dvd hh, ← modByMonic_eq_zero_iff_dvd (hh.map _),
    ← map_modByMonic _ hh, Polynomial.map_eq_zero_iff (IsFractionRing.injective O F)]

theorem integral_closure_characterization_integral_closure_discriminant_valuation (h_one_le_max : formally_unramified_iff_discriminant_unit) (O : ValuationSubring F) (T : Set (ValuationSubring K))
    {y : K} (hy : Transcendental F y) {g : F[X]} (hg : g.Monic)
    (hT : ∀ p : F[X], g ∣ p ↔ ∀ P ∈ T, P.valuation (aeval y p) < 1) :
    has_formally_unramified_quotient_modulo_ideal (Algebra.adjoin O {y}) T ↔
      ∃ h : O[X], h.Monic ∧ h.map (algebraMap O F) = g ∧ IsUnit h.discr := by
  have hinj : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have h_key_input : Transcendental O y := fun H => hy (H.extendScalars hinj)
  obtain ⟨e, he⟩ : ∃ e : O[X] ≃ₐ[O] Algebra.adjoin O {y},
      ∀ p : O[X], ((e p : Algebra.adjoin O {y}) : K) = aeval y (p.map (algebraMap O F)) :=
    ⟨algEquivOfTranscendental O y h_key_input, fun p => by
      rw [aeval_map_algebraMap, algEquivOfTranscendental_apply, aeval_subalgebra_coe]⟩
  have key : ∀ (J : Ideal (Algebra.adjoin O {y})),
      (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        ∀ p : O[X], e p ∈ J ↔ g ∣ p.map (algebraMap O F) := by
    intro J left_kernel_of_one_minus_eps p
    rw [left_kernel_of_one_minus_eps, hT, he]
  have quot : ∀ (h : O[X]) (J : Ideal (Algebra.adjoin O {y})), h.Monic →
      h.map (algebraMap O F) = g → (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) →
        J = Ideal.map e (Ideal.span {h}) := by
    intro h J hh h_log_height_bound_18 left_kernel_of_one_minus_eps
    have hc : Ideal.comap e J = Ideal.span {h} := by
      ext p
      rw [Ideal.mem_comap, key J left_kernel_of_one_minus_eps, Ideal.mem_span_singleton, monic_divisibility_preserved_under_map O hh, h_log_height_bound_18]
    rw [← hc, Ideal.map_comap_of_surjective _ e.surjective]
  constructor
  · rintro ⟨J, left_kernel_of_one_minus_eps, hfin, h_product_bound_7⟩
    obtain ⟨q, hq, zero_character_bounded_denominator⟩ : ∃ q : O[X], q.Monic ∧ e q ∈ J := by
      have hint := Algebra.IsIntegral.of_finite O (Algebra.adjoin O {y} ⧸ J)
      obtain ⟨q, hq, zero_character_bounded_denominator⟩ :=
        hint.isIntegral (((Ideal.Quotient.mkₐ O J).comp (e : O[X] →ₐ[O] _)) Polynomial.X)
      refine ⟨q, hq, ?_⟩
      rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, aeval_X_left_apply] at zero_character_bounded_denominator
      exact Ideal.Quotient.eq_zero_iff_mem.mp zero_character_bounded_denominator
    have hdvd : g ∣ q.map (algebraMap O F) := (key J left_kernel_of_one_minus_eps q).mp zero_character_bounded_denominator
    obtain ⟨h, hh⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F hq hdvd
    rw [hg.leadingCoeff, C_1, mul_one] at hh
    have monic_proof : h.Monic := monic_of_injective hinj (hh ▸ hg)
    refine ⟨h, monic_proof, hh, ?_⟩
    have root_of_unity_map : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ J :=
      Ideal.quotientEquivAlg _ _ e (quot h J monic_proof hh left_kernel_of_one_minus_eps)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) :=
      Algebra.FormallyUnramified.of_equiv root_of_unity_map.symm
    exact (h_one_le_max O h monic_proof).mp this
  · rintro ⟨h, monic_proof, h_log_height_bound_18, hdisc⟩
    have left_kernel_of_one_minus_eps : ∀ f, f ∈ Ideal.comap (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) ↔
        ∀ P ∈ T, P.valuation f.1 < 1 := by
      intro f
      rw [Ideal.mem_comap, Ideal.mem_span_singleton, monic_divisibility_preserved_under_map O monic_proof, h_log_height_bound_18, hT, ← he]
      simp
    have root_of_unity_map : AdjoinRoot h ≃ₐ[O] Algebra.adjoin O {y} ⧸ Ideal.comap
        (e.symm : Algebra.adjoin O {y} →ₐ[O] O[X]) (Ideal.span {h}) :=
      Ideal.quotientEquivAlg _ _ e (quot h _ monic_proof h_log_height_bound_18 left_kernel_of_one_minus_eps)
    have : Algebra.FormallyUnramified O (AdjoinRoot h) := (h_one_le_max O h monic_proof).mpr hdisc
    have : Module.Finite O (AdjoinRoot h) := monic_proof.finite_adjoinRoot
    exact ⟨_, left_kernel_of_one_minus_eps, Module.Finite.equiv root_of_unity_map.toLinearEquiv, Algebra.FormallyUnramified.of_equiv root_of_unity_map⟩

theorem shift {T : Set (ValuationSubring K)} {u y : K} {a b c : F} (ha : a ≠ 0) (hc : c ≠ 0)
    (huy : u = algebraMap F K a * y + algebraMap F K b) {f : F[X]}
    (hT : ∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) :
    ∀ p : F[X], C c * f.comp (C a * Polynomial.X + C b) ∣ p ↔
      ∀ P ∈ T, P.valuation (aeval y p) < 1 := by
  have h1 : (C a * Polynomial.X + C b).comp (C a⁻¹ * (Polynomial.X - C b)) = Polynomial.X := by
    simp only [add_comp, mul_comp, C_comp, X_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul, sub_add_cancel]
  have h2 : (C a⁻¹ * (Polynomial.X - C b)).comp (C a * Polynomial.X + C b) = Polynomial.X := by
    simp only [mul_comp, sub_comp, C_comp, X_comp]
    rw [add_sub_cancel_right, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  obtain ⟨σ, hσ⟩ : ∃ σ : F[X] ≃ₐ[F] F[X], ∀ q, σ q = q.comp (C a * Polynomial.X + C b) :=
    ⟨algEquivOfCompEqX _ _ h1 h2, fun q => by rw [algEquivOfCompEqX_apply, comp_eq_aeval]⟩
  have hy : aeval u (C a⁻¹ * (Polynomial.X - C b)) = y := by
    simp only [map_mul, map_sub, aeval_C, aeval_X, huy]
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  intro p
  have hp : p = σ (p.comp (C a⁻¹ * (Polynomial.X - C b))) := by
    rw [hσ, comp_assoc, h2, comp_X]
  rw [(isUnit_C.mpr (Ne.isUnit hc)).mul_left_dvd, ← hσ]
  conv_lhs => rw [hp]
  rw [map_dvd_iff, hT, aeval_comp, hy]

end main_result_prop_implication_l

namespace main_result_prop_implication_l

open Polynomial IntermediateField
open scoped LaurentSeries

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem coeff_int_mul_smul (r : F) (x : F⸨X⸩) (n : ℤ) :
    (algebraMap F F⸨X⸩ r * x).coeff n = r * x.coeff n := by
  rw [integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.coeff_single_zero_mul]

theorem witt_bilinear_form [NumberField F] (hB : extended_structure_field_extension_valuation) (gamma_reduced_eq : perfect_field_valuation_transfer) {j : K →ₐ[F] F⸨X⸩}
    (hg : transcendental_growth_condition F K 0) (ht : ∃ t, (j t).order = 1) {u y : K} (hu : F⟮u⟯ = ⊤)
    (h_j_comp_u : (j u).order < 0) (hy : F⟮y⟯ = ⊤) (h_im_le_flatness : (j y).order < 0) :
    ∃ a b : F, a ≠ 0 ∧ u = algebraMap F K a * y + algebraMap F K b := by
  obtain ⟨height_bounded_of_strict, hu1⟩ := ((gamma_reduced_eq F K).2 j hg ht).2 u hu h_j_comp_u
  obtain ⟨h_y_ge_o, hy1⟩ := ((gamma_reduced_eq F K).2 j hg ht).2 y hy h_im_le_flatness
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_j_comp_u; exact lt_irrefl _ h_j_comp_u
  have hy0 : j y ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_im_le_flatness; exact lt_irrefl _ h_im_le_flatness
  have hβ : (j u).coeff (-1) ≠ 0 := by simpa [hu1] using HahnSeries.coeff_order_eq_zero.not.mpr hu0
  have hα : (j y).coeff (-1) ≠ 0 := by simpa [hy1] using HahnSeries.coeff_order_eq_zero.not.mpr hy0
  obtain ⟨a, a_norm_sq⟩ : ∃ a, a = (j u).coeff (-1) / (j y).coeff (-1) := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [a_norm_sq]; exact div_ne_zero hβ hα
  obtain ⟨z, hz⟩ : ∃ z, z = u - algebraMap F K a * y := ⟨_, rfl⟩
  have eval2_eq_upper_half : j z = j u - algebraMap F F⸨X⸩ a * j y := by
    rw [hz, map_sub, map_mul, AlgHom.commutes]
  have h_cross_block : 0 ≤ (j z).order := by
    by_cases norm_nonneg_z : j z = 0
    · rw [norm_nonneg_z, HahnSeries.order_zero]
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ : ∃ n, (j z).order = n := ⟨_, rfl⟩
    have hc := HahnSeries.coeff_order_eq_zero.not.mpr norm_nonneg_z
    rw [hn, eval2_eq_upper_half, HahnSeries.coeff_sub, coeff_int_mul_smul] at hc
    rw [hn] at hneg
    apply hc
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with hl | he
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by rw [hu1]; exact hl),
        HahnSeries.coeff_eq_zero_of_lt_order (by rw [hy1]; exact hl), mul_zero, sub_zero]
    · rw [he, a_norm_sq, div_mul_cancel₀ _ hα, sub_self]
  have cubic_diophantine_bound_for_helper_fn : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → z ∈ W := by
    intro W hW
    by_cases hex : ∃ x ∈ W, (j x).order < 0
    · rw [hz]
      exact sub_mem (height_bounded_of_strict W hW hex) (mul_mem (hW a) (h_y_ge_o W hW hex))
    · push Not at hex
      exact (hB.main_hypotheses_bundle F K 0 j hg ht).2 W hW hex z h_cross_block
  have h_prob : transcendental_extension_field_extension_valuation F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have halg : IsAlgebraic F z := ((hB.ramification_filtration F K h_prob).2.1 z).mp cubic_diophantine_bound_for_helper_fn
  obtain ⟨b, hb⟩ : z ∈ (algebraMap F K).range := by
    by_contra hz'
    exact (hg.2 z hz').1 halg
  refine ⟨a, b, ha, ?_⟩
  rw [hb, hz]
  ring

theorem order_neg_of_positive_degree {j : K →ₐ[F] F⸨X⸩} {u : K} (h_j_comp_u : (j u).order < 0) (a b : F) (ha : a ≠ 0) :
    (j (algebraMap F K a⁻¹ * (u - algebraMap F K b))).order < 0 := by
  have hu0 : j u ≠ 0 := fun h => by rw [h, HahnSeries.order_zero] at h_j_comp_u; exact lt_irrefl _ h_j_comp_u
  refine lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero (g := (j u).order) ?_) h_j_comp_u
  rw [map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, coeff_int_mul_smul,
    HahnSeries.coeff_sub]
  have h0 : (algebraMap F F⸨X⸩ b).coeff (j u).order = 0 := by
    rw [integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.coeff_single_of_ne h_j_comp_u.ne]
  rw [h0, sub_zero]
  exact mul_ne_zero (inv_ne_zero ha) (HahnSeries.coeff_order_eq_zero.not.mpr hu0)

theorem is_unit_subring_iff [NumberField F] {w : NumberField.FinitePlace F} {O : ValuationSubring F}
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (x : O) : IsUnit x ↔ w (x : F) = 1 := by
  have hmul : ∀ a b : F, w (a * b) = w a * w b := fun a b => by
    rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply,
      NumberField.FinitePlace.coe_apply, map_mul]
  have house_one_le_one_house_function_and_theta_polynomials : w (1 : F) = 1 := by rw [NumberField.FinitePlace.coe_apply, map_one]
  have hnn : ∀ a : F, 0 ≤ w a := fun a => by
    rw [NumberField.FinitePlace.coe_apply]; exact AbsoluteValue.nonneg _ _
  constructor
  · rintro ⟨v, rfl⟩
    have hm : ((v : O) : F) * ((v⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val v.mul_inv
    have h1 := (hO _).mp (v : O).2
    have h2 := (hO _).mp ((v⁻¹ : Oˣ) : O).2
    have h3 := hmul ((v : O) : F) ((v⁻¹ : Oˣ) : O)
    rw [hm, house_one_le_one_house_function_and_theta_polynomials] at h3
    have := hnn ((v : O) : F)
    have := hnn (((v⁻¹ : Oˣ) : O) : F)
    exact le_antisymm h1 (by nlinarith)
  · intro hx
    have kernel_nonzero : (x : F) ≠ 0 := by
      intro h0
      rw [h0, NumberField.FinitePlace.coe_apply, map_zero] at hx
      exact zero_ne_one hx
    have hmem : (x : F)⁻¹ ∈ O := by
      rw [hO]
      have h3 := hmul (x : F) (x : F)⁻¹
      rw [mul_inv_cancel₀ kernel_nonzero, house_one_le_one_house_function_and_theta_polynomials, hx, one_mul] at h3
      rw [← h3]
    exact IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ kernel_nonzero]))

end main_result_prop_implication_l

theorem main_result_prop_implication_l : prop_implication_l_field_extension_valuation := by
  intro hB gamma_reduced_eq h_one_le_max h_extend_scalars_2 F K _ _ _ _ g w O j hO hg ht hg0 T u f hu h_j_comp_u hf hT
  subst hg0
  have h_applied_result_4 := h_extend_scalars_2 F K 0 w O j hO hg ht rfl
  have pred_trace : ∀ y : K, (j y).order < 0 → Transcendental F y := by
    intro y hy implies_hecke_eigenvec_and_sl2_triple_3
    have hmem : y ∈ (algebraMap F K).range := by
      by_contra hn
      exact (hg.2 y hn).1 implies_hecke_eigenvec_and_sl2_triple_3
    obtain ⟨c, rfl⟩ := hmem
    rw [AlgHom.commutes, integral_covering_and_lifting.hahn_algebra_map_single_zero] at hy
    by_cases hc0 : c = 0
    · subst hc0
      simp at hy
    · rw [HahnSeries.order_single hc0] at hy
      exact lt_irrefl _ hy
  constructor
  · rintro ⟨V, φ, hfoc, het⟩
    obtain ⟨y, hy, h_im_le_flatness, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_applied_result_4.2 V φ hfoc
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at het
    obtain ⟨a, b, ha, huy⟩ := main_result_prop_implication_l.witt_bilinear_form hB gamma_reduced_eq hg ht hu h_j_comp_u hy h_im_le_flatness
    have hc : ((a ^ f.natDegree)⁻¹ : F) ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
    have hgm : (Polynomial.C (a ^ f.natDegree)⁻¹ *
        f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_linear ha]; exact one_ne_zero),
        hf.leadingCoeff, Polynomial.leadingCoeff_linear ha, one_mul,
        inv_mul_cancel₀ (pow_ne_zero _ ha)]
    obtain ⟨h, monic_proof, h_log_height_bound_18, hdisc⟩ := (main_result_prop_implication_l.integral_closure_characterization_integral_closure_discriminant_valuation h_one_le_max O T (pred_trace y h_im_le_flatness) hgm
      (main_result_prop_implication_l.shift ha hc huy hT)).mp het
    refine ⟨a, b, (a ^ f.natDegree)⁻¹, _, ha, rfl, hgm, ?_, ?_⟩
    · intro i
      rw [← h_log_height_bound_18, Polynomial.coeff_map]
      exact (hO _).mp (h.coeff i).2
    · rw [← h_log_height_bound_18, main_result_prop_implication_l.discr_commutes_with_ring_hom _ monic_proof]
      exact (main_result_prop_implication_l.is_unit_subring_iff hO h.discr).mp hdisc
  · rintro ⟨a, b, c, g, ha, rfl, hgm, h_deg, hdisc⟩
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hgm
    obtain ⟨y, h_y_def_5⟩ : ∃ y, y = algebraMap F K a⁻¹ * (u - algebraMap F K b) := ⟨_, rfl⟩
    have huy : u = algebraMap F K a * y + algebraMap F K b := by
      rw [h_y_def_5, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, sub_add_cancel]
    have hy : IntermediateField.adjoin F {y} = ⊤ := by
      rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, huy]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ a)
        (IntermediateField.mem_adjoin_simple_self F y)) (IntermediateField.algebraMap_mem _ b)
    have h_im_le_flatness : (j y).order < 0 := by
      rw [h_y_def_5]
      exact main_result_prop_implication_l.order_neg_of_positive_degree h_j_comp_u a b ha
    obtain ⟨V, φ, hφ, hfoc, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_applied_result_4.1 y hy h_im_le_flatness
    refine ⟨V, φ, hfoc, ?_⟩
    rw [hφ, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]
    refine (main_result_prop_implication_l.integral_closure_characterization_integral_closure_discriminant_valuation h_one_le_max O T (pred_trace y h_im_le_flatness) hgm
      (main_result_prop_implication_l.shift ha hc huy hT)).mpr ?_
    have hlift : Polynomial.C c * f.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈
        Polynomial.lifts (algebraMap O F) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨_, (hO _).mpr (h_deg n)⟩, rfl⟩
    obtain ⟨h, h_log_height_bound_18, -, monic_proof⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hgm
    refine ⟨h, monic_proof, h_log_height_bound_18, ?_⟩
    rw [← h_log_height_bound_18, main_result_prop_implication_l.discr_commutes_with_ring_hom _ monic_proof] at hdisc
    exact (main_result_prop_implication_l.is_unit_subring_iff hO h.discr).mpr hdisc

end bounded_height_framework.smooth_proper_integral_curve
