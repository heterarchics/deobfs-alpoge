import Proofs.algebraic_independence_lindelof

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve



section section_2

open height_bound_conjectures_2 NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem counting_function_zero (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    lindelof_integral σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [lindelof_integral, ENNReal.zero_rpow_of_pos h]

theorem algebraic_independent_transcendental [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, kernel_nonzero⟩ := hT
  exact ⟨p, kernel_nonzero, by rw [aeval_def]; exact hp⟩

theorem algebraMap_order_nonnegative (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem integral_counting_function_identity [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, Field.field_membership_via_valuation_subring j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.field_membership_via_valuation_subring j c ∧ Field.field_membership_via_valuation_subring j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : valuation_adjoin_subalgebra j)
    (phi_decomposition : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : valuation_adjoin_subalgebra j →+* ℂ //
        x.comp (algebraMap F (valuation_adjoin_subalgebra j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = lindelof_integral σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : valuation_adjoin_subalgebra j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : valuation_adjoin_subalgebra j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : valuation_adjoin_subalgebra j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ valuation_adjoin_subalgebra j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (valuation_adjoin_subalgebra j).comap j
  have quotient_mv_poly_prop : ∀ f, Field.field_membership_via_valuation_subring j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, norm_inv_two_complex_le_one⟩ := hfr z
    exact ⟨⟨c * z, quotient_mv_poly_prop _ norm_inv_two_complex_le_one⟩, ⟨c, quotient_mv_poly_prop _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] valuation_adjoin_subalgebra j := (j.comp B.val).codRestrict (valuation_adjoin_subalgebra j) fun f => f.2
  have h_retraction_2 : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have h_bound_on_o : φ₀ ∈ B := show j φ₀ ∈ valuation_adjoin_subalgebra j by rw [phi_decomposition]; exact φ.2
  have h_subtype_eq : ι ⟨φ₀, h_bound_on_o⟩ = φ := Subtype.ext phi_decomposition
  have h_r_eq_phi0 : r φ = φ₀ := by rw [← h_subtype_eq, h_retraction_2]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have computable_bound_existence_established : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : valuation_adjoin_subalgebra j →+* ℂ, x.comp (algebraMap F (valuation_adjoin_subalgebra j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x h_x_decomposition hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra kernel_nonzero
    let R := Algebra.adjoin F {φ₀}
    have h_subalgebra_le : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_bound_on_o)
    letI : Algebra R B := (Subalgebra.inclusion h_subalgebra_le).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have h_factorization_16 : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem kernel_nonzero (RingHom.mem_ker.2 hb') hp0 h_factorization_16
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have h_extra_82 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← phi_decomposition, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← h_extra_82]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, h_x_decomposition] at h2
      exact h2
    have zero_character_bounded_denominator := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, zero_character_bounded_denominator, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : valuation_adjoin_subalgebra j →+* ℂ // x.comp (algebraMap F (valuation_adjoin_subalgebra j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : padic_norm_bounds K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : padic_norm_bounds K σ // χ.1 φ₀ = T} → {x : valuation_adjoin_subalgebra j →+* ℂ //
        x.comp (algebraMap F (valuation_adjoin_subalgebra j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (valuation_adjoin_subalgebra j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [h_r_eq_phi0]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, h_retraction_2] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, h_x_decomposition, h_prod_ne_zero⟩
        have hi := hinj x h_x_decomposition (h_prod_ne_zero ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun h_x_decomposition c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, h_bound_on_o⟩).trans ((congrArg x h_subtype_eq).trans h_prod_ne_zero)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ valuation_adjoin_subalgebra j by rw [hr]; exact y.2
          have iota_eq_self : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x iota_eq_self)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : valuation_adjoin_subalgebra j →+* ℂ // x.comp (algebraMap F (valuation_adjoin_subalgebra j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, computable_bound_existence_established, map_div₀]
  unfold lindelof_integral
  exact lintegral_congr_ae ((algebraic_independent_transcendental σ).mono hsum)

end section_2

theorem prop_a_implies_c_g_h_result : prop_a_implies_c_g_h := by
  intro hG h_one_le_mul h_module_ext F K _ _ _ _ h_le_hi j t m hz ht hm σ s
  open height_bound_conjectures_2 KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.conjecture_main_props F K h_le_hi.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → transcendental_separable_field_extension_valuation F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.field_valuation_2 F K).1 _).2 ⟨h_le_hi, rfl⟩
    obtain ⟨hA, -⟩ := hG.main_hypotheses_bundle F K _ j hgen hz
    obtain ⟨y₀, hy₀, hg_witness_2⟩ := hG.has_neg_order_element F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.cardinality_delta_norm_bounds F K _ j hgen hz
    obtain ⟨j_plus_one_le_t, hch⟩ := h_module_ext F K h_le_hi j t m hz ht hm
    have h_ring_hom_inj : Function.Injective j := j.toRingHom.injective
    have deriv_pow_ne_zero : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ j_plus_one_le_t
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, corollary_Q, heq, hint⟩
      obtain ⟨φ₀, -, phi_decomposition⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have homogeneous_poly_deriv_at_zero : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact corollary_Q (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← phi_decomposition, homogeneous_poly_deriv_at_zero, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := h_ring_hom_inj (mul_right_cancel₀ deriv_pow_ne_zero h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := h_le_hi.2 φ₀ hφa
        have moller_character_formula : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, moller_character_formula, zero_pow hm.ne', mul_zero, counting_function_zero σ hm]
        exact zero_le_one
      · rw [hs, ← h_one_le_mul F K h_le_hi σ m t φ₀ _ d hm ht hd.symm,
          ← integral_counting_function_identity σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b phi_decomposition hae hbe]
        exact hint
    · intro padic_val_bound
      have h_transcendental_6 : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := h_le_hi.2 y₀ hy
        rw [j.commutes] at hg_witness_2
        exact algebraMap_order_nonnegative c hg_witness_2
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have moller_character_formula : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ h_transcendental_6)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ moller_character_formula
      obtain ⟨c, hc, hc1, norm_inv_two_complex_le_one⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, norm_inv_two_complex_le_one, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply h_ring_hom_inj
        rw [map_zero]
        exact congrArg Subtype.val h
      · show j c * (j s * LaurentSeries.derivative F (j t) ^ m) =
          j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m
        have e1 : c * (s / d ^ m) * d ^ m = c * s := by rw [mul_assoc, div_mul_cancel₀ s hdm]
        calc j c * (j s * LaurentSeries.derivative F (j t) ^ m)
            = j (c * (s / d ^ m) * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
              rw [e1, map_mul, mul_assoc]
          _ = j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m := by
              rw [(hch y₀ d).1 hd.symm, mul_pow, map_mul j (c * (s / d ^ m)) (d ^ m), map_pow,
                mul_assoc]
      · rw [integral_counting_function_identity σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ h_transcendental_6) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, h_one_le_mul F K h_le_hi σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact padic_val_bound

end bounded_height_framework.smooth_proper_integral_curve
