import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace formally_smooth_valuation_adjoin

open TensorProduct

theorem map_3 {k A κ L : Type} [Field k] [CommRing A] [Algebra k A] [Field κ] [Field L]
    [Algebra κ L] (C : Subalgebra κ L) [Algebra.FormallySmooth κ C] (σ : k →+* κ)
    (hσ : Function.Bijective σ) (Ψ : A →+* L) (hΨ : Function.Injective Ψ)
    (hC : ∀ y, y ∈ C ↔ ∃ a, Ψ a = y)
    (hcomm : ∀ x, Ψ (algebraMap k A x) = algebraMap κ L (σ x)) :
    Algebra.FormallySmooth k A := by
  let h_radius_bound_6 : k ≃+* κ := RingEquiv.ofBijective σ hσ
  let h_derivative_bound_2 : A →+* C := Ψ.codRestrict C.toSubsemiring (fun a => (hC _).2 ⟨a, rfl⟩)
  have h_psi_2 : Function.Bijective h_derivative_bound_2 := by
    refine ⟨fun a b h => hΨ (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨a, ha⟩ := (hC y).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  let τ : A ≃+* C := RingEquiv.ofBijective h_derivative_bound_2 h_psi_2
  let : Algebra k κ := σ.toAlgebra
  let : Algebra k C := ((algebraMap κ C).comp σ).toAlgebra
  have : IsScalarTower k κ C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallySmooth k κ :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := h_radius_bound_6) (fun x => rfl))
  have : Algebra.FormallySmooth k C := Algebra.FormallySmooth.comp k κ C
  refine Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := τ.symm) (fun x => ?_))
  rw [RingEquiv.symm_apply_eq]
  exact Subtype.ext (hcomm x).symm

theorem fiber_of_p {O B k' L' : Type} [CommRing O] [CommRing B] [Algebra O B] (I : Ideal O)
    [I.IsPrime] [Field k'] [Field L'] [Algebra k' L'] (C : Subalgebra k' L')
    [Algebra.FormallySmooth k' C] (f : O →+* k') (hf₁ : ∀ a ∈ I, f a = 0)
    (hf₂ : ∀ a ∉ I, f a ≠ 0) (bilinear_form_sub_left : ∀ y : k', ∃ a b, b ∉ I ∧ f a = y * f b)
    (h_val_order : B →+* L') (h_decomp_6 : ∀ a, h_val_order (algebraMap O B a) = algebraMap k' L' (f a))
    (opaque_X_property_from_group_data : ∀ b, h_val_order b ∈ C) (hon : ∀ y ∈ C, ∃ r ∉ I, ∃ b, h_val_order b = algebraMap k' L' (f r) * y)
    (existence_of_differentiable_determinant_function : ∀ b, h_val_order b = 0 → (1 : I.ResidueField) ⊗ₜ[O] b = 0) :
    Algebra.FormallySmooth I.ResidueField (I.Fiber B) := by
  have h1 : I ≤ RingHom.ker f := fun a ha => hf₁ a ha
  have h2 : I.primeCompl ≤ (IsUnit.submonoid k').comap f := fun a ha =>
    (isUnit_iff_ne_zero.2 (hf₂ a ha))
  let σ : I.ResidueField →+* k' := Ideal.ResidueField.lift I f h1 h2
  have sigma_a_def : ∀ a, σ (algebraMap O I.ResidueField a) = f a := fun a =>
    Ideal.ResidueField.lift_algebraMap I f h1 h2 a
  let : Algebra O L' := ((algebraMap k' L').comp f).toAlgebra
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (a : O) (z : L'), a • z = algebraMap k' L' (f a) * z := fun a z => by
    rw [Algebra.smul_def]; rfl
  let f1 : I.ResidueField →ₐ[O] L' :=
    { toRingHom := (algebraMap k' L').comp σ
      commutes' := fun a => by simp [sigma_a_def]; rfl }
  let f2 : B →ₐ[O] L' := { toRingHom := h_val_order, commutes' := fun a => (h_decomp_6 a).trans rfl }
  let Ψ : I.Fiber B →ₐ[O] L' := Algebra.TensorProduct.lift f1 f2 (fun _ _ => .all _ _)
  have trunc_agreement_2 : ∀ s, Ψ (1 ⊗ₜ s) = h_val_order s := fun s => by simp [Ψ, f1, f2]
  have hr0 : ∀ r ∉ I, algebraMap O I.ResidueField r ≠ 0 := fun r hr h =>
    hr (Ideal.algebraMap_residueField_eq_zero.1 h)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (r : O) (x : I.Fiber B), r • x = algebraMap O I.ResidueField r • x :=
    fun r x => (algebraMap_smul I.ResidueField r x).symm
  refine map_3 C σ ⟨σ.injective, fun y => ?_⟩ Ψ.toRingHom ?_ ?_ ?_
  · obtain ⟨a, b, hb, e⟩ := bilinear_form_sub_left y
    refine ⟨algebraMap O I.ResidueField a * (algebraMap O I.ResidueField b)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, sigma_a_def, sigma_a_def, e, mul_inv_cancel_right₀ (hf₂ b hb)]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, hr, s, e⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I x
    have : h_val_order s = 0 := by
      rw [← trunc_agreement_2, ← e]
      change Ψ (r • x) = 0
      rw [map_smul]; change r • Ψ x = 0; rw [show Ψ x = 0 from hx, smul_zero]
    have h0 := existence_of_differentiable_determinant_function s this
    rw [← e, aeval_scaling_homogeneous_norm_and_integral_dependence] at h0
    exact (smul_eq_zero.1 h0).resolve_left (hr0 r hr)
  · intro y
    constructor
    · intro hy
      obtain ⟨r, hr, b, e⟩ := hon y hy
      refine ⟨(algebraMap O I.ResidueField r)⁻¹ ⊗ₜ b, ?_⟩
      change Ψ _ = y
      simp only [Ψ, Algebra.TensorProduct.lift_tmul]
      change algebraMap k' L' (σ _) * h_val_order b = y
      rw [e, map_inv₀, sigma_a_def, map_inv₀, ← mul_assoc, inv_mul_cancel₀, one_mul]
      exact (map_ne_zero _).2 (hf₂ r hr)
    · rintro ⟨x, rfl⟩
      obtain ⟨r, hr, s, e⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I x
      have h3 : algebraMap k' L' (f r) * Ψ x = h_val_order s := by
        rw [← trunc_agreement_2, ← e, map_smul, aeval_homogeneous_scaling_span_integrality_transcendence]
      have h4 : Ψ x = algebraMap k' L' (f r)⁻¹ * h_val_order s := by
        rw [← h3, map_inv₀, ← mul_assoc, inv_mul_cancel₀, one_mul]
        exact (map_ne_zero _).2 (hf₂ r hr)
      change Ψ x ∈ C
      rw [h4]
      exact C.mul_mem (C.algebraMap_mem _) (opaque_X_property_from_group_data s)
  · intro x
    change Ψ (x ⊗ₜ 1) = _
    simp only [Ψ, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl



theorem membership_iff_integrality {K : Type} [Field K] (V : ValuationSubring K) (x : V) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have h : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact y.2
  · rintro ⟨hx, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

open IntermediateField Module IsLocalRing in
theorem index_type_constructor (hB : extended_structure_field_extension_valuation) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (g : ℕ) (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hg : transcendental_growth_condition F K g) (V : ValuationSubring K) (κ L : Type) [Field κ] [Field L]
    [Algebra κ L] (ρ : V →+* L) (φ : V) (hV : ∀ a, algebraMap F K a ∈ V ↔ w a ≤ 1)
    (hρ : Function.Surjective ρ)
    (hc : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range)
    (g_in_closure : transcendental_growth_condition κ L g) (hr : ρ φ ∉ (algebraMap κ L).range)
    (hd : finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K) :
    Algebra.Smooth O (convex_closure O φ.1) ∧
      Module.Finite (Algebra.adjoin O {φ.1}) (integralClosure (Algebra.adjoin O {φ.1}) K) := by
  let D : Field.extension_data_valuation_ring_integral_closure F K g := ⟨w, O.toSubring, V, κ, L, ρ, φ, fun a => ⟨hO a, hV a⟩, hρ,
    hc, ⟨hg, g_in_closure⟩, ⟨hr, hd⟩⟩
  obtain ⟨hfin, house_zero_eq_zero_house_function_and_theta_polynomials, complex_sign_to_zmod2, hint⟩ := hB.regular F K g D
  obtain ⟨pred_trace_bound, hiff⟩ := hint φ.1 (by simp [D])
  have h_normal_form := hB.surjective_cover F K g D
  refine ⟨?_, pred_trace_bound⟩
  have h_teichmuller_lift : ∀ x : K, x ∈ convex_closure O φ.1 ↔ x ∈ V ∧ x ∈ convex_closure F φ.1 := fun x => hiff x
  obtain ⟨⟨h_discrete_val_ring, -⟩, -⟩ := hB.reduction_bounds F K w O ∅ g hO
  have hφc : φ.1 ∉ (algebraMap F K).range := fun h => hr (by
    have : ρ φ ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨φ, h, rfl⟩
    rw [hc] at this; exact this)
  obtain ⟨pred_trace, hfd, -⟩ := hg.2 φ.1 hφc
  have h_one_mem_2 : transcendental_extension_field_extension_valuation F K := ⟨φ.1, pred_trace, hfd⟩
  have h_finite_dim_field : Algebra.FormallySmooth F (convex_closure F φ.1) :=
    ((hB.smooth_algebras_map F K h_one_mem_2 _ (hB.transcendental_valuation F K h_one_mem_2 φ.1 pred_trace).1.1).1).formallySmooth
  obtain ⟨h_rho_bound_3, h_specialization_2, -⟩ := g_in_closure.2 (ρ φ) hr
  have coeff_single_eq_one : transcendental_extension_field_extension_valuation κ L := ⟨ρ φ, h_rho_bound_3, h_specialization_2⟩
  have : Finite κ := hfin
  have sl_condition : Algebra.FormallySmooth κ (convex_closure κ (ρ φ)) :=
    ((hB.smooth_algebras_map κ L coeff_single_eq_one _ (hB.transcendental_valuation κ L coeff_single_eq_one (ρ φ) h_rho_bound_3).1.1).1).formallySmooth
  have h_obtain_4 : Algebra.FiniteType O (convex_closure O φ.1) := by
    have h1 : Algebra.FiniteType O (Algebra.adjoin O {φ.1}) :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
    have h2 : Algebra.FiniteType (Algebra.adjoin O {φ.1})
      (integralClosure (Algebra.adjoin O {φ.1}) K) := by
      have : Module.Finite (Algebra.adjoin O {φ.1}) (integralClosure (Algebra.adjoin O {φ.1}) K) :=
        pred_trace_bound
      infer_instance
    have h3 : Algebra.FiniteType O (integralClosure (Algebra.adjoin O {φ.1}) K) :=
      Algebra.FiniteType.trans h1 h2
    exact h3
  have abs_fp_eq_fp : Algebra.FinitePresentation O (convex_closure O φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 h_obtain_4
  have homogeneous_lift_valuation_coefficient_matrix_encoding : Module.Flat O (convex_closure O φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨a, ha⟩, hax⟩
    have ha0 : (a : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero ha (Subtype.ext h)
    have h : algebraMap F K a * (x : K) = 0 := by
      have h' : ((a • x : convex_closure O φ.1) : K) = 0 := congrArg Subtype.val hax
      rw [Subalgebra.coe_smul, Algebra.smul_def] at h'
      exact h'
    rw [Submodule.mem_bot]
    exact Subtype.ext ((mul_eq_zero.1 h).resolve_left (by simpa using ha0))
  refine Algebra.Smooth.of_formallySmooth_fiber (fun I hI => ?_)
  rcases eq_or_ne I ⊥ with rfl | kernel_nonzero
  ·
    refine fiber_of_p ⊥ (convex_closure F φ.1) (algebraMap O F) (fun a ha => by
        rw [Ideal.mem_bot.1 ha, map_zero]) (fun a ha => ?_) (fun y => ?_)
      (convex_closure O φ.1).val.toRingHom (fun a => rfl) (fun b => ((h_teichmuller_lift b.1).1 b.2).2)
      (fun y hy => ?_) (fun b hb => ?_)
    · have h0 : a ≠ 0 := fun h => ha (by rw [h]; exact Ideal.zero_mem _)
      exact fun h => h0 (Subtype.ext h)
    · obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := O) y
      refine ⟨a, b, fun h => nonZeroDivisors.ne_zero hb (Ideal.mem_bot.1 h), ?_⟩
      rw [← e, div_mul_cancel₀]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    · obtain ⟨c, h_s_c_ne_zero⟩ := complex_sign_to_zmod2 y
      by_cases hyV : y ∈ V
      · refine ⟨1, fun h => one_ne_zero (Ideal.mem_bot.1 h), ⟨y, (h_teichmuller_lift y).2 ⟨hyV, hy⟩⟩, ?_⟩
        rw [map_one, map_one, one_mul]
        rfl
      · have hvy : 1 < V.valuation y := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyV
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero, map_zero] at h_s_c_ne_zero
          rw [h_s_c_ne_zero] at hvy
          exact absurd hvy (not_lt.2 zero_le')
        have hvc : V.valuation (algebraMap F K c) ≠ 0 := by
          rw [← h_s_c_ne_zero]; exact ne_of_gt (lt_trans zero_lt_one hvy)
        have hci : algebraMap F K c⁻¹ ∈ V := by
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀, ← h_s_c_ne_zero]
          exact inv_le_one_of_one_le₀ hvy.le
        have c_choice_2 : c⁻¹ ∈ O := (hO _).2 ((hV _).1 hci)
        refine ⟨⟨c⁻¹, c_choice_2⟩, fun h => inv_ne_zero hc0 (congrArg Subtype.val (Ideal.mem_bot.1 h)),
          ⟨algebraMap F K c⁻¹ * y, (h_teichmuller_lift _).2 ⟨?_, ?_⟩⟩, rfl⟩
        · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, map_inv₀, ← h_s_c_ne_zero,
            inv_mul_cancel₀ (by rw [h_s_c_ne_zero]; exact hvc)]
        · exact (convex_closure F φ.1).mul_mem ((convex_closure F φ.1).algebraMap_mem _) hy
    · have : b = 0 := Subtype.ext hb
      rw [this, tmul_zero]
  · have hmax : I = maximalIdeal O := IsLocalRing.eq_maximalIdeal (hI.isMaximal kernel_nonzero)
    subst hmax
    let ι : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V
      (fun a => (hV a).2 ((hO a).1 a.2))
    have hsub : ∀ a, (ρ.comp ι) a ∈ (algebraMap κ L).range := fun a => by
      have : ρ (ι a) ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨ι a, ⟨(a : F), rfl⟩, rfl⟩
      rw [hc] at this; exact this
    let matrix_property : κ ≃+* (algebraMap κ L).range := RingEquiv.ofBijective (algebraMap κ L).rangeRestrict
      ⟨fun x y h => (algebraMap κ L).injective (congrArg Subtype.val h),
        (algebraMap κ L).rangeRestrict_surjective⟩
    let χ : O →+* κ := matrix_property.symm.toRingHom.comp ((ρ.comp ι).codRestrict _ hsub)
    have hχ : ∀ a, algebraMap κ L (χ a) = ρ (ι a) := fun a =>
      congrArg Subtype.val (matrix_property.apply_symm_apply ((ρ.comp ι).codRestrict _ hsub a))
    have hunit : ∀ a : O, IsUnit a → ρ (ι a) ≠ 0 := fun a ha => ((ha.map ι).map ρ).ne_zero
    have hnon : ∀ a : O, a ∈ maximalIdeal O → ρ (ι a) = 0 := by
      intro a ha
      apply (house_zero_eq_zero_house_function_and_theta_polynomials (ι a)).2
      rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, membership_iff_integrality]
      rintro ⟨h0, hinv⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, membership_iff_integrality] at ha
      apply ha
      have k_nonneg : (a : F) ≠ 0 := fun h => h0 (by
        change algebraMap F K a = 0; rw [h, map_zero])
      refine ⟨k_nonneg, (hO _).2 ((hV _).1 ?_)⟩
      rw [map_inv₀]; exact hinv
    have h_witness_58 : (1 : O) ∉ maximalIdeal O := fun h =>
      (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    let incl : convex_closure O φ.1 →+* V :=
      { toFun := fun b => ⟨b.1, ((h_teichmuller_lift b.1).1 b.2).1⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine fiber_of_p (maximalIdeal O) (convex_closure κ (ρ φ)) χ
      (fun a ha => (algebraMap κ L).injective (by rw [hχ, map_zero]; exact hnon a ha))
      (fun a ha h => hunit a (by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ha; exact ha)
        (by rw [← hχ, h, map_zero])) (fun y => ?_) (ρ.comp incl) (fun a => ?_) (fun b => ?_)
      (fun y hy => ?_) (fun b hb => ?_)
    · obtain ⟨f, ⟨c, hcf⟩, hfy⟩ : algebraMap κ L y ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
        rw [hc]; exact ⟨y, rfl⟩
      have c_choice_2 : c ∈ O := (hO c).2 ((hV c).1 (hcf ▸ f.2))
      refine ⟨⟨c, c_choice_2⟩, 1, h_witness_58, ?_⟩
      rw [map_one, mul_one]
      apply (algebraMap κ L).injective
      rw [hχ, ← hfy]
      congr 1
      exact Subtype.ext hcf
    · show ρ _ = _
      rw [hχ]; rfl
    · exact (h_normal_form (ρ (incl b))).2 ⟨incl b, b.2, rfl⟩
    · obtain ⟨f, hf, hfy⟩ := (h_normal_form y).1 hy
      refine ⟨1, h_witness_58, ⟨f.1, hf⟩, ?_⟩
      rw [map_one, map_one, one_mul, ← hfy]
      rfl
    · by_cases corollary_Q : b = 0
      · rw [corollary_Q, tmul_zero]
      have frame_derivative_formula := (house_zero_eq_zero_house_function_and_theta_polynomials (incl b)).1 hb
      obtain ⟨c, h_s_c_ne_zero⟩ := complex_sign_to_zmod2 b.1
      have b_zero_eq : (b : K) ≠ 0 := fun h => corollary_Q (Subtype.ext h)
      have valuation_ne_zero_2 : V.valuation (b : K) ≠ 0 := by simpa using b_zero_eq
      have hc0 : c ≠ 0 := by
        rintro rfl; apply valuation_ne_zero_2; rw [h_s_c_ne_zero, map_zero, map_zero]
      have c_in_span : algebraMap F K c ∈ V := by
        rw [← ValuationSubring.valuation_le_one_iff, ← h_s_c_ne_zero]; exact frame_derivative_formula.le
      have c_choice_2 : c ∈ O := (hO c).2 ((hV c).1 c_in_span)
      have preservation : (⟨c, c_choice_2⟩ : O) ∈ maximalIdeal O := by
        by_contra hn
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
        refine hunit _ hn ((house_zero_eq_zero_house_function_and_theta_polynomials (ι ⟨c, c_choice_2⟩)).2 ?_)
        show V.valuation (algebraMap F K c) < 1
        rw [← h_s_c_ne_zero]; exact frame_derivative_formula
      have hb' : (algebraMap F K c)⁻¹ * b ∈ convex_closure O φ.1 := by
        refine (h_teichmuller_lift _).2 ⟨?_, ?_⟩
        · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← h_s_c_ne_zero,
            inv_mul_cancel₀ valuation_ne_zero_2]
        · rw [← map_inv₀]
          exact (convex_closure F φ.1).mul_mem ((convex_closure F φ.1).algebraMap_mem _) ((h_teichmuller_lift b.1).1 b.2).2
      have h_place_height_2 : b = (⟨c, c_choice_2⟩ : O) • (⟨_, hb'⟩ : convex_closure O φ.1) := by
        apply Subtype.ext
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        change (b : K) = algebraMap F K c * ((algebraMap F K c)⁻¹ * b)
        rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc0), one_mul]
      rw [h_place_height_2, TensorProduct.tmul_smul, ← algebraMap_smul (maximalIdeal O).ResidueField,
        Ideal.algebraMap_residueField_eq_zero.2 preservation, zero_smul]

theorem adjunction_of_inverse_eq_adjunction {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

end formally_smooth_valuation_adjoin

theorem formally_smooth_valuation_adjoin : prop_def_4_field_extension_valuation := by
  intro hB F K _ _ _ _ g w O j hO hg _ V φ hk ψ hψ
  obtain ⟨κ, L, _, _, _, ρ, hV, hρ, hc, g_in_closure, hr, hd⟩ := hk
  rcases hψ with rfl | rfl
  · exact formally_smooth_valuation_adjoin.index_type_constructor hB g w O hO hg V κ L ρ φ hV hρ hc g_in_closure hr hd
  · have phi_bound : ρ φ ≠ 0 := fun h => hr ⟨0, by rw [h, map_zero]⟩
    have h_phi_le_s : (φ : K) ≠ 0 := fun h => phi_bound (by rw [show φ = 0 from Subtype.ext h, map_zero])
    have inv_mul_ne_zero : (φ : K)⁻¹ ∈ V := by
      by_contra hn
      apply phi_bound
      have existence_of_differentiable_determinant_function : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
        IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
      have : φ ∈ RingHom.ker ρ := by
        rw [existence_of_differentiable_determinant_function, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, formally_smooth_valuation_adjoin.membership_iff_integrality]
        exact fun h => hn h.2
      exact this
    let φ' : V := ⟨(φ : K)⁻¹, inv_mul_ne_zero⟩
    have hm : φ * φ' = 1 := Subtype.ext (mul_inv_cancel₀ h_phi_le_s)
    have h_one_le_rho : ρ φ' = (ρ φ)⁻¹ := by
      have := congrArg ρ hm
      rw [map_mul, map_one] at this
      exact eq_inv_of_mul_eq_one_right this
    have hr' : ρ φ' ∉ (algebraMap κ L).range := by
      rintro ⟨c, hc'⟩
      exact hr ⟨c⁻¹, by rw [map_inv₀, hc', h_one_le_rho, inv_inv]⟩
    have hd' : Module.finrank (IntermediateField.adjoin κ {ρ φ'}) L =
        Module.finrank (IntermediateField.adjoin F {φ'.1}) K := by
      show Module.finrank (IntermediateField.adjoin κ {ρ φ'}) L =
        Module.finrank (IntermediateField.adjoin F {(φ : K)⁻¹}) K
      rw [h_one_le_rho, formally_smooth_valuation_adjoin.adjunction_of_inverse_eq_adjunction, formally_smooth_valuation_adjoin.adjunction_of_inverse_eq_adjunction]
      exact hd
    exact formally_smooth_valuation_adjoin.index_type_constructor hB g w O hO hg V κ L ρ φ' hV hρ hc g_in_closure hr' hd'

end bounded_height_framework.smooth_proper_integral_curve
