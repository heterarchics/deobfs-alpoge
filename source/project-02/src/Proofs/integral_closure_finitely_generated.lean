import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem integral_closure_is_dedekind_domain_reduced_basis_valuation {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem localization_elements_as_fractions {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem element_as_integral_fraction (hI : integral_closure_membership_via_valuations_reduced_basis_valuation) (hX : transcendental_finite_adjoin)
    (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hR : valuation_ring_characterization_reduced_basis_valuation) (hV : valuation_residue_approximation)
    (P : valuation_subring_data_reduced_basis_valuation k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.upper_tail_sup 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have h_closure_3 := integral_closure_is_dedekind_domain_reduced_basis_valuation (k := k) hx
  have h_intro_44 : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have cone_element_from_finset : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let algebraic_height_bounds_3 : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain algebraic_height_bounds_3 := h_closure_3
  have : IsFractionRing algebraic_height_bounds_3 F := h_intro_44
  let ψ : algebraic_height_bounds_3 →+* P.R := (algebraic_height_bounds_3.subtype).codRestrict P.R (fun g => cone_element_from_finset g.1 g.2)
  let p : Ideal algebraic_height_bounds_3 := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : algebraic_height_bounds_3, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, frame_derivative_formula⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val frame_derivative_formula
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have h_c_exists_3 : y ∈ algebraic_height_bounds_3 := (hI k F x y hnc).2 fun Q hQ => Q.val_sub_valuation_algebraic_properties_3 hM hA hQ (Q.zero_algebraMap hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.to_fin_conversion y := (P.iff_le_valuation hy0).1 (P.val_residue_exists hV hxP)
    intro hbot
    have hyp : (⟨y, h_c_exists_3⟩ : algebraic_height_bounds_3) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have dist_lt_half_r : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 dist_lt_half_r
    rw [mul_inv_cancel₀ hy0, P.height_one_valuation_one hM] at h1
    have h2 : 0 ≤ P.to_fin_conversion y⁻¹ := (P.iff_le_valuation dist_lt_half_r).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime algebraic_height_bounds_3 p
  have h_component : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain algebraic_height_bounds_3 hpne B.toSubring
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [rational_in_zmultiples_implies_zero]⟩
  obtain ⟨g_at_base, h0, height_bound_with_discriminant_height_and_lattice_definitions, hfe⟩ := IsFractionRing.div_surjective (A := algebraic_height_bounds_3) f
  have q_power_ne_zero : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions⟩ (Subtype.ext h)
  have h_idempotent_4 : f = (g_at_base : F) / (h0 : F) := hfe.symm
  have gcd_ne_zero : (g_at_base : F) ≠ 0 := fun h => rational_in_zmultiples_implies_zero (by rw [h_idempotent_4, h, zero_div])
  have hle := LocalSubring.le_ofPrime algebraic_height_bounds_3 p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨g_at_base, hle g_at_base.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (g_at_base : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := localization_elements_as_fractions p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [h_idempotent_4, inv_div]; field_simp; linear_combination hc'
    have h_hg_at_zero : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero rational_in_zmultiples_implies_zero hcs
    have place_pos : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases g_prime_in_p : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ g_prime_in_p
    · exact ⟨s', s'.2, g', g'.2, h_hg_at_zero, hinv g' g_prime_in_p, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = g_at_base := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := localization_elements_as_fractions p c.2
    have hcf : (c : F) = f := by
      rw [h_idempotent_4]; field_simp; linear_combination hc'
    have place_pos : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, place_pos, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem integral_closure_finitely_generated (hX : transcendental_finite_adjoin) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have h_nonzero_finite : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := h_nonzero_finite.fg_top
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact g'.2
  · intro g hg
    have hmem : (⟨g, hg⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈
        Submodule.span (Algebra.adjoin k {x}) (t : Set _) := by
      rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (y : integralClosure (Algebra.adjoin k {x}) F) _ => (y : F) ∈ Algebra.adjoin k (insert x ((t.image Subtype.val : Finset F) : Set F)))
      ?_ ?_ ?_ ?_ hmem
    · intro y hy
      apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      simp only [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa using add_mem hy hz
    · intro r y _ hy
      change (r : F) * (y : F) ∈ _
      exact mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) r.2) hy

theorem main_implication_chain_holds_reduced_basis_valuation : implication_chain_ten_props_integral_closure := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := k) (F := F)
  have h_x0_not_in_image : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.upper_tail_sup 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, h_x0_not_in_image, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply h_x0_not_in_image c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := integral_closure_finitely_generated hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.to_fin_conversion (a y))).toNat : ℕ) : ℤ) with hc0_2
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.upper_tail_sup (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.to_fin_conversion (a y))).toNat) hy
      have h2 : (-(P.to_fin_conversion (a y))) ≤ ((-(P.to_fin_conversion (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.to_fin_conversion (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [hc0_2]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.upper_tail_sup 0 g ∧ P.upper_tail_sup (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2⟩
        refine ⟨by simpa using P.field_valuation_mul hM hg0 height_bound_with_discriminant_height_and_lattice_definitions, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.field_valuation_mul hM hg0 norm_le_one_2
        · simpa using P.field_valuation_mul hM height_bound_with_discriminant_height_and_lattice_definitions hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨height_bound_with_discriminant_height_and_lattice_definitions, norm_le_one_2⟩
        exact ⟨hA k F P _ _ _ hg0 height_bound_with_discriminant_height_and_lattice_definitions, by rw [map_add]; exact hA k F P _ _ _ hg1 norm_le_one_2⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.zero_algebraMap hC c, ?_⟩
        show P.upper_tail_sup (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.val_mono_valuation_algebraic_properties_3 (by omega) (P.zero_algebraMap hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have twisted_period_cond : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.upper_tail_sup (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, height_bound_with_discriminant_height_and_lattice_definitions, hhi, rfl⟩ :=
    element_as_integral_fraction hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have v_le_bound_expr : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ height_bound_with_discriminant_height_and_lattice_definitions]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ height_bound_with_discriminant_height_and_lattice_definitions, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [v_le_bound_expr]
  have log_ratio_bound_snd : P.upper_tail_sup 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.field_valuation_mul hM (P.val_sub_valuation_algebraic_properties_3 hM hA (twisted_period_cond g hg) (by simpa using P.field_valuation_mul hM hf (twisted_period_cond h hh))) log_ratio_bound_snd

end bounded_height_framework.reduced_basis_valuation
