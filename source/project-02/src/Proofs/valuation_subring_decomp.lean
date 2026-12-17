import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_result_42

open Module IsLocalRing

variable {F K : Type} [Field F] [Field K] [Algebra F K]

def hahn_series_algebra_map_eventual_arithmetic_properties (B : Subalgebra F K) (W : ValuationSubring K) (h : ∀ b : B, b.1 ∈ W) : B →+* W where
  toFun b := ⟨b.1, h b⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem var_selector (B : Subalgebra F K) (hB : dedekind_fraction_ring_structure B) (W : ValuationSubring K) (htop : W ≠ ⊤)
    (h : ∀ b : B, b.1 ∈ W) (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B) :
    Function.Surjective ((residue W).comp (hahn_series_algebra_map_eventual_arithmetic_properties B W h)) ∧
      (RingHom.ker ((residue W).comp (hahn_series_algebra_map_eventual_arithmetic_properties B W h))).IsMaximal ∧
      RingHom.ker ((residue W).comp (hahn_series_algebra_map_eventual_arithmetic_properties B W h)) ≠ ⊥ ∧
      ∀ b, b ∈ RingHom.ker ((residue W).comp (hahn_series_algebra_map_eventual_arithmetic_properties B W h)) ↔ W.valuation b.1 < 1 := by
  have := hB.is_dedekind_domain_2
  set q := (residue W).comp (hahn_series_algebra_map_eventual_arithmetic_properties B W h) with hq
  have hmem : ∀ b, b ∈ RingHom.ker q ↔ W.valuation b.1 < 1 := by
    intro b
    rw [RingHom.mem_ker, hq, RingHom.comp_apply, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  have hprime : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  have kernel_nonzero : RingHom.ker q ≠ ⊥ := by
    intro hbot
    apply htop
    rw [eq_top_iff]
    intro z _
    have := hB.fraction
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have hy1 : W.valuation y.1 = 1 := by
      refine le_antisymm ((W.valuation_le_one_iff _).2 (h y)) ?_
      refine not_lt.1 fun hlt => hy0 ?_
      have : y ∈ RingHom.ker q := (hmem y).2 hlt
      rw [hbot] at this
      exact (Submodule.mem_bot _).1 this
    rw [← W.valuation_le_one_iff, map_div₀]
    change W.valuation x.1 / W.valuation y.1 ≤ 1
    rw [hy1, div_one]
    exact (W.valuation_le_one_iff _).2 (h x)
  have hmax : (RingHom.ker q).IsMaximal := hprime.isMaximal kernel_nonzero
  refine ⟨?_, hmax, kernel_nonzero, hmem⟩
  intro r
  obtain ⟨w, rfl⟩ := residue_surjective r
  obtain ⟨s, hsB, hs1, approximation_bound_transfer⟩ := happ w.1 w.2
  have hs : (⟨s, hsB⟩ : B) ∉ RingHom.ker q := fun hk => by
    have := (hmem _).1 hk
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  obtain ⟨y, i, hi, hyi⟩ := hmax.exists_inv hs
  refine ⟨y * ⟨s * w.1, approximation_bound_transfer⟩, ?_⟩
  have h_inv_ge_one : q i = 0 := hi
  have h1 : q y * q ⟨s, hsB⟩ = 1 := by
    have := congrArg q hyi
    rw [map_add, map_mul, h_inv_ge_one, add_zero, map_one] at this
    exact this
  have h2 : q ⟨s * w.1, approximation_bound_transfer⟩ = q ⟨s, hsB⟩ * residue W w := by
    rw [hq, RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
    rfl
  rw [map_mul, h2, ← mul_assoc, h1, one_mul]

theorem valuation_subring_order_from_subalgebra (B : Subalgebra F K) (W W' : ValuationSubring K)
    (h' : ∀ b : B, b.1 ∈ W') (happ : ∀ f ∈ W, ∃ s ∈ B, W.valuation s = 1 ∧ s * f ∈ B)
    (existence_of_differentiable_determinant_function : ∀ b : B, W.valuation b.1 < 1 ↔ W'.valuation b.1 < 1) : W ≤ W' := by
  intro f hf
  obtain ⟨s, hsB, hs1, approximation_bound_transfer⟩ := happ f hf
  have hs' : W'.valuation s = 1 := by
    refine le_antisymm ((W'.valuation_le_one_iff _).2 (h' ⟨s, hsB⟩)) (not_lt.1 fun hlt => ?_)
    have := (existence_of_differentiable_determinant_function ⟨s, hsB⟩).2 hlt
    change W.valuation s < 1 at this
    rw [hs1] at this
    exact lt_irrefl _ this
  rw [← W'.valuation_le_one_iff]
  have := (W'.valuation_le_one_iff _).2 (h' ⟨s * f, approximation_bound_transfer⟩)
  change W'.valuation (s * f) ≤ 1 at this
  rwa [map_mul, hs', one_mul] at this

theorem ideal_sheaf_data_infimum (B : Subalgebra F K) (hB : dedekind_fraction_ring_structure B) {ι : Type} [Fintype ι]
    (W : ι → ValuationSubring K) (hinj : Function.Injective W) (htop : ∀ i, W i ≠ ⊤)
    (h : ∀ i (b : B), b.1 ∈ W i)
    (happ : ∀ i, ∀ f ∈ W i, ∃ s ∈ B, (W i).valuation s = 1 ∧ s * f ∈ B) :
    ∃ (I : Ideal B) (p : ι → Ideal B) (_ : ∀ i, (p i).IsMaximal),
      (∀ b, b ∈ I ↔ ∀ i, (W i).valuation b.1 < 1) ∧ I ≠ ⊥ ∧ I.IsRadical ∧
      finrank F (B ⧸ I) = ∑ i, finrank F (B ⧸ p i) ∧
      ∀ i, ∃ ρ : W i →+* B ⧸ p i, Function.Surjective ρ ∧
        ∀ (b : B) (w : W i), w.1 = b.1 → ρ w = Ideal.Quotient.mk (p i) b := by
  have := hB.is_dedekind_domain_2
  have := hB.finiteType
  let q : ∀ i, B →+* ResidueField (W i) := fun i => (residue (W i)).comp (hahn_series_algebra_map_eventual_arithmetic_properties B (W i) (h i))
  have hq := fun i => var_selector B hB (W i) (htop i) (h i) (happ i)
  let p : ι → Ideal B := fun i => RingHom.ker (q i)
  have hmax : ∀ i, (p i).IsMaximal := fun i => (hq i).2.1
  have kernel_nonzero : ∀ i, p i ≠ ⊥ := fun i => (hq i).2.2.1
  have hmem : ∀ i b, b ∈ p i ↔ (W i).valuation b.1 < 1 := fun i => (hq i).2.2.2
  have hcop : Pairwise (Function.onFun IsCoprime p) := by
    intro i i' hii
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    refine (hmax i).coprime_of_ne (hmax i') fun hp => hii (hinj (le_antisymm ?_ ?_))
    · exact valuation_subring_order_from_subalgebra B _ _ (h i') (happ i) fun b => by rw [← hmem, ← hmem, hp]
    · exact valuation_subring_order_from_subalgebra B _ _ (h i) (happ i') fun b => by rw [← hmem, ← hmem, hp]
  refine ⟨⨅ i, p i, p, hmax, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [Ideal.mem_iInf, hmem]
  · choose a ha ha0 using fun i => Submodule.exists_mem_ne_zero_of_ne_bot (kernel_nonzero i)
    intro hbot
    have hc : ∏ i, a i ∈ ⨅ i, p i := by
      rw [Ideal.mem_iInf]
      intro i
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
      rw [hd]
      exact Ideal.mul_mem_right _ _ (ha i)
    rw [hbot, Ideal.mem_bot] at hc
    exact Finset.prod_ne_zero_iff.2 (fun i _ => ha0 i) hc
  · exact Ideal.isRadical_iInf _ fun i => (hmax i).isPrime.isRadical
  · have e : (B ⧸ ⨅ i, p i) ≃ₐ[F] ∀ i, B ⧸ p i :=
      AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient p hcop) fun r => by
        rw [← Ideal.Quotient.mk_algebraMap]
        funext i
        exact (Ideal.quotientInfToPiQuotient_mk' p _ i).trans
          (Ideal.Quotient.mk_algebraMap F (p i) r)
    have : ∀ i, Module.Finite F (B ⧸ p i) := fun i => by
      have := hmax i
      let := Ideal.Quotient.field (p i)
      have : Algebra.FiniteType F (B ⧸ p i) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ F (p i))
          (Ideal.Quotient.mkₐ_surjective F (p i))
      exact finite_of_finite_type_of_isJacobsonRing F (B ⧸ p i)
    have : ∀ i, Module.Free F (B ⧸ p i) := fun i => Module.Free.of_divisionRing F _
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  · intro i
    let e := RingHom.quotientKerEquivOfSurjective (hq i).1
    refine ⟨e.symm.toRingHom.comp (residue (W i)), e.symm.surjective.comp residue_surjective, ?_⟩
    intro b w hw
    have hw' : residue (W i) w = q i b := by
      show residue (W i) w = residue (W i) (hahn_series_algebra_map_eventual_arithmetic_properties B (W i) (h i) b)
      congr 1
      exact Subtype.ext hw
    show e.symm (residue (W i) w) = _
    rw [hw']
    exact RingHom.quotientKerEquivOfSurjective_symm_apply (hq i).1 b

end main_result_42

theorem main_result_42 : implies_multi_hypothesis_b := by
  intro b h_weighted_bound_6 hV F _ _ P j hj
  obtain ⟨h_le_hi, -, hG, -⟩ := b.words' F P.C
  have h_prob : transcendental_extension_field_extension_valuation F P.C.field := h_le_hi.1
  obtain ⟨φ, phi_exists, h_phi_component⟩ := b.has_neg_order_element F P.C.field P.C.genus_2 j hG hj.1
  obtain ⟨h_gen_witness_2, -, h_exists_7⟩ := h_weighted_bound_6 F P.C.field P.C.genus_2 j hG hj.1 φ (-(j φ).order).toNat phi_exists
    (by omega) (by omega)
  have hB : dedekind_fraction_ring_structure (convex_closure F φ) := (b.transcendental_valuation F P.C.field h_prob φ h_gen_witness_2).1.1
  have aeval_homogeneous_scaling_span_integrality_transcendence : Algebra.Smooth F (convex_closure F φ) := (b.smooth_algebras_map F P.C.field h_prob _ hB).1
  obtain ⟨hreg, analyticity_hyp⟩ := b.main_hypotheses_bundle F P.C.field P.C.genus_2 j hG hj.1
  have is_unit_preserved_under_ring_map : (convex_closure F φ).map j = valuation_adjoin_subalgebra j := by
    ext y
    rw [Subalgebra.mem_map, hreg]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_exists_7 f).1 hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨f, (h_exists_7 f).2 hf, rfl⟩
  have h_ring_hom_inj : Function.Injective j := j.toRingHom.injective
  let eB : convex_closure F φ ≃ₐ[F] valuation_adjoin_subalgebra j :=
    ((convex_closure F φ).equivMapOfInjective j h_ring_hom_inj).trans (Subalgebra.equivOfEq _ _ is_unit_preserved_under_ring_map)
  have heB : ∀ c, ((eB c : valuation_adjoin_subalgebra j) : _) = j c.1 := fun c => rfl
  obtain ⟨⟨add_order_eq_n, sieve_nonzero_cond⟩, -⟩ := b.cardinality_delta_norm_bounds F P.C.field P.C.genus_2 j hG hj.1
  refine ⟨⟨Algebra.Smooth.of_equiv eB, add_order_eq_n, sieve_nonzero_cond⟩, ?_⟩
  obtain ⟨-, eL, h_cast_ne_zero⟩ := b.valuation_local_props F P.C
  let W : P.Δ → ValuationSubring P.C.field := fun y => (eL y.1).1
  have hW : ∀ y : P.Δ, (W y).toSubring = stalk_image_subring y.1 := fun y => (h_cast_ne_zero y.1).1
  have h_injective_w : Function.Injective W := fun y y' h_eval_pair =>
    Subtype.ext (eL.injective (Subtype.ext h_eval_pair))
  have w_ne_top : ∀ y : P.Δ, W y ≠ ⊤ := fun y =>
    ((hV F P.C y.1 (W y) (hW y)).2.1).1 (P.closed y.1 y.2)
  have hsub : ∀ (y : P.Δ) (c : convex_closure F φ), c.1 ∈ W y := by
    intro y c
    refine (h_exists_7 c.1).1 c.2 (W y) (eL y.1).2 ?_
    by_contra kernel_nonzero
    simp only [not_exists, not_and, not_lt] at kernel_nonzero
    have hx : W y = (eL P.x.sequence_term).1 := by
      apply ValuationSubring.toSubring_injective
      rw [(h_cast_ne_zero P.x.sequence_term).1]
      ext z
      change z ∈ W y ↔ z ∈ stalk_image_subring P.x.sequence_term
      rw [← hj.2 z]
      exact ⟨kernel_nonzero z, analyticity_hyp (W y) (eL y.1).2 kernel_nonzero z⟩
    have hyx : y.1 = P.x.sequence_term := eL.injective (Subtype.ext hx)
    exact P.off (hyx ▸ y.2)
  have happ : ∀ (y : P.Δ), ∀ f ∈ W y,
      ∃ s ∈ convex_closure F φ, (W y).valuation s = 1 ∧ s * f ∈ convex_closure F φ := by
    intro y
    have hO := b.valuation_props P.C.field (convex_closure F φ).toSubring hB.is_dedekind_domain_2 hB.fraction
    exact (hO.2.2 (W y) fun f hf => hsub y ⟨f, hf⟩).1
  obtain ⟨I₀, p, p_is_maximal, hI₀, kernel_nonzero, delta_bound_hypothesis, hfin, hρ⟩ :=
    main_result_42.ideal_sheaf_data_infimum (convex_closure F φ) hB W h_injective_w w_ne_top hsub happ
  let I : Ideal (valuation_adjoin_subalgebra j) := Ideal.comap (eB.symm : valuation_adjoin_subalgebra j →+* convex_closure F φ) I₀
  have h_ideal_property : ∀ a, a ∈ I ↔ eB.symm a ∈ I₀ := fun a => Ideal.mem_comap
  have eq_maximal_ideal : I = Ideal.map (eB : convex_closure F φ →+* valuation_adjoin_subalgebra j) I₀ := by
    refine le_antisymm (fun a ha => ?_) (Ideal.map_le_iff_le_comap.2 fun c hc => ?_)
    · have := Ideal.mem_map_of_mem (eB : convex_closure F φ →+* valuation_adjoin_subalgebra j) ((h_ideal_property a).1 ha)
      simpa using this
    · rw [Ideal.mem_comap, h_ideal_property]
      simpa using hc
  refine ⟨I, ?_, ?_, ?_, ?_⟩
  · intro f a bilinear_form_add_left_pointwise_product_bilinear_shift
    have hpre : (eB.symm a).1 = f := h_ring_hom_inj (by rw [← heB, AlgEquiv.apply_symm_apply, bilinear_form_add_left_pointwise_product_bilinear_shift])
    rw [h_ideal_property, hI₀, hpre]
    constructor
    · intro H y hy
      exact ((hV F P.C y _ (hW ⟨y, hy⟩)).1 f).2 (H ⟨y, hy⟩)
    · intro H y
      exact ((hV F P.C y.1 _ (hW y)).1 f).1 (H y.1 y.2)
  · intro hbot
    apply kernel_nonzero
    rw [eq_bot_iff]
    intro c hc
    have h_is_integral_19 : eB c ∈ I := by
      rw [h_ideal_property, AlgEquiv.symm_apply_apply]
      exact hc
    rw [hbot, Ideal.mem_bot] at h_is_integral_19
    rw [Ideal.mem_bot]
    exact eB.injective (h_is_integral_19.trans (map_zero eB).symm)
  · exact delta_bound_hypothesis.comap _
  · rw [LinearEquiv.finrank_eq (Ideal.quotientEquivAlg I₀ I eB eq_maximal_ideal).symm.toLinearEquiv, hfin,
      Pair.frame_degree, ← Finset.sum_coe_sort P.Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨ρ, term_nqxpzj, num_den_bound⟩ := hρ y
    have := p_is_maximal y
    let := Ideal.Quotient.field (p y)
    refine ((hV F P.C y.1 (W y) (hW y)).2.2 (convex_closure F φ ⧸ p y) ρ term_nqxpzj fun a w hw => ?_).symm
    rw [num_den_bound (algebraMap F (convex_closure F φ) a) w hw, Ideal.Quotient.mk_algebraMap]

end bounded_height_framework.smooth_proper_integral_curve
