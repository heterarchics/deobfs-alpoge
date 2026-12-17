import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace adjoin_root_injectivity_and_irreducibility

open Polynomial

theorem map_injective_hahn_series_coefficients_and_embeddings {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (h : R[X]) (hm : h.Monic) :
    Function.Injective (AdjoinRoot.map f h (h.map f) dvd_rfl) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    have key : (AdjoinRoot.map f h (h.map f) dvd_rfl).comp (AdjoinRoot.mk h) =
        (AdjoinRoot.mk (h.map f)).comp (mapRingHom f) := by
      ext a <;> simp
    have hx' : AdjoinRoot.mk (h.map f) (g.map f) = 0 := by
      rw [← hx]
      exact (RingHom.congr_fun key g).symm
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (hm.map f),
      ← map_modByMonic f hm] at hx'
    rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hm]
    exact (Polynomial.map_eq_zero_iff hf).mp hx'

theorem ring_is_fraction_ring {O F : Type} [CommRing O] [IsDomain O] [Field F] [Algebra O F]
    [IsFractionRing O F] (h : O[X]) (hm : h.Monic)
    [Fact (Irreducible (h.map (algebraMap O F)))] :
    letI := (AdjoinRoot.map (algebraMap O F) h (h.map (algebraMap O F)) dvd_rfl).toAlgebra
    IsFractionRing (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap O F))) := by
  let _ := (AdjoinRoot.map (algebraMap O F) h (h.map (algebraMap O F)) dvd_rfl).toAlgebra
  have inj := map_injective_hahn_series_coefficients_and_embeddings (algebraMap O F) (IsFractionRing.injective O F) h hm
  have : FaithfulSMul (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap O F))) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine IsFractionRing.of_field _ _ fun z => ?_
  induction z using AdjoinRoot.induction_on with
  | ih g =>
    obtain ⟨b, hb, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors O) g
    have corollary_Q : algebraMap O F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    refine ⟨AdjoinRoot.mk h (IsLocalization.integerNormalization (nonZeroDivisors O) g),
      AdjoinRoot.of h b, ?_⟩
    have key : (AdjoinRoot.map (algebraMap O F) h (h.map (algebraMap O F)) dvd_rfl).comp
        (AdjoinRoot.mk h) = (AdjoinRoot.mk (h.map (algebraMap O F))).comp
          (mapRingHom (algebraMap O F)) := by
      ext a <;> simp
    have e1 := RingHom.congr_fun key (IsLocalization.integerNormalization (nonZeroDivisors O) g)
    simp only [RingHom.comp_apply, coe_mapRingHom] at e1
    change AdjoinRoot.mk _ g = AdjoinRoot.map (algebraMap O F) h _ dvd_rfl _ /
      AdjoinRoot.map (algebraMap O F) h _ dvd_rfl _
    rw [e1, hg, AdjoinRoot.map_of,
      ← algebraMap_smul F b g, smul_eq_C_mul, map_mul, AdjoinRoot.mk_C,
      eq_div_iff ((_root_.map_ne_zero _).mpr corollary_Q), mul_comm]

end adjoin_root_injectivity_and_irreducibility

theorem tensor_domain_irreducible_extension_consequence : prop_o_field_extension_valuation_3 := by
  intro geom_structure h_intro_38 intro_hypothesis_8 h_bounded_2 M h hm hirr
  obtain ⟨h_irreducible_8, hdom, h_discrete_val_ring, -, h_trace_hyp⟩ := intro_hypothesis_8 M.O M.F h hm hirr
  have : Fact (Irreducible (h.map (algebraMap M.O M.F))) := ⟨h_irreducible_8⟩
  have hd : IsDomain (TensorProduct M.F (AdjoinRoot (h.map (algebraMap M.O M.F))) M.K) :=
    geom_structure M.F M.K M.function.1 M.function (AdjoinRoot (h.map (algebraMap M.O M.F)))
  have hq : (((h.map (algebraMap M.O M.F)).map
      (Algebra.TensorProduct.includeRight (R := M.F) (A := M.K)).toRingHom).map
        ((Algebra.TensorProduct.rid M.F M.F M.K).toRingEquiv :
          TensorProduct M.F M.K M.F →+* M.K)) =
      h.map (algebraMap M.O M.K) := by
    simp only [Polynomial.map_map]
    congr 1
    ext a
    simp [IsScalarTower.algebraMap_apply M.O M.F M.K, Algebra.smul_def]
  have h_irreducible_12 : Irreducible (h.map (algebraMap M.O M.K)) := by
    let e : AdjoinRoot (h.map (algebraMap M.O M.K)) ≃+*
        TensorProduct M.F (AdjoinRoot (h.map (algebraMap M.O M.F))) M.K :=
      (AdjoinRoot.mapRingEquiv (Algebra.TensorProduct.rid M.F M.F M.K).toRingEquiv _ _
        (by rw [hq])).symm.trans
        ((AdjoinRoot.tensorAlgEquiv (R := M.F) (T := M.K) (h.map (algebraMap M.O M.F)) _
          rfl).symm.toRingEquiv.trans (Algebra.TensorProduct.comm M.F M.K _).toRingEquiv)
    have := MulEquiv.isDomain _ e.toMulEquiv
    have hp : (Ideal.span {h.map (algebraMap M.O M.K)}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp this
    exact ((Ideal.span_singleton_prime (hm.map _).ne_zero).mp hp).irreducible
  have : Fact (Irreducible (h.map (algebraMap M.O M.K))) := ⟨h_irreducible_12⟩
  have hdvd : h.map (algebraMap M.O M.K) ∣
      (h.map (algebraMap M.O M.F)).map (algebraMap M.F M.K) :=
    ⟨1, by rw [mul_one, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]⟩
  let φ₁ := AdjoinRoot.map (algebraMap M.O M.F) h (h.map (algebraMap M.O M.F)) dvd_rfl
  let φ₂ := AdjoinRoot.map (algebraMap M.F M.K) _ _ hdvd
  let a₁ : Algebra (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap M.O M.F))) := φ₁.toAlgebra
  let a₂ : Algebra (AdjoinRoot (h.map (algebraMap M.O M.F)))
      (AdjoinRoot (h.map (algebraMap M.O M.K))) := φ₂.toAlgebra
  let a₃ : Algebra (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap M.O M.K))) :=
    (φ₂.comp φ₁).toAlgebra
  have t : IsScalarTower (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap M.O M.F)))
      (AdjoinRoot (h.map (algebraMap M.O M.K))) := IsScalarTower.of_algebraMap_eq' rfl
  have hfr := adjoin_root_injectivity_and_irreducibility.ring_is_fraction_ring (F := M.F) h hm
  have hfin : Module.Finite M.F (AdjoinRoot (h.map (algebraMap M.O M.F))) :=
    (AdjoinRoot.powerBasis (hm.map _).ne_zero).finite
  have halg : Algebra.IsAlgebraic M.F (AdjoinRoot (h.map (algebraMap M.O M.F))) :=
    Algebra.IsAlgebraic.of_finite _ _
  have gamma_def : IsScalarTower M.F M.K (AdjoinRoot (h.map (algebraMap M.O M.K))) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      simp [AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq']
  have q_parameter : IsScalarTower M.F (AdjoinRoot (h.map (algebraMap M.O M.F)))
      (AdjoinRoot (h.map (algebraMap M.O M.K))) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      show _ = φ₂ _
      simp [φ₂, AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq']
  have htop : IntermediateField.adjoin (AdjoinRoot (h.map (algebraMap M.O M.F)))
      (Set.range (algebraMap M.K (AdjoinRoot (h.map (algebraMap M.O M.K))))) = ⊤ := by
    rw [eq_top_iff]
    intro x hx0
    clear hx0
    have hx : x ∈ Algebra.adjoin M.K {AdjoinRoot.root (h.map (algebraMap M.O M.K))} := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy]
      have : AdjoinRoot.root (h.map (algebraMap M.O M.K)) =
          algebraMap _ _ (AdjoinRoot.root (h.map (algebraMap M.O M.F))) :=
        (AdjoinRoot.map_root _ _ _ _).symm
      rw [this]
      exact IntermediateField.algebraMap_mem _ _
    | algebraMap r => exact IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  have h_sum_elim_eq_2 := (h_intro_38 M.F M.K (AdjoinRoot (h.map (algebraMap M.O M.F)))
    (AdjoinRoot (h.map (algebraMap M.O M.K))) M.function halg htop).2.1
  have upper_half_apply : ∀ a, algebraMap (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap M.O M.K)))
      (AdjoinRoot.of h a) = RingEquiv.refl _ (AdjoinRoot.of _ (algebraMap M.O M.K a)) := by
    intro a
    show φ₂ (φ₁ _) = _
    simp [φ₁, φ₂, ← IsScalarTower.algebraMap_apply]
  have bounded_integral_power_and_root : algebraMap (AdjoinRoot h) (AdjoinRoot (h.map (algebraMap M.O M.K)))
      (AdjoinRoot.root h) = RingEquiv.refl _ (AdjoinRoot.root (h.map (algebraMap M.O M.K))) := by
    show φ₂ (φ₁ _) = _
    simp [φ₁, φ₂]
  have hat := h_bounded_2 M.O M.K (AdjoinRoot (h.map (algebraMap M.O M.K))) h (RingEquiv.refl _)
    M.torsor_construction hm upper_half_apply bounded_integral_power_and_root M.atlas
  let M' : auxiliary_polynomial_system_height_bound_transcendence :=
    { O := AdjoinRoot h
      F := AdjoinRoot (h.map (algebraMap M.O M.F))
      K := AdjoinRoot (h.map (algebraMap M.O M.K))
      domain := hdom
      discrete := h_discrete_val_ring
      algebra₁ := a₁
      algebra₂ := a₂
      h_alg_instance := a₃
      sub_fin_succ := t
      fraction := hfr
      h_perfect_field := Algebra.IsAlgebraic.perfectField M.F
      h_perfect_residue := h_trace_hyp M.h_perfect_residue
      function := h_sum_elim_eq_2
      torsor_construction := _
      atlas := hat }
  exact ⟨M', RingEquiv.refl _, RingEquiv.refl _, upper_half_apply, bounded_integral_power_and_root, fun c hc => ⟨c, hc, rfl⟩⟩

end bounded_height_framework.smooth_proper_integral_curve
