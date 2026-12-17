import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace extension_data_valuation_ring_integral_closure

variable {k : Type} [Field k]

lemma spec_preserves_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) :
    spec_map_of_ring_hom_galois_stabilizer_spec ψ ≫ spec_map_of_ring_hom_galois_stabilizer_spec φ = spec_map_of_ring_hom_galois_stabilizer_spec (ψ.comp φ) := by
  apply Over.OverMorphism.ext
  simp only [spec_map_of_ring_hom_galois_stabilizer_spec, Over.comp_left, Over.homMk_left, ← Spec.map_comp]
  rfl

def precompose_monoid_hom {X Y M : Over (Spec (.of k))} [MonObj M] (f : X ⟶ Y) : (Y ⟶ M) →* (X ⟶ M) where
  toFun g := f ≫ g
  map_one' := MonObj.comp_one f
  map_mul' := MonObj.comp_mul f

lemma relation_descend {K K' : Type} [Field K] [Field K'] (g : CommRingCat.of K ⟶ CommRingCat.of K')
    {X : Scheme.{0}} (u v : Spec (.of K) ⟶ X) (h : Spec.map g ≫ u = Spec.map g ≫ v) : u = v := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective u
  obtain ⟨⟨x', ψ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective v
  simp only [Scheme.SpecToEquivOfField_symm_apply, ← Category.assoc, ← Spec.map_comp] at h ⊢
  have h' : (⟨x, φ ≫ g⟩ : Σ x, X.residueField x ⟶ CommRingCat.of K') = ⟨x', ψ ≫ g⟩ :=
    (X.SpecToEquivOfField K').symm.injective (by simpa using h)
  obtain ⟨e, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h'
  dsimp only at e he
  subst e
  have : φ = ψ := by
    ext t
    apply g.hom.injective
    simpa using congr_arg (fun q => q.hom t) he
  rw [this]

lemma preimmersion_lift_exists {K K' : Type} [Field K] [Field K'] {X Y : Scheme.{0}} (j : Y ⟶ X) [IsPreimmersion j]
    (a : Spec (.of K) ⟶ X) (g : CommRingCat.of K ⟶ CommRingCat.of K') (h : Spec (.of K') ⟶ Y)
    (hh : Spec.map g ≫ a = h ≫ j) : ∃ b : Spec (.of K) ⟶ Y, b ≫ j = a := by
  obtain ⟨⟨x, φ⟩, rfl⟩ := (X.SpecToEquivOfField K).symm.surjective a
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hh ⊢
  obtain ⟨p⟩ : Nonempty (Spec (.of K')) := ⟨IsLocalRing.closedPoint K'⟩
  have hx : ∃ y, j y = x := ⟨h p, by
    have := congr_arg (fun f => f p) hh
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at this
    exact this.symm⟩
  obtain ⟨y, rfl⟩ := hx
  have hs : Surjective (j.residueFieldMap y) := by
    intro z
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨t, rfl⟩ := j.stalkMap_surjective y s
    exact ⟨X.residue _ t, congr_arg (fun q => q.hom t) (Scheme.residue_residueFieldMap j y)⟩
  have : IsIso (j.residueFieldMap y) := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(j.residueFieldMap y).hom.injective, hs⟩
  refine ⟨Spec.map (inv (j.residueFieldMap y) ≫ φ) ≫ Y.fromSpecResidueField y, ?_⟩
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]

def frobenius_fixed_subfield (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (m : ℕ) :
    IntermediateField k Ω :=
  { ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω).eqLocusField (RingHom.id Ω) with
    algebraMap_mem' := fun c => (FiniteField.frobeniusAlgHom k Ω ^ m).commutes c }

lemma frobenius_fixed_iff_pow_card {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ} {x : Ω} :
    x ∈ frobenius_fixed_subfield k Ω m ↔ x ^ (Fintype.card k ^ m) = x := by
  change (FiniteField.frobeniusAlgHom k Ω ^ m) x = x ↔ _
  simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma root_of_unity_in_valuation_subring_frobenius_spectrum_lifts {Ω : Type} [Field Ω] (O : ValuationSubring Ω) {N : ℕ} (hN : 2 ≤ N) {x : Ω}
    (hx : x ^ N = x) : x ∈ O := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rcases O.mem_or_inv_mem x with h | h
  · exact h
  by_cases h0 : x = 0
  · rw [h0]; exact O.zero_mem
  have h1 : x * x ^ n = 1 := by
    apply mul_right_cancel₀ h0
    rw [← _root_.pow_succ', _root_.one_mul, ← _root_.pow_succ, hx]
  have h2 : x = x⁻¹ ^ n := by
    rw [inv_pow]; exact eq_inv_of_mul_eq_one_left h1
  rw [h2]
  exact O.pow_mem h n

lemma frobenius_root_is_algebraic {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] {m : ℕ}
    (hm : 0 < m) {x : Ω} (hx : x ^ (Fintype.card k ^ m) = x) : IsAlgebraic k x :=
  ⟨Polynomial.X ^ Fintype.card k ^ m - Polynomial.X,
    FiniteField.X_pow_card_pow_sub_X_ne_zero k (by omega) Fintype.one_lt_card, by simp [hx]⟩

def flatness_restrict {k R Ω : Type} [Field k] [CommRing R] [Field Ω] [Algebra k R] [Algebra k Ω]
    (O : ValuationSubring Ω) [Algebra k O] (hk : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c)
    (f : R →ₐ[k] Ω) (hf : ∀ y, f y ∈ O) : R →ₐ[k] O :=
  { f.toRingHom.codRestrict O hf with
    commutes' := fun c => Subtype.ext ((f.commutes c).trans (hk c).symm) }

end extension_data_valuation_ring_integral_closure

theorem opaque_main_implication_chain_three : reduction_implication_chain := by
  intro h_inj_result k Ω _ _ _ _ B O hO
  let : Algebra k O := ((algebraMap k Ω).codRestrict O hO).toAlgebra
  have h_valuation_le_one : ∀ c, (algebraMap k O c : Ω) = algebraMap k Ω c := fun _ => rfl
  have : IsScalarTower k O Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp (algebraMap k O)).toAlgebra
  let incl : O →ₐ[k] Ω := IsScalarTower.toAlgHom k O Ω
  let res : O →ₐ[k] IsLocalRing.ResidueField O :=
    { IsLocalRing.residue O with commutes' := fun _ => rfl }
  have hres : ∀ a b : O, res a = res b → (a : Ω) - b ∈ O.nonunits := fun a b h =>
    O.mem_nonunits_iff_exists_mem_maximalIdeal.mpr ⟨_, Ideal.Quotient.eq.mp h⟩
  have hb := h_inj_result k O Ω B.toOver B.proper
  let E : (spec k O ⟶ B.toOver) ≃* (spec k Ω ⟶ B.toOver) :=
    MulEquiv.ofBijective (extension_data_valuation_ring_integral_closure.precompose_monoid_hom (spec_map_of_ring_hom_galois_stabilizer_spec incl)) hb
  let ρ := (extension_data_valuation_ring_integral_closure.precompose_monoid_hom (spec_map_of_ring_hom_galois_stabilizer_spec res)).comp E.symm.toMonoidHom
  have hρ : ∀ P, ρ P = spec_map_of_ring_hom_galois_stabilizer_spec res ≫ E.symm P := fun _ => rfl
  have hE : ∀ P Q, E.symm P = Q ↔ P = spec_map_of_ring_hom_galois_stabilizer_spec incl ≫ Q := fun P Q => E.symm_apply_eq
  refine ⟨ρ.ker, ?_, ?_⟩
  · intro σ τ Q hc
    have hQ : Q = spec_map_of_ring_hom_galois_stabilizer_spec incl ≫ E.symm Q := (hE Q _).mp rfl
    have key : ∀ (σ' : Ω →ₐ[k] Ω) (h : ∀ y : O, σ'.comp incl y ∈ O),
        ρ (spec_map_of_ring_hom_galois_stabilizer_spec σ' ≫ Q) = spec_map_of_ring_hom_galois_stabilizer_spec (res.comp (extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one (σ'.comp incl) h)) ≫
          E.symm Q := by
      intro σ' h
      have h0 : σ'.comp incl = incl.comp (extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one (σ'.comp incl) h) :=
        AlgHom.ext fun _ => rfl
      have h1 : E.symm (spec_map_of_ring_hom_galois_stabilizer_spec σ' ≫ Q) =
          spec_map_of_ring_hom_galois_stabilizer_spec (extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one (σ'.comp incl) h) ≫ E.symm Q := by
        rw [hE]
        conv_lhs => rw [hQ]
        rw [← Category.assoc, extension_data_valuation_ring_integral_closure.spec_preserves_composition, ← Category.assoc, extension_data_valuation_ring_integral_closure.spec_preserves_composition]
        exact congr_arg (fun a => spec_map_of_ring_hom_galois_stabilizer_spec a ≫ E.symm Q) h0
      rw [hρ, h1, ← Category.assoc, extension_data_valuation_ring_integral_closure.spec_preserves_composition]
    have h2 : res.comp (extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one (σ.comp incl) fun y => (hc y y.2).1) =
        res.comp (extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one (τ.comp incl) fun y => (hc y y.2).2.1) := by
      ext y
      apply Ideal.Quotient.eq.mpr
      obtain ⟨_, hm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp (hc y y.2).2.2
      exact hm
    rw [MonoidHom.mem_ker, map_div, key σ (fun y => (hc y y.2).1), key τ (fun y => (hc y y.2).2.1),
      h2, div_self']
  · intro m c hm hc
    have hq : 2 ≤ Fintype.card k ^ m :=
      (Fintype.one_lt_card (α := k)).trans_le (Nat.le_self_pow (by omega) _)
    let L := extension_data_valuation_ring_integral_closure.frobenius_fixed_subfield k Ω m
    have effective_transfer_hyp : ∀ x : L, algebraMap L Ω x ∈ O := fun x =>
      extension_data_valuation_ring_integral_closure.root_of_unity_in_valuation_subring_frobenius_spectrum_lifts O hq (extension_data_valuation_ring_integral_closure.frobenius_fixed_iff_pow_card.mp x.2)
    let alg_hom_5 : L →ₐ[k] Ω := IsScalarTower.toAlgHom k L Ω
    let j_invariant_from_period_pair : L →ₐ[k] O := extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one alg_hom_5 effective_transfer_hyp
    obtain ⟨⟨x, φ⟩, hx⟩ := (B.toOver.left.SpecToEquivOfField Ω).symm.surjective c.left
    simp only [Scheme.SpecToEquivOfField_symm_apply] at hx
    have hφ : ∀ t, φ t ∈ L := by
      have h1 : (Spec.map (CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)) ≫ Spec.map φ) ≫
            B.toOver.left.fromSpecResidueField x =
          Spec.map φ ≫ B.toOver.left.fromSpecResidueField x := by
        rw [Category.assoc, hx]
        exact congr_arg (fun f => f.left) hc
      rw [← Spec.map_comp] at h1
      have h2 : (⟨x, φ ≫ CommRingCat.ofHom
          ((FiniteField.frobeniusAlgHom k Ω ^ m : Ω →ₐ[k] Ω) : Ω →+* Ω)⟩ :
            Σ x, B.toOver.left.residueField x ⟶ CommRingCat.of Ω) = ⟨x, φ⟩ :=
        (B.toOver.left.SpecToEquivOfField Ω).symm.injective h1
      obtain ⟨_, he⟩ := Scheme.SpecToEquivOfField_eq_iff.mp h2
      intro t
      have h3 := congr_arg (fun q => q.hom t) he
      simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.id_comp,
        CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
      exact h3
    let h_galois_embedding : B.toOver.left.residueField x ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (φ.hom.codRestrict L hφ)
    have h_phi_eq_i : h_galois_embedding ≫ CommRingCat.ofHom alg_hom_5.toRingHom = φ := by ext t; rfl
    let spec_morphism : Spec (.of L) ⟶ B.toOver.left := Spec.map h_galois_embedding ≫ B.toOver.left.fromSpecResidueField x
    have spec_map_comp_eq : Spec.map (CommRingCat.ofHom alg_hom_5.toRingHom) ≫ spec_morphism = c.left := by
      rw [← hx, ← Category.assoc, ← Spec.map_comp, h_phi_eq_i]
    have over_field : spec_morphism ≫ B.toOver.hom = (spec k L).hom := by
      apply extension_data_valuation_ring_integral_closure.relation_descend (CommRingCat.ofHom alg_hom_5.toRingHom)
      rw [← Category.assoc, spec_map_comp_eq, Over.w c]
      change Spec.map (CommRingCat.ofHom (algebraMap k Ω)) = Spec.map (CommRingCat.ofHom
        alg_hom_5.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap k L))
      rw [← Spec.map_comp]
      rfl
    let supported_by_K_only : spec k L ⟶ B.toOver := Over.homMk spec_morphism over_field
    have supported_by_k : spec_map_of_ring_hom_galois_stabilizer_spec alg_hom_5 ≫ supported_by_K_only = c := Over.OverMorphism.ext spec_map_comp_eq
    have h_special_derivation : E.symm c = spec_map_of_ring_hom_galois_stabilizer_spec j_invariant_from_period_pair ≫ supported_by_K_only := by
      rw [hE]
      conv_lhs => rw [← supported_by_k]
      rw [← Category.assoc, extension_data_valuation_ring_integral_closure.spec_preserves_composition]
      rfl
    have h_teichmuller_mem : ρ c = spec_map_of_ring_hom_galois_stabilizer_spec (res.comp j_invariant_from_period_pair) ≫ supported_by_K_only := by
      rw [hρ, h_special_derivation, ← Category.assoc, extension_data_valuation_ring_integral_closure.spec_preserves_composition]
    refine ⟨fun pow_le_house_pow => ?_, fun R _ _ j f hj hf hN => ?_⟩
    · rw [MonoidHom.mem_ker, h_teichmuller_mem] at pow_le_house_pow
      have h1 : supported_by_K_only = 1 := by
        apply Over.OverMorphism.ext
        apply extension_data_valuation_ring_integral_closure.relation_descend (CommRingCat.ofHom (res.comp j_invariant_from_period_pair).toRingHom)
        exact congr_arg (fun f => f.left) (pow_le_house_pow.trans (MonObj.comp_one (spec_map_of_ring_hom_galois_stabilizer_spec (res.comp j_invariant_from_period_pair))).symm)
      rw [← supported_by_k, h1, MonObj.comp_one]
    · have hj' : IsPreimmersion j.left := hj.toIsPreimmersion
      let mv_poly_int_to_complex_reindex : R →ₐ[k] O := extension_data_valuation_ring_integral_closure.flatness_restrict O h_valuation_le_one f hf
      have h_conjugation : E.symm (spec_map_of_ring_hom_galois_stabilizer_spec f ≫ j) = spec_map_of_ring_hom_galois_stabilizer_spec mv_poly_int_to_complex_reindex ≫ j := by
        rw [hE, ← Category.assoc, extension_data_valuation_ring_integral_closure.spec_preserves_composition]
        rfl
      rw [MonoidHom.mem_ker, map_div, div_eq_one, h_teichmuller_mem, hρ, h_conjugation, ← Category.assoc,
        extension_data_valuation_ring_integral_closure.spec_preserves_composition] at hN
      have hN' := congr_arg (fun f => f.left) hN
      simp only [Over.comp_left] at hN'
      obtain ⟨b, hb⟩ := extension_data_valuation_ring_integral_closure.preimmersion_lift_exists j.left spec_morphism (CommRingCat.ofHom (res.comp j_invariant_from_period_pair).toRingHom)
        (Spec.map (CommRingCat.ofHom (res.comp mv_poly_int_to_complex_reindex).toRingHom)) hN'.symm
      obtain ⟨h, rfl⟩ := Spec.map_surjective b
      have hk : CommRingCat.ofHom (algebraMap k R) ≫ h = CommRingCat.ofHom (algebraMap k L) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        have h1 : j.left ≫ B.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) := Over.w j
        rw [← h1, ← Category.assoc, hb]
        exact over_field
      let defect_function : R →ₐ[k] L := { h.hom with commutes' := fun c => congr_arg (fun q => q.hom c) hk }
      have g_in_closure : spec_map_of_ring_hom_galois_stabilizer_spec defect_function ≫ j = supported_by_K_only := Over.OverMorphism.ext hb
      refine ⟨alg_hom_5.comp defect_function, ?_, fun y => ⟨?_, ?_⟩⟩
      · rw [← extension_data_valuation_ring_integral_closure.spec_preserves_composition, Category.assoc, g_in_closure, supported_by_k]
      · exact extension_data_valuation_ring_integral_closure.frobenius_root_is_algebraic hm (extension_data_valuation_ring_integral_closure.frobenius_fixed_iff_pow_card.mp (defect_function y).2)
      · have h2 : Spec.map (CommRingCat.ofHom (res.comp mv_poly_int_to_complex_reindex).toRingHom) =
            Spec.map (h ≫ CommRingCat.ofHom (res.comp j_invariant_from_period_pair).toRingHom) := by
          rw [Spec.map_comp]
          apply (cancel_mono j.left).mp
          rw [Category.assoc, hb]
          exact hN'
        exact hres (mv_poly_int_to_complex_reindex y) (j_invariant_from_period_pair (defect_function y)) (congr_arg (fun q => q.hom y) (Spec.map_injective h2))

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
