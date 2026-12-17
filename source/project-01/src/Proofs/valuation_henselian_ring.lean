module
public import Proofs.derivation_valuation_tower_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Polynomial IsLocalRing

private theorem valuation_subring_comap_eq {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    (B : ValuationSubring E) (W : ValuationSubring Ω)
    (hW : ∀ x : B, ((algebraMap E Ω).comp B.subtype) x ∈ W.toSubring)
    (hloc : IsLocalHom (((algebraMap E Ω).comp B.subtype).codRestrict W.toSubring hW)) :
    W.comap (algebraMap E Ω) = B := by
  ext x
  rw [ValuationSubring.mem_comap]
  refine ⟨fun hx => ?_, fun hx => hW ⟨x, hx⟩⟩
  by_contra hxB
  have hx0 : x ≠ 0 := by rintro rfl; exact hxB B.zero_mem
  have hinv : x⁻¹ ∈ B := (B.mem_or_inv_mem x).resolve_left hxB
  have hu : IsUnit (((algebraMap E Ω).comp B.subtype).codRestrict W.toSubring hW ⟨x⁻¹, hinv⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap E Ω x, hx⟩, ?_⟩
    apply Subtype.ext
    simp [hx0]
  obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hb' : (b : E) * x⁻¹ = 1 := congrArg Subtype.val hb
  rw [mul_inv_eq_one₀ hx0] at hb'
  exact hxB (hb' ▸ b.2)

private theorem nonunit_product_factor_gaussian_theta_transformations {Ω : Type} [Field Ω] (W : ValuationSubring Ω)
    (s : Multiset Ω) (hs : ∀ a ∈ s, a ∈ W) (h : s.prod ∈ W.nonunits) :
    ∃ a ∈ s, a ∈ W.nonunits := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, ValuationSubring.mem_nonunits_iff, map_one] at h
    exact absurd h (lt_irrefl _)
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    by_cases ha : a ∈ W.nonunits
    · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
    · have h1 : W.valuation a = 1 := le_antisymm
        ((W.valuation_le_one_iff a).2 (hs a (Multiset.mem_cons_self _ _)))
        (not_lt.1 (fun h' => ha ((W.mem_nonunits_iff).2 h')))
      rw [ValuationSubring.mem_nonunits_iff, map_mul, h1, one_mul,
        ← ValuationSubring.mem_nonunits_iff] at h
      obtain ⟨b, hb, hb'⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) h
      exact ⟨b, Multiset.mem_cons_of_mem hb, hb'⟩

private theorem unit_plus_maximal_ideal_is_unit {R : Type} [CommRing R] [IsLocalRing R] {u m : R}
    (hu : IsUnit u) (hm : m ∈ maximalIdeal R) : IsUnit (u + m) := by
  by_contra h
  have h' : u + m ∈ maximalIdeal R := (mem_maximalIdeal _).2 h
  have : u ∈ maximalIdeal R := by simpa using (maximalIdeal R).sub_mem h' hm
  exact (mem_maximalIdeal _).1 this hu

private theorem unique_extension_implies_henselian {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
    [IsAlgClosed Ω] [IsGalois E Ω] (B : ValuationSubring E)
    (hU : ∀ W₁ W₂ : ValuationSubring Ω, W₁.comap (algebraMap E Ω) = B →
      W₂.comap (algebraMap E Ω) = B → W₁ = W₂) :
    HenselianLocalRing B := by
  set φ : B →+* Ω := (algebraMap E Ω).comp B.subtype with hφ
  obtain ⟨W, hW, hloc⟩ := IsLocalRing.exists_factor_valuationRing φ
  have coeff_sum_bounded : W.comap (algebraMap E Ω) = B := valuation_subring_comap_eq B W hW hloc
  set ψ : B →+* W := φ.codRestrict W.toSubring hW
  have hσ : ∀ (σ : Ω ≃ₐ[E] Ω) (x : Ω), σ x ∈ W ↔ x ∈ W := by
    intro σ x
    have h := hU (W.comap (σ : Ω →+* Ω)) W ?_ coeff_sum_bounded
    · have h' := ValuationSubring.mem_comap (A := W) (f := (σ : Ω →+* Ω)) (x := x)
      rw [h] at h'
      exact h'.symm
    · rw [ValuationSubring.comap_comap]
      convert coeff_sum_bounded using 2
      ext y
      simp
  have nonunit_preservation : ∀ (σ : Ω ≃ₐ[E] Ω) (x : Ω), σ x ∈ W.nonunits ↔ x ∈ W.nonunits := by
    intro σ x
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
      hσ, map_eq_zero]
  have pred_trace : ∀ y : E, algebraMap E Ω y ∈ W.nonunits ↔ y ∈ B.nonunits := by
    intro y
    rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
      ← ValuationSubring.mem_comap (A := W), coeff_sum_bounded, map_eq_zero]
  have hfix : ∀ (σ : Ω ≃ₐ[E] Ω) (b : B), σ (φ b) = φ b := fun σ b => σ.commutes _
  have hcoe : ∀ (f : B[X]) (a : W), ((((f.map ψ).eval a : W)) : Ω) = f.eval₂ φ (a : Ω) := by
    intro f a
    rw [eval_map]
    exact hom_eval₂ f ψ W.subtype a
  refine { is_henselian := fun f hf a₀ h₀ h₁ => ?_ }
  set G : Polynomial Ω := f.map φ with hG
  have measurable_g : G.Monic := hf.map φ
  have hroots : ∀ α ∈ G.roots, α ∈ W := by
    intro α hα
    have hint : IsIntegral W α := by
      refine ⟨f.map ψ, hf.map ψ, ?_⟩
      have h := (mem_roots measurable_g.ne_zero).1 hα
      rw [IsRoot, hG, eval_map] at h
      rw [eval₂_map]
      exact h
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    exact hy ▸ y.2
  have hsplit : G = (G.roots.map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq measurable_g
      (IsAlgClosed.card_roots_eq_natDegree)).symm
  have heval : G.eval (φ a₀) = (G.roots.map fun a => φ a₀ - a).prod := by
    conv_lhs => rw [hsplit]
    rw [eval_multiset_prod, Multiset.map_map]
    simp
  have h_min_spec : G.eval (φ a₀) ∈ W.nonunits := by
    rw [hG, eval_map, eval₂_at_apply, hφ, RingHom.comp_apply, pred_trace,
]
    exact ValuationSubring.coe_mem_nonunits_iff.2 h₀
  rw [heval] at h_min_spec
  obtain ⟨d, hd, hdn⟩ := nonunit_product_factor_gaussian_theta_transformations W _ (by
    intro d hd
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hd
    exact W.sub_mem (hW a₀) (hroots α hα)) h_min_spec
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hd
  have roots_exist := hroots α hα
  have h_witness_1 : f.eval₂ φ α = 0 := by
    have h := (mem_roots measurable_g.ne_zero).1 hα
    rwa [IsRoot, hG, eval_map] at h
  have alpha_n_bound : α - φ a₀ ∈ W.nonunits := by
    rw [← neg_sub]
    exact neg_mem hdn
  have huniq : ∀ β : Ω, β ∈ W → f.eval₂ φ β = 0 → β - φ a₀ ∈ W.nonunits → β = α := by
    intro β h_beta_mem beta_is_root beta_prime_bound
    have hmax : ∀ (γ : W), (γ : Ω) - φ a₀ ∈ W.nonunits → γ - ψ a₀ ∈ maximalIdeal W := by
      intro γ hγ
      rw [← ValuationSubring.coe_mem_nonunits_iff]
      exact hγ
    have fderiv_of_smooth_map_differentiable : IsUnit ((f.map ψ).derivative.eval ⟨α, roots_exist⟩) := by
      have hu : IsUnit ((f.map ψ).derivative.eval (ψ a₀)) := by
        rw [derivative_map, eval_map, eval₂_at_apply]
        exact h₁.map ψ
      have hdvd := sub_dvd_eval_sub (⟨α, roots_exist⟩ : W) (ψ a₀) (f.map ψ).derivative
      have hm : (f.map ψ).derivative.eval ⟨α, roots_exist⟩ - (f.map ψ).derivative.eval (ψ a₀) ∈
          maximalIdeal W := by
        obtain ⟨c, hc⟩ := hdvd
        rw [hc]
        exact (maximalIdeal W).mul_mem_right _ (hmax ⟨α, roots_exist⟩ alpha_n_bound)
      simpa using unit_plus_maximal_ideal_is_unit hu hm
    have key := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
      (f := f.map ψ) (a := ⟨α, roots_exist⟩) (b := ⟨β, h_beta_mem⟩)
      (Subtype.ext (by rw [hcoe]; exact h_witness_1)) (Subtype.ext (by rw [hcoe]; exact beta_is_root)) (by
        rw [← mem_nonunits_iff, ← mem_maximalIdeal]
        have := (maximalIdeal W).sub_mem (hmax ⟨α, roots_exist⟩ alpha_n_bound) (hmax ⟨β, h_beta_mem⟩ beta_prime_bound)
        simpa using this) fderiv_of_smooth_map_differentiable
    exact (congrArg Subtype.val key).symm
  have transcendence_lift_instance : ∀ σ : Ω ≃ₐ[E] Ω, σ α = α := by
    intro σ
    refine huniq (σ α) ((hσ σ α).2 roots_exist) ?_ ?_
    · have h := hom_eval₂ f φ (σ : Ω →+* Ω) α
      have hc : (σ : Ω →+* Ω).comp φ = φ := RingHom.ext (hfix σ)
      rw [hc, h_witness_1, map_zero] at h
      exact h.symm
    · rw [← hfix σ a₀, ← map_sub, nonunit_preservation]
      exact alpha_n_bound
  obtain ⟨e, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed α).2 transcendence_lift_instance
  have heB : e ∈ B := by
    rw [← coeff_sum_bounded, ValuationSubring.mem_comap, he]
    exact roots_exist
  refine ⟨⟨e, heB⟩, ?_, ?_⟩
  · have hinj : Function.Injective φ :=
      (algebraMap E Ω).injective.comp Subtype.val_injective
    apply hinj
    rw [map_zero, ← eval₂_at_apply, hφ, RingHom.comp_apply]
    simpa [he] using h_witness_1
  · rw [← ValuationSubring.coe_mem_nonunits_iff, ← pred_trace]
    show algebraMap E Ω (e - (a₀ : E)) ∈ W.nonunits
    rw [map_sub, he]
    exact alpha_n_bound

theorem valuation_uniqueness_instance : valuation_uniqueness_implies_henselian_preservation := by
  intro hU L' N _ _ _ _ F h_val_subring_4 _ _ henselian_ring E hFE
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toRingHom.toAlgebra
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L' E).injective
  have : IsGalois E (AlgebraicClosure E) := inferInstance
  refine unique_extension_implies_henselian (Ω := AlgebraicClosure E) _ fun W₁ W₂ h₁ h₂ => ?_
  have hcomap : ∀ W : ValuationSubring (AlgebraicClosure E),
      W.comap (algebraMap E (AlgebraicClosure E)) = h_val_subring_4.comap (algebraMap E N) →
      W.comap (algebraMap F (AlgebraicClosure E)) = h_val_subring_4.comap (algebraMap F N) := by
    intro W hW
    rw [IsScalarTower.algebraMap_eq F E (AlgebraicClosure E), ← ValuationSubring.comap_comap, hW,
      ValuationSubring.comap_comap]
    rfl
  have : Algebra.IsAlgebraic F N := Algebra.IsAlgebraic.of_finite F N
  have is_algebraic : Algebra.IsAlgebraic F E := by
    refine ⟨fun x => ?_⟩
    let g : E →ₐ[F] N := { E.val.toRingHom with commutes' := fun _ => rfl }
    exact (isAlgebraic_algHom_iff g Subtype.val_injective).1
      (Algebra.IsAlgebraic.isAlgebraic (g x))
  have halg : Algebra.IsAlgebraic F (AlgebraicClosure E) := Algebra.IsAlgebraic.trans F E _
  exact hU F (AlgebraicClosure E) halg W₁ W₂ (by rw [hcomap W₁ h₁]; exact henselian_ring)
    (by rw [hcomap W₁ h₁, hcomap W₂ h₂])

end bounded_height_framework_2.gaussian_theta_transformations
