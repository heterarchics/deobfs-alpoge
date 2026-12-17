import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace alg_equiv_adjoin_integrality

open IntermediateField
open scoped LaurentSeries

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem map_adjoins_under_equiv (e : K ≃ₐ[k] K') (φ : K) :
    IntermediateField.map (e : K →ₐ[k] K') k⟮φ⟯ = k⟮e φ⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem finite_dimensional_adjoin_preserved (e : K ≃ₐ[k] K') (φ : K) [FiniteDimensional k⟮φ⟯ K] :
    FiniteDimensional k⟮e φ⟯ K' := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (map_adjoins_under_equiv e φ))).toRingEquiv
  exact Module.Finite.of_equiv_equiv i e.toRingEquiv (by ext x; rfl)

theorem finrank_adjoin_invariant (e : K ≃ₐ[k] K') (φ : K) :
    Module.finrank k⟮e φ⟯ K' = Module.finrank k⟮φ⟯ K := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (map_adjoins_under_equiv e φ))).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext x; rfl)).symm

theorem finite_dimensional_adjoin_iff (e : K ≃ₐ[k] K') (φ : K) :
    FiniteDimensional k⟮e φ⟯ K' ↔ FiniteDimensional k⟮φ⟯ K := by
  constructor
  · intro h
    have := finite_dimensional_adjoin_preserved e.symm (e φ)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h
    exact finite_dimensional_adjoin_preserved e φ

theorem transcendental_invariant_under_equiv (e : K ≃ₐ[k] K') (φ : K) :
    Transcendental k (e φ) ↔ Transcendental k φ :=
  (isAlgebraic_algHom_iff e.toAlgHom e.injective).not

theorem hahn_series_map_subtype_range (e : K ≃ₐ[k] K') (φ : K) :
    e φ ∈ (algebraMap k K').range ↔ φ ∈ (algebraMap k K).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, e.injective (by rw [e.commutes, ha])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (e.commutes a).symm⟩

theorem alg_equiv_preserves_integrality (e : K ≃ₐ[k] K') (x f : K) (h : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k {e x}) (e f) := by
  have hmem : ∀ y : Algebra.adjoin k {x}, e y ∈ Algebra.adjoin k {e x} := by
    intro y
    rw [show Algebra.adjoin k {e x} = (Algebra.adjoin k {x}).map e.toAlgHom by
      rw [← Algebra.adjoin_image, Set.image_singleton]; rfl]
    exact ⟨y, y.2, rfl⟩
  let φ' := (e.toAlgHom.comp (Algebra.adjoin k {x}).val).codRestrict _ hmem
  exact IsIntegral.map_of_comp_eq (φ' : Algebra.adjoin k {x} →+* Algebra.adjoin k {e x})
    (e : K →+* K') (by ext y; rfl) h

theorem alg_equiv_image_integrality_set (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    (e : K → K') '' {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)} =
    {f | IsIntegral (Algebra.adjoin k {e φ}) f ∧
      IsIntegral (Algebra.adjoin k {(e φ)⁻¹}) (f / e φ ^ m)} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨alg_equiv_preserves_integrality e φ f h1, ?_⟩
    have := alg_equiv_preserves_integrality e φ⁻¹ (f / φ ^ m) h2
    rw [map_inv₀, map_div₀, map_pow] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm f', ⟨?_, ?_⟩, by simp⟩
    · have := alg_equiv_preserves_integrality e.symm (e φ) f' h1
      rw [AlgEquiv.symm_apply_apply] at this
      exact this
    · have := alg_equiv_preserves_integrality e.symm (e φ)⁻¹ (f' / e φ ^ m) h2
      rw [map_inv₀, map_div₀, map_pow, AlgEquiv.symm_apply_apply] at this
      exact this

theorem alg_equiv_module_map_compat (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    integral_submodule_height_bound_conjectures_3 k (e φ) m = (integral_submodule_height_bound_conjectures_3 k φ m).map e.toLinearEquiv.toLinearMap := by
  unfold integral_submodule_height_bound_conjectures_3
  rw [Submodule.map_span]
  congr 1
  exact (alg_equiv_image_integrality_set e φ m).symm

theorem alg_equiv_module_finrank_eq (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    Module.finrank k (integral_submodule_height_bound_conjectures_3 k (e φ) m) = Module.finrank k (integral_submodule_height_bound_conjectures_3 k φ m) := by
  rw [alg_equiv_module_map_compat e φ m, LinearEquiv.finrank_map_eq]

theorem alg_equiv_transfer_property_g (e : K ≃ₐ[k] K') (g : ℕ) (h : transcendental_growth_condition k K' g) : transcendental_growth_condition k K g := by
  obtain ⟨⟨φ', hφ'⟩, h2⟩ := h
  refine ⟨⟨e.symm φ', fun hm => hφ' ?_⟩, fun φ hφ => ?_⟩
  · simpa using (hahn_series_map_subtype_range e (e.symm φ')).2 hm
  · obtain ⟨ht, hf, homogeneous_form_eval_diophantine_approximation_main_2⟩ := h2 (e φ) (fun hm => hφ ((hahn_series_map_subtype_range e φ).1 hm))
    refine ⟨(transcendental_invariant_under_equiv e φ).1 ht, (finite_dimensional_adjoin_iff e φ).1 hf, ?_⟩
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with m hm
    rwa [alg_equiv_module_finrank_eq, finrank_adjoin_invariant] at hm

def valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality (e : K ≃ₐ[k] K') (V' : ValuationSubring K') : V'.comap (e : K →+* K') →+* V' where
  toFun x := ⟨e x, x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem symm_mem_comap_valuation_subring (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    e.symm y.1 ∈ V'.comap (e : K →+* K') := by
  rw [ValuationSubring.mem_comap]
  simp

theorem comap_ring_hom_left_inverse (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality e V' ⟨e.symm y.1, symm_mem_comap_valuation_subring e V' y⟩ = y := by
  ext
  simp [valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality]

theorem comap_ring_hom_surjective (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    Function.Surjective (valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality e V') := by
  intro y
  exact ⟨_, comap_ring_hom_left_inverse e V' y⟩

theorem comap_ring_hom_preserves_base_field_image (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality e V' '' {f | f.1 ∈ (algebraMap k K).range} = {f | f.1 ∈ (algebraMap k K').range} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (hahn_series_map_subtype_range e f.1).2 hf
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap k K a, ?_⟩, ⟨a, rfl⟩, ?_⟩
    · rw [ValuationSubring.mem_comap]
      simp [ha]
    · ext
      simp [valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality, ha]

theorem alg_equiv_transfer_absolute_value_property (e : K ≃ₐ[k] K') (g : ℕ) (w : AbsoluteValue k ℝ) (h : local_growth_realization K' g w) :
    local_growth_realization K g w := by
  obtain ⟨V', κ, L, _, _, _, ρ', φ', hw, hs, hc, hg, hφ, hd⟩ := h
  refine ⟨V'.comap (e : K →+* K'), κ, L, inferInstance, inferInstance, inferInstance,
    ρ'.comp (valuation_subring_comap_ring_hom_alg_equiv_adjoin_integrality e V'), ⟨e.symm φ'.1, symm_mem_comap_valuation_subring e V' φ'⟩, fun a => ?_,
    hs.comp (comap_ring_hom_surjective e V'), ?_, hg, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← hw a]
    simp
  · rw [RingHom.coe_comp, Set.image_comp, comap_ring_hom_preserves_base_field_image, hc]
  · rwa [RingHom.comp_apply, comap_ring_hom_left_inverse]
  · rw [RingHom.comp_apply, comap_ring_hom_left_inverse, hd, ← finrank_adjoin_invariant e, AlgEquiv.apply_symm_apply]

theorem alg_equiv_image_valuation_subring_condition (e : K ≃ₐ[k] K') (j : K' →ₐ[k] k⸨X⸩) :
    (e : K → K') '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∃ y ∈ P, ((j.comp (e : K →ₐ[k] K')) y).order < 0) → f ∈ P} =
    {f | ∀ P : ValuationSubring K', (∀ a, algebraMap k K' a ∈ P) →
      (∃ y ∈ P, (j y).order < 0) → f ∈ P} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩ P' hP' ⟨y', h_y_exists_8, hy'⟩
    have := hf (P'.comap (e : K →+* K'))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP' a)
      ⟨e.symm y', by rw [ValuationSubring.mem_comap]; simpa using h_y_exists_8, by simpa using hy'⟩
    rwa [ValuationSubring.mem_comap] at this
  · intro hf'
    refine ⟨e.symm f', ?_, by simp⟩
    rintro P hP ⟨y, h_y_exists_8, hy⟩
    have := hf' (P.comap (e.symm : K' →+* K))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP a)
      ⟨e y, by rw [ValuationSubring.mem_comap]; simpa using h_y_exists_8, by simpa using hy⟩
    rw [ValuationSubring.mem_comap] at this
    simpa using this

end alg_equiv_adjoin_integrality

theorem alg_equiv_adjoin_integrality : wedge_base_change := by
  intro k K K' _ _ _ _ _ e g
  refine ⟨alg_equiv_adjoin_integrality.alg_equiv_transfer_property_g e g, fun w => alg_equiv_adjoin_integrality.alg_equiv_transfer_absolute_value_property e g w, fun j => ?_⟩
  unfold valuation_adjoin_subalgebra
  congr 1
  rw [← alg_equiv_adjoin_integrality.alg_equiv_image_valuation_subring_condition e j, ← Set.image_comp]
  rfl

end bounded_height_framework.smooth_proper_integral_curve
