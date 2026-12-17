import Proofs.smooth_point_homogeneous

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.smooth_point_away_localization
open CategoryTheory AlgebraicGeometry MvPolynomial matrix_quadratic_forms

variable {O ι : Type} [CommRing O] {f : MvPolynomial ι O} {d₀ : ℕ} (M : graded_cover_structure_matrix_quadratic_forms_2 (Ideal.span {f}))
  {F : Type} [Field F]

private theorem eval2_homogeneous_vanishing (hf : f.IsHomogeneous d₀) {k : ι} (a : M.ring k →+* F) (c : F) :
    eval₂ (a.comp ((M.specialized_aeval k).comp C)) (c • fun i => a (M.specialized_aeval k (X i))) f = 0 := by
  have h := RingHom.congr_fun (show a.comp (M.specialized_aeval k) =
      eval₂Hom (a.comp ((M.specialized_aeval k).comp C)) (fun i => a (M.specialized_aeval k (X i))) from
    MvPolynomial.ringHom_ext (fun o => by simp) (fun i => by simp)) f
  simp only [RingHom.comp_apply, coe_eval₂Hom, M.pull_zero k f (Ideal.mem_span_singleton_self f), map_zero] at h
  rw [vanishing_ideal_cone_geometry.eval_homogeneous_scaling_vanishing_ideal_cone_geometry_3 hf, ← h, mul_zero]

private theorem spec_point_factorization (Q : Spec (.of F) ⟶ M.space.left) : ∃ e y, weierstrass_data_local_condition M Q e y := by
  have : Subsingleton (Spec (.of F)) := (inferInstance : Subsingleton (PrimeSpectrum F))
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  obtain ⟨k, z, hz⟩ := M.cover (Q x)
  have hr : Set.range Q ⊆ Set.range (M.adjoin_subalgebra k) := by
    rintro _ ⟨x', rfl⟩
    exact ⟨z, by rw [hz, Subsingleton.elim x' x]⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift (M.adjoin_subalgebra k) Q hr)
  refine ⟨a.hom.comp ((M.specialized_aeval k).comp C), fun i => a.hom (M.specialized_aeval k (X i)), k, 1, a.hom, ?_, fun o => rfl,
    fun i => by simp⟩
  rw [CommRingCat.ofHom_hom, ha, IsOpenImmersion.lift_fac]

private theorem exists_r_mu_bound (hf : f.IsHomogeneous d₀) {k l : ι} (a : M.ring k →+* F) (b : M.ring l →+* F)
    (h : Spec.map (CommRingCat.ofHom a) ≫ M.adjoin_subalgebra k = Spec.map (CommRingCat.ofHom b) ≫ M.adjoin_subalgebra l) :
    ∃ t : F, ∀ i, a (M.specialized_aeval k (X i)) = t * b (M.specialized_aeval l (X i)) := by
  let x : Spec (.of F) := (default : PrimeSpectrum F)
  have hw : b (M.specialized_aeval l (X k)) ≠ 0 := by
    have hmem : Spec.map (CommRingCat.ofHom b) x ∈ M.adjoin_subalgebra l ⁻¹ᵁ (M.adjoin_subalgebra k).opensRange := by
      show M.adjoin_subalgebra l (Spec.map (CommRingCat.ofHom b) x) ∈ (M.adjoin_subalgebra k).opensRange
      rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    rw [M.preimage] at hmem
    have tau_maps_into_o : M.specialized_aeval l (X k) ∉ (Spec.map (CommRingCat.ofHom b) x).asIdeal := hmem
    intro h0
    exact tau_maps_into_o (by rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal]; exact Ideal.mem_comap.2 (by
      rw [CommRingCat.hom_ofHom, h0]; exact zero_mem _))
  let ψ : MvPolynomial ι O →+* F :=
    eval₂Hom (b.comp ((M.specialized_aeval l).comp C)) ((b (M.specialized_aeval l (X k)))⁻¹ • fun i => b (M.specialized_aeval l (X i)))
  have h_embed_prop : ∀ i, ψ (X i) = (b (M.specialized_aeval l (X k)))⁻¹ * b (M.specialized_aeval l (X i)) := fun i => by simp [ψ]
  have h_sum_eq_18 : ∀ p ∈ Ideal.span {f}, ψ p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, show ψ f = 0 from eval2_homogeneous_vanishing M hf b _, mul_zero]
  obtain ⟨a', ha'⟩ := M.lift k F ψ (by rw [h_embed_prop]; exact inv_mul_cancel₀ hw) h_sum_eq_18
  have hg := M.glue k l F a' b _ (isUnit_iff_ne_zero.2 (inv_ne_zero hw))
    (fun o => by rw [← RingHom.comp_apply a', ha']; simp [ψ])
    (fun i => by rw [← RingHom.comp_apply a', ha', h_embed_prop])
  have heq : a' = a := congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono (M.adjoin_subalgebra k)).1 (hg.trans h.symm)))
  exact ⟨_, fun i => by rw [← heq, ← RingHom.comp_apply a', ha', h_embed_prop]⟩

theorem morphism_group : additive_point_functor := by
  intro O ι _ f d₀ M hf F _ Q
  refine ⟨spec_point_factorization M Q, fun e y q_in_witt_ideal => ?_⟩
  obtain ⟨k, u, a, hQ, hc, hy⟩ := q_in_witt_ideal
  have hy' : y = (u : F) • fun i => a (M.specialized_aeval k (X i)) := funext fun i => by rw [hy]; rfl
  have he : e = a.comp ((M.specialized_aeval k).comp C) := RingHom.ext fun o => (hc o).symm
  refine ⟨fun h0 => u.ne_zero ?_, ?_, ?_, fun Q' y' h' => ?_⟩
  · have := congrFun h0 k
    rw [hy, M.specialized_aeval_eq_one, map_one, mul_one] at this
    exact this
  · rw [hy', he]
    exact eval2_homogeneous_vanishing M hf a u
  · rw [hQ, Category.assoc, M.spec_map_eq, he, CommRingCat.ofHom_comp, Spec.map_comp]
  · obtain ⟨k', u', a', hQ', hc', h_extra_22⟩ := h'
    constructor
    · intro h_transpose_mul_inv
      obtain ⟨t, ht⟩ := exists_r_mu_bound M hf a' a (hQ'.symm.trans (h_transpose_mul_inv.trans hQ))
      refine ⟨u' * t * (u : F)⁻¹, funext fun i => ?_⟩
      rw [h_extra_22, ht, Pi.smul_apply, hy, smul_eq_mul, mul_assoc (_ * t), inv_mul_cancel_left₀ u.ne_zero, mul_assoc]
    · rintro ⟨t, rfl⟩
      have ht : t ≠ 0 := by
        rintro rfl
        have := h_extra_22 k'
        rw [zero_smul, Pi.zero_apply, M.specialized_aeval_eq_one, map_one, mul_one] at this
        exact u'.ne_zero this.symm
      have e1 : ∀ i, (u' : F) * a' (M.specialized_aeval k' (X i)) = t * (u * a (M.specialized_aeval k (X i))) := fun i =>
        (h_extra_22 i).symm.trans (by rw [Pi.smul_apply, hy, smul_eq_mul])
      have hg := M.glue k' k F a' a ((u' : F)⁻¹ * t * u)
        (isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero u'.ne_zero) ht) u.ne_zero))
        (fun o => (hc' o).trans (hc o).symm)
        (fun i => by rw [mul_assoc, mul_assoc, ← e1 i, ← mul_assoc, inv_mul_cancel₀ u'.ne_zero, one_mul])
      rw [hQ', hQ]
      exact hg

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems.smooth_point_away_localization
