module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField MvPolynomial V_structure

private lemma aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling {σ R S : Type} [Fintype σ] [CommSemiring R]
    [CommSemiring S] [Algebra R S] {H : MvPolynomial σ R} {e : ℕ} (hH : H.IsHomogeneous e)
    (r : S) (x : σ → S) :
    aeval (fun i => r * x i) H = r ^ e * aeval x H := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have := hH (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']

private lemma stalk_germ_generic_point_compat {k : Type} [Field k] (V : V_structure k) (x : V.X)
    (s : Γ(V.X, ⊤)) :
    algebraMap (V.X.presheaf.stalk x) V.K ((V.X.presheaf.germ ⊤ x trivial).hom s) =
      (V.X.presheaf.germ ⊤ (genericPoint V.X) trivial).hom s := by
  rw [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]
  exact congrArg (fun f => CommRingCat.Hom.hom f s)
    (TopCat.Presheaf.germ_stalkSpecializes V.X.presheaf (U := ⊤) trivial _)

theorem local_factorization_nonvanishing_main : local_factorization_nonvanishing := by
  intro group_convolution_form k _ _ V D F _ _ _ P y hP complex_sign_to_zmod2
  obtain ⟨w, a, hw, frame_derivative_formula, ⟨i₀, hi₀⟩, hy⟩ := complex_sign_to_zmod2
  obtain ⟨b, hb⟩ := V.teichmuller_cover P.pt
  obtain ⟨G, e, hG, h_cast_nonneg_2, h_continuous_on_4⟩ := group_convolution_form k V D P.pt hP
  obtain ⟨c, hc, power_series_homogenized_eval⟩ := h_continuous_on_4 b hb
  refine ⟨G, e, hG, h_cast_nonneg_2, ?_⟩
  set H := G.map (algebraMap (𝓞 k) k)
  have hH : H.IsHomogeneous e := hG.map _
  have hinj : Function.Injective (algebraMap (V.X.presheaf.stalk P.pt) V.K) :=
    IsFractionRing.injective _ _
  have hv' : ∀ i, V.coord i = algebraMap _ V.K (a i) * w := fun i => by
    simpa [smul_eq_mul] using frame_derivative_formula i
  have h_mul_eq_one : algebraMap _ V.K (a b) ≠ 0 := fun h => V.elem_map_nonzero b (by rw [hv' b, h, zero_mul])
  have h_ratio_in_oval : ∀ i, V.coord i / V.coord b =
      (algebraMap _ V.K (a b))⁻¹ * algebraMap _ V.K (a i) := fun i => by
    rw [hv', hv', mul_div_mul_right _ _ hw, div_eq_inv_mul]
  have hunit : IsUnit (a b) := by
    obtain ⟨r, hr⟩ := (V.mem_local_ring_iff_aeval b P.pt).1 hb i₀
    have : a i₀ = r * a b := hinj (by
      rw [map_mul, hr, h_ratio_in_oval, mul_right_comm, inv_mul_cancel₀ h_mul_eq_one, one_mul])
    exact isUnit_of_mul_isUnit_right (this ▸ hi₀)
  let φ : k →+* V.X.presheaf.stalk P.pt := (V.X.presheaf.germ ⊤ P.pt trivial).hom.comp V.const
  have h_phi_le_s : (algebraMap _ V.K).comp φ = algebraMap k V.K := by
    ext t
    rw [RingHom.comp_apply, V.algebraMap_eq]
    exact stalk_germ_generic_point_compat V P.pt (V.const t)
  have h_q_2 : eval₂ φ a H = c * a b ^ e := hinj (by
    rw [eval₂_comp_left, h_phi_le_s, ← aeval_def, map_mul, map_pow, power_series_homogenized_eval]
    simp_rw [h_ratio_in_oval]
    rw [aeval_homogeneous_scaling_valuation_preservation_and_aeval_scaling hH, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h_mul_eq_one,
      one_pow, one_mul]
    rfl)
  let ρ : V.X.presheaf.stalk P.pt →+* F := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  have h_rho_comp_phi : ρ.comp φ = algebraMap k F := RingHom.ext fun t => P.forall_c_property t
  have norm_yt_bound : aeval y H = ρ (eval₂ φ a H) := by
    rw [eval₂_comp_left, h_rho_comp_phi, aeval_def]
    congr 1
    funext i
    exact hy i
  rw [norm_yt_bound, h_q_2, map_mul, map_pow]
  exact mul_ne_zero (hc.map ρ).ne_zero (pow_ne_zero _ (hunit.map ρ).ne_zero)

end bounded_height_framework.V.extended_scheme_height_properties
