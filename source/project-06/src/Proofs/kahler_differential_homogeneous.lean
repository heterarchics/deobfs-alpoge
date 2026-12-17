module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField MvPolynomial V_structure

private theorem aeval_homogeneous_scaling_kahler_differential_scheme_theory_4 {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {φ : MvPolynomial (Fin n) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : K)
    (y : Fin n → K) : aeval (fun i => c * y i) φ = c ^ e * aeval y φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

private theorem generic_point_not_in_support_kahler_differential_scheme_theory {k : Type} [Field k] (V : V_structure k)
    {D : V.X.IdealSheafData} (hD : is_regular_embedding D) : genericPoint V.X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, left_kernel_of_one_minus_eps⟩ := hD (genericPoint V.X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (V.X.presheaf.stalk (genericPoint V.X)) = 0 :=
      ringKrullDim_eq_zero_of_field V.X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at left_kernel_of_one_minus_eps
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, left_kernel_of_one_minus_eps]; exact Submodule.mem_top)
    (by rwa [V.X.basicOpen_of_isUnit isUnit_one])

private theorem nonvanishing_of_spanned_homogeneous (hoff : homogeneous_polynomial_local_unit_factorization) (hlift : polynomial_clearing_denominators)
    {k : Type} [Field k] [NumberField k] (V : V_structure k)
    {D : V.X.IdealSheafData} (hD : is_regular_embedding D) {θ : 𝓞 k} (hθ : θ ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) {r : ℕ}
    (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
    (h_deformation : ∀ G e, G.IsHomogeneous e → V.polynomial_local_integrality θ D G →
      G ∈ Ideal.span (Set.range g)) :
    ∃ j, aeval (V.normalized_coordinate_vector θ) (g j) ≠ 0 := by
  obtain ⟨G, e, hG, h_cast_nonneg_2, hunit⟩ := hoff k V D _ (generic_point_not_in_support_kahler_differential_scheme_theory V hD)
  obtain ⟨b, hb⟩ := V.teichmuller_cover (genericPoint V.X)
  obtain ⟨c, hc, power_series_homogenized_eval⟩ := hunit b hb
  obtain ⟨N, L, hN, hL⟩ := hlift k V D θ hθ hgen
  obtain ⟨g', g_exists, h_property_4, hg'⟩ := hL G e hG h_cast_nonneg_2 b
  have approx_comap_prop : aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
    rw [← power_series_homogenized_eval]
    exact (hc.map _).ne_zero
  have corollary_Q : V.coord b / V.coord 0 ≠ 0 := div_ne_zero (V.elem_map_nonzero b) (V.elem_map_nonzero 0)
  have homogeneous_scaling_identity : (fun i => V.coord i / V.coord 0) =
      fun i => V.coord b / V.coord 0 * (V.coord i / V.coord b) := by
    funext i
    field_simp [V.elem_map_nonzero i, V.elem_map_nonzero b, V.elem_map_nonzero 0]
  have complex_sign_to_zmod2 : aeval (V.normalized_coordinate_vector θ) g' = N * (V.coord b / V.coord 0) ^ L *
      ((V.coord b / V.coord 0) ^ e *
        aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))) := by
    rw [← aeval_homogeneous_scaling_kahler_differential_scheme_theory_4 (hG.map _), ← homogeneous_scaling_identity]
    exact hg' V.K _
  have kernel_nonzero : aeval (V.normalized_coordinate_vector θ) g' ≠ 0 := by
    rw [complex_sign_to_zmod2]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ corollary_Q))
      (mul_ne_zero (pow_ne_zero _ corollary_Q) approx_comap_prop)
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (aeval (R := ℤ) (V.normalized_coordinate_vector θ)) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.2 (h j))
  exact kernel_nonzero (RingHom.mem_ker.1 (hle (h_deformation g' (e + L) g_exists h_property_4)))

theorem primitive_element_chain_implies_main_hypothesis : main_hypothesis_chain_kahler_differential_scheme_theory := by
  intro hprim h_prim_root_3 hrank homogeneous_poly_deriv_at_zero hoff hlift hfin k _ _ V D hD
  obtain ⟨θ, hθ, hgen⟩ := hprim k
  obtain ⟨r, g, deg, hhom, h_homogeneous_in_set, h_deformation⟩ := hfin k V D θ
  exact ⟨⟨θ, hθ, hgen, h_prim_root_3 k V θ hθ hgen,
    Classical.choice (homogeneous_poly_deriv_at_zero k V.K V.dim (hrank k V)), r, g, deg, hhom, h_homogeneous_in_set, h_deformation,
    nonvanishing_of_spanned_homogeneous hoff hlift V hD hθ hgen g h_deformation⟩⟩

end bounded_height_framework.V.extended_scheme_height_properties
