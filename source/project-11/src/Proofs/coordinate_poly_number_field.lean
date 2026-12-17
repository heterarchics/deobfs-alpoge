import Proofs.number_field_degree_bounds
import Proofs.witt_vector_hensel
import Proofs.witt_vector_char_zero

section

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_witt

open NumberField Polynomial

variable {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
  {co : 𝓞 F →+ (Fin d → ℤ)}

private def coordinate_polynomial_number_field_height_witt (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)

private theorem coordinate_poly_aeval_equals_delta_x (hT : number_field_power_basis_structure F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (coordinate_polynomial_number_field_height_witt co x) = Δ * x := by
  simp [coordinate_polynomial_number_field_height_witt, hT.product_expansion_via_structure_constants, zsmul_eq_mul]

private theorem aeval_transfer_number_field_height_witt (hT : number_field_power_basis_structure F d θ f Δ co)
    {R : Type*} [CommRing R] {β : R} (hβ : aeval β f = 0) {g : ℤ[X]} (hg : aeval θ g = 0) :
    aeval β g = 0 := by
  have hf : f ≠ 1 := fun h ↦ by
    have := hT.natDegree_eq
    have : 0 < d := hT.finrank_eq ▸ Module.finrank_pos
    simp_all
  have hlt : (g %ₘ f).natDegree < d := hT.natDegree_eq ▸ natDegree_modByMonic_lt g hT.monic hf
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.aeval_eq_zero, hg, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.linearIndependent _ hsum.symm
  have hr : g %ₘ f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · simp [coeff_eq_zero_of_natDegree_lt (hlt.trans_le (not_lt.1 hn))]
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr, map_zero]

private def coordinate_ring_hom (hT : number_field_power_basis_structure F d θ f Δ co) {R : Type*} [CommRing R]
    {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) : 𝓞 F →+* R where
  toFun x := u * aeval β (coordinate_polynomial_number_field_height_witt co x)
  map_one' := by
    have h := aeval_transfer_number_field_height_witt hT hβ (g := coordinate_polynomial_number_field_height_witt co 1 - C Δ)
      (by simp [coordinate_poly_aeval_equals_delta_x hT])
    rw [map_sub, sub_eq_zero] at h
    simpa [h] using hu
  map_mul' x y := by
    have h := aeval_transfer_number_field_height_witt hT hβ
      (g := C Δ * coordinate_polynomial_number_field_height_witt co (x * y) -
        coordinate_polynomial_number_field_height_witt co x * coordinate_polynomial_number_field_height_witt co y)
      (by simp [coordinate_poly_aeval_equals_delta_x hT]; ring)
    simp only [map_sub, map_mul, eq_intCast, map_intCast, sub_eq_zero] at h
    linear_combination (u * u) * h - u * aeval β (coordinate_polynomial_number_field_height_witt co (x * y)) * hu
  map_zero' := by simp [coordinate_polynomial_number_field_height_witt]
  map_add' x y := by simp [coordinate_polynomial_number_field_height_witt, Finset.sum_add_distrib, add_mul, mul_add]

private theorem coordinate_ring_hom_delta_mul (hT : number_field_power_basis_structure F d θ f Δ co)
    {R : Type*} [CommRing R] {β u : R} (hβ : aeval β f = 0) (hu : u * Δ = 1) (x : 𝓞 F) :
    Δ * coordinate_ring_hom hT hβ hu x = aeval β (coordinate_polynomial_number_field_height_witt co x) := by
  rw [coordinate_ring_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← mul_assoc,
    mul_comm (Δ : R), hu, one_mul]

private theorem embedding_unique_on_generator (hT : number_field_power_basis_structure F d θ f Δ co) {L : Type}
    [Field L] [Algebra ℚ L] {τ τ' : F →ₐ[ℚ] L} (h : τ θ = τ' θ) : τ = τ' := by
  have morphism_evaluation_at_points : LinearIndependent ℤ fun a : Fin d ↦ (θ : F) ^ (a : ℕ) := by
    simpa [Function.comp_def] using hT.linearIndependent.map'
      ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 (IsFractionRing.injective (𝓞 F) F))
  have hQ := (LinearIndependent.iff_fractionRing ℤ ℚ).1 morphism_evaluation_at_points
  have : Nonempty (Fin d) := ⟨⟨0, hT.finrank_eq ▸ Module.finrank_pos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hQ (by simp [hT.finrank_eq])
  exact AlgHom.toLinearMap_injective (B.ext fun a ↦ by simp [B, h])

private theorem norm_product_formula_number_field_height_witt (hT : number_field_power_basis_structure F d θ f Δ co) {R L : Type} [CommRing R]
    [Field L] [CharZero L] [IsAlgClosed L] (ι : R →+* L) (hι : Function.Injective ι)
    {α : Fin d → R} (hα : f.map (algebraMap ℤ R) = ∏ i, (X - C (α i)))
    {σ : Fin d → (𝓞 F →+* R)} (hσ : ∀ i x, Δ * σ i x = aeval (α i) (coordinate_polynomial_number_field_height_witt co x))
    (x : 𝓞 F) : ∏ i, σ i x = Algebra.norm ℤ x := by
  have hf : f.map (algebraMap ℤ L) = ∏ i, (X - C (ι (α i))) := by
    rw [← RingHom.ext_int (ι.comp (algebraMap ℤ R)) (algebraMap ℤ L), ← Polynomial.map_map, hα]
    simp [Polynomial.map_prod]
  have bounded_integral_power_and_root (τ : F →ₐ[ℚ] L) : ∃ i, τ θ = ι (α i) := by
    have h := aeval_algHom_apply (τ.toRingHom.comp (algebraMap (𝓞 F) F)).toIntAlgHom θ f
    rw [hT.aeval_eq_zero, map_zero, aeval_def, ← eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff] at h
    obtain ⟨i, -, hi⟩ := h
    exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  choose Φ hΦ using bounded_integral_power_and_root
  have h_phi_y : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨fun τ τ' h ↦ ?_, ?_⟩
    · exact embedding_unique_on_generator hT (by rw [hΦ, hΦ, h])
    · rw [AlgHom.card, hT.finrank_eq, Fintype.card_fin]
  have hΔ : (Δ : L) ≠ 0 := Int.cast_ne_zero.2 hT.ne_zero
  have hτ (τ : F →ₐ[ℚ] L) : τ x = ι (σ (Φ τ) x) := by
    apply mul_left_cancel₀ hΔ
    calc (Δ : L) * τ x = (τ.toRingHom.comp (algebraMap (𝓞 F) F)) (Δ * x) := by simp
      _ = aeval (τ θ) (coordinate_polynomial_number_field_height_witt co x) := by
        rw [← coordinate_poly_aeval_equals_delta_x hT]
        exact (aeval_algHom_apply (RingHom.toIntAlgHom _) θ _).symm
      _ = ι (Δ * σ (Φ τ) x) := by
        rw [hΦ, hσ]
        exact aeval_algHom_apply ι.toIntAlgHom _ _
      _ = Δ * ι (σ (Φ τ) x) := by simp
  apply hι
  rw [map_prod, map_intCast, ← Fintype.prod_bijective Φ h_phi_y _ _ hτ]
  exact_mod_cast (Algebra.norm_eq_prod_embeddings ℚ L (x : F)).symm.trans
    (by rw [← Algebra.coe_norm_int x]; simp)

theorem norm_witt_vector_lift {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} (hT : number_field_power_basis_structure F d θ f Δ co)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ) :
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := by
  obtain ⟨A, B, hAB⟩ := hT.two_generator_ideal_integer_bound
  have hΔ : (Δ : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := fun h ↦
    hp ((CharP.intCast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p Δ).1 h)
  have hsep : ((f.map (algebraMap ℤ (WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))).map
      WittVector.constantCoeff).Separable := by
    have h := congrArg (map (algebraMap ℤ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, eq_intCast,
      Polynomial.map_intCast] at h
    rw [Polynomial.map_map, RingHom.ext_int (WittVector.constantCoeff.comp _)
      (algebraMap ℤ (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))]
    refine ⟨C (Δ : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⁻¹ * A.map (algebraMap ℤ _),
      C (Δ : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⁻¹ * B.map (algebraMap ℤ _), ?_⟩
    linear_combination C (Δ : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⁻¹ * h +
      (by rw [← C_eq_intCast, ← C_mul, inv_mul_cancel₀ hΔ, C_1] :
        C (Δ : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⁻¹ * (Δ : (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)[X]) = 1)
  have total_coeff_degree : (f.map (algebraMap ℤ (WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))).natDegree = d := by
    rw [hT.monic.natDegree_map, hT.natDegree_eq]
  obtain ⟨Θ, hΘ, -⟩ := multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_factorization_alg_closed _ (hT.monic.map _) hsep
  obtain ⟨α, hα⟩ : ∃ α : Fin d → WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      f.map (algebraMap ℤ _) = ∏ i, (X - C (α i)) :=
    ⟨fun i ↦ Θ (i.cast total_coeff_degree.symm), hΘ.trans (Fintype.prod_equiv (finCongr total_coeff_degree) _ _ fun _ ↦ rfl)⟩
  have bounded_integral_power_and_root (i : Fin d) : aeval (α i) f = 0 := by
    rw [aeval_def, ← eval_map, hα, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hu := multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_unit_criterion p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Δ hp
  have := multivariate_polynomial_homogeneous.witt_vector_arithmetic.witt_vector_char_zero_witt_vector_arithmetic p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  let K := FractionRing (WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
  let ι : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →+* AlgebraicClosure K :=
    (algebraMap K (AlgebraicClosure K)).comp (algebraMap _ K)
  have hι : Function.Injective ι :=
    (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective _ K)
  have : CharZero (AlgebraicClosure K) := (RingHom.charZero_iff hι).1 inferInstance
  exact ⟨fun i ↦ coordinate_ring_hom hT (bounded_integral_power_and_root i) hu.val_inv_mul,
    norm_product_formula_number_field_height_witt hT ι hι hα fun i ↦ coordinate_ring_hom_delta_mul hT (bounded_integral_power_and_root i) _⟩

end multivariate_polynomial_homogeneous.number_field_height_witt
