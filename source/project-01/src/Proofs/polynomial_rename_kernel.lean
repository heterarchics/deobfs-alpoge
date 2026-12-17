module
public import Proofs.graded_nullstellensatz

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open MvPolynomial Matrix bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.bounded_integral_presentation
open scoped Nat

private theorem ball_containment_preserved_under_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {g : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h ↦ Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem aeval_split_sum_eval {c ι B : Type} [CommRing B] (w : ι → B)
    (P : MvPolynomial (c ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ w)) (int_to_ring_map B P) = eval_poly_ring_hom c w P := by
  rw [aeval_def, eval₂_map, eval_poly_ring_hom, coe_eval₂Hom]
  congr 1

private theorem vanishing_rename_inr {c ι B : Type} [CommRing B] (w : ι → B)
    (existence_of_differentiable_determinant_function : kernel_factors_through_rename) {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    eval_poly_ring_hom c w (rename Sum.inr F) = 0 := by
  rw [← RingHom.mem_ker, existence_of_differentiable_determinant_function c ι B w]
  exact Ideal.mem_map_of_mem _ hF

private theorem ideal_membership_from_relation {c ι κ B : Type} [CommRing B] {n : ℕ} {w : ι → B}
    {h : κ → MvPolynomial ι ℤ} (hn : IsUnit (n : B))
    (hrel : ∀ F : MvPolynomial ι ℤ, aeval w F = 0 → ∃ e : ℕ, n ^ e • F ∈ Ideal.span (Set.range h))
    {F : MvPolynomial ι ℤ} (hF : aeval w F = 0) :
    int_to_ring_map B (rename (Sum.inr (α := c)) F) ∈ lifted_ideal B fun j ↦ rename Sum.inr (h j) := by
  obtain ⟨e, he⟩ := hrel F hF
  have hmem := Ideal.mem_map_of_mem (int_to_ring_map B)
    (Ideal.mem_map_of_mem (rename (Sum.inr (α := c))) he)
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp, map_nsmul, map_nsmul,
    nsmul_eq_mul] at hmem
  have hu : IsUnit ((n : MvPolynomial (c ⊕ ι) B) ^ e) := by
    simpa only [map_natCast] using (hn.map (C : B →+* MvPolynomial (c ⊕ ι) B)).pow e
  rw [Nat.cast_pow] at hmem
  exact (Ideal.unit_mul_mem_iff_mem _ hu).1 hmem

theorem main_result_108 : main_theorem_implication_graded_kernel_cone := by
  intro h_eval_lift_zero existence_of_differentiable_determinant_function G hG c ι κ B _ _ _ _ N n g a b w h A hgen hN hn hunit hκ hh hrel hA
  obtain ⟨m, A', hA', h_le_a, hlift⟩ := hG g (c ⊕ ι) (Fin a) (Fin b) κ A
    (fun j ↦ rename Sum.inr (h j)) hA hκ fun j ↦
      ball_containment_preserved_under_rename Sum.inr_injective (hh j).2
  refine ⟨m, A', hA', fun v ↦ ⟨fun ratio_le_sum_cross ↦ ?_, ?_⟩⟩
  · choose k P hP using fun l ↦ h_eval_lift_zero c ι B N w hgen (v l)
    set K := ∑ l, k l
    set x : Fin b → MvPolynomial (c ⊕ ι) ℤ := fun l ↦ (N : MvPolynomial (c ⊕ ι) ℤ) ^ (K - k l) * P l
    have hx : eval_poly_ring_hom c w ∘ x = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      simp only [x, Function.comp_apply, map_mul, map_pow, map_natCast, ← hP, ← mul_assoc,
        ← pow_add, Pi.smul_apply, smul_eq_mul]
      rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))]
    have hAx : ∀ i, int_to_ring_map B ((A *ᵥ x) i) ∈ lifted_ideal B fun j ↦ rename Sum.inr (h j) := by
      intro i
      have hi : (A *ᵥ x) i ∈ RingHom.ker (eval_poly_ring_hom c w) := by
        rw [RingHom.mem_ker, RingHom.map_mulVec, hx, mulVec_smul, ratio_le_sum_cross, smul_zero, Pi.zero_apply]
      rw [existence_of_differentiable_determinant_function c ι B w] at hi
      have hle : (RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] B)).map
          (rename Sum.inr : MvPolynomial ι ℤ →ₐ[ℤ] MvPolynomial (c ⊕ ι) ℤ) ≤
          (lifted_ideal B fun j ↦ rename Sum.inr (h j)).comap (int_to_ring_map B) :=
        Ideal.map_le_iff_le_comap.2 fun F hF ↦ ideal_membership_from_relation hn hrel hF
      exact hle hi
    obtain ⟨z, hz⟩ := hlift B hunit (int_to_ring_map B ∘ x) fun i ↦ by
      rw [← RingHom.map_mulVec]
      exact hAx i
    set ψ : MvPolynomial (c ⊕ ι) B →+* MvPolynomial c B :=
      (aeval (Sum.elim X (C ∘ w)) : MvPolynomial (c ⊕ ι) B →ₐ[B] MvPolynomial c B).toRingHom
    have hψ : A'.map (eval_poly_ring_hom c w) *ᵥ (ψ ∘ z) = (N : MvPolynomial c B) ^ K • v := by
      ext1 l
      have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (A'.map (int_to_ring_map B)).map ψ = A'.map (eval_poly_ring_hom c w) := by
        rw [Matrix.map_map]
        exact congrArg A'.map (funext fun P ↦ aeval_split_sum_eval w P)
      rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← RingHom.map_mulVec, hz, ← hx]
      exact aeval_split_sum_eval w (x l)
    obtain ⟨u, hu⟩ := ((hN.map (C : B →+* MvPolynomial c B)).pow K)
    refine ⟨(↑u⁻¹ : MvPolynomial c B) • (ψ ∘ z), ?_⟩
    rw [mulVec_smul, hψ, smul_smul, ← map_natCast (C : B →+* MvPolynomial c B) N, ← hu,
      Units.inv_mul, one_smul]
  · rintro ⟨z, rfl⟩
    have house_zero_eq_zero_house_function_and_theta_polynomials : (A * A').map (eval_poly_ring_hom c w) = 0 := by
      have hle : Ideal.span (Set.range fun j ↦ rename Sum.inr (h j)) ≤
          RingHom.ker (eval_poly_ring_hom c w) := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨l, rfl⟩
        exact vanishing_rename_inr w existence_of_differentiable_determinant_function (hh l).1
      exact Matrix.ext fun i j ↦ RingHom.mem_ker.1 (hle (h_le_a i j))
    rw [mulVec_mulVec, ← Matrix.map_mul, house_zero_eq_zero_house_function_and_theta_polynomials, zero_mulVec]

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
