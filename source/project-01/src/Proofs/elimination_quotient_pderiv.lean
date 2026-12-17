module
public import Proofs.effective_nullstellensatz_14
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.Unramified.Field

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial
open scoped TensorProduct

namespace implicit_function_data_gaussian_theta_transformations

variable {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι) (K : Type) [Field K]

private abbrev free_ring_instance : Type := MvPolynomial {l : ι // l ∉ V.dependent} K

private abbrev extended_poly_ring : Type := MvPolynomial (V.dependent ⊕ Unit) (V.free_ring_instance K)

private def coeff_in_W_of_sum_mem (l : ι) : V.extended_poly_ring K :=
  if h : l ∈ V.dependent then X (Sum.inl ⟨l, h⟩) else C (X ⟨l, h⟩)

private def lift : MvPolynomial ι K →ₐ[K] V.extended_poly_ring K := aeval (V.coeff_in_W_of_sum_mem K)

private def relation_generators : V.dependent ⊕ Unit → V.extended_poly_ring K :=
  Sum.elim (fun i => V.lift K (map (Int.castRingHom K) (V.eqn i)))
    (fun _ => X (Sum.inr ()) * V.lift K (map (Int.castRingHom K) V.Δ) - 1)

private abbrev scaled_difference : Type := V.extended_poly_ring K ⧸ Ideal.span (Set.range (V.relation_generators K))

private theorem pderiv_inl_lift_X (a : V.dependent) (l : ι) :
    pderiv (Sum.inl a) (V.coeff_in_W_of_sum_mem K l) = V.lift K (pderiv (a : ι) (X l)) := by
  unfold coeff_in_W_of_sum_mem
  split_ifs with h
  · rw [pderiv_X, pderiv_X]
    by_cases implies_hecke_eigenvec_and_sl2_triple_3 : (a : ι) = l
    · have : a = ⟨l, h⟩ := Subtype.ext implies_hecke_eigenvec_and_sl2_triple_3
      subst this
      simp
    · have : a ≠ ⟨l, h⟩ := fun e => implies_hecke_eigenvec_and_sl2_triple_3 (by rw [e])
      simp [Ne.symm implies_hecke_eigenvec_and_sl2_triple_3, Ne.symm this]
  · have implies_hecke_eigenvec_and_sl2_triple_3 : (a : ι) ≠ l := fun e => h (e ▸ a.2)
    rw [pderiv_C, pderiv_X]
    simp [Ne.symm implies_hecke_eigenvec_and_sl2_triple_3]

private theorem pderiv_inl_lift (a : V.dependent) (g : MvPolynomial ι K) :
    pderiv (Sum.inl a) (V.lift K g) = V.lift K (pderiv (a : ι) g) := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show V.lift K (X l) = V.coeff_in_W_of_sum_mem K l from aeval_X _ _, V.pderiv_inl_lift_X K a l]

private theorem pderiv_inr_lift (g : MvPolynomial ι K) :
    pderiv (Sum.inr ()) (V.lift K g) = 0 := by
  induction g using MvPolynomial.induction_on with
  | C k => simp [lift]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p l hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show V.lift K (X l) = V.coeff_in_W_of_sum_mem K l from aeval_X _ _]
    unfold coeff_in_W_of_sum_mem
    split_ifs with h
    · simp [pderiv_X]
    · simp

private def naive_presubmersive_presentation : Algebra.PreSubmersivePresentation (V.free_ring_instance K) (V.scaled_difference K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := V.relation_generators K) id Function.injective_id

private theorem jacobi_matrix_eq_pderiv (i j : V.dependent ⊕ Unit) :
    (V.naive_presubmersive_presentation K).jacobiMatrix i j = pderiv i (V.relation_generators K j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem jacobi_matrix_det_formula : (V.naive_presubmersive_presentation K).jacobiMatrix.det =
    V.lift K (map (Int.castRingHom K)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det) *
      V.lift K (map (Int.castRingHom K) V.Δ) := by
  set M := (V.naive_presubmersive_presentation K).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, jacobi_matrix_eq_pderiv, relation_generators, pderiv_inr_lift]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ =
        ((V.lift K).toRingHom.comp (MvPolynomial.map (Int.castRingHom K))).mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, jacobi_matrix_eq_pderiv, relation_generators, pderiv_inl_lift, pderiv_map]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, jacobi_matrix_eq_pderiv, relation_generators, pderiv_inr_lift, pderiv_X]

private theorem lift_delta_isUnit : IsUnit (algebraMap (V.extended_poly_ring K) (V.scaled_difference K)
    (V.lift K (map (Int.castRingHom K) V.Δ))) := by
  refine isUnit_iff_exists_inv.mpr ⟨algebraMap (V.extended_poly_ring K) (V.scaled_difference K) (X (Sum.inr ())), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (V.extended_poly_ring K) (V.scaled_difference K)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨Sum.inr (), rfl⟩

private def submersive_presentation_elimination_data_jacobi_presentation : Algebra.SubmersivePresentation (V.free_ring_instance K) (V.scaled_difference K)
    (V.dependent ⊕ Unit) (V.dependent ⊕ Unit) where
  __ := V.naive_presubmersive_presentation K
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, V.jacobi_matrix_det_formula K,
      map_mul]
    refine IsUnit.mul_iff.mpr ⟨isUnit_of_dvd_unit ?_ (V.lift_delta_isUnit K), V.lift_delta_isUnit K⟩
    exact map_dvd _ (map_dvd _ (map_dvd _ V.det_divides_delta))

private theorem target_ring_isReduced : IsReduced (V.scaled_difference K) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (V.free_ring_instance K) (V.scaled_difference K) :=
    (V.submersive_presentation_elimination_data_jacobi_presentation K).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  let L := FractionRing (V.free_ring_instance K)
  have : IsReduced (L ⊗[V.free_ring_instance K] V.scaled_difference K) :=
    Algebra.FormallyUnramified.isReduced_of_field L _
  let f := Algebra.TensorProduct.includeRight (R := V.free_ring_instance K) (A := L) (B := V.scaled_difference K)
  have hf : Function.Injective f := by
    have : ⇑f = (LinearMap.rTensor (V.scaled_difference K) (Algebra.ofId (V.free_ring_instance K) L).toLinearMap).comp
        (Algebra.TensorProduct.lid (V.free_ring_instance K) (V.scaled_difference K)).symm.toLinearMap := by
      ext x; simp [f]
    rw [this]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _
      (IsFractionRing.injective (V.free_ring_instance K) L)).comp
      (Algebra.TensorProduct.lid _ _).symm.injective
  exact isReduced_of_injective f hf

private theorem power_transfer_between_sets (f : MvPolynomial ι K)
    (hmem : V.lift K f ∈ Ideal.span (Set.range (V.relation_generators K))) :
    ∃ s : ℕ, map (Int.castRingHom K) V.Δ ^ s * f ∈
      Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i)) := by
  set δ := map (Int.castRingHom K) V.Δ
  set J := Ideal.span (Set.range fun i => map (Int.castRingHom K) (V.eqn i))
  let ring_hom_map : V.free_ring_instance K →+* Localization.Away δ :=
    eval₂Hom (algebraMap K (Localization.Away δ))
      (fun l => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (l : ι)))
  let χ : V.extended_poly_ring K →+* Localization.Away δ := eval₂Hom ring_hom_map
    (Sum.elim (fun a => algebraMap (MvPolynomial ι K) (Localization.Away δ) (X (a : ι)))
      (fun _ => IsLocalization.Away.invSelf δ))
  have hχ : ∀ g, χ (V.lift K g) = algebraMap (MvPolynomial ι K) (Localization.Away δ) g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C k =>
      simp [χ, ring_hom_map, lift,
        IsScalarTower.algebraMap_apply K (MvPolynomial ι K) (Localization.Away δ)]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p l hp =>
      simp only [map_mul, hp]
      congr 1
      rw [show V.lift K (X l) = V.coeff_in_W_of_sum_mem K l from aeval_X _ _]
      unfold coeff_in_W_of_sum_mem
      split_ifs with h <;> simp [χ, ring_hom_map]
  have hIJ : Ideal.span (Set.range (V.relation_generators K)) ≤
      Ideal.comap χ (Ideal.map (algebraMap (MvPolynomial ι K) (Localization.Away δ)) J) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rcases j with i | u
    · simp only [relation_generators, Sum.elim_inl, SetLike.mem_coe, Ideal.mem_comap, hχ]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp only [relation_generators, Sum.elim_inr, SetLike.mem_coe, Ideal.mem_comap, map_sub, map_mul,
        map_one, hχ]
      have : χ (X (Sum.inr ())) = IsLocalization.Away.invSelf δ := by simp [χ]
      rw [this, mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
      exact Ideal.zero_mem _
  have hf' := hIJ hmem
  rw [Ideal.mem_comap, hχ,
    IsLocalization.mem_map_algebraMap_iff (Submonoid.powers δ) (Localization.Away δ)] at hf'
  obtain ⟨⟨⟨a, ha⟩, ⟨m, k, rfl⟩⟩, h⟩ := hf'
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers δ) (Localization.Away δ)] at h
  obtain ⟨⟨c, j, rfl⟩, hc⟩ := h
  refine ⟨j + k, ?_⟩
  have : δ ^ (j + k) * f = δ ^ j * a := by
    simp only at hc
    rw [← hc]; ring
  rw [this]
  exact J.mul_mem_left _ ha

end implicit_function_data_gaussian_theta_transformations

private theorem prime_ideal_quotient_field_gaussian_theta_transformations {A : Type} [CommRing A] (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (S : Type) (_ : Field S) (φ : A →+* S), ∀ a, φ a = 0 → a ∈ 𝔭 :=
  ⟨FractionRing (A ⧸ 𝔭), inferInstance, (algebraMap _ _).comp (Ideal.Quotient.mk 𝔭),
    fun a h => Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (A ⧸ 𝔭) (FractionRing (A ⧸ 𝔭)) (by simpa using h))⟩

open implicit_function_data_gaussian_theta_transformations in
theorem main_result_placeholder_gaussian_theta_transformations_4 : effective_nullstellensatz_over_field := by
  intro ι _ _ V K _ f hf
  have hrel : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range (V.relation_generators K)))
      (V.relation_generators K j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  have h0 : Ideal.Quotient.mk (Ideal.span (Set.range (V.relation_generators K))) (V.lift K f) = 0 := by
    have := V.target_ring_isReduced K
    refine IsNilpotent.eq_zero ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro 𝔭 h_intro_var_16
    have : 𝔭.IsPrime := h_intro_var_16
    obtain ⟨S, _, φ, hφ⟩ := prime_ideal_quotient_field_gaussian_theta_transformations 𝔭
    let ψ : V.extended_poly_ring K →+* S := φ.comp (Ideal.Quotient.mk _)
    let : Algebra K S := (ψ.comp (algebraMap K (V.extended_poly_ring K))).toAlgebra
    have hψ : ∀ g : MvPolynomial ι K, aeval (fun l => ψ (V.coeff_in_W_of_sum_mem K l)) g = ψ (V.lift K g) := by
      intro g
      rw [lift, aeval_def, aeval_def, eval₂_comp_left]
      rfl
    have hz : ∀ g : MvPolynomial ι ℤ, aeval (fun l => ψ (V.coeff_in_W_of_sum_mem K l)) g =
        ψ (V.lift K (map (Int.castRingHom K) g)) := by
      intro g
      rw [← hψ, ← algebraMap_int_eq, aeval_map_algebraMap]
    have h_sum_eq_15 : ∀ j, ψ (V.relation_generators K j) = 0 := fun j => by
      simp only [ψ, RingHom.comp_apply, hrel, map_zero]
    have heq : ∀ i, aeval (fun l => ψ (V.coeff_in_W_of_sum_mem K l)) (V.eqn i) = 0 := fun i => by
      rw [hz]; exact h_sum_eq_15 (Sum.inl i)
    have hΔ : aeval (fun l => ψ (V.coeff_in_W_of_sum_mem K l)) V.Δ ≠ 0 := by
      rw [hz]
      intro h
      have := h_sum_eq_15 (Sum.inr ())
      simp [relation_generators, h] at this
    have hfx := hf S _ heq hΔ
    rw [hψ] at hfx
    exact hφ _ hfx
  have hmem : V.lift K f ∈ Ideal.span (Set.range (V.relation_generators K)) :=
    Ideal.Quotient.eq_zero_iff_mem.mp h0
  exact V.power_transfer_between_sets K f hmem

end bounded_height_framework_2.gaussian_theta_transformations
