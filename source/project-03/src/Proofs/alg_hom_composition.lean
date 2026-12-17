import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

theorem alg_hom_compose_map {k R S T : Type} [CommRing k] [CommRing R] [CommRing S]
    [CommRing T] [Algebra k R] [Algebra k S] [Algebra k T] (a : S →ₐ[k] T) (b : R →ₐ[k] S) :
    spec_map_of_ring_hom_galois_stabilizer_spec a ≫ spec_map_of_ring_hom_galois_stabilizer_spec b = spec_map_of_ring_hom_galois_stabilizer_spec (a.comp b) := by
  ext1
  simp [spec_map_of_ring_hom_galois_stabilizer_spec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem adjoin_alg_hom_ext {k Ω T : Type} [Field k] [Field Ω] [Algebra k Ω] [Ring T]
    [Algebra k T] {S : Set Ω} (a b : IntermediateField.adjoin k S →ₐ[k] T)
    (h : ∀ x (hx : x ∈ S), a ⟨x, IntermediateField.subset_adjoin k S hx⟩ =
      b ⟨x, IntermediateField.subset_adjoin k S hx⟩) : a = b := by
  ext ⟨x, hx⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    have e : (⟨algebraMap k Ω c, IntermediateField.algebraMap_mem _ c⟩ :
        IntermediateField.adjoin k S) = algebraMap k _ c := rfl
    rw [e, a.commutes, b.commutes]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, add_mem hx hy⟩ : IntermediateField.adjoin k S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, mul_mem hx hy⟩ : IntermediateField.adjoin k S) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]
  | inv x hx ihx =>
    have e : (⟨x⁻¹, inv_mem hx⟩ : IntermediateField.adjoin k S) = (⟨x, hx⟩)⁻¹ := rfl
    rw [e]
    set z : IntermediateField.adjoin k S := ⟨x, hx⟩
    by_cases hz : z = 0
    · simp [hz]
    · have h1 : a z⁻¹ * a z = 1 := by rw [← map_mul, inv_mul_cancel₀ hz, map_one]
      have h2 : a z * b z⁻¹ = 1 := by rw [ihx, ← map_mul, mul_inv_cancel₀ hz, map_one]
      exact left_inv_eq_right_inv h1 h2

theorem dual_number_criteria_imply_finite_torsion : main_implication_b_neron_group_law_main_theorems := by
  intro hU hT hC k _ G _ n hG hn
  classical
  rcases hC k G n hG with h | ⟨R, _, _, j, f, hj, hjn, hf, h_homogeneous_2, -⟩
  · exact h
  exfalso
  set K := IntermediateField.adjoin k (Set.range f) with hK
  let f' : R →ₐ[k] K :=
    f.codRestrict K.toSubalgebra (fun r => IntermediateField.subset_adjoin k _ ⟨r, rfl⟩)
  have hfin : Algebra.EssFiniteType k K := by
    obtain ⟨s, hs⟩ := hf.out
    refine IntermediateField.essFiniteType_iff.mpr ⟨s.image f, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_le_iff, Finset.coe_image]
      rintro _ ⟨r, -, rfl⟩
      exact IntermediateField.subset_adjoin k _ ⟨r, rfl⟩
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨r, rfl⟩
      have hr : r ∈ Algebra.adjoin k (s : Set R) := by rw [hs]; trivial
      have h1 : f r ∈ (Algebra.adjoin k (s : Set R)).map f := ⟨r, hr, rfl⟩
      rw [AlgHom.map_adjoin, ← Finset.coe_image] at h1
      exact IntermediateField.algebra_adjoin_le_adjoin k _ h1
  have h_not_algebraic : ¬ Algebra.IsAlgebraic k K := by
    intro halg
    obtain ⟨r, hr⟩ := h_homogeneous_2
    have h1 := (halg.isAlgebraic (f' r)).algHom K.val
    have h2 : K.val (f' r) = algebraMap (RatFunc k) (integral_span k) RatFunc.X := hr
    rw [h2, isAlgebraic_algebraMap_iff (algebraMap (RatFunc k) (integral_span k)).injective] at h1
    exact RatFunc.transcendental_X h1
  have homogeneous_poly_deriv_at_zero := mt (hU k K hfin) h_not_algebraic
  simp only [not_forall] at homogeneous_poly_deriv_at_zero
  obtain ⟨s, hs1, x, hx⟩ := homogeneous_poly_deriv_at_zero
  set inc : K →ₐ[k] DualNumber K := TrivSqZeroExt.inlAlgHom k K K
  set Q := spec_map_of_ring_hom_galois_stabilizer_spec (s.comp f') ≫ j
  set P := spec_map_of_ring_hom_galois_stabilizer_spec (inc.comp f') ≫ j
  have bilinear_form_sub_left : (TrivSqZeroExt.fstHom k K K).comp s = AlgHom.id k K := by
    exact AlgHom.ext fun y => hs1 y
  have h_cover_2 : (TrivSqZeroExt.fstHom k K K).comp inc = AlgHom.id k K := by
    exact AlgHom.ext fun y => rfl
  have h_q_plus_one_bound : spec_map_of_ring_hom_galois_stabilizer_spec (TrivSqZeroExt.fstHom k K K) ≫ Q = spec_map_of_ring_hom_galois_stabilizer_spec f' ≫ j := by
    rw [← Category.assoc, alg_hom_compose_map, ← AlgHom.comp_assoc, bilinear_form_sub_left,
      AlgHom.id_comp]
  have hP1 : spec_map_of_ring_hom_galois_stabilizer_spec (TrivSqZeroExt.fstHom k K K) ≫ P = spec_map_of_ring_hom_galois_stabilizer_spec f' ≫ j := by
    rw [← Category.assoc, alg_hom_compose_map, ← AlgHom.comp_assoc, h_cover_2,
      AlgHom.id_comp]
  have n_cast_ne_zero : (n : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero _).mpr hn
  have hv1 : spec_map_of_ring_hom_galois_stabilizer_spec (TrivSqZeroExt.fstHom k K K) ≫ (Q / P) = 1 := by
    rw [GrpObj.comp_div, h_q_plus_one_bound, hP1, div_self']
  have v_none_eq_x : (Q / P) ^ n = 1 := by
    rw [div_pow, ← MonObj.comp_pow, ← MonObj.comp_pow, hjn, MonObj.comp_one,
      MonObj.comp_one, div_self']
  have boolean_component_weight := hT k K G n (Q / P) n_cast_ne_zero hv1 v_none_eq_x
  rw [div_eq_one] at boolean_component_weight
  have : IsImmersion j.left := hj
  have hleft := congrArg (fun g => g.left) boolean_component_weight
  simp only [Q, P, Over.comp_left, spec_map_of_ring_hom_galois_stabilizer_spec, Over.homMk_left] at hleft
  have mv_poly_bounded := congrArg CommRingCat.Hom.hom (Spec.map_injective (cancel_mono j.left |>.mp hleft))
  have hcomp : s.comp f' = inc.comp f' := AlgHom.coe_ringHom_injective mv_poly_bounded
  have h_s_eq_inc : s = inc := by
    apply adjoin_alg_hom_ext
    rintro _ ⟨r, rfl⟩
    exact congrArg (fun g => g r) hcomp
  apply hx
  rw [h_s_eq_inc]
  rfl

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
