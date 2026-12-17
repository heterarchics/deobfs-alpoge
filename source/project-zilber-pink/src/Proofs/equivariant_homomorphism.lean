import Proofs.rational_span_characterization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Module

theorem kernel_membership_via_equivariant_map {n : ℕ} {L L' : structure_alt_jac n} {g g' : sq_matrix n ℝ} (e : g * g' = 1) (h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g)
    {x : vec_2 n ℝ} (a : g *ᵥ x ∈ special_mu_set L') : x ∈ special_mu_set L := by
  have e' := mul_eq_one_comm.1 e
  have k : gᵀ * transpose_relation L' ℝ * g = transpose_relation L ℝ := matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ad_trace_bilinear_form, ad_trace_bilinear_form, ← mul_one (_ * _), ← e,
      ← mul_assoc, trace_mul_comm, mul_assoc, ← h, ← mul_assoc _ g, ← h, mul_assoc g, ← mul_assoc g', e', one_mul]
  have p := fun m => (SemiconjBy.pow_right (h x) m).eq
  have u : IsUnit g := ⟨⟨g, g', e, e'⟩, rfl⟩
  refine ⟨u.mul_left_cancel (by rw [p, a.1, mul_neg, h, neg_mul]), ?_⟩
  convert a.2.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 u) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← k]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]

variable {D D' : data_bundle_almost_complex_lattice_automorphic} {α : Matrix (Fin D'.n) (Fin D.n) ℚ}
theorem hom_equivariance_of_ad (h : D.Hom D' α) (x : vec_2 D.n ℝ) : map_to_real_x α * ad D.L ℝ x = ad D'.L ℝ (map_to_real_x α *ᵥ x) * map_to_real_x α := by
  induction (mem_real_span_top : x ∈ _) using Submodule.span_induction with
  | mem x a =>
    obtain ⟨x, -, rfl⟩ := a
    rw [coe_matrix_vecMul_commute, ad_real_commutes_with_coe, ad_real_commutes_with_coe, ← rat_det_mul, h.1, rat_det_mul]
  | zero => simp [ad_zero_simultaneous_diagonalization_lie]
  | add x z _ _ a b => rw [mulVec_add, ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, Matrix.mul_add, Matrix.add_mul, a, b]
  | smul c x _ a => rw [mulVec_smul, ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, Matrix.mul_smul, Matrix.smul_mul, a]
theorem equiv_implies_bijective_and_image_containment (h : D.matroid_isomorphism D' α) : Function.Bijective (map_to_real_x α).mulVec ∧ D'.X ⊆ (map_to_real_x α).mulVec '' D.X := by
  have k := hom_equivariance_of_ad h.2.2
  obtain ⟨⟨n, L, y, hy⟩, n', L', y', hy'⟩ := D, D'
  obtain ⟨h1, rfl : n = n', -, h2⟩ := h
  obtain ⟨u, hu⟩ := (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h1.trans (finrank_fin_fun ℚ).symm)))).map (Rat.castHom ℝ).mapMatrix
  replace hu : map_to_real_x α = u.1 := hu.symm
  replace h2 : map_to_real_x α *ᵥ y ∈ affine_set L' y' := h2 y (mem_connectedComponentIn hy)
  rw [hu] at k h2 ⊢
  have e : ∀ x, u.1 *ᵥ u⁻¹.1 *ᵥ x = x := fun x => by rw [mulVec_mulVec, u.mul_inv, one_mulVec]
  exact ⟨⟨mulVec_injective_iff_isUnit.2 u.isUnit, mulVec_surjective_iff_isUnit.2 u.isUnit⟩, fun x a =>
    ⟨_, (isPreconnected_connectedComponentIn.image (u⁻¹.1 *ᵥ ·) (continuous_const.matrix_mulVec
      continuous_id).continuousOn).subset_connectedComponentIn (F := special_mu_set L) ⟨_, h2, (mulVec_mulVec _ _ _).trans (by
        rw [u.inv_mul, one_mulVec])⟩ (Set.image_subset_iff.2 fun z b => kernel_membership_via_equivariant_map u.mul_inv k
          ((e z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, a, rfl⟩, e x⟩⟩

theorem f_property : F.axiom_equivariance := by
  intro D D' α U y h hU
  obtain ⟨⟨inj, surjectivity_alpha⟩, on⟩ := equiv_implies_bijective_and_image_containment h
  have k : ∀ x z, map_to_real_x α *ᵥ ad D.L ℝ x *ᵥ z = ad D'.L ℝ (map_to_real_x α *ᵥ x) *ᵥ map_to_real_x α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, hom_equivariance_of_ad h.2.2, mulVec_mulVec]
  have k' : ∀ x z, α *ᵥ ad D.L ℚ x *ᵥ z = ad D'.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z := fun x z => by
    rw [mulVec_mulVec, h.2.2.1, mulVec_mulVec]
  have s1 : ∀ U, D.Sub U → D'.Sub (U.map α.mulVecLin) := by
    rintro U a _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩
    exact ⟨_, a x b z c, k' x z⟩
  have s2 : ∀ U, D'.Sub U → D.Sub (U.comap α.mulVecLin) := fun U a x b z c =>
    (congrArg (· ∈ U) (k' x z)).mpr (a _ b _ c)
  have m : ∀ U x, map_to_real_x α *ᵥ x ∈ real_span_lie (Submodule.map α.mulVecLin U) ↔ x ∈ real_span_lie U := fun U x => by
    rw [span_map_eq_map_span]
    exact ⟨fun ⟨z, a, b⟩ => inj b ▸ a, fun a => ⟨x, a, rfl⟩⟩
  have p : real_span_lie (U.map α.mulVecLin) ⊓ D'.pp (map_to_real_x α *ᵥ y) = (real_span_lie U ⊓ D.pp y).map (map_to_real_x α).mulVecLin := by
    rw [Submodule.map_inf _ inj, span_map_eq_map_span]
    refine congrArg _ (le_antisymm ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      obtain ⟨z, rfl⟩ := surjectivity_alpha z
      exact ⟨_, ⟨z, rfl⟩, k y z⟩
    · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨_, (k y z).symm⟩
  have N : D'.compatible_tau_lie (U.map α.mulVecLin) (map_to_real_x α *ᵥ y) := ⟨h.2.2.2 y hU.1, s1 U hU.2.1, by
    rintro _ ⟨x, a, rfl⟩
    rw [mulVecLin_apply, ← coe_matrix_vecMul_commute, ← k, m]
    exact hU.2.2 x a⟩
  refine ⟨N, Set.Subset.antisymm ?_ fun x a => ?_, by
    rw [data_bundle_almost_complex_lattice_automorphic.product_height, p, ← (Submodule.equivMapOfInjective (map_to_real_x α).mulVecLin inj _).finrank_eq, data_bundle_almost_complex_lattice_automorphic.product_height],
    le_antisymm (sInf_le ⟨s1 _ (projection_satisfies_relation hU.1).2.1, (m _ _).2 (projection_satisfies_relation hU.1).2.2⟩) (Submodule.map_le_iff_le_comap.2
      (sInf_le ⟨s2 _ (projection_satisfies_relation N.1).2.1, span_rational_comap_iff.2 (projection_satisfies_relation N.1).2.2⟩)), fun t => ⟨N, fun U' a b =>
        Submodule.map_le_iff_le_comap.2 (t.2 _ (s2 _ a) fun x c => span_rational_comap_iff.2 (b (p.ge ⟨x, c, rfl⟩)))⟩⟩
  · rintro _ ⟨x, a, rfl⟩
    exact ⟨h.2.2.2 x a.1, mulVec_sub (map_to_real_x α) x y ▸ (m _ _).2 a.2⟩
  · obtain ⟨x, b, rfl⟩ := on a.1
    exact ⟨x, ⟨b, (m _ _).1 ((mulVec_sub (map_to_real_x α) x y).symm ▸ a.2)⟩, rfl⟩

end almost_complex_lattice_automorphic.L
