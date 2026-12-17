module
public import Proofs.galois_action_matrix_rep
public import Proofs.weierstrass_point_sign
public import Proofs.variable_change_uniqueness
public import Proofs.algebraic_closure_automorphism

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

private theorem map_x_coord_base_change {R S A B : Type} [CommRing R] [CommRing S] [Field A] [Field B]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] {V : WeierstrassCurve R} (f : A →ₐ[S] B)
    (P : (V.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := V) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact (map_one f).symm
  | some h => rfl

private theorem map_identity_fixes_point {R S A : Type} [CommRing R] [CommRing S] [Field A]
    [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A] {V : WeierstrassCurve R}
    (f : A →ₐ[S] A) (hf : ∀ x, f x = x) (P : (V.baseChange A).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map (W' := V) f P = P := by
  cases P with
  | zero => rfl
  | some h => simp only [WeierstrassCurve.Affine.Point.map_some, hf]

private theorem variable_change_x_formula (h_module : variable_change_x_scaling) {L : Type} [Field L]
    {A B : WeierstrassCurve L} {C : WeierstrassCurve.VariableChange L} (h : C • A = B) :
    ∃ ψ : B.toAffine.Point ≃+ A.toAffine.Point, ∀ P, P ≠ 0 →
      (ψ P).xRep 0 = (C.u : L) ^ 2 * P.xRep 0 + C.r := by
  subst h
  exact h_module L A C

private theorem j_invariant_equals {L : Type} [Field L] (E : WeierstrassCurve L) [E.IsElliptic] :
    j_invariant_variant E = E.j := by
  rw [WeierstrassCurve.j_eq, j_invariant_variant, div_eq_inv_mul]

private theorem map_commutes_with_j_invariant {L M : Type} [Field L] [Field M] (E : WeierstrassCurve L) (f : L →+* M) :
    j_invariant_variant (E.map f) = f (j_invariant_variant E) := by
  simp only [j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem isogeny_lift_with_galois_action (h_module : variable_change_x_scaling) {K F : Type} [Field K]
    [Field F] [CharZero K] [Algebra K F] [FiniteDimensional K F] {p : ℕ} [Fact p.Prime]
    {V : WeierstrassCurve K} {W : WeierstrassCurve F} (hV : V.Δ ≠ 0) (hW : W.Δ ≠ 0)
    (hj : algebraMap K F (j_invariant_variant V) = j_invariant_variant W) (sieve_bound : j_invariant_variant W ≠ 0) (hj₁ : j_invariant_variant W ≠ 1728)
    {eval_at_point_derivation_wronskian_galois_invariance : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure V} (h_intro_65 : full_p_torsion_embedding V p eval_at_point_derivation_wronskian_galois_invariance) :
    ∃ (h_finset_exists : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W) (euler_eval_in_span_2 : full_p_torsion_embedding W p h_finset_exists)
      (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)),
      ((galois_to_gl_hom_j_invariant_torsion h_intro_65).comp ρ).range.relIndex (galois_to_gl_hom_j_invariant_torsion h_intro_65).range ≤ finrank K F ∧
        ∀ σ, galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ) = galois_to_gl_hom_j_invariant_torsion euler_eval_in_span_2 σ ∨ galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ) = -galois_to_gl_hom_j_invariant_torsion euler_eval_in_span_2 σ := by
  obtain ⟨ι, ρ, h_comp_eq_rho, h_q_pow_le_rho, hρ⟩ := algebraic_closure_automorphism_index_bound K F
  have h_extra_bound_6 : (V.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap K (AlgebraicClosure F)).injective).mpr hV
  have hw_2 : (W.baseChange (AlgebraicClosure F)).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hW
  have h_j_inv_eq : j_invariant_variant (V.baseChange (AlgebraicClosure F)) = j_invariant_variant (W.baseChange (AlgebraicClosure F)) := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, map_commutes_with_j_invariant, map_commutes_with_j_invariant, ← hj,
      ← IsScalarTower.algebraMap_apply]
  have : (V.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h_extra_bound_6⟩
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hw_2⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq (V.baseChange (AlgebraicClosure F))
    (W.baseChange (AlgebraicClosure F)) (by rw [← j_invariant_equals, ← j_invariant_equals, h_j_inv_eq])
  obtain ⟨ψ, hψ⟩ := variable_change_x_formula h_module hC
  let trivial_namespace_member : weierstrass_points_algebraic_closure V →+ (V.baseChange (AlgebraicClosure F)).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := V) (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  have h_iterate_bound_5 : Function.Injective trivial_namespace_member := WeierstrassCurve.Affine.Point.map_injective _
  have surjective_map_3 : Function.Surjective trivial_namespace_member := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map (W' := V) (ι.symm : AlgebraicClosure F →ₐ[K] AlgebraicClosure K) Q, by
      simp only [trivial_namespace_member]
      rw [WeierstrassCurve.Affine.Point.map_map]
      exact map_identity_fixes_point _ (fun x ↦ by simp) Q⟩
  let h_finset_exists : (Fin 2 → ZMod p) →+ weierstrass_points_algebraic_closure W := ψ.symm.toAddMonoidHom.comp (trivial_namespace_member.comp eval_at_point_derivation_wronskian_galois_invariance)
  have euler_eval_in_span_2 : full_p_torsion_embedding W p h_finset_exists := by
    refine ⟨ψ.symm.injective.comp (h_iterate_bound_5.comp h_intro_65.1), fun T hT ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := surjective_map_3 (ψ T)
    have hQp : p • Q = 0 := h_iterate_bound_5 (by rw [map_nsmul, hQ, ← map_nsmul, hT, map_zero, map_zero])
    obtain ⟨v, rfl⟩ := h_intro_65.2 Q hQp
    exact ⟨v, by simp [h_finset_exists, hQ]⟩
  refine ⟨h_finset_exists, euler_eval_in_span_2, ρ, ?_, fun σ ↦ ?_⟩
  · rw [MonoidHom.range_comp, (galois_to_gl_hom_j_invariant_torsion h_intro_65).range_eq_map, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero h_q_pow_le_rho) (Subgroup.index_dvd_of_le le_sup_left)).trans hρ
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have pow_j_le_w : j_invariant_variant (W.baseChange (AlgebraicClosure F)) = algebraMap F (AlgebraicClosure F) (j_invariant_variant W) :=
    map_commutes_with_j_invariant W _
  have hc₄ : (V.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := fun h ↦ sieve_bound <|
    (algebraMap F (AlgebraicClosure F)).injective <| by rw [← pow_j_le_w, ← h_j_inv_eq, j_invariant_variant, h, map_zero]; simp
  have c6_ne_zero_2 : (V.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := fun h ↦ hj₁ <|
    (algebraMap F (AlgebraicClosure F)).injective <| by
      have hrel := (V.baseChange (AlgebraicClosure F)).c_relation
      rw [h] at hrel
      rw [← pow_j_le_w, ← h_j_inv_eq, j_invariant_variant, map_ofNat, div_eq_iff h_extra_bound_6]
      linear_combination -hrel
  have witt_vector_prop_2 : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (C.u : AlgebraicClosure F) ^ 2 = (C.u : AlgebraicClosure F) ^ 2 ∧ σ C.r = C.r := by
    intro σ
    have sigma_sq_le_v : (V.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        V.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp [IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)]
    have sigma_exists_2 : (W.baseChange (AlgebraicClosure F)).map (σ : AlgebraicClosure F →+* AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1
      ext x
      simp
    have hC' : C.map (σ : AlgebraicClosure F →+* AlgebraicClosure F) • V.baseChange (AlgebraicClosure F) =
        W.baseChange (AlgebraicClosure F) := by
      rw [← sigma_sq_le_v, WeierstrassCurve.map_variableChange, hC, sigma_exists_2]
    exact variable_change_u_squared_unique hc₄ c6_ne_zero_2 hC hC'
  let alg_closure_automorphism : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → (AlgebraicClosure F →ₐ[K] AlgebraicClosure F) :=
    fun σ ↦ (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).restrictScalars K
  have hA : ∀ σ Q, trivial_namespace_member (galois_action_morphism_group V (ρ σ) Q) = WeierstrassCurve.Affine.Point.map (W' := V) (alg_closure_automorphism σ) (trivial_namespace_member Q) := by
    intro σ Q
    have h : (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F).comp
        ((ρ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : AlgebraicClosure K →ₐ[K] AlgebraicClosure K) =
        (alg_closure_automorphism σ).comp (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure F) :=
      AlgHom.ext (h_comp_eq_rho σ)
    simp only [trivial_namespace_member, galois_action_morphism_group, WeierstrassCurve.Affine.Point.map_map, h]
  have hB : ∀ σ R, galois_action_morphism_group W σ (ψ.symm R) = ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (alg_closure_automorphism σ) R) ∨
      galois_action_morphism_group W σ (ψ.symm R) = -ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (alg_closure_automorphism σ) R) := by
    intro σ R
    obtain ⟨hu, hr⟩ := witt_vector_prop_2 σ
    rcases eq_or_ne R 0 with rfl | hR
    · left
      simp only [map_zero]
    have hS : ψ.symm R ≠ 0 := (map_ne_zero_iff _ ψ.symm.injective).mpr hR
    have hT : ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (alg_closure_automorphism σ) R) ≠ 0 :=
      (map_ne_zero_iff _ ψ.symm.injective).mpr
        ((map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hR)
    have h_bound_instance : galois_action_morphism_group W σ (ψ.symm R) ≠ 0 :=
      (map_ne_zero_iff _ (WeierstrassCurve.Affine.Point.map_injective _)).mpr hS
    refine weierstrass_same_x_implies_negation h_bound_instance hT ?_
    have h1 := hψ _ hT
    have h2 := hψ _ hS
    rw [ψ.apply_symm_apply, map_x_coord_base_change] at h1
    rw [ψ.apply_symm_apply] at h2
    rw [h2] at h1
    have h_u0_le_u : (C.u : AlgebraicClosure F) ^ 2 ≠ 0 := pow_ne_zero _ C.u.ne_zero
    show (WeierstrassCurve.Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)
      (ψ.symm R)).xRep 0 = _
    rw [map_x_coord_base_change]
    refine mul_left_cancel₀ h_u0_le_u ?_
    simp only [alg_closure_automorphism, AlgHom.coe_restrictScalars', map_add, map_mul, map_pow, AlgEquiv.coe_toAlgHom] at h1 ⊢
    linear_combination h1 - (σ ((ψ.symm R).xRep 0)) * hu - hr
  have key : ∀ v, galois_action_morphism_group W σ (h_finset_exists v) = h_finset_exists ((galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) ∨
      galois_action_morphism_group W σ (h_finset_exists v) = -h_finset_exists ((galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) := by
    intro v
    have h : h_finset_exists ((galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) =
        ψ.symm (WeierstrassCurve.Affine.Point.map (W' := V) (alg_closure_automorphism σ) (trivial_namespace_member (eval_at_point_derivation_wronskian_galois_invariance v))) := by
      simp only [h_finset_exists, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        ← galois_action_gl_matrix_eq, hA]
    rw [h]
    exact hB σ (trivial_namespace_member (eval_at_point_derivation_wronskian_galois_invariance v))
  rcases pointwise_sign_dichotomy_for_additive_maps ((galois_action_morphism_group W σ).comp h_finset_exists)
      (h_finset_exists.comp (Matrix.mulVecLin (galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ) : Matrix (Fin 2) (Fin 2) (ZMod p))).toAddMonoidHom)
      key with h | h
  · left
    exact (galois_gl_hom_unique euler_eval_in_span_2 fun v ↦ DFunLike.congr_fun h v).symm
  · right
    rw [galois_gl_hom_unique euler_eval_in_span_2 (g := -galois_to_gl_hom_j_invariant_torsion h_intro_65 (ρ σ)) fun v ↦ ?_, neg_neg]
    rw [Units.val_neg, Matrix.neg_mulVec, map_neg]
    exact DFunLike.congr_fun h v

end valuation_height_bounds_4.entropy_structure
