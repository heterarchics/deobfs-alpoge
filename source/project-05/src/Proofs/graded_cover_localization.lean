import Proofs.affine_spec_factorization
import Proofs.weighted_homogeneous_eval_3

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_evaluation_ideal_2
namespace matrix_quadratic_forms

open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

structure graded_cover_structure_matrix_quadratic_forms_3 {O ι : Type} [CommRing O] (I : Ideal (MvPolynomial ι O)) where
  space : Over (Spec (.of O))
  ring : ι → Type
  [commRing : ∀ k, CommRing (ring k)]
  base_change_index : ∀ k, Spec (.of (ring k)) ⟶ space.left
  [open_immersion_2 : ∀ k, IsOpenImmersion (base_change_index k)]
  specialized_aeval : ∀ k, MvPolynomial ι O →+* ring k
  proper : IsProper space.hom
  cover : ∀ y, ∃ k z, base_change_index k z = y
  spec_map_eq : ∀ k, base_change_index k ≫ space.hom = spec_map_of_ring_hom_galois_scheme_definitions ((specialized_aeval k).comp C)
  preimage : ∀ k l, base_change_index l ⁻¹ᵁ (base_change_index k).opensRange = PrimeSpectrum.basicOpen (specialized_aeval l (X k))
  surjective_cover : ∀ k s, ∃ n p, IsHomogeneous p n ∧ specialized_aeval k p = s
  specialized_aeval_eq_one : ∀ k, specialized_aeval k (X k) = 1
  cone_finite_set_vanishing : ∀ k, ∀ p ∈ I, specialized_aeval k p = 0
  lift : ∀ k (R : Type) [CommRing R] (ψ : MvPolynomial ι O →+* R), ψ (X k) = 1 →
    (∀ p ∈ I, ψ p = 0) →
    ∃ α : ring k →+* R, α.comp (specialized_aeval k) = ψ
  glue : ∀ k l (R : Type) [CommRing R] (a : ring k →+* R) (b : ring l →+* R) (u : R), IsUnit u →
    (∀ o, a (specialized_aeval k (C o)) = b (specialized_aeval l (C o))) →
      (∀ i, a (specialized_aeval k (X i)) = u * b (specialized_aeval l (X i))) →
    spec_map_of_ring_hom_galois_scheme_definitions a ≫ base_change_index k = spec_map_of_ring_hom_galois_scheme_definitions b ≫ base_change_index l

attribute [instance] graded_cover_structure_matrix_quadratic_forms_3.commRing graded_cover_structure_matrix_quadratic_forms_3.open_immersion_2

namespace graded_cover_structure_matrix_quadratic_forms_3

variable {O B ι R : Type} [CommRing O] [CommRing B] [CommRing R] [Algebra O B]

private theorem graded_algebra_nonempty_from_surjective_homogeneous {π : MvPolynomial ι O →ₐ[O] B} (hπ : Function.Surjective π)
    (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) :
    Nonempty (GradedAlgebra fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) := by
  classical
  have h : DirectSum.IsInternal fun n => (homogeneousSubmodule ι O n).map π.toLinearMap := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => DFinsupp.ext fun m => Subtype.ext ?_,
      fun a => ?_⟩
    · choose p hp e using fun n => (z n).2
      by_contra c
      have h1 := hk (∑ n ∈ DFinsupp.support z, p n) m (by
        rw [map_sum, ← hz, DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
        exact Finset.sum_congr rfl fun n _ => e n)
      simp only [map_sum, fun n => homogeneousComponent_of_mem (m := m) (hp n), apply_ite π,
        map_zero, Finset.sum_ite_eq] at h1
      rw [ite_eq_left (DFinsupp.mem_support_iff.2 fun k => c (congrArg _ k))] at h1
      exact c ((e m).symm.trans h1)
    · obtain ⟨p, rfl⟩ := hπ a
      refine ⟨∑ n ∈ Finset.range (p.totalDegree + 1), DirectSum.of _ n
        ⟨_, _, homogeneousComponent_mem n p, rfl⟩, ?_⟩
      rw [map_sum, ← congrArg π (sum_homogeneousComponent p), map_sum]
      exact Finset.sum_congr rfl fun n _ => DirectSum.coeAddMonoidHom_of _ _ _
  exact ⟨{ h.chooseDecomposition with
    one_mem := ⟨1, isHomogeneous_one ι O, map_one π⟩
    mul_mem := fun _ _ _ _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩ => ⟨p * q, IsHomogeneous.mul hp hq,
      e ▸ e' ▸ map_mul π p q⟩ }⟩

variable (𝒜 : ℕ → Submodule O B) [GradedAlgebra 𝒜]

private noncomputable def away_localization_lift_graded_away_localization (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) : Away 𝒜 f →+* R :=
  (IsLocalization.Away.lift (S := Localization.Away f) f u).comp (algebraMap _ _)

private theorem away_localization_apply_eq (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) {d : ℕ} (hf : f ∈ 𝒜 d) (n : ℕ)
    (a : B) (ha) :
    ψ f ^ n * away_localization_lift_graded_away_localization 𝒜 ψ u (Away.mk 𝒜 hf n a ha) = ψ a := by
  have := congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (IsLocalization.mk'_spec' (Localization.Away f) a (⟨f ^ n, n, rfl⟩ : Submonoid.powers f))
  rw [map_mul, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq, map_pow] at this
  rw [away_localization_lift_graded_away_localization, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  exact this

private noncomputable def away_base_ring_map (f : B) : O →+* Away 𝒜 f :=
  (fromZeroRingHom 𝒜 _).comp (algebraMap O (𝒜 0))

private theorem away_localization_algebra_map_eq (ψ : B →+* R) {f : B} (u : IsUnit (ψ f)) (o : O) :
    away_localization_lift_graded_away_localization 𝒜 ψ u (away_base_ring_map 𝒜 f o) = ψ (algebraMap O B o) :=
  (congrArg (IsLocalization.Away.lift (S := Localization.Away f) f u)
    (Localization.mk_one_eq_algebraMap _)).trans
    (IsLocalization.Away.lift_eq f u _)

variable {𝒜} {π : MvPolynomial ι O →ₐ[O] B}
  (h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a)
include h

omit [GradedAlgebra 𝒜] in
private theorem proj_X_in_away_one (i : ι) : π (X i) ∈ 𝒜 1 := (h _ _).2 ⟨_, isHomogeneous_X O i, rfl⟩

private noncomputable def away_eval_at_Xk (k : ι) : MvPolynomial ι O →+* Away 𝒜 (π (X k)) :=
  eval₂Hom (away_base_ring_map 𝒜 _) fun i => Away.isLocalizationElem (proj_X_in_away_one h k) (proj_X_in_away_one h i)

private theorem away_eval_Xk_mul_inv (ψ : B →+* R) {k : ι} (u : IsUnit (ψ (π (X k)))) (i : ι) :
    ψ (π (X k)) * away_localization_lift_graded_away_localization 𝒜 ψ u (away_eval_at_Xk h k (X i)) = ψ (π (X i)) := by
  have := away_localization_apply_eq 𝒜 ψ u (proj_X_in_away_one h k) 1 (π (X i) ^ 1) (by simpa using proj_X_in_away_one h i)
  rw [pow_one] at this
  rw [away_eval_at_Xk, coe_eval₂Hom, eval₂_X]
  exact this.trans (by rw [pow_one])

private theorem away_lift_of_homogeneous_eq_mk (k : ι) {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n) (ha) :
    away_eval_at_Xk h k p = Away.mk 𝒜 (proj_X_in_away_one h k) n (π p) ha := by
  have u := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (π (X k))) (π (X k))
  have e : away_localization_lift_graded_away_localization 𝒜 _ u = algebraMap _ _ := by
    ext s
    exact IsLocalization.lift_id _
  refine val_injective _ ((u.pow n).mul_left_cancel ?_)
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply, ← e,
    away_localization_apply_eq,
    away_eval_at_Xk, coe_eval₂Hom, eval₂_comp_left, ← eval2_homogeneous_scaling_galois_evaluation_ideal hp,
    show π p = eval₂ (algebraMap O B) (π ∘ X) p from AlgHom.congr_fun (aeval_unique π) p,
      eval₂_comp_left]
  congr 1
  · exact RingHom.ext (away_localization_algebra_map_eq 𝒜 _ u)
  · funext i
    simpa [away_eval_at_Xk] using away_eval_Xk_mul_inv h _ u i

private theorem away_eval_zero_poly (hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0) (k : ι)
    {p : MvPolynomial ι O} (hp : π p = 0) : away_eval_at_Xk h k p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [away_lift_of_homogeneous_eq_mk h k (homogeneousComponent_isHomogeneous n p) (hk p n hp ▸ zero_mem _)]
  exact val_injective _ (by simp [hk p n hp, Localization.mk_zero])

private theorem away_surjective_on_homogeneous (k : ι) (s : Away 𝒜 (π (X k))) :
    ∃ n p, IsHomogeneous p n ∧ away_eval_at_Xk h k p = s := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (proj_X_in_away_one h k) s
  obtain ⟨p, hp, rfl⟩ := (h n a).1 (by simpa using ha)
  exact ⟨n, p, hp, away_lift_of_homogeneous_eq_mk h k hp ha⟩

private theorem away_lift_of_X_k_eq_one (k : ι) : away_eval_at_Xk h k (X k) = 1 := by
  rw [away_eval_at_Xk, coe_eval₂Hom, eval₂_X]
  exact val_injective _ ((Localization.mk_self (⟨_, 1, rfl⟩ : Submonoid.powers (π (X k)))).trans
    val_one.symm)

private theorem away_hom_ext {k : ι} {a b : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
    a (away_base_ring_map 𝒜 _ o) = b (away_base_ring_map 𝒜 _ o))
    (hX : ∀ i, a (away_eval_at_Xk h k (X i)) = b (away_eval_at_Xk h k (X i))) : a = b := by
  have : a.comp (away_eval_at_Xk h k) = b.comp (away_eval_at_Xk h k) :=
    ringHom_ext (fun o => by simpa [away_eval_at_Xk] using hC o) hX
  ext s
  obtain ⟨n, p, -, rfl⟩ := away_surjective_on_homogeneous h k s
  exact RingHom.congr_fun this p

private theorem is_proper_composite_finite [Finite ι] (hπ : Function.Surjective π) :
    IsProper (Proj.toSpecZero 𝒜 ≫ spec_map_of_ring_hom_galois_scheme_definitions (algebraMap O (𝒜 0))) := by
  have : Algebra.FiniteType O B := .of_surjective π hπ
  have : IsScalarTower O (𝒜 0) B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) B := .of_restrictScalars_finiteType O _ _
  have : IsClosedImmersion (spec_map_of_ring_hom_galois_scheme_definitions (algebraMap O (𝒜 0))) :=
    IsClosedImmersion.spec_of_surjective _ fun a => by
      obtain ⟨p, hp, e⟩ := (h _ _).1 a.2
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      exact ⟨_, Subtype.ext ((π.commutes _).symm.trans ((congrArg π hp.symm).trans e))⟩
  infer_instance

private theorem basic_open_cover_top_graded_away_localization_3 (hπ : Function.Surjective π) :
    ⨆ k, Proj.basicOpen 𝒜 (π (X k)) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' 𝒜 _ (fun i => ⟨1, proj_X_in_away_one h i⟩) (eq_top_iff.2 fun a _ => ?_)
  obtain ⟨p, rfl⟩ := hπ a
  induction p using MvPolynomial.induction_on with
  | C a => exact (π.commutes a).symm ▸ Subalgebra.algebraMap_mem _ (algebraMap O (𝒜 0) a)
  | add p q hp hq => exact map_add π p q ▸ add_mem (hp trivial) (hq trivial)
  | mul_X p i hp => exact map_mul π p _ ▸ mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem away_map_comp_eq_graded_away_localization_3 (ψ : B →+* R) {k l : ι} {x : B} (hx : x = π (X k) * π (X l))
    (u : IsUnit (ψ x)) {a : Away 𝒜 (π (X k)) →+* R} (hC : ∀ o,
      a (away_base_ring_map 𝒜 _ o) = ψ (algebraMap O B o))
    (hX : ∀ i, ψ (π (X k)) * a (away_eval_at_Xk h k (X i)) = ψ (π (X i))) :
    (away_localization_lift_graded_away_localization 𝒜 ψ u).comp (awayMap 𝒜 (proj_X_in_away_one h l) hx) = a := by
  refine away_hom_ext h (fun o => ?_) fun i => u.mul_left_cancel ?_
  · rw [hC, ← away_localization_algebra_map_eq 𝒜 ψ u]
    exact congrArg (away_localization_lift_graded_away_localization 𝒜 ψ u) (awayMap_fromZeroRingHom 𝒜 (proj_X_in_away_one h l) hx _)
  · have := away_localization_apply_eq 𝒜 ψ u (hx ▸ SetLike.mul_mem_graded (proj_X_in_away_one h k) (proj_X_in_away_one h l)) 1
      (π (X i) * π (X l) ^ 1)
      (by simpa using SetLike.mul_mem_graded (proj_X_in_away_one h i) (proj_X_in_away_one h l))
    rw [← awayMap_mk 𝒜 (proj_X_in_away_one h l) hx 1 (proj_X_in_away_one h k) _ (by simpa using proj_X_in_away_one h i),
      ← away_lift_of_homogeneous_eq_mk h k (isHomogeneous_X O i), pow_one] at this
    rw [RingHom.comp_apply, this, pow_one, hx, map_mul, map_mul, ← hX i]
    ring

omit h in
theorem tower_morphism_exists [Finite ι] (I : Ideal (MvPolynomial ι O)) (hI : ∀ p ∈ I, ∀ n,
    homogeneousComponent n p ∈ I) :
    Nonempty (graded_cover_structure_matrix_quadratic_forms_3 I) := by
  let π := Ideal.Quotient.mkₐ O I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective O I
  have h0 : ∀ p, π p = 0 ↔ p ∈ I := fun p => Ideal.Quotient.eq_zero_iff_mem
  have hk : ∀ p n, π p = 0 → π (homogeneousComponent n p) = 0 :=
    fun p n e => (h0 _).2 (hI p ((h0 p).1 e) n)
  obtain ⟨inst⟩ := graded_algebra_nonempty_from_surjective_homogeneous hπ hk
  generalize hA : (fun n => (homogeneousSubmodule ι O n).map π.toLinearMap) = 𝒜 at inst
  have h : ∀ n a, a ∈ 𝒜 n ↔ ∃ p : MvPolynomial ι O, p.IsHomogeneous n ∧ π p = a :=
    hA ▸ fun _ _ => Iff.rfl
  refine ⟨{
    space := Over.mk (Proj.toSpecZero 𝒜 ≫ spec_map_of_ring_hom_galois_scheme_definitions (algebraMap O (𝒜 0)))
    ring := fun k => Away 𝒜 (π (X k))
    base_change_index := fun k => Proj.awayι 𝒜 _ (proj_X_in_away_one h k) one_pos
    open_immersion_2 :=
      fun k => inferInstanceAs (IsOpenImmersion (Proj.awayι 𝒜 _ (proj_X_in_away_one h k) one_pos))
    specialized_aeval := away_eval_at_Xk h
    proper := is_proper_composite_finite h hπ
    cover := fun y => ?_
    spec_map_eq := fun k => ?_
    preimage := fun k l => ?_
    surjective_cover := away_surjective_on_homogeneous h
    specialized_aeval_eq_one := away_lift_of_X_k_eq_one h
    cone_finite_set_vanishing := fun k p hp => away_eval_zero_poly h hk k ((h0 p).2 hp)
    lift := fun k R _ ψ h1 hψ => ?_
    glue := fun k l R _ a b u hu hC hX => ?_ }⟩
  · obtain ⟨k, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 ((basic_open_cover_top_graded_away_localization_3 h hπ).ge (Set.mem_univ y))
    exact ⟨k, (Proj.opensRange_awayι 𝒜 _ (proj_X_in_away_one h k) one_pos).ge hy⟩
  · refine (Proj.awayι_toSpecZero_assoc 𝒜 _ (proj_X_in_away_one h k) one_pos _).trans
      ((Spec.map_comp _ _).symm.trans ?_)
    exact congrArg spec_map_of_ring_hom_galois_scheme_definitions (RingHom.ext fun o => (eval₂Hom_C _ _ o).symm)
  · refine (congrArg _ (Proj.opensRange_awayι 𝒜 _ (proj_X_in_away_one h k) one_pos)).trans
      ((Proj.awayι_preimage_basicOpen 𝒜 (proj_X_in_away_one h l) one_pos (proj_X_in_away_one h k) one_pos).trans ?_)
    rw [away_eval_at_Xk, coe_eval₂Hom, eval₂_X]
  · have u : IsUnit (Ideal.Quotient.lift I ψ hψ (π (X k))) :=
      (show ψ (X k) = 1 from h1) ▸ isUnit_one
    refine ⟨away_localization_lift_graded_away_localization 𝒜 _ u, ringHom_ext (fun o => ?_) fun i => ?_⟩
    · rw [RingHom.comp_apply, away_eval_at_Xk, eval₂Hom_C, away_localization_algebra_map_eq]
      rfl
    · have : ψ (X k) * _ = ψ (X i) := away_eval_Xk_mul_inv h _ u i
      rwa [h1, one_mul] at this
  · let ψ := Ideal.Quotient.lift I (a.comp (away_eval_at_Xk h k)) fun p hp => by
      rw [RingHom.comp_apply, away_eval_zero_poly h hk k ((h0 p).2 hp), map_zero]
    have hψ : ∀ p, ψ (π p) = a (away_eval_at_Xk h k p) := fun _ => rfl
    have h1 : ψ (π (X k)) = 1 := by rw [hψ, away_lift_of_X_k_eq_one, map_one]
    have h2 : ψ (π (X l)) = u := by rw [hψ, hX, away_lift_of_X_k_eq_one, map_one, mul_one]
    have hc : ∀ o, a (away_base_ring_map 𝒜 _ o) = ψ (algebraMap O _ o) :=
      fun o => congrArg a (eval₂Hom_C _ _ o).symm
    have v : IsUnit (ψ (π (X k) * π (X l))) := by rwa [map_mul, h1, h2, one_mul]
    have e1 := away_map_comp_eq_graded_away_localization_3 h ψ rfl v hc fun i => by rw [h1, one_mul, hψ]
    have e2 := away_map_comp_eq_graded_away_localization_3 h ψ (mul_comm _ _) v (a := b)
      (fun o => ((congrArg b (eval₂Hom_C _ _ o)).symm.trans (hC o).symm).trans
        ((congrArg a (eval₂Hom_C _ _ o)).trans (hc o))) fun i => by rw [h2, hψ, hX]
    rw [← e1, ← e2]
    simp only [spec_map_of_ring_hom_galois_scheme_definitions, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    exact congrArg _ ((Proj.SpecMap_awayMap_awayι 𝒜 (proj_X_in_away_one h k) one_pos (proj_X_in_away_one h l) rfl).trans
      (Proj.SpecMap_awayMap_awayι 𝒜 (proj_X_in_away_one h l) one_pos (proj_X_in_away_one h k) (mul_comm _ _)).symm)

end graded_cover_structure_matrix_quadratic_forms_3

end matrix_quadratic_forms
