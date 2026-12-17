import Mathlib
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem subscheme_preimage_of_affine_open_is_affine_open {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem finset_compl_card_eq_sub (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def fin_compl_order_embedding (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (finset_compl_card_eq_sub m S)

theorem fin_compl_order_embedding_notin_S (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    fin_compl_order_embedding m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (finset_compl_card_eq_sub m S) i)

theorem fin_compl_order_embedding_surjective_onto_compl (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), fin_compl_order_embedding m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (finset_compl_card_eq_sub m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def ideal_spanned_by_vars_in_S (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem ideal_spanned_by_vars_in_S_unfold (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    ideal_spanned_by_vars_in_S k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem var_in_ideal_of_mem_S (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ ideal_spanned_by_vars_in_S k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def alg_hom_inclusion_of_complement_vars (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (fin_compl_order_embedding m S i.down))

@[simp] theorem alg_hom_inclusion_maps_var_to_var (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    alg_hom_inclusion_of_complement_vars k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (fin_compl_order_embedding m S i)) :=
  MvPolynomial.aeval_X _ _

theorem alg_hom_inclusion_maps_const_to_const (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    alg_hom_inclusion_of_complement_vars k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (fin_compl_order_embedding m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def proj_var_or_zero (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S h)))

def alg_hom_projection_killing_S (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (proj_var_or_zero k m S)

theorem alg_hom_projection_kills_var_in_S (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : alg_hom_projection_killing_S k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : alg_hom_projection_killing_S k m S (MvPolynomial.X (ULift.up.{u} j)) = proj_var_or_zero k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem retraction_maps_variable_to_variable (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    alg_hom_projection_killing_S k m S (MvPolynomial.X (ULift.up.{u} (fin_compl_order_embedding m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : fin_compl_order_embedding m S i ∉ S := fin_compl_order_embedding_notin_S m S i
  have h1 : alg_hom_projection_killing_S k m S (MvPolynomial.X (ULift.up.{u} (fin_compl_order_embedding m S i)))
      = proj_var_or_zero k m S (ULift.up.{u} (fin_compl_order_embedding m S i)) := MvPolynomial.aeval_X _ _
  have h2 : proj_var_or_zero k m S (ULift.up.{u} (fin_compl_order_embedding m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (fin_compl_order_embedding_surjective_onto_compl m S hnot) = i :=
    (fin_compl_order_embedding m S).injective (Classical.choose_spec (fin_compl_order_embedding_surjective_onto_compl m S hnot))
  rw [h1, h2, h3]

theorem retraction_maps_constant_to_constant (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    alg_hom_projection_killing_S k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (proj_var_or_zero k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem retraction_maps_ideal_to_zero (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ ideal_spanned_by_vars_in_S k m S) :
    alg_hom_projection_killing_S k m S q = 0 := by
  have existence_of_differentiable_determinant_function : ideal_spanned_by_vars_in_S k m S ≤ RingHom.ker ((alg_hom_projection_killing_S k m S).toRingHom) := by
    rw [ideal_spanned_by_vars_in_S_unfold, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (alg_hom_projection_killing_S k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      alg_hom_projection_kills_var_in_S k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((alg_hom_projection_killing_S k m S).toRingHom) := existence_of_differentiable_determinant_function hq
  have h2 : (alg_hom_projection_killing_S k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem quotient_map_preserves_etale {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let mv_poly_alg_2 : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom house_zero_eq_zero_house_function_and_theta_polynomials,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu frame_derivative_formula
      rw [map_add, map_add, hu, frame_derivative_formula]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem section_retraction_is_identity (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    alg_hom_projection_killing_S k m S (alg_hom_inclusion_of_complement_vars k m S q) = q := by
  have h : (alg_hom_projection_killing_S k m S).comp (alg_hom_inclusion_of_complement_vars k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, alg_hom_inclusion_maps_var_to_var, retraction_maps_variable_to_variable, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem retraction_section_agree_mod_ideal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S) (alg_hom_inclusion_of_complement_vars k m S (alg_hom_projection_killing_S k m S p))
      = Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (ideal_spanned_by_vars_in_S k m S)).comp
        ((alg_hom_inclusion_of_complement_vars k m S).comp (alg_hom_projection_killing_S k m S))
      = Ideal.Quotient.mkₐ k (ideal_spanned_by_vars_in_S k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, alg_hom_projection_kills_var_in_S k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact var_in_ideal_of_mem_S k m S hj
    · obtain ⟨i, rfl⟩ := fin_compl_order_embedding_surjective_onto_compl m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, retraction_maps_variable_to_variable, alg_hom_inclusion_maps_var_to_var]
  exact DFunLike.congr_fun h p

private theorem quotient_section_bijective (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S)).comp (alg_hom_inclusion_of_complement_vars k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : alg_hom_inclusion_of_complement_vars k m S q ∈ ideal_spanned_by_vars_in_S k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := retraction_maps_ideal_to_zero k m S hq'
    rwa [section_retraction_is_identity] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨alg_hom_projection_killing_S k m S p, ?_⟩
    show Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S) (alg_hom_inclusion_of_complement_vars k m S (alg_hom_projection_killing_S k m S p))
        = Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S) p
    exact retraction_section_agree_mod_ideal k m S p

theorem composed_quotient_section_etale (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (left_kernel_of_one_minus_eps : J = Ideal.map f (ideal_spanned_by_vars_in_S k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (alg_hom_inclusion_of_complement_vars k m S).toRingHom).Etale := by
  subst left_kernel_of_one_minus_eps
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (ideal_spanned_by_vars_in_S k m S))).comp f).comp
        (alg_hom_inclusion_of_complement_vars k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (ideal_spanned_by_vars_in_S k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (ideal_spanned_by_vars_in_S k m S)).comp (alg_hom_inclusion_of_complement_vars k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact quotient_section_bijective k m S
  · exact quotient_map_preserves_etale hf (ideal_spanned_by_vars_in_S k m S)

private theorem derivation_commutes_with_ring_hom_ideal_sheaf_smooth_resolution {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (rho_le_bound_2 : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let mv_poly_alg_2 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let alg_inst : Algebra A B := ρ.toAlgebra
  let alg_instance_7 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_idempotent_4 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, rho_le_bound_2 a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have kaehler_diff_vanishes : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [kaehler_diff_vanishes, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem tale_chart_data.restriction_compatible_with_sheaf_map {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : tale_chart_data p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.restrict_embedding_to_smaller_subalgebra hVU).mv_polynomial_var_image j = (X.presheaf.map (homOfLE hVU).op).hom (c.mv_polynomial_var_image j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [tale_chart_data.restrict_embedding_to_smaller_subalgebra, tale_chart_data.mv_polynomial_var_image]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem tale_chart_data.ideal_map_matches_sheaf_data (c : tale_chart_data p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    Ideal.map c.away_localization_ring_hom (ideal_spanned_by_vars_in_S k m S) = Z.ideal ⟨U, hU⟩ := by
  have h_sum_elim_eq_2 : (fun j : Fin m => c.away_localization_ring_hom (MvPolynomial.X (ULift.up.{u} j))) = c.mv_polynomial_var_image :=
    funext fun j => c.eval_ring_hom_X_maps_to_coord j
  rw [c.ideal_sheaf_data_span hU Z S h, ideal_spanned_by_vars_in_S_unfold, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) h_sum_elim_eq_2

def tale_chart_data.subscheme_chart_global_section (c : tale_chart_data p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image (fin_compl_order_embedding m S i.down)))

private theorem scheme_appTop_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem iso_inv_hom_left_inverse {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem iso_hom_inv_right_inverse {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem iso_inv_bijective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [iso_hom_inv_right_inverse, iso_hom_inv_right_inverse] at h
  · intro x
    exact ⟨e.hom.hom x, iso_inv_hom_left_inverse e x⟩

private theorem iso_hom_inv_hom_id {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [scheme_appTop_comp] at h1
  rw [h1]
  simp

private theorem spec_iso_poly_ring_hom_commutes (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    affine_space_global_sections_ring_hom K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem spec_iso_poly_ring_X (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    affine_space_global_sections_ring_hom K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [spec_iso_poly_ring_hom_commutes, ← h]
  exact iso_hom_inv_hom_id
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem spec_iso_poly_ring_C (K : Type u) [Field K] (n : ℕ) (a : K) :
    affine_space_global_sections_ring_hom K n (MvPolynomial.C a) =
      ((affine_space_structure_morphism K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have prime_spec_base_iff : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      affine_space_structure_morphism K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have centralizer_adjoin_approx : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = affine_space_structure_morphism K n := by
    rw [← prime_spec_base_iff, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have logHeight_nat_bound := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [logHeight_nat_bound]
    rfl
  rw [spec_iso_poly_ring_hom_commutes, h1, ← scheme_appTop_comp, centralizer_adjoin_approx]

private theorem etal_spec_map {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem etal_of_vector_morphism {scheme_3 : Scheme.{u}} [IsAffine scheme_3]
    {K : Type u} [Field K]
    {n : ℕ} (q : scheme_3 ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(scheme_3, ⊤))
    (frame_derivative_formula : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have phi_decomposition : φ.hom.Etale := frame_derivative_formula
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = scheme_3.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = scheme_3.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (scheme_3.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = scheme_3.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := etal_spec_map φ phi_decomposition
  rw [key]
  infer_instance

private theorem spec_iso_poly_ring_compat {scheme_3 : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : scheme_3 ⟶ affine_space_scheme K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (affine_space_global_sections_ring_hom K n x) := by
  rw [spec_iso_poly_ring_hom_commutes]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [scheme_appTop_comp]

private theorem subscheme_ideal_quotient_section (bounded_representation_data : X.IdealSheafData) (safe_set : X.Opens)
    (hUo : IsAffineOpen safe_set) (z : Γ(X, safe_set)) :
    (bounded_representation_data.subschemeι.appLE safe_set (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) le_rfl).hom z
      = (bounded_representation_data.subschemeObjIso ⟨safe_set, hUo⟩).inv.hom
          (Ideal.Quotient.mk (bounded_representation_data.ideal ⟨safe_set, hUo⟩) z) := by
  have hh : bounded_representation_data.subschemeι.app safe_set
      = CommRingCat.ofHom (Ideal.Quotient.mk (bounded_representation_data.ideal ⟨safe_set, hUo⟩)) ≫
        (bounded_representation_data.subschemeObjIso ⟨safe_set, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app bounded_representation_data ⟨safe_set, hUo⟩
  have h2 : bounded_representation_data.subschemeι.appLE safe_set (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) le_rfl = bounded_representation_data.subschemeι.app safe_set := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem chart_map_poly_eval (c : tale_chart_data p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.away_localization_ring_hom x = U.topIso.hom.hom (c.map.appTop.hom (affine_space_global_sections_ring_hom k m x)) :=
  rfl

private theorem subscheme_preimage_top_iso_compat {scheme_3 y_2 : Scheme.{u}} (q : scheme_3 ⟶ y_2)
    (bounded_representation_data : scheme_3.IdealSheafData) (safe_set : scheme_3.Opens) (x : Γ(y_2, ⊤)) :
    (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).topIso.inv.hom
        ((bounded_representation_data.subschemeι.appLE safe_set (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) le_rfl).hom
          (safe_set.topIso.hom.hom (((safe_set.ι ≫ q).appTop).hom x)))
      = (((bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).ι ≫ (bounded_representation_data.subschemeι ≫ q)).appTop).hom x := by
  have h_preimage_top : q ⁻¹ᵁ (⊤ : y_2.Opens) = ⊤ := by simp
  have h_preimage_top_2 : (bounded_representation_data.subschemeι ≫ q) ⁻¹ᵁ (⊤ : y_2.Opens) = ⊤ := by simp
  have e1 : safe_set ≤ q ⁻¹ᵁ (⊤ : y_2.Opens) := le_top.trans h_preimage_top.ge
  have e2 : (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) ≤ (bounded_representation_data.subschemeι ≫ q) ⁻¹ᵁ (⊤ : y_2.Opens) :=
    le_top.trans h_preimage_top_2.ge
  have hq : (safe_set.ι ≫ q).appTop = q.appLE ⊤ safe_set e1 ≫ safe_set.topIso.inv :=
    (appLE_topIso_inv_compat q safe_set e1).symm
  have norm_inv_two_rat_le_one : (bounded_representation_data.subschemeι ≫ q).appLE ⊤ (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) e2 ≫
        (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).topIso.inv
      = ((bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).ι ≫ (bounded_representation_data.subschemeι ≫ q)).appTop :=
    appLE_topIso_inv_compat (bounded_representation_data.subschemeι ≫ q) (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) e2
  have key : (safe_set.ι ≫ q).appTop ≫ safe_set.topIso.hom ≫
        bounded_representation_data.subschemeι.appLE safe_set (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) le_rfl ≫
          (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).topIso.inv
      = ((bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).ι ≫ (bounded_representation_data.subschemeι ≫ q)).appTop := by
    rw [hq, ← norm_inv_two_rat_le_one, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((safe_set.ι ≫ q).appTop ≫ safe_set.topIso.hom ≫
      bounded_representation_data.subschemeι.appLE safe_set (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set) le_rfl ≫
        (bounded_representation_data.subschemeι ⁻¹ᵁ safe_set).topIso.inv).hom x = _
  rw [key]

private theorem chart_restriction_poly_eval_factorization (c : tale_chart_data p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.subscheme_chart_global_section Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.away_localization_ring_hom).comp
            (alg_hom_inclusion_of_complement_vars k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have over_field : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.subscheme_chart_global_section Z S) ≫ affine_space_structure_morphism k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [spec_iso_poly_ring_compat, spec_iso_poly_ring_C, ← scheme_appTop_comp, over_field]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.away_localization_ring_hom (alg_hom_inclusion_of_complement_vars k m S (MvPolynomial.C a)))))
    rw [alg_hom_inclusion_maps_const_to_const, chart_map_poly_eval, spec_iso_poly_ring_C, ← scheme_appTop_comp,
      c.tale_chart_commute, ← subscheme_ideal_quotient_section Z U hU, subscheme_preimage_top_iso_compat]
  · obtain ⟨i⟩ := i
    rw [spec_iso_poly_ring_compat, spec_iso_poly_ring_X, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image (fin_compl_order_embedding m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.away_localization_ring_hom (alg_hom_inclusion_of_complement_vars k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [alg_hom_inclusion_maps_var_to_var, tale_chart_data.eval_ring_hom_X_maps_to_coord, ← subscheme_ideal_quotient_section Z U hU]

theorem tale_chart_data.chart_vector_etal (c : tale_chart_data p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.subscheme_chart_global_section Z S)) := by
  have main_result_instance_witt_vector_weight_filtration : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := subscheme_preimage_of_affine_open_is_affine_open Z hU
  refine etal_of_vector_morphism _ _ ?_
  rw [chart_restriction_poly_eval_factorization c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact composed_quotient_section_etale k m S c.away_localization_ring_hom (c.chart_algebra_etale hU) (Z.ideal ⟨U, hU⟩)
      (c.ideal_map_matches_sheaf_data hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (iso_inv_bijective (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (iso_inv_bijective (Z.subschemeObjIso ⟨U, hU⟩))

def tale_chart_data.chart_restrict_ideal_sheaf_smooth_resolution_3 (c : tale_chart_data p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) :
    tale_chart_data (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  tale_chart_data.polynomial_eval_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.subscheme_chart_global_section Z S)
    (c.chart_vector_etal hU Z S h)

theorem tale_chart_data.chart_restrict_vector_coord (c : tale_chart_data p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (i : Fin (m - S.card)) :
    (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).mv_polynomial_var_image i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image (fin_compl_order_embedding m S i)) := by
  have ideal_map_stalk : (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.subscheme_chart_global_section Z S) :=
    tale_chart_data.tale_chart_of_affine_space_hom_map_eq (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.subscheme_chart_global_section Z S) (c.chart_vector_etal hU Z S h)
  have hypothesis_name : ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.mv_polynomial_var_image (fin_compl_order_embedding m S i))) := by
    rw [ideal_map_stalk]
    apply AffineSpace.homOfVector_appTop_coord
  rw [tale_chart_data.eq_algebraMap_X (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h) i, hypothesis_name]
  exact iso_hom_inv_right_inverse _ _

private theorem chart_restrict_poly_eval (c : tale_chart_data p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).away_localization_ring_hom x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.away_localization_ring_hom (alg_hom_inclusion_of_complement_vars k m S x)) := by
  have ideal_map_stalk : (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.subscheme_chart_global_section Z S) :=
    tale_chart_data.tale_chart_of_affine_space_hom_map_eq (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.subscheme_chart_global_section Z S) (c.chart_vector_etal hU Z S h)
  have hψ := DFunLike.congr_fun (chart_restriction_poly_eval_factorization c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [chart_map_poly_eval (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h) x, ideal_map_stalk, ← spec_iso_poly_ring_compat, hψ,
    iso_hom_inv_right_inverse]
  exact (subscheme_ideal_quotient_section Z U hU _).symm

private theorem presheaf_map_composite {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem top_iso_inv_eq_app_le {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact presheaf_map_composite _ _ _

private theorem coord_map_eq_subscheme_top_iso_inv (c : tale_chart_data p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (i : Fin (m - S.card)) :
    ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image (fin_compl_order_embedding m S i))) := by
  simp [tale_chart_data.chart_restrict_ideal_sheaf_smooth_resolution_3, tale_chart_data.tale_chart_of_affine_space_hom_map_eq,
    tale_chart_data.subscheme_chart_global_section]

theorem tale_chart_data.comap_ideal_sheaf_singleton (c : tale_chart_data p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : ideal_sheaf_data_restrict E U = c.pullback_ideal {fin_compl_order_embedding m S i}) :
    ideal_sheaf_data_restrict (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).pullback_ideal {i} := by
  have h_affine_open_4 : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := subscheme_preimage_of_affine_open_is_affine_open Z hU
  have main_result_instance_witt_vector_weight_filtration : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := h_affine_open_4
  have hAa : IsAffine (affine_space_scheme k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have complexification_tensor_lift : (ideal_sheaf_data_restrict (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_affine_open_4⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, h_affine_open_4⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, h_affine_open_4⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, h_affine_open_4⟩ le_rfl
  have pade_approx_main : E.ideal ⟨U, hU⟩ = Ideal.span {c.mv_polynomial_var_image (fin_compl_order_embedding m S i)} := by
    rw [c.ideal_sheaf_data_span hU E {fin_compl_order_embedding m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).pullback_ideal {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).map.appTop).hom
        ((coordinate_ideal_sheaf_data k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [tale_chart_data.pullback_ideal_eq]
    exact Scheme.IdealSheafData.comap_ideal_top_eq_ideal_map_appTop _ _
  have valuation_compat : (coordinate_ideal_sheaf_data k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, Scheme.IdealSheafData.ofIdealTop_ideal_top_eq_id, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (ideal_sheaf_data_restrict (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).pullback_ideal {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [complexification_tensor_lift, hL2, pade_approx_main, hR1, valuation_compat]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [coord_map_eq_subscheme_top_iso_inv, top_iso_inv_eq_app_le]

theorem comap_preserves_trivial_ideal {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : ideal_sheaf_data_restrict E U = ⊤) :
    ideal_sheaf_data_restrict (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [ideal_sheaf_data_restrict_eq_comap] at hE
  rw [ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem subscheme_inclusion_app_le_surjective {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [subscheme_ideal_quotient_section Z U hU, hz]
  exact iso_inv_hom_left_inverse _ y

theorem tale_chart_data.fg_intermediate_field_implies_algebraic [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = structure_morphism_ring_hom k p U)
    (c : tale_chart_data p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.mv_polynomial_var_image j) = if j = i then 1 else 0 := by
  classical
  let w_algebra_inst : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (tale_chart_data.eval_ring_hom_C_pointwise c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.chart_algebra_formally_etale hU
  refine ⟨(integral_closure_kahler_differential.derivation_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((integral_closure_kahler_differential.derivation_basis_integral_closure_kahler_differential k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, integral_closure_kahler_differential.derivation_basis_apply]
    rfl
  have hypothesis_name : c.mv_polynomial_var_image j
      = integral_closure_kahler_differential.mv_polynomial_var_image k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (tale_chart_data.chart_aeval_eq c j).symm
  rw [hB, hypothesis_name, integral_closure_kahler_differential.kaehler_differential_derivation_on_generators]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem tale_chart_data.derivation_commutes_with_subscheme_map (c : tale_chart_data p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = structure_morphism_ring_hom k p U)
    (h_algebraic_independence : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      structure_morphism_ring_hom k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.mv_polynomial_var_image j) = if j = fin_compl_order_embedding m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).mv_polynomial_var_image j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have hypothesis_name : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.mv_polynomial_var_image j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j)) := by
    intro j
    by_cases hj : j ∈ S
    · have h_mem_iff_mul_eq_zero : c.mv_polynomial_var_image j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_sheaf_data_span hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have house_zero_eq_zero_house_function_and_theta_polynomials : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.mv_polynomial_var_image j) = 0 := by
        rw [subscheme_ideal_quotient_section Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr h_mem_iff_mul_eq_zero, map_zero]
      have kernel_nonzero : j ≠ fin_compl_order_embedding m S i := fun hh => fin_compl_order_embedding_notin_S m S i (hh ▸ hj)
      rw [hD j, if_neg kernel_nonzero, house_zero_eq_zero_house_function_and_theta_polynomials]
      simp
    · obtain ⟨l, rfl⟩ := fin_compl_order_embedding_surjective_onto_compl m S hj
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.mv_polynomial_var_image (fin_compl_order_embedding m S l)) = (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h).mv_polynomial_var_image l :=
        (tale_chart_data.chart_restrict_vector_coord c hU Z S h l).symm
      rw [hD (fin_compl_order_embedding m S l), nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : fin_compl_order_embedding m S l = fin_compl_order_embedding m S i =>
          hli ((fin_compl_order_embedding m S).injective hh))]
        exact map_zero _
  refine derivation_commutes_with_ring_hom_ideal_sheaf_smooth_resolution c.away_localization_ring_hom (c.chart_algebra_formally_etale hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.eval_ring_hom_C_pointwise a
  · intro a
    rw [halg, h_algebraic_independence, ← tale_chart_data.eval_ring_hom_C_pointwise c a,
      ← tale_chart_data.eval_ring_hom_C_pointwise (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S h) a,
      chart_restrict_poly_eval c hU Z S h, alg_hom_inclusion_maps_const_to_const]
  · rintro ⟨j⟩
    rw [tale_chart_data.eval_ring_hom_X_maps_to_coord]
    exact hypothesis_name j

end ideal_sheaf_smooth_resolution
