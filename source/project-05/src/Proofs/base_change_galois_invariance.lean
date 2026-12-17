import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.GroupTheory.IndexNSmul
import Proofs.galois_automorphism_descent

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry NumberField
variable {K F M : intermediate_field_Q_galois_automorphisms_alg_closure}

theorem map_compatible_with_base_change {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : proper_integral_group_object_etale_derivations_galois_spectrum K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : additive_monoid_hom_to_obj A i) :
    (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A ψ h P).to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ ≫ P.to_left_component := rfl

theorem base_change_map_injective {K R R' : Type} [Field K] [Field R] [Field R'] (A : proper_integral_group_object_etale_derivations_galois_spectrum K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A ψ h) := by
  intro P Q e
  have : Flat (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ)
  exact additive_monoid_hom_to_obj.ext ((cancel_epi (spec_map_of_ring_hom_etale_derivations_galois_spectrum ψ)).mp (congrArg additive_monoid_hom_to_obj.to_left_component e))

theorem torsion_element_lifts_etale_derivations_galois_spectrum (h : torsion_cardinality_formula) {A : proper_integral_group_object_etale_derivations_galois_spectrum K} {σ : K →+* ℂ}
    {e : alg_closure_Q →+* ℂ}
    (he : e.comp (algebraMap K alg_closure_Q) = σ) {n : ℕ} (hn : n ≠ 0) {P : additive_monoid_hom_to_obj A σ}
      (hP : n • P = 0) :
    ∃ Q : height_one_spectrum_adic A, additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := height_one_spectrum_adic A) n).ker →
    (nsmulAddMonoidHom (α := additive_monoid_hom_to_obj A σ) n).ker :=
    fun Q => ⟨additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e he Q.1, by
      show n • additive_monoid_hom_to_obj.points_map_galois_scheme_definitions A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A alg_closure_Q (algebraMap K alg_closure_Q) n hn
  have : Finite (nsmulAddMonoidHom (α := additive_monoid_hom_to_obj A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (base_change_map_injective A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem exists_ring_hom_to_complex : Nonempty (alg_closure_Q →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : alg_closure_Q →ₐ[ℚ] ℂ)⟩

theorem galois_invariant_implies_in_base_field [NumberField K] {z : alg_closure_Q} (h : ∀ g : field_fixing_subgroup K,
    g.1 z = z) : z ∈ K := by
  have := is_galois_extension_galois_automorphisms_alg_closure K
  have h1 : z ∈ (⊥ : IntermediateField K alg_closure_Q) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.proper_integral_group_scheme

open CategoryTheory AlgebraicGeometry NumberField
section
section Algebra
variable {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω]

theorem fg_subalgebra_has_algebra_map_to_base {S : Subalgebra k Ω} (h : S.FG) : Nonempty (S →ₐ[k] k) := by
  have := (Subalgebra.fg_iff_finiteType S).1 h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field m
  have : Module.Finite k (S ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

theorem fg_subalgebra_nonzero_element_detected {S : Subalgebra k Ω} (h : S.FG) {x : S} (hx : x ≠ 0) :
    ∃ s : S →ₐ[k] k, s x ≠ 0 := by
  classical
  obtain ⟨T, hT⟩ := h
  have le : S ≤ Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω) :=
    hT ▸ Algebra.adjoin_mono (by simp)
  obtain ⟨s⟩ :=
    fg_subalgebra_has_algebra_map_to_base (S := Algebra.adjoin k (↑(insert (x : Ω)⁻¹ T) : Set Ω)) ⟨_, rfl⟩
  refine ⟨s.comp (Subalgebra.inclusion le), fun e => one_ne_zero (α := k) ?_⟩
  have ceiling_quotient_formula : Subalgebra.inclusion le x * ⟨(x : Ω)⁻¹, Algebra.subset_adjoin (by simp)⟩ = 1 :=
    Subtype.ext (mul_inv_cancel₀ fun z => hx (Subtype.ext z))
  rw [← map_one s, ← ceiling_quotient_formula, map_mul]
  exact mul_eq_zero_of_left e _

theorem fg_subalgebra_finite_range_implies_base {S : Subalgebra k Ω} (h : S.FG) {x : S}
    (hf : (Set.range fun s : S →ₐ[k] k => s x).Finite) : ∃ c, algebraMap k S c = x := by
  have z : ∏ c ∈ hf.toFinset, (x - algebraMap k S c) = 0 := by
    by_contra z
    obtain ⟨s, hs⟩ := fg_subalgebra_nonzero_element_detected h z
    apply hs
    rw [map_prod]
    exact Finset.prod_eq_zero (hf.mem_toFinset.2 ⟨s, rfl⟩) (by simp)
  obtain ⟨c, -, e⟩ := Finset.prod_eq_zero_iff.1 z
  exact ⟨c, (sub_eq_zero.1 e).symm⟩

end Algebra

variable {K : intermediate_field_Q_galois_automorphisms_alg_closure} {X : proper_integral_group_object_etale_derivations_galois_spectrum K}

theorem restriction_composition {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {i : K →+* R}
    {j : K →+* S}
    {l : K →+* T} (φ : R →+* S) (ψ : S →+* T) (h : φ.comp i = j) (h' : ψ.comp j = l)
    {χ : R →+* T} (e : ψ.comp φ = χ) (h'' : χ.comp i = l) (P : additive_monoid_hom_to_obj X i) :
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X ψ h' (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X φ h P) = additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X χ h'' P := by
  apply additive_monoid_hom_to_obj.ext
  rw [map_compatible_with_base_change, map_compatible_with_base_change, map_compatible_with_base_change, ← Category.assoc,
    spec_map_comp_etale_derivations_galois_spectrum, e]

theorem restriction_identity_is_identity {R : Type} [CommRing R] {i : K →+* R} (h) (P : additive_monoid_hom_to_obj X i) :
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (RingHom.id R) h P = P := by
  apply additive_monoid_hom_to_obj.ext
  rw [map_compatible_with_base_change]
  simp [spec_map_of_ring_hom_etale_derivations_galois_spectrum]

theorem restriction_injective_of_injective {R S : Type} [CommRing R] [IsDomain R] [CommRing S]
    {i : K →+* R} {j : K →+* S}
    {φ : R →+* S} (hφ : Function.Injective φ) (h : φ.comp i = j) :
    Function.Injective (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X φ h) := by
  intro P Q e
  have : IsDominant (spec_map_of_ring_hom_etale_derivations_galois_spectrum φ) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ).2 (by
    rw [(RingHom.injective_iff_ker_eq_bot φ).1 hφ]; exact bot_le)⟩
  exact additive_monoid_hom_to_obj.ext (ext_of_isDominant_of_isSeparated X.X.hom
    ((polarization_base_change P).trans (polarization_base_change Q).symm) (spec_map_of_ring_hom_etale_derivations_galois_spectrum φ)
      (congrArg additive_monoid_hom_to_obj.to_left_component e))

variable {Ω : Type} [Field Ω] [Algebra alg_closure_Q Ω]

noncomputable abbrev alg_hom_composite (K : intermediate_field_Q_galois_automorphisms_alg_closure) (R : Type) [CommRing R]
    [Algebra alg_closure_Q R] : K →+* R :=
  (algebraMap alg_closure_Q R).comp (algebraMap K alg_closure_Q)

theorem alg_hom_commutes_with_composite {R S : Type} [CommRing R] [CommRing S] [Algebra alg_closure_Q R]
    [Algebra alg_closure_Q S]
    (s : R →ₐ[alg_closure_Q] S) : (s : R →+* S).comp (alg_hom_composite K R) = alg_hom_composite K S :=
  RingHom.ext fun _ => s.commutes _

theorem exists_fg_subalgebra_containing_point (Q : additive_monoid_hom_to_obj X (alg_hom_composite K Ω)) :
    ∃ (S : Subalgebra alg_closure_Q Ω) (_ : S.FG) (Q' : additive_monoid_hom_to_obj X (alg_hom_composite K S)),
    additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (S.val : S →+* Ω) (alg_hom_commutes_with_composite _) Q' = Q ∧
    ((Set.range fun s : S →ₐ[alg_closure_Q] alg_closure_Q =>
      additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s) Q').Finite →
      ∃ P : height_one_spectrum_adic X, additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q Ω) rfl P = Q) := by
  classical
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (Q.to_left_component x))
  have hr : Set.range Q.to_left_component ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j Q.to_left_component hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ X.X.hom)
  have e : Spec.map a ≫ j = Q.to_left_component := by rw [ha, IsOpenImmersion.lift_fac]
  have hft : b.hom.FiniteType := by
    rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
    infer_instance
  have hab : b ≫ a = CommRingCat.ofHom (alg_hom_composite K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hb, ← Category.assoc, e]
    exact polarization_base_change Q
  have hab' : ∀ y : K, a (b y) = algebraMap alg_closure_Q Ω y := fun y =>
    congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) hab
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  let S := Algebra.adjoin alg_closure_Q (↑(T.image a) : Set Ω)
  have mem : ∀ z, a.hom z ∈ S := fun z => by
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Finset.mem_image_of_mem _ hy)
    | algebraMap y => exact (hab' y).symm ▸ S.algebraMap_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  have pt : ∀ {R' : Type} [CommRing R'] {i : K →+* R'} (c : R →+* R'), c.comp b.hom = i →
      ∃ P : additive_monoid_hom_to_obj X i, P.to_left_component = spec_map_of_ring_hom_etale_derivations_galois_spectrum c ≫ j := by
    intro R' _ i c hc
    refine ⟨Additive.ofMul (Over.homMk (spec_map_of_ring_hom_etale_derivations_galois_spectrum c ≫ j) ?_), rfl⟩
    change (spec_map_of_ring_hom_etale_derivations_galois_spectrum c ≫ j) ≫ X.X.hom = spec_map_of_ring_hom_etale_derivations_galois_spectrum i
    rw [Category.assoc, ← hb, ← hc, ← spec_map_comp_etale_derivations_galois_spectrum]
    rfl
  obtain ⟨Q', hQ'⟩ := pt (i := alg_hom_composite K S) (a.hom.codRestrict S mem)
    (RingHom.ext fun y => Subtype.ext (hab' y))
  refine ⟨S, ⟨_, rfl⟩, Q', additive_monoid_hom_to_obj.ext ?_, fun hf => ?_⟩
  · rw [map_compatible_with_base_change, hQ', ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, ← e]
    rfl
  · have mor : ∀ s : S →ₐ[alg_closure_Q] alg_closure_Q,
      (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s) Q').to_left_component =
        spec_map_of_ring_hom_etale_derivations_galois_spectrum ((s : S →+* alg_closure_Q).comp (a.hom.codRestrict S mem)) ≫ j := fun s => by
      rw [map_compatible_with_base_change, hQ', ← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum]
    have k : ∀ z, ∃ c, algebraMap alg_closure_Q S c = ⟨a.hom z, mem z⟩ := fun z => by
      refine fg_subalgebra_finite_range_implies_base ⟨_, rfl⟩ ?_
      obtain ⟨u, hu⟩ := (Function.factorsThrough_iff
        (f := fun s : S →ₐ[alg_closure_Q] alg_closure_Q =>
          additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s) Q')
        fun s : S →ₐ[alg_closure_Q] alg_closure_Q => s ⟨a.hom z, mem z⟩).1 fun s s' h => by
          have h' := congrArg additive_monoid_hom_to_obj.to_left_component h
          rw [mor, mor, cancel_mono] at h'
          exact congrArg (fun f : R ⟶ .of alg_closure_Q => f z) (Spec.map_injective h')
      rw [hu, Set.range_comp]
      exact hf.image u
    obtain ⟨s⟩ := fg_subalgebra_has_algebra_map_to_base (S := S) ⟨_, rfl⟩
    refine ⟨additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s) Q',
      additive_monoid_hom_to_obj.ext ?_⟩
    rw [map_compatible_with_base_change]
    refine (congrArg _ (mor s)).trans ?_
    rw [← Category.assoc, spec_map_comp_etale_derivations_galois_spectrum, ← e]
    congr 2
    ext z
    obtain ⟨c, hc⟩ := k z
    change algebraMap alg_closure_Q Ω (s ⟨a.hom z, mem z⟩) = a.hom z
    rw [← hc, s.commutes]
    exact congrArg Subtype.val hc

theorem n_smul_divisibility_lift {n : ℕ} {P : height_one_spectrum_adic X}
    {Q : additive_monoid_hom_to_obj X (alg_hom_composite K Ω)}
    (h : n • Q = additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q Ω) rfl P) :
      ∃ Q₀ : height_one_spectrum_adic X, n • Q₀ = P := by
  obtain ⟨S, hS, Q', e, -⟩ := exists_fg_subalgebra_containing_point Q
  obtain ⟨s⟩ := fg_subalgebra_has_algebra_map_to_base hS
  have k : n • Q' = additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q S) rfl P := by
    apply restriction_injective_of_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective
      (alg_hom_commutes_with_composite _)
    rw [map_nsmul, e, h, restriction_composition _ _ _ _ (χ := algebraMap alg_closure_Q Ω) rfl]
  refine ⟨additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s) Q', ?_⟩
  have := congrArg (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s)) k
  rw [map_nsmul] at this
  exact this.trans ((restriction_composition _ (s : S →+* alg_closure_Q) _ _ (χ := RingHom.id alg_closure_Q)
    (RingHom.ext s.commutes)
    rfl P).trans (restriction_identity_is_identity _ P))

theorem n_smul_kernel_card_equality {n : ℕ}
    (hf : Finite (nsmulAddMonoidHom (α := height_one_spectrum_adic X) n).ker) :
    Nat.card (nsmulAddMonoidHom (α := height_one_spectrum_adic X) n).ker =
      Nat.card (nsmulAddMonoidHom (α := additive_monoid_hom_to_obj X (alg_hom_composite K Ω)) n).ker := by
  refine Nat.card_eq_of_bijective (fun P =>
    ⟨additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q Ω) rfl P.1, ?_⟩)
    ⟨fun P Q e => Subtype.ext (base_change_map_injective X _ rfl (congrArg Subtype.val e)),
      fun Q => ?_⟩
  · show n • additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q Ω) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]
  · obtain ⟨S, hS, Q', e, h⟩ := exists_fg_subalgebra_containing_point Q.1
    have k : n • Q' = 0 := by
      apply restriction_injective_of_injective (φ := (S.val : S →+* Ω)) Subtype.val_injective
        (alg_hom_commutes_with_composite _)
      rw [map_nsmul, e, map_zero]
      exact Q.2
    obtain ⟨P, hP⟩ :=
      h ((Set.toFinite ((nsmulAddMonoidHom (α := height_one_spectrum_adic X) n).ker : Set
      (height_one_spectrum_adic X))).subset
      (by
        rintro _ ⟨s, rfl⟩
        exact (map_nsmul (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (s : S →+* alg_closure_Q) (alg_hom_commutes_with_composite s))
          n Q').symm.trans (by rw [k, map_zero])))
    refine ⟨⟨P, base_change_map_injective X (algebraMap alg_closure_Q Ω) rfl ?_⟩, Subtype.ext hP⟩
    show additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X _ rfl (n • P) = _
    rw [map_nsmul, hP, map_zero]
    exact Q.2

theorem n_smul_surjective_and_kernel_card {I G : Type} [Fintype I] [AddCommGroup G] {u : (I →
    ℂ) →+ G}
    (hs : Function.Surjective u) (h1 : DiscreteTopology u.ker)
    (h2 : Submodule.span ℝ (u.ker : Set (I → ℂ)) = ⊤) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (nsmulAddMonoidHom (α := G) n) ∧
      Nat.card (nsmulAddMonoidHom (α := G) n).ker = n ^ (2 * Fintype.card I) := by
  have n0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have d : ∀ z : I → ℂ, n • ((n : ℂ)⁻¹ • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n0]
  have d' : ∀ z : I → ℂ, (n : ℂ)⁻¹ • (n • z) = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ n0]
  refine ⟨fun P => ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := hs P
    exact ⟨u ((n : ℂ)⁻¹ • z), (map_nsmul u n _).symm.trans (congrArg u (d z))⟩
  have : DiscreteTopology u.ker.toIntSubmodule := h1
  have : IsZLattice ℝ u.ker.toIntSubmodule := ⟨h2⟩
  have := ZLattice.module_finite ℝ u.ker.toIntSubmodule
  have := ZLattice.module_free ℝ u.ker.toIntSubmodule
  let f : u.ker.toIntSubmodule →+ G :=
    AddMonoidHom.mk' (fun z => u ((n : ℂ)⁻¹ • z.1)) fun z z' => by
      rw [← map_add, ← smul_add]; rfl
  have e1 : f.range = (nsmulAddMonoidHom (α := G) n).ker := by
    ext P
    constructor
    · rintro ⟨z, rfl⟩
      exact ((map_nsmul u n _).symm.trans (congrArg u (d z.1))).trans z.2
    · intro hP
      obtain ⟨z, rfl⟩ := hs P
      exact ⟨⟨n • z, (map_nsmul u n z).trans hP⟩, congrArg u (d' z)⟩
  have e2 : f.ker = (nsmulAddMonoidHom (α := u.ker.toIntSubmodule) n).range := by
    ext z
    constructor
    · exact fun hz => ⟨⟨_, hz⟩, Subtype.ext (d z.1)⟩
    · rintro ⟨y, rfl⟩
      exact (congrArg u (d' y.1)).trans y.2
  rw [← e1, ← AddSubgroup.index_ker, e2, AddSubgroup.index_range_nsmul, ZLattice.rank ℝ]
  simp [Module.finrank_pi_fintype, mul_comm]

end

theorem main_result_from_hypotheses_torsion (h₁ : uniformization_conjecture_etale_derivations_galois_spectrum_2) (h₂ : uniformization_kernel_dense_etale_derivations_galois_spectrum_2) :
    torsion_surjective_and_card := by
  intro K X n hn
  obtain ⟨e⟩ := exists_ring_hom_to_complex
  let _ := e.toAlgebra
  obtain ⟨c⟩ := h₁ K X
  obtain ⟨u, hu⟩ := c.exp (alg_hom_composite K ℂ)
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := h₂ K X c.U c.t _ u hu
  obtain ⟨s, k⟩ := n_smul_surjective_and_kernel_card hu.surj ceiling_quotient_formula degree_formula_local_embedding_approximation hn
  rw [Fintype.card_fin] at k
  have : Finite (nsmulAddMonoidHom (α := additive_monoid_hom_to_obj X (alg_hom_composite K ℂ)) n).ker :=
    Nat.finite_of_card_ne_zero (k ▸ pow_ne_zero _ hn)
  refine ⟨fun P => ?_, (n_smul_kernel_card_equality ?_).trans k⟩
  · obtain ⟨Q, hQ⟩ := s (additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q ℂ) rfl P)
    exact n_smul_divisibility_lift hQ
  · refine Finite.of_injective
      (β := (nsmulAddMonoidHom (α := additive_monoid_hom_to_obj X (alg_hom_composite K ℂ)) n).ker)
      (fun P => ⟨additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q ℂ) rfl P.1, ?_⟩)
      fun P Q e => Subtype.ext (base_change_map_injective X _ rfl (congrArg Subtype.val e))
    show n • additive_monoid_hom_to_obj.points_map_galois_scheme_definitions X (algebraMap alg_closure_Q ℂ) rfl P.1 = 0
    rw [← map_nsmul, show n • P.1 = 0 from P.2, map_zero]

theorem conclusion_from_main_torsion_cardinality (h : torsion_surjective_and_card) : torsion_cardinality_formula := by
  intro K X Ω _ _ i n hn
  have : Algebra.IsAlgebraic ℚ alg_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K alg_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  obtain ⟨e, rfl⟩ : ∃ e : alg_closure_Q →+* Ω, e.comp (algebraMap K alg_closure_Q) = i := by
    let _ := i.toAlgebra
    let e : alg_closure_Q →ₐ[K] Ω := IsAlgClosed.lift
    exact ⟨e, RingHom.ext e.commutes⟩
  let _ := e.toAlgebra
  have k := (h K X n hn).2
  exact (n_smul_kernel_card_equality (Ω := Ω) (Nat.finite_of_card_ne_zero
    (k ▸ pow_ne_zero _ hn))).symm.trans k

end multivariate_polynomial_homogeneous.proper_integral_group_scheme

end
