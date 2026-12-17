import Mathlib

open scoped TensorProduct

namespace ideal_sheaf_smooth_resolution
namespace kahler_differential_polynomial_basis

section Coord

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
variable [Algebra (MvPolynomial ι k) S]

noncomputable def mv_polynomial_var_image (i : ι) : S := algebraMap (MvPolynomial ι k) S (MvPolynomial.X i)

end Coord

section Poly

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
variable [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]

omit [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S] in
private theorem kaehler_differential_of_vars_linear_independent :
    LinearIndependent S fun i : ι =>
      (1 : S) ⊗ₜ[MvPolynomial ι k]
        (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i)) := by
  have h_sum_elim_eq_2 : (fun i : ι => (1 : S) ⊗ₜ[MvPolynomial ι k]
        (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i))) =
      ⇑(Algebra.TensorProduct.basis S (KaehlerDifferential.mvPolynomialBasis k ι)) := by
    funext i
    rw [Algebra.TensorProduct.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply]
  rw [h_sum_elim_eq_2]
  exact (Algebra.TensorProduct.basis S
    (KaehlerDifferential.mvPolynomialBasis k ι)).linearIndependent

private theorem kaehler_differential_in_span_of_vars (K : Type*) [CommRing K] (σ : Type*)
    (f : MvPolynomial σ K) :
    KaehlerDifferential.D K (MvPolynomial σ K) f ∈
      Submodule.span (MvPolynomial σ K)
        (Set.range fun i : σ =>
          KaehlerDifferential.D K (MvPolynomial σ K) (MvPolynomial.X i)) := by
  induction f using MvPolynomial.induction_on
  · rename_i a
    rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    exact Submodule.zero_mem _
  · rename_i p q hp hq
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  · rename_i p i hp
    rw [Derivation.leibniz]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem _ _ hp)

private theorem kaehler_differential_vars_span_top (K : Type*) [CommRing K] (σ : Type*) :
    Submodule.span (MvPolynomial σ K)
        (Set.range fun i : σ =>
          KaehlerDifferential.D K (MvPolynomial σ K) (MvPolynomial.X i)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact kaehler_differential_in_span_of_vars K σ f

private theorem algebra_smul_one_tmul
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module R M] (a : A) (m : M) :
    a • ((1 : A) ⊗ₜ[R] m) = a ⊗ₜ[R] m := by
  have h2 : a • (1 : A) = a := by rw [smul_eq_mul, mul_one]
  have h1 : ((a • (1 : A)) ⊗ₜ[R] m : A ⊗[R] M) = a • ((1 : A) ⊗ₜ[R] m) := by
    rw [TensorProduct.smul_tmul']
  rw [h2] at h1
  exact h1.symm

private theorem span_one_tmul_top
    (R : Type*) [CommRing R] (A : Type*) [CommRing A] [Algebra R A]
    (M : Type*) [AddCommGroup M] [Module R M]
    (τ : Type*) (g : τ → M)
    (hs : Submodule.span R (Set.range g) = ⊤) :
    ⊤ ≤ Submodule.span A (Set.range fun i : τ => (1 : A) ⊗ₜ[R] g i) := by
  have key : ∀ m : M, ∀ a : A,
      a ⊗ₜ[R] m ∈ Submodule.span A (Set.range fun i : τ => (1 : A) ⊗ₜ[R] g i) := by
    intro m
    have hm : m ∈ Submodule.span R (Set.range g) := by
      rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
    · rintro x ⟨i, rfl⟩ a
      rw [← algebra_smul_one_tmul R A M a (g i)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro a
      rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy a
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ (hx a) (hy a)
    · intro r x _ hx a
      have e : a ⊗ₜ[R] (r • x) = (r • a) ⊗ₜ[R] x := by
        rw [TensorProduct.smul_tmul]
      rw [e]
      exact hx (r • a)
  intro w _
  refine TensorProduct.induction_on w ?_ ?_ ?_
  · exact Submodule.zero_mem _
  · intro a m
    exact key m a
  · intro u v hu boolean_component_weight
    exact Submodule.add_mem _ hu boolean_component_weight

omit [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S] in
private theorem kaehler_span_one_tmul_X :
    ⊤ ≤ Submodule.span S (Set.range fun i : ι =>
        (1 : S) ⊗ₜ[MvPolynomial ι k]
          (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i))) :=
  span_one_tmul_top (MvPolynomial ι k) S (KaehlerDifferential k (MvPolynomial ι k)) ι
    (fun i : ι => KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i))
    (kaehler_differential_vars_span_top k ι)

noncomputable def basis_kahler_poly :
    Module.Basis ι S (S ⊗[MvPolynomial ι k] KaehlerDifferential k (MvPolynomial ι k)) :=
  Module.Basis.mk (kaehler_differential_of_vars_linear_independent k ι S) (kaehler_span_one_tmul_X k ι S)

@[simp]
theorem map_base_change_basis_eq_D (i : ι) :
    KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S (basis_kahler_poly k ι S i) =
      KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i) := by
  have h : basis_kahler_poly k ι S i =
      (1 : S) ⊗ₜ[MvPolynomial ι k]
        (KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i)) :=
    Module.Basis.mk_apply (kaehler_differential_of_vars_linear_independent k ι S) (kaehler_span_one_tmul_X k ι S) i
  have h2 : mv_polynomial_var_image k ι S i = algebraMap (MvPolynomial ι k) S (MvPolynomial.X i) := rfl
  rw [h, KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, h2]

theorem surjective_map_base_change
    (h : Submodule.span S
        (Set.range fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) = ⊤) :
    Function.Surjective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) := by
  have hrange :
      LinearMap.range (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) = ⊤ := by
    rw [eq_top_iff, ← h, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine SetLike.mem_coe.mpr (LinearMap.mem_range.mpr
      ⟨(1 : S) ⊗ₜ[MvPolynomial ι k]
          KaehlerDifferential.D k (MvPolynomial ι k) (MvPolynomial.X i), ?_⟩)
    simp [mv_polynomial_var_image, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  exact LinearMap.range_eq_top.mp hrange

theorem formally_unramified_of_surjective
    (h : Function.Surjective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S)) :
    Algebra.FormallyUnramified (MvPolynomial ι k) S := by
  have h_flatness := KaehlerDifferential.exact_mapBaseChange_map k (MvPolynomial ι k) S
  have hD : ∀ s : S, KaehlerDifferential.D (MvPolynomial ι k) S s = 0 := by
    intro s
    obtain ⟨y, hy⟩ := h (KaehlerDifferential.D k S s)
    have h2 := h_flatness.apply_apply_eq_zero y
    rw [hy, KaehlerDifferential.map_D] at h2
    simpa using h2
  have key : ∀ x : KaehlerDifferential (MvPolynomial ι k) S, x = 0 := by
    intro x
    have hx : x ∈ Submodule.span S
        (Set.range (KaehlerDifferential.D (MvPolynomial ι k) S)) := by
      rw [KaehlerDifferential.span_range_derivation]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact hD s
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul c a _ ha => rw [ha, smul_zero]
  exact Algebra.FormallyUnramified.mk ⟨fun a b => by rw [key a, key b]⟩

theorem formally_unramified_of_span
    (h : Submodule.span S
        (Set.range fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) = ⊤) :
    Algebra.FormallyUnramified (MvPolynomial ι k) S :=
  formally_unramified_of_surjective k ι S (surjective_map_base_change k ι S h)

theorem bijective_map_base_change
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (hb : ∀ i : ι, b i = KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) :
    Function.Bijective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) := by
  have h : (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S) =
      (((basis_kahler_poly k ι S).equiv b (Equiv.refl ι)) :
        (S ⊗[MvPolynomial ι k] KaehlerDifferential k (MvPolynomial ι k)) →ₗ[S]
          KaehlerDifferential k S) := by
    refine (basis_kahler_poly k ι S).ext fun i => ?_
    rw [map_base_change_basis_eq_D]
    simp [hb i]
  have hx : ∀ x, KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) S x =
      ((basis_kahler_poly k ι S).equiv b (Equiv.refl ι)) x := by
    intro x
    have h2 := congrArg
      (fun f : (S ⊗[MvPolynomial ι k] KaehlerDifferential k (MvPolynomial ι k)) →ₗ[S]
        KaehlerDifferential k S => f x) h
    simpa using h2
  constructor
  · intro x y hxy
    apply ((basis_kahler_poly k ι S).equiv b (Equiv.refl ι)).injective
    rw [← hx, ← hx, hxy]
  · intro y
    obtain ⟨x, hxe⟩ := ((basis_kahler_poly k ι S).equiv b (Equiv.refl ι)).surjective y
    exact ⟨x, (hx x).trans hxe⟩

theorem formally_etale_of_basis_D [Algebra.FormallySmooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (hb : ∀ i : ι, b i = KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) :
    Algebra.FormallyEtale (MvPolynomial ι k) S := by
  have hbij := bijective_map_base_change k ι S b hb
  have hfu : Algebra.FormallyUnramified (MvPolynomial ι k) S :=
    formally_unramified_of_surjective k ι S hbij.2
  have norm_le_one_2 : Subsingleton (Algebra.H1Cotangent (MvPolynomial ι k) S) := by
    have key : ∀ z : Algebra.H1Cotangent (MvPolynomial ι k) S, z = 0 := by
      intro z
      have hz : Algebra.H1Cotangent.δ k (MvPolynomial ι k) S z = 0 := by
        have h0 := (Algebra.H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial ι k)
          S).apply_apply_eq_zero z
        refine hbij.1 ?_
        rw [h0, map_zero]
      obtain ⟨w, hw⟩ := (Algebra.H1Cotangent.exact_map_δ k (MvPolynomial ι k) S z).mp hz
      rw [← hw, Subsingleton.elim w 0, map_zero]
    exact ⟨fun x y => by rw [key x, key y]⟩
  refine ⟨?_, ?_⟩
  · infer_instance
  · infer_instance

theorem etale_of_basis_D [Finite ι] [Algebra.Smooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (hb : ∀ i : ι, b i = KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) :
    Algebra.Etale (MvPolynomial ι k) S := by
  obtain ⟨bilinear_form_sub_left, hfp⟩ := (inferInstance : Algebra.Smooth k S)
  have fs_decompose : Algebra.FormallySmooth k S := bilinear_form_sub_left
  have h_monotone_cond : Algebra.FinitePresentation k S := hfp
  have hft : Algebra.FiniteType k (MvPolynomial ι k) := by
    have := Fintype.ofFinite ι
    infer_instance
  have hfe : Algebra.FormallyEtale (MvPolynomial ι k) S :=
    formally_etale_of_basis_D k ι S b hb
  have h_finite_presentation : Algebra.FinitePresentation (MvPolynomial ι k) S := by
    apply Algebra.FinitePresentation.of_restrict_scalars_finitePresentation (R := k)
  exact ⟨hfe, h_finite_presentation⟩

end Poly

section delta_function_structure

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
variable (S : Type*) [CommRing S]
variable [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]

omit [IsScalarTower k (MvPolynomial ι k) S] in
private theorem linIndep_D_of_det_unit (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))) :
    LinearIndependent S fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i) :=
  (b.is_basis_iff_det.mpr h).1

omit [IsScalarTower k (MvPolynomial ι k) S] in
private theorem span_D_of_det_unit (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))) :
    ⊤ ≤ Submodule.span S
        (Set.range fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) := by
  have hb := b.is_basis_iff_det.mpr h
  have h2 : Submodule.span S
      (Set.range fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i)) = ⊤ := hb.2
  exact h2.ge

noncomputable def basis_D_of_det_unit (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))) :
    Module.Basis ι S (KaehlerDifferential k S) :=
  Module.Basis.mk (linIndep_D_of_det_unit k ι S b h) (span_D_of_det_unit k ι S b h)

omit [IsScalarTower k (MvPolynomial ι k) S] in
@[simp]
theorem basis_D_of_det_unit_apply (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))) (i : ι) :
    basis_D_of_det_unit k ι S b h i = KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i) :=
  Module.Basis.mk_apply (linIndep_D_of_det_unit k ι S b h) (span_D_of_det_unit k ι S b h) i

theorem formally_etale_of_det_unit [Algebra.FormallySmooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))) :
    Algebra.FormallyEtale (MvPolynomial ι k) S :=
  formally_etale_of_basis_D k ι S (basis_D_of_det_unit k ι S b h) (basis_D_of_det_unit_apply k ι S b h)

theorem etale_of_det_unit_kahler_basis [Algebra.Smooth k S]
    (b : Module.Basis ι S (KaehlerDifferential k S))
    (h : IsUnit (b.det fun i : ι => KaehlerDifferential.D k S (mv_polynomial_var_image k ι S i))) :
    Algebra.Etale (MvPolynomial ι k) S := by
  have hfin : Finite ι := inferInstance
  exact etale_of_basis_D k ι S (basis_D_of_det_unit k ι S b h) (basis_D_of_det_unit_apply k ι S b h)

end delta_function_structure

section h_section_28

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S] [Algebra k S]
variable (S' : Type*) [CommRing S'] [Algebra k S'] [Algebra S S'] [IsScalarTower k S S']
variable [Algebra.FormallyEtale S S']

private theorem kahler_basis_map_linear_independent
    (b : Module.Basis ι S (KaehlerDifferential k S)) :
    LinearIndependent S' fun i : ι => KaehlerDifferential.map k k S S' (b i) := by
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k S S'
  have h_sum_elim_eq_2 : (fun i : ι => KaehlerDifferential.map k k S S' (b i)) =
      ⇑((Algebra.TensorProduct.basis S' b).map hbc.equiv) := by
    funext i
    rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, hbc.equiv_tmul, one_smul]
  rw [h_sum_elim_eq_2]
  exact ((Algebra.TensorProduct.basis S' b).map hbc.equiv).linearIndependent

private theorem kahler_basis_map_span_top (b : Module.Basis ι S (KaehlerDifferential k S)) :
    ⊤ ≤ Submodule.span S'
        (Set.range fun i : ι => KaehlerDifferential.map k k S S' (b i)) := by
  have hsub : Subsingleton (KaehlerDifferential S S') :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have h_flatness := KaehlerDifferential.exact_mapBaseChange_map k S S'
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k S S') := by
    intro x
    obtain ⟨y, hy⟩ := (h_flatness x).mp (Subsingleton.elim _ _)
    exact ⟨y, hy⟩
  have h_deformation : ⊤ ≤ Submodule.span S' (Set.range fun i : ι => (1 : S') ⊗ₜ[S] b i) :=
    span_one_tmul_top S S' (KaehlerDifferential k S) ι (⇑b) b.span_eq
  have hle : Submodule.span S' (Set.range fun i : ι => (1 : S') ⊗ₜ[S] b i) ≤
      Submodule.comap (KaehlerDifferential.mapBaseChange k S S')
        (Submodule.span S'
          (Set.range fun i : ι => KaehlerDifferential.map k k S S' (b i))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : KaehlerDifferential.mapBaseChange k S S' ((1 : S') ⊗ₜ[S] b i) ∈
        Submodule.span S'
          (Set.range fun j : ι => KaehlerDifferential.map k k S S' (b j)) := by
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
      exact Submodule.subset_span ⟨i, rfl⟩
    exact h1
  intro x _
  obtain ⟨y, rfl⟩ := hsurj x
  exact hle (h_deformation Submodule.mem_top)

noncomputable def kahler_basis_map (b : Module.Basis ι S (KaehlerDifferential k S)) :
    Module.Basis ι S' (KaehlerDifferential k S') :=
  Module.Basis.mk (kahler_basis_map_linear_independent k ι S S' b) (kahler_basis_map_span_top k ι S S' b)

@[simp]
theorem kahler_basis_map_apply (b : Module.Basis ι S (KaehlerDifferential k S)) (i : ι) :
    kahler_basis_map k ι S S' b i = KaehlerDifferential.map k k S S' (b i) :=
  Module.Basis.mk_apply (kahler_basis_map_linear_independent k ι S S' b)
    (kahler_basis_map_span_top k ι S S' b) i

theorem kahler_basis_map_of_universal_derivations (b : Module.Basis ι S (KaehlerDifferential k S)) (x : ι → S)
    (hx : ∀ i : ι, b i = KaehlerDifferential.D k S (x i)) (i : ι) :
    kahler_basis_map k ι S S' b i = KaehlerDifferential.D k S' (algebraMap S S' (x i)) := by
  rw [kahler_basis_map_apply, hx i, KaehlerDifferential.map_D]

end h_section_28

end kahler_differential_polynomial_basis
end ideal_sheaf_smooth_resolution
