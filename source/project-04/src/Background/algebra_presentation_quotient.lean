import Mathlib

open scoped TensorProduct

namespace ideal_sheaf_smooth_resolution
namespace submersive_presentation_2

universe u

section Data

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

noncomputable def lift_relation_to_mvpoly (j : σ) : MvPolynomial ι S :=
  Function.surjInv (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

theorem lift_maps_back_to_relation (j : σ) :
    MvPolynomial.map (algebraMap S R) (lift_relation_to_mvpoly hsurj P j) = P.relation j :=
  Function.surjInv_eq (MvPolynomial.map_surjective (algebraMap S R) hsurj) (P.relation j)

abbrev presentation_quotient_ring : Type u :=
  MvPolynomial ι S ⧸ Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))

private theorem aeval_to_quotient_surjective :
    Function.Surjective
      ⇑(MvPolynomial.aeval (fun i : ι =>
          Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] presentation_quotient_ring hsurj P) := by
  have q_exists : (MvPolynomial.aeval (fun i : ι =>
      Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] presentation_quotient_ring hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) :=
    MvPolynomial.algHom_ext (fun i => by simp)
  have h : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (fun i : ι =>
        Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) (MvPolynomial.X i)) :
        MvPolynomial ι S →ₐ[S] presentation_quotient_ring hsurj P) q =
      Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) q := by
    intro q
    rw [q_exists]
    rfl
  intro x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨q, h q⟩

noncomputable def algebra_generators_from_presentation : Algebra.Generators S (presentation_quotient_ring hsurj P) ι where
  val i := Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) (MvPolynomial.X i)
  σ' := Function.surjInv (aeval_to_quotient_surjective hsurj P)
  aeval_val_σ' := Function.surjInv_eq (aeval_to_quotient_surjective hsurj P)

private theorem span_relations_equals_ker :
    Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)) = (algebra_generators_from_presentation hsurj P).ker := by
  have complex_sign_to_zmod2 : (algebra_generators_from_presentation hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
        (MvPolynomial.X i) := rfl
  have h : (MvPolynomial.aeval (algebra_generators_from_presentation hsurj P).val :
        MvPolynomial ι S →ₐ[S] presentation_quotient_ring hsurj P) =
      Ideal.Quotient.mkₐ S (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) :=
    MvPolynomial.algHom_ext fun i => by
      simp [complex_sign_to_zmod2]
  have hq : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (algebra_generators_from_presentation hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) q :=
    fun q => DFunLike.congr_fun h q
  refine Ideal.ext fun q => ?_
  have hmem : q ∈ (algebra_generators_from_presentation hsurj P).ker ↔
      (MvPolynomial.aeval (algebra_generators_from_presentation hsurj P).val) q = 0 := Iff.rfl
  rw [hmem, hq q, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def algebra_presentation_submersive_presentation : Algebra.Presentation S (presentation_quotient_ring hsurj P) ι σ where
  toGenerators := algebra_generators_from_presentation hsurj P
  relation := lift_relation_to_mvpoly hsurj P
  span_range_relation_eq_ker := span_relations_equals_ker hsurj P

noncomputable def pre_submersive_presentation_submersive_presentation :
    Algebra.PreSubmersivePresentation S (presentation_quotient_ring hsurj P) ι σ where
  toPresentation := algebra_presentation_submersive_presentation hsurj P
  map := P.map
  map_inj := P.map_inj

@[simp] theorem pre_submersive_relation_simp (j : σ) :
    (pre_submersive_presentation_submersive_presentation hsurj P).relation j = lift_relation_to_mvpoly hsurj P j := rfl

@[simp] theorem pre_submersive_map_simp :
    (pre_submersive_presentation_submersive_presentation hsurj P).map = P.map := rfl

abbrev localization_away_jacobian_submersive_presentation : Type u := Localization.Away (pre_submersive_presentation_submersive_presentation hsurj P).jacobian

private theorem composed_jacobian_is_unit :
    IsUnit (Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := localization_away_jacobian_submersive_presentation hsurj P)
        (pre_submersive_presentation_submersive_presentation hsurj P).jacobian) (pre_submersive_presentation_submersive_presentation hsurj P)).jacobian := by
  rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
    Algebra.smul_def]
  exact (IsLocalization.Away.algebraMap_isUnit (S := localization_away_jacobian_submersive_presentation hsurj P)
      (pre_submersive_presentation_submersive_presentation hsurj P).jacobian).mul
    (Algebra.SubmersivePresentation.localizationAway (S := localization_away_jacobian_submersive_presentation hsurj P)
      (pre_submersive_presentation_submersive_presentation hsurj P).jacobian).jacobian_isUnit

noncomputable def submersive_presentation :
    Algebra.SubmersivePresentation S (localization_away_jacobian_submersive_presentation hsurj P) (Unit ⊕ ι) (Unit ⊕ σ) where
  toPreSubmersivePresentation :=
    Algebra.PreSubmersivePresentation.comp
      (Algebra.PreSubmersivePresentation.localizationAway (S := localization_away_jacobian_submersive_presentation hsurj P)
        (pre_submersive_presentation_submersive_presentation hsurj P).jacobian) (pre_submersive_presentation_submersive_presentation hsurj P)
  jacobian_isUnit := composed_jacobian_is_unit hsurj P

theorem is_standard_smooth_presentation [Finite ι] :
    Algebra.IsStandardSmooth S (localization_away_jacobian_submersive_presentation hsurj P) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Fintype σ := Fintype.ofFinite σ
  exact ⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance, ⟨submersive_presentation hsurj P⟩⟩

noncomputable def lift_to_tensor :
    MvPolynomial ι R →ₐ[R] R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P :=
  MvPolynomial.aeval fun i : ι =>
    (1 : R) ⊗ₜ[S] (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P)
      (Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) (MvPolynomial.X i)))

private theorem lift_to_tensor_on_mapped_poly (f : MvPolynomial ι S) :
    lift_to_tensor hsurj P (MvPolynomial.map (algebraMap S R) f) =
      (1 : R) ⊗ₜ[S] (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P)
        (Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) f)) := by
  induction f using MvPolynomial.induction_on
  next a =>
    have hI : Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
        (MvPolynomial.C a) = algebraMap S (presentation_quotient_ring hsurj P) a := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (Ideal.Quotient.mkₐ S (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))).commutes a
    have hL : lift_to_tensor hsurj P (MvPolynomial.map (algebraMap S R) (MvPolynomial.C a))
        = algebraMap S (R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) a := by
      rw [MvPolynomial.map_C]
      simp only [lift_to_tensor, MvPolynomial.aeval_C]
      rw [← IsScalarTower.algebraMap_apply S R (R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) a]
    rw [hL, hI, ← IsScalarTower.algebraMap_apply S (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) a,
      Algebra.algebraMap_eq_smul_one a, Algebra.algebraMap_eq_smul_one a,
      Algebra.TensorProduct.one_def, TensorProduct.tmul_smul]
  next p q hp hq =>
    simp [hp, hq, TensorProduct.tmul_add]
  next p i hp =>
    have hX : lift_to_tensor hsurj P (MvPolynomial.X i)
        = (1 : R) ⊗ₜ[S] (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P)
            (Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
              (MvPolynomial.X i))) := by
      simp [lift_to_tensor]
    simp [hp, hX, Algebra.TensorProduct.tmul_mul_tmul]

private theorem lift_to_tensor_vanishes_on_relations (j : σ) :
    lift_to_tensor hsurj P (P.relation j) = 0 := by
  have hz : Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
      (lift_relation_to_mvpoly hsurj P j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  have h := lift_to_tensor_on_mapped_poly hsurj P (lift_relation_to_mvpoly hsurj P j)
  rw [lift_maps_back_to_relation hsurj P j, hz] at h
  simpa using h

private theorem lift_to_tensor_factors_through_aeval (q : MvPolynomial ι R)
    (hq : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q = 0) :
    lift_to_tensor hsurj P q = 0 := by
  have hmem : q ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hq
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (lift_to_tensor hsurj P : MvPolynomial ι R →+* R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.coe_toRingHom]
    exact lift_to_tensor_vanishes_on_relations hsurj P j
  simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hsub hmem

private theorem sigma_preserves_one :
    lift_to_tensor hsurj P (P.σ' 1) = 1 := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (1 : B) - 1) = 0 := by
    rw [map_sub, map_one, P.aeval_val_σ' 1, sub_self]
  have hA : P.σ' (1 : B) - 1 ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (lift_to_tensor hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    exact lift_to_tensor_vanishes_on_relations hsurj P j
  have h0 : lift_to_tensor hsurj P (P.σ' (1 : B) - 1) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_one] at h0
  linear_combination h0

private theorem sigma_preserves_mul (x y : B) :
    lift_to_tensor hsurj P (P.σ' (x * y)) =
      lift_to_tensor hsurj P (P.σ' x) * lift_to_tensor hsurj P (P.σ' y) := by
  have existence_of_differentiable_determinant_function : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' (x * y) - P.σ' x * P.σ' y) = 0 := by
    simp [P.aeval_val_σ']
  have h := lift_to_tensor_factors_through_aeval hsurj P _ existence_of_differentiable_determinant_function
  rw [map_sub, map_mul] at h
  linear_combination h

private theorem sigma_preserves_zero :
    lift_to_tensor hsurj P (P.σ' 0) = 0 := by
  have hrel : ∀ j : σ, lift_to_tensor hsurj P (P.relation j) = 0 := by
    intro j
    have hq : Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
        (lift_relation_to_mvpoly hsurj P j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
    rw [← lift_maps_back_to_relation hsurj P j, lift_to_tensor_on_mapped_poly]
    simp [hq]
  have h0 : (MvPolynomial.aeval P.val) (P.σ' (0 : B)) = 0 := P.aeval_val_σ' 0
  have hmem : P.σ' (0 : B) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h0
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (lift_to_tensor hsurj P).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr (hrel j))
  exact RingHom.mem_ker.mp (hsub hmem)

private theorem sigma_preserves_add (x y : B) :
    lift_to_tensor hsurj P (P.σ' (x + y)) =
      lift_to_tensor hsurj P (P.σ' x) + lift_to_tensor hsurj P (P.σ' y) := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 := by
    rw [map_sub, map_add, P.aeval_val_σ' (x + y), P.aeval_val_σ' x, P.aeval_val_σ' y, sub_self]
  have hA : P.σ' (x + y) - (P.σ' x + P.σ' y) ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (lift_to_tensor hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact lift_to_tensor_vanishes_on_relations hsurj P j
  have h0 : lift_to_tensor hsurj P (P.σ' (x + y) - (P.σ' x + P.σ' y)) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  rw [map_sub, map_add] at h0
  linear_combination h0

private theorem sigma_commutes_with_algebra_map (r : R) :
    lift_to_tensor hsurj P (P.σ' (algebraMap R B r)) =
      algebraMap R (R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) r := by
  have h1 : (MvPolynomial.aeval P.val) (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 := by
    rw [map_sub, P.aeval_val_σ' (algebraMap R B r), MvPolynomial.aeval_C, sub_self]
  have hA : P.σ' (algebraMap R B r) - MvPolynomial.C r ∈
      Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val]
    exact RingHom.mem_ker.mpr h1
  have hsub : Ideal.span (Set.range P.relation) ≤
      RingHom.ker (lift_to_tensor hsurj P).toRingHom := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨j, rfl⟩ := hz
    exact lift_to_tensor_vanishes_on_relations hsurj P j
  have h0 : lift_to_tensor hsurj P (P.σ' (algebraMap R B r) - MvPolynomial.C r) = 0 :=
    RingHom.mem_ker.mp (hsub hA)
  have hC : lift_to_tensor hsurj P (MvPolynomial.C r) =
      algebraMap R (R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) r := by
    have directed_by_r := (lift_to_tensor hsurj P).commutes r
    rwa [MvPolynomial.algebraMap_eq] at directed_by_r
  rw [map_sub, hC] at h0
  linear_combination h0

noncomputable def sigma_as_alg_hom : B →ₐ[R] R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P where
  toFun b := lift_to_tensor hsurj P (P.σ' b)
  map_one' := sigma_preserves_one hsurj P
  map_mul' := sigma_preserves_mul hsurj P
  map_zero' := sigma_preserves_zero hsurj P
  map_add' := sigma_preserves_add hsurj P
  commutes' := sigma_commutes_with_algebra_map hsurj P

theorem sigma_composed_with_aeval_eq_lift (q : MvPolynomial ι R) :
    sigma_as_alg_hom hsurj P (MvPolynomial.aeval P.val q) = lift_to_tensor hsurj P q := by
  have existence_of_differentiable_determinant_function : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q) - q) = 0 := by
    rw [map_sub, P.aeval_val_σ', sub_self]
  have h := lift_to_tensor_factors_through_aeval hsurj P _ existence_of_differentiable_determinant_function
  rw [map_sub] at h
  have hf : sigma_as_alg_hom hsurj P ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)
      = lift_to_tensor hsurj P
          (P.σ' ((MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) q)) := rfl
  rw [hf]
  linear_combination h

section Tower

variable [Algebra S B] [IsScalarTower S R B]

theorem aeval_vanishes_on_relation_ideal (q : MvPolynomial ι S)
    (hq : q ∈ Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) :
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q = 0 := by
  have hsub : Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)) ≤
      RingHom.ker (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B).toRingHom := by
    rw [Ideal.span_le]
    rintro x ⟨j, rfl⟩
    have hmem : P.relation j ∈ Ideal.span (Set.range P.relation) :=
      Ideal.subset_span ⟨j, rfl⟩
    rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val] at hmem
    have h0 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) (P.relation j) = 0 := by
      simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hmem
    have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
        (MvPolynomial.map (algebraMap S R) (lift_relation_to_mvpoly hsurj P j)) =
          (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) (lift_relation_to_mvpoly hsurj P j) := by
      rw [MvPolynomial.aeval_map_algebraMap]
    rw [lift_maps_back_to_relation hsurj P j] at h1
    have h2 : (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
        (lift_relation_to_mvpoly hsurj P j) = 0 := by
      rw [← h1]
      exact h0
    simpa only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] using h2
  simpa only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hsub hq

noncomputable def quotient_lift_to_B : presentation_quotient_ring hsurj P →ₐ[S] B :=
  Ideal.Quotient.liftₐ (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
    (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B)
    (aeval_vanishes_on_relation_ideal hsurj P)

@[simp] theorem quotient_lift_simp (q : MvPolynomial ι S) :
    quotient_lift_to_B hsurj P
        (Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) q) =
      (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) q := rfl

private theorem jacobian_is_unit :
    IsUnit ((quotient_lift_to_B hsurj P).toRingHom (pre_submersive_presentation_submersive_presentation hsurj P).jacobian) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  have complex_sign_to_zmod2 : (pre_submersive_presentation_submersive_presentation hsurj P).val =
      fun i : ι => Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
        (MvPolynomial.X i) := rfl
  have main_conjunction_third_group_holds : ∀ q : MvPolynomial ι S,
      (MvPolynomial.aeval (pre_submersive_presentation_submersive_presentation hsurj P).val) q =
        Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) q := by
    have h : (MvPolynomial.aeval (pre_submersive_presentation_submersive_presentation hsurj P).val :
          MvPolynomial ι S →ₐ[S] presentation_quotient_ring hsurj P) =
        Ideal.Quotient.mkₐ S (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) :=
      MvPolynomial.algHom_ext fun i => by simp [complex_sign_to_zmod2]
    exact fun q => DFunLike.congr_fun h q
  have h_matrix_def_2 : ∀ a b : σ,
      MvPolynomial.map (algebraMap S R) ((pre_submersive_presentation_submersive_presentation hsurj P).jacobiMatrix a b)
        = P.jacobiMatrix a b := by
    intro a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_apply, pre_submersive_map_simp,
      pre_submersive_relation_simp, ← MvPolynomial.pderiv_map, lift_maps_back_to_relation]
  have h1 : (pre_submersive_presentation_submersive_presentation hsurj P).jacobiMatrix.map
      (MvPolynomial.map (algebraMap S R)) = P.jacobiMatrix := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.map_apply]
    exact h_matrix_def_2 a b
  have det_bound_divisibility : MvPolynomial.map (algebraMap S R)
      ((pre_submersive_presentation_submersive_presentation hsurj P).jacobiMatrix.det) = P.jacobiMatrix.det := by
    calc MvPolynomial.map (algebraMap S R) ((pre_submersive_presentation_submersive_presentation hsurj P).jacobiMatrix.det)
        = ((pre_submersive_presentation_submersive_presentation hsurj P).jacobiMatrix.map
            (MvPolynomial.map (algebraMap S R))).det := RingHom.map_det ..
      _ = P.jacobiMatrix.det := by rw [h1]
  have h_mem_filter_10 : (pre_submersive_presentation_submersive_presentation hsurj P).jacobian =
      Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P)))
        ((pre_submersive_presentation_submersive_presentation hsurj P).jacobiMatrix.det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    exact main_conjunction_third_group_holds _
  have h_j_lt_bound : P.jacobian =
      (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B) P.jacobiMatrix.det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      Algebra.Generators.algebraMap_apply]
  have h2 : IsUnit (quotient_lift_to_B hsurj P ((pre_submersive_presentation_submersive_presentation hsurj P).jacobian)) := by
    have v_le_bound_expr : quotient_lift_to_B hsurj P ((pre_submersive_presentation_submersive_presentation hsurj P).jacobian) = P.jacobian := by
      rw [h_mem_filter_10, quotient_lift_simp, h_j_lt_bound, ← det_bound_divisibility]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      rw [← IsScalarTower.algebraMap_eq S R B]
    rw [v_le_bound_expr]
    exact P.jacobian_isUnit
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using h2

private theorem away_lift_compat_algebra_map (s : S) :
    ((IsLocalization.Away.lift (pre_submersive_presentation_submersive_presentation hsurj P).jacobian
        (jacobian_is_unit hsurj P) : localization_away_jacobian_submersive_presentation hsurj P →+* B))
      (algebraMap S (localization_away_jacobian_submersive_presentation hsurj P) s) = algebraMap S B s := by
  have h : ∀ x : presentation_quotient_ring hsurj P,
      ((IsLocalization.Away.lift (pre_submersive_presentation_submersive_presentation hsurj P).jacobian
          (jacobian_is_unit hsurj P) : localization_away_jacobian_submersive_presentation hsurj P →+* B))
        (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) x) =
        (quotient_lift_to_B hsurj P).toRingHom x := by
    intro x
    exact IsLocalization.lift_eq ..
  rw [IsScalarTower.algebraMap_apply S (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) s, h]
  exact (quotient_lift_to_B hsurj P).commutes s

noncomputable def jacobian_alg_hom : localization_away_jacobian_submersive_presentation hsurj P →ₐ[S] B :=
  { (IsLocalization.Away.lift (pre_submersive_presentation_submersive_presentation hsurj P).jacobian
      (jacobian_is_unit hsurj P) : localization_away_jacobian_submersive_presentation hsurj P →+* B) with
    commutes' := away_lift_compat_algebra_map hsurj P }

theorem jacobian_alg_hom_on_algebra_map (x : presentation_quotient_ring hsurj P) :
    jacobian_alg_hom hsurj P (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) x) =
      quotient_lift_to_B hsurj P x := by
  have h : jacobian_alg_hom hsurj P (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) x) =
      (IsLocalization.Away.lift (pre_submersive_presentation_submersive_presentation hsurj P).jacobian
        (jacobian_is_unit hsurj P) : localization_away_jacobian_submersive_presentation hsurj P →+* B)
        (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) x) := rfl
  rw [h]
  simp only [IsLocalization.Away.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem jacobian_alg_hom_surjective : Function.Surjective (jacobian_alg_hom hsurj P) := by
  intro b
  obtain ⟨p, hp⟩ := MvPolynomial.map_surjective (algebraMap S R) hsurj (P.σ' b)
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  refine ⟨algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P)
    (Ideal.Quotient.mk (Ideal.span (Set.range (lift_relation_to_mvpoly hsurj P))) p), ?_⟩
  rw [jacobian_alg_hom_on_algebra_map, quotient_lift_simp, ← h1, hp]
  exact P.aeval_val_σ' b

noncomputable def tensor_lift_alg_hom_submersive_presentation : (R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) →ₐ[R] B :=
  Algebra.TensorProduct.lift (Algebra.ofId R B) (jacobian_alg_hom hsurj P)
    (fun _ _ => Commute.all _ _)

private theorem section_on_algebra_map_eq_tensor (q : presentation_quotient_ring hsurj P) :
    sigma_as_alg_hom hsurj P (quotient_lift_to_B hsurj P q) =
      (1 : R) ⊗ₜ[S] (algebraMap (presentation_quotient_ring hsurj P) (localization_away_jacobian_submersive_presentation hsurj P) q) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : (MvPolynomial.aeval P.val : MvPolynomial ι R →ₐ[R] B)
      (MvPolynomial.map (algebraMap S R) p) =
        (MvPolynomial.aeval P.val : MvPolynomial ι S →ₐ[S] B) p := by
    rw [MvPolynomial.aeval_map_algebraMap]
  rw [quotient_lift_simp, ← h1, sigma_composed_with_aeval_eq_lift]
  exact lift_to_tensor_on_mapped_poly hsurj P p

private theorem section_on_alg_hom_eq_tensor (x : localization_away_jacobian_submersive_presentation hsurj P) :
    sigma_as_alg_hom hsurj P (jacobian_alg_hom hsurj P x) = (1 : R) ⊗ₜ[S] x := by
  have key : (sigma_as_alg_hom hsurj P).toRingHom.comp (jacobian_alg_hom hsurj P).toRingHom =
      (Algebra.TensorProduct.includeRight :
        localization_away_jacobian_submersive_presentation hsurj P →ₐ[S] R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P).toRingHom := by
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (pre_submersive_presentation_submersive_presentation hsurj P).jacobian) ?_
    refine RingHom.ext fun q => ?_
    have h := section_on_algebra_map_eq_tensor hsurj P q
    rw [← jacobian_alg_hom_on_algebra_map hsurj P q] at h
    exact h
  exact DFunLike.congr_fun key x

theorem tensor_lift_alg_hom_bijective : Function.Bijective (tensor_lift_alg_hom_submersive_presentation hsurj P) := by
  constructor
  · have hleft : Function.LeftInverse (sigma_as_alg_hom hsurj P) (tensor_lift_alg_hom_submersive_presentation hsurj P) := by
      intro t
      refine TensorProduct.induction_on
        (motive := fun t => sigma_as_alg_hom hsurj P (tensor_lift_alg_hom_submersive_presentation hsurj P t) = t) t ?_ ?_ ?_
      · simp
      · intro r x
        have h1 : tensor_lift_alg_hom_submersive_presentation hsurj P (r ⊗ₜ[S] x)
            = algebraMap R B r * jacobian_alg_hom hsurj P x := by
          simp only [tensor_lift_alg_hom_submersive_presentation, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
        have h2 : sigma_as_alg_hom hsurj P (algebraMap R B r)
            = r ⊗ₜ[S] (1 : localization_away_jacobian_submersive_presentation hsurj P) := (sigma_as_alg_hom hsurj P).commutes r
        rw [h1, map_mul, h2, section_on_alg_hom_eq_tensor,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      · intro a b ha hb
        rw [map_add, map_add, ha, hb]
    exact hleft.injective
  · intro b
    obtain ⟨x, hx⟩ := jacobian_alg_hom_surjective hsurj P b
    refine ⟨(1 : R) ⊗ₜ[S] x, ?_⟩
    rw [← hx]
    simp only [tensor_lift_alg_hom_submersive_presentation, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

noncomputable def tensor_jacobian_alg_equiv : (R ⊗[S] localization_away_jacobian_submersive_presentation hsurj P) ≃ₐ[R] B :=
  AlgEquiv.ofBijective (tensor_lift_alg_hom_submersive_presentation hsurj P) (tensor_lift_alg_hom_bijective hsurj P)

theorem tensor_jacobian_alg_equiv_on_one_tensor (b' : localization_away_jacobian_submersive_presentation hsurj P) :
    tensor_jacobian_alg_equiv hsurj P (1 ⊗ₜ[S] b') = jacobian_alg_hom hsurj P b' := by
  have h : tensor_jacobian_alg_equiv hsurj P (1 ⊗ₜ[S] b')
      = (Algebra.ofId R B) (1 : R) * jacobian_alg_hom hsurj P b' := rfl
  rw [h, map_one, one_mul]

end Tower

end Data

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem standard_smooth_decomposition [Algebra.IsStandardSmooth R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmooth S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  obtain ⟨ι, σ, hι, hσ, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth R B›
  have : Finite ι := hσ
  have : Finite σ := hι
  exact ⟨localization_away_jacobian_submersive_presentation hsurj P, inferInstance, inferInstance, jacobian_alg_hom hsurj P,
    is_standard_smooth_presentation hsurj P, jacobian_alg_hom_surjective hsurj P,
    tensor_jacobian_alg_equiv hsurj P, tensor_jacobian_alg_equiv_on_one_tensor hsurj P⟩

end Statement

end submersive_presentation_2
end ideal_sheaf_smooth_resolution
