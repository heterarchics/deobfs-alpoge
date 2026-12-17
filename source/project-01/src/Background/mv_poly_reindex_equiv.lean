import Mathlib

universe u

namespace ideal_sheaf_smooth_resolution

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def mvpoly_reindex_type (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance mvpoly_reindex_comm_ring (f : τ → MvPolynomial σ R) : CommRing (mvpoly_reindex_type f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance mvpoly_reindex_algebra (f : τ → MvPolynomial σ R) : Algebra R (mvpoly_reindex_type f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def mvpoly_reindex_alg_equiv (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] mvpoly_reindex_type f :=
  AlgEquiv.refl

def mvpoly_reindex_eval_alg_hom (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] mvpoly_reindex_type f :=
  (mvpoly_reindex_alg_equiv f).toAlgHom.comp (MvPolynomial.aeval f)

instance mvpoly_reindex_algebra_instance (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (mvpoly_reindex_type f) :=
  (mvpoly_reindex_eval_alg_hom f).toRingHom.toAlgebra

theorem mvpoly_reindex_algebra_map_eq (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (mvpoly_reindex_type f) p = mvpoly_reindex_alg_equiv f (MvPolynomial.aeval f p) :=
  rfl

private theorem mvpoly_reindex_scalar_tower_compat (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (mvpoly_reindex_type f) r
      = algebraMap (MvPolynomial τ R) (mvpoly_reindex_type f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [mvpoly_reindex_algebra_map_eq, AlgHom.commutes, AlgEquiv.commutes]

instance mvpoly_reindex_is_scalar_tower (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (mvpoly_reindex_type f) :=
  IsScalarTower.of_algebraMap_eq (mvpoly_reindex_scalar_tower_compat f)

def mvpoly_substitution_generator (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev mvpoly_substitution_ideal (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (mvpoly_substitution_generator f))

def mvpoly_substitution_alg_hom (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] mvpoly_reindex_type f :=
  MvPolynomial.aeval (fun i : σ => mvpoly_reindex_alg_equiv f (MvPolynomial.X i))

theorem mvpoly_substitution_maps_X (f : τ → MvPolynomial σ R) (i : σ) :
    mvpoly_substitution_alg_hom f (MvPolynomial.X i) = mvpoly_reindex_alg_equiv f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem mvpoly_substitution_maps_C (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    mvpoly_substitution_alg_hom f (MvPolynomial.C a) = mvpoly_reindex_alg_equiv f (MvPolynomial.aeval f a) := by
  have h : mvpoly_substitution_alg_hom f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (mvpoly_reindex_type f) a := by
    simp [mvpoly_substitution_alg_hom]
  rw [h, mvpoly_reindex_algebra_map_eq]

private theorem eval_map_c_eq_comp (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    mvpoly_substitution_alg_hom f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = mvpoly_reindex_alg_equiv f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, mvpoly_substitution_maps_C, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, mvpoly_substitution_maps_X]

theorem eval_relation_is_zero (f : τ → MvPolynomial σ R) (i : τ) :
    mvpoly_substitution_alg_hom f (mvpoly_substitution_generator f i) = 0 := by
  simp only [mvpoly_substitution_generator, map_sub, mvpoly_substitution_maps_C, eval_map_c_eq_comp, MvPolynomial.aeval_X, sub_self]

theorem eval_surjective_ideal_sheaf_smooth_resolution (f : τ → MvPolynomial σ R) :
    Function.Surjective (mvpoly_substitution_alg_hom f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((mvpoly_reindex_alg_equiv f).symm x), ?_⟩
  rw [eval_map_c_eq_comp, AlgEquiv.apply_symm_apply]

private theorem eval_inverse_roundtrip (f : τ → MvPolynomial σ R) (x : mvpoly_reindex_type f) :
    mvpoly_substitution_alg_hom f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((mvpoly_reindex_alg_equiv f).symm x)) = x := by
  rw [eval_map_c_eq_comp, AlgEquiv.apply_symm_apply]

private def substitute_vars_hom (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem substitute_vars_on_C (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    substitute_vars_hom f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [substitute_vars_hom]

private theorem substitute_vars_on_X (f : τ → MvPolynomial σ R) (i : σ) :
    substitute_vars_hom f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [substitute_vars_hom]

private theorem eval_factors_through_substitute (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    mvpoly_substitution_alg_hom f p = mvpoly_reindex_alg_equiv f (substitute_vars_hom f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [mvpoly_substitution_maps_C, substitute_vars_on_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, mvpoly_substitution_maps_X, substitute_vars_on_X]

private theorem c_minus_aeval_in_ideal (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ mvpoly_substitution_ideal f := by
  induction a using MvPolynomial.induction_on with
  | C r =>
      have key : (MvPolynomial.C (MvPolynomial.C r : MvPolynomial τ R) :
            MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (MvPolynomial.C r : MvPolynomial τ R)) = 0 := by
        simp [MvPolynomial.algebraMap_eq]
      rw [key]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have key : (MvPolynomial.C (p + q) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p + q))
          = (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f p))
            + (MvPolynomial.C q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
      have hrel : mvpoly_substitution_generator f j ∈ mvpoly_substitution_ideal f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * mvpoly_substitution_generator f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [mvpoly_substitution_generator, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem p_minus_map_substitute_in_ideal (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_vars_hom f p)
      ∈ mvpoly_substitution_ideal f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [substitute_vars_on_C]
      exact c_minus_aeval_in_ideal f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_vars_hom f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_vars_hom f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (substitute_vars_hom f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (substitute_vars_hom f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (substitute_vars_hom f q))
            * MvPolynomial.X i := by
        simp only [map_mul, substitute_vars_on_X, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def presentation_generators_ideal_sheaf_smooth_resolution (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (mvpoly_reindex_type f) σ where
  val := fun i => mvpoly_reindex_alg_equiv f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((mvpoly_reindex_alg_equiv f).symm x)
  aeval_val_σ' := eval_inverse_roundtrip f

private theorem mem_ker_iff_eval_zero (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (presentation_generators_ideal_sheaf_smooth_resolution f).ker ↔ mvpoly_substitution_alg_hom f p = 0 := Iff.rfl

private theorem span_relations_eq_kernel (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (mvpoly_substitution_generator f)) = (presentation_generators_ideal_sheaf_smooth_resolution f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (mem_ker_iff_eval_zero f _).2 (eval_relation_is_zero f i)
  · intro p hp
    have hp' : mvpoly_substitution_alg_hom f p = 0 := (mem_ker_iff_eval_zero f p).1 hp
    have h0 : substitute_vars_hom f p = 0 := by
      have h1 := eval_factors_through_substitute f p
      rw [hp'] at h1
      have h2 : mvpoly_reindex_alg_equiv f (substitute_vars_hom f p) = mvpoly_reindex_alg_equiv f 0 := by
        rw [← h1, map_zero]
      exact (mvpoly_reindex_alg_equiv f).injective h2
    have hmem := p_minus_map_substitute_in_ideal f p
    rwa [h0, map_zero, sub_zero] at hmem

def algebra_presentation_ideal_sheaf_smooth_resolution (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (mvpoly_reindex_type f) σ τ where
  toGenerators := presentation_generators_ideal_sheaf_smooth_resolution f
  relation := mvpoly_substitution_generator f
  span_range_relation_eq_ker := span_relations_eq_kernel f

def pre_submersive_presentation_ideal_sheaf_smooth_resolution (f : τ → MvPolynomial σ R) (v : τ → σ)
    (ratio_le_sum_cross : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (mvpoly_reindex_type f) σ τ where
  toPresentation := algebra_presentation_ideal_sheaf_smooth_resolution f
  map := v
  map_inj := ratio_le_sum_cross

@[simp] theorem pre_submersive_relation_eq (f : τ → MvPolynomial σ R) (v : τ → σ)
    (ratio_le_sum_cross : Function.Injective v) :
    (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v ratio_le_sum_cross).relation = mvpoly_substitution_generator f :=
  rfl

@[simp] theorem map_of_construction_eq_v (f : τ → MvPolynomial σ R) (v : τ → σ)
    (ratio_le_sum_cross : Function.Injective v) :
    (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v ratio_le_sum_cross).map = v :=
  rfl

def pderiv_matrix (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem pderiv_matrix_apply (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    pderiv_matrix f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem jacobi_matrix_eq_neg_map_pderiv_matrix [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (ratio_le_sum_cross : Function.Injective v) :
    (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v ratio_le_sum_cross).jacobiMatrix
      = -((pderiv_matrix f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [pre_submersive_relation_eq, map_of_construction_eq_v,
    mvpoly_substitution_generator, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, pderiv_matrix_apply]

theorem jacobian_eq_sign_times_det_pderiv [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (ratio_le_sum_cross : Function.Injective v) :
    (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v ratio_le_sum_cross).jacobian
      = (-1 : mvpoly_reindex_type f) ^ Fintype.card τ * mvpoly_reindex_alg_equiv f (pderiv_matrix f v).det := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ((pderiv_matrix f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (pderiv_matrix f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (pderiv_matrix f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    jacobi_matrix_eq_neg_map_pderiv_matrix, Matrix.det_neg, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact eval_map_c_eq_comp f _

theorem jacobian_is_unit_iff_det_pderiv_is_unit [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (ratio_le_sum_cross : Function.Injective v) :
    IsUnit (pre_submersive_presentation_ideal_sheaf_smooth_resolution f v ratio_le_sum_cross).jacobian ↔ IsUnit (pderiv_matrix f v).det := by
  rw [jacobian_eq_sign_times_det_pderiv]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (mvpoly_reindex_alg_equiv f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (mvpoly_reindex_alg_equiv f))

end

end ideal_sheaf_smooth_resolution
