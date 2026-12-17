module
public import Proofs.graded_complex_homotopy

public section

noncomputable section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneous_component_mul_graded_flatness_complex {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule σ R) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  rwa [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]

namespace graded_complex

variable {ι R : Type*} [CommRing R] (C : graded_complex ι R)

private def twist_degree_filter (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    Fin (C.rank j) → MvPolynomial ι R :=
  fun l => if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat (v l) else 0

private theorem twist_degree_filter_membership (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    C.twist_degree_filter j d v ∈ C.span_power j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  by_cases h : 0 ≤ d - C.twist j l <;>
    simp only [twist_degree_filter, h, ↓reduceIte, homogeneousComponent_mem, Submodule.zero_mem]

private theorem proj_id_on_submodule {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι R}
    (boolean_component_weight : v ∈ C.span_power j d) : C.twist_degree_filter j d v = v := by
  funext l
  have hl := Submodule.mem_pi.1 boolean_component_weight l (Set.mem_univ l)
  by_cases h : 0 ≤ d - C.twist j l
  · simp only [h, ↓reduceIte] at hl
    simp only [twist_degree_filter, h, ↓reduceIte,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).1 hl)]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hl
    simp only [twist_degree_filter, h, ↓reduceIte, hl]

private theorem diff_commutes_with_proj (j : ℕ) (d : ℤ) (u : Fin (C.rank (j + 1)) → MvPolynomial ι R) :
    (C.diff j).mulVec (C.twist_degree_filter (j + 1) d u) = C.twist_degree_filter j d ((C.diff j).mulVec u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, twist_degree_filter]
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneous_component_mul_graded_flatness_complex hh]
    by_cases hl : 0 ≤ d - C.twist (j + 1) l
    · simp only [hl, ↓reduceIte, show n ≤ (d - C.twist j k).toNat by omega,
        show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · simp only [hl, ↓reduceIte, show ¬n ≤ (d - C.twist j k).toNat by omega, mul_zero]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

private theorem diff_maps_into_submodule {j : ℕ} {d : ℤ} {v : Fin (C.rank (j + 1)) → MvPolynomial ι R}
    (boolean_component_weight : v ∈ C.span_power (j + 1) d) : (C.diff j).mulVec v ∈ C.span_power j d := by
  rw [← C.proj_id_on_submodule boolean_component_weight, diff_commutes_with_proj]
  exact C.twist_degree_filter_membership j d _

private def diff_linear_map (d : ℤ) : C.span_power 1 d →ₗ[R] C.span_power 0 d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff 0)).restrictScalars R ∘ₗ (C.span_power 1 d).subtype)
    fun v => C.diff_maps_into_submodule v.2

private abbrev diff_range_submodule (d : ℤ) : Submodule R (C.span_power 0 d) :=
  (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars R)).comap (C.span_power 0 d).subtype

private theorem range_eq_ker_exactness (d : ℤ) : LinearMap.range (C.diff_linear_map d) = C.diff_range_submodule d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨C.twist_degree_filter 1 d u, C.twist_degree_filter_membership 1 d u⟩, Subtype.ext ?_⟩
    change (C.diff 0).mulVec (C.twist_degree_filter 1 d u) = x.1
    rw [diff_commutes_with_proj, show (C.diff 0).mulVec u = x.1 from hu, C.proj_id_on_submodule x.2]

end graded_complex

open graded_complex

theorem base_change_full_conjecture : conjecture_base_change_preserves_degree.{u} := by
  intro hbase _ ι B B' _ _ _ C d
  set C' := C.map_graded_complex (algebraMap B B')
  obtain ⟨e, he⟩ := hbase ι B B' C 0 d
  obtain ⟨e₁, he₁⟩ := hbase ι B B' C 1 d
  have hcomm : e.toLinearMap ∘ₗ (C.diff_linear_map d).baseChange B' =
      C'.diff_linear_map d ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : e (1 ⊗ₜ C.diff_linear_map d v) = C'.diff_linear_map d (e₁ (1 ⊗ₜ v)) := by
      refine Subtype.ext (funext fun k => (he _ k).trans ?_)
      change MvPolynomial.map (algebraMap B B') ((C.diff 0).mulVec v.1 k) =
        ((C.diff 0).map (MvPolynomial.map (algebraMap B B'))).mulVec (e₁ (1 ⊗ₜ v)).1 k
      exact (RingHom.map_mulVec (MvPolynomial.map (algebraMap B B')) (C.diff 0) v.1 k).trans
        (congrArg (fun w => Matrix.mulVec _ w k) (funext fun l => (he₁ v l).symm))
    have ha : ∀ {M : Type u} [AddCommGroup M] [Module B M] (m : M),
        a ⊗ₜ[B] m = a • (1 ⊗ₜ[B] m : B' ⊗[B] M) := fun m => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    rw [ha, ha, map_smul, map_smul, map_smul, h1]
  have hc : ∀ s, e ((C.diff_linear_map d).baseChange B' s) = C'.diff_linear_map d (e₁ s) :=
    fun s => LinearMap.congr_fun hcomm s
  have hex : Function.Exact ((C.diff_linear_map d).baseChange B')
      ((C.diff_range_submodule d).mkQ.baseChange B') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact B' (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, range_eq_ker_exactness]))
      (Submodule.mkQ_surjective _)
  let ψ := (C.diff_range_submodule d).mkQ.baseChange B' ∘ₗ e.symm.toLinearMap
  have hψ : Function.Surjective ψ := by
    have h0 : Function.Surjective ((C.diff_range_submodule d).mkQ.baseChange B') := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _)
    exact h0.comp e.symm.surjective
  have existence_of_differentiable_determinant_function : LinearMap.ker ψ = C'.diff_range_submodule d := by
    ext x
    rw [LinearMap.mem_ker, ← C'.range_eq_ker_exactness d]
    refine (hex (e.symm x)).trans ⟨fun ⟨s, hs⟩ => ⟨e₁ s, ?_⟩, fun ⟨t, ht⟩ => ⟨e₁.symm t, ?_⟩⟩
    · rw [← hc, hs, LinearEquiv.apply_symm_apply]
    · apply e.injective
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(Submodule.quotEquivOfEq _ _ existence_of_differentiable_determinant_function.symm).trans (ψ.quotKerEquivOfSurjective hψ)⟩

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
