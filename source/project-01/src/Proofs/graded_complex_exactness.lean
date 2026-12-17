module
public import Proofs.graded_complex_homotopy

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial TensorProduct graded_complex

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type u} [CommRing B]

private theorem decompose_eq_homogeneous_component_graded_flatness_complex (p : MvPolynomial ι B) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule ι B) p n : MvPolynomial ι B) =
      homogeneousComponent n p :=
  decomposition.decompose'_apply p n

private theorem homogeneous_component_mul_graded_flatness_complex {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : MvPolynomial ι B) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι B) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  simpa only [decompose_eq_homogeneous_component_graded_flatness_complex] using h

private def twist_degree_filter {κ : Type*} (t : κ → ℤ) (d : ℤ) (u : κ → MvPolynomial ι B) :
    κ → MvPolynomial ι B :=
  fun l => if 0 ≤ d - t l then homogeneousComponent (d - t l).toNat (u l) else 0

namespace graded_complex

variable (C : graded_complex ι B)

private theorem twist_homogeneous_in_module (j : ℕ) (d : ℤ)
    (u : Fin (C.rank j) → MvPolynomial ι B) :
    twist_degree_filter (C.twist j) d u ∈ C.span_power j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  simp only [twist_degree_filter]
  split_ifs
  · exact homogeneousComponent_mem _ _
  · exact Submodule.zero_mem _

private theorem diff_commutes_with_proj {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι B}
    (ratio_le_sum_cross : v ∈ C.span_power j d) (u : Fin (C.rank (j + 1)) → MvPolynomial ι B)
    (hu : (C.diff j).mulVec u = v) : (C.diff j).mulVec (twist_degree_filter (C.twist (j + 1)) d u) = v := by
  ext k : 1
  have h_val_lt_one_4 := Submodule.mem_pi.1 ratio_le_sum_cross k (Set.mem_univ _)
  subst hu
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, mem_homogeneousSubmodule] at h_val_lt_one_4
    rw [← homogeneousComponent_eq_self h_val_lt_one_4]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneous_component_mul_graded_flatness_complex hh, twist_degree_filter]
    split_ifs with hl hnm hnm
    · rw [show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · omega
    · omega
    · rw [mul_zero]
  · simp only [hk, ↓reduceIte, Submodule.mem_bot] at h_val_lt_one_4
    rw [h_val_lt_one_4]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [twist_degree_filter, show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

variable [Fintype ι]

private def diff_linear_map (h : differential_exactness_property.{u}) (j : ℕ) (d : ℤ) :
    C.span_power (j + 1) d →ₗ[B] C.span_power j d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff j)).restrictScalars B ∘ₗ (C.span_power (j + 1) d).subtype)
    fun v => (h ι B C j).1 d v v.2

private theorem cochain_map_eq_mul_vec_diff (h : differential_exactness_property.{u}) (j : ℕ) (d : ℤ) (v : C.span_power (j + 1) d) :
    (C.diff_linear_map h j d v : Fin (C.rank j) → MvPolynomial ι B) = (C.diff j).mulVec v :=
  rfl

private theorem range_eq_ker_exactness (h : differential_exactness_property.{u}) {j : ℕ} {d₀ d : ℤ}
    (hC : C.exactness_above_degree j d₀) (hd : d₀ ≤ d) : LinearMap.range (C.diff_linear_map h (j + 1) d) =
      LinearMap.ker (C.diff_linear_map h j d) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    simp [cochain_map_eq_mul_vec_diff, Matrix.mulVec_mulVec, C.diff_mul_diff]
  · intro ratio_le_sum_cross
    have cons_le_sum_pairs : (C.diff j).mulVec v = 0 := congrArg Subtype.val ratio_le_sum_cross
    obtain ⟨w, hw, hwv⟩ := ((h ι B C j).2 d₀).1 hC d hd v v.2 cons_le_sum_pairs
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

private theorem range_cochain_map_zero (h : differential_exactness_property.{u}) (d : ℤ) :
    LinearMap.range (C.diff_linear_map h 0 d) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.span_power 0 d).subtype := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨_, C.twist_homogeneous_in_module 1 d w⟩, Subtype.ext (C.diff_commutes_with_proj v.2 w hw)⟩

end graded_complex

theorem flat_hypotheses_conjunction_proof : flat_hypotheses_conjunction.{u} := by
  intro h_generic hbc hmul reduce_polynomial_identity_to_S ι B B' _ _ _ _ C d₀ k h_flatness homogeneous_lift_valuation_coefficient_matrix_encoding j hj d hd v ratio_le_sum_cross cons_le_sum_pairs
  choose e he using fun i => hbc ι B B' C i d
  have hfl : ∀ i, Module.Flat B (C.span_power i d) := fun i =>
    have := (h_generic ι B C i d).1
    inferInstance
  have hex : ∀ i < k, LinearMap.range (C.diff_linear_map hmul (i + 1) d) =
      LinearMap.ker (C.diff_linear_map hmul i d) := fun i hi => C.range_eq_ker_exactness hmul (h_flatness i hi) hd
  have homogeneous_poly_norm_bound_variety_ideal_tools : ∀ i < k, Module.Flat B (C.span_power i d ⧸ LinearMap.range (C.diff_linear_map hmul i d)) →
      Module.Flat B (C.span_power (i + 1) d ⧸ LinearMap.range (C.diff_linear_map hmul (i + 1) d)) ∧
        LinearMap.range ((C.diff_linear_map hmul (i + 1) d).baseChange B') =
          LinearMap.ker ((C.diff_linear_map hmul i d).baseChange B') := fun i hi hM =>
    have := hfl (i + 1)
    have := hfl i
    have h := reduce_polynomial_identity_to_S B _ _ _ _ _ (hex i hi) inferInstance inferInstance hM
    ⟨h.1, h.2 B'⟩
  have h_finrank_le_4 : ∀ i ≤ k,
      Module.Flat B (C.span_power i d ⧸ LinearMap.range (C.diff_linear_map hmul i d)) := by
    intro i hi
    induction i with
    | zero =>
      have := homogeneous_lift_valuation_coefficient_matrix_encoding d hd
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ (C.range_cochain_map_zero hmul d))
    | succ i ih => exact (homogeneous_poly_norm_bound_variety_ideal_tools i (by omega) (ih (by omega))).1
  have hcomm : ∀ i, (e i).toLinearMap ∘ₗ (C.diff_linear_map hmul i d).baseChange B' =
      (C.map_graded_complex (algebraMap B B')).diff_linear_map hmul i d ∘ₗ (e (i + 1)).toLinearMap := by
    intro i
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg _ (Subtype.ext (funext fun (l : Fin (C.rank i)) => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [he, graded_complex.cochain_map_eq_mul_vec_diff, graded_complex.cochain_map_eq_mul_vec_diff, RingHom.map_mulVec]
    congr 1
    exact funext fun l => (he (i + 1) x l).symm
  have ht :
      (e (j + 1)).symm ⟨v, ratio_le_sum_cross⟩ ∈ LinearMap.ker ((C.diff_linear_map hmul j d).baseChange B') := by
    rw [LinearMap.mem_ker, ← (e j).map_eq_zero_iff]
    have := LinearMap.congr_fun (hcomm j) ((e (j + 1)).symm ⟨v, ratio_le_sum_cross⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearEquiv.apply_symm_apply]
    exact Subtype.ext cons_le_sum_pairs
  rw [← (homogeneous_poly_norm_bound_variety_ideal_tools j hj (h_finrank_le_4 j hj.le)).2] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨(e (j + 2) s).1, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun (hcomm (j + 1)) s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, LinearEquiv.apply_symm_apply,
    graded_complex.cochain_map_eq_mul_vec_diff] at this
  exact this.symm

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
