import Mathlib
import Proofs.smoothness_elimination_density

set_option autoImplicit false

namespace almost_complex_lattice_automorphic.smoothness_elimination_density

open Matrix

section
variable {e r : ℕ}

def extract_column (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → ℂ := fun i => m i j

noncomputable def column_elimination_update (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) : Fin e → Fin r → ℂ :=
  fun i k => if k = j then
    -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m) k') / z (extract_column j m) j
    else m i k

theorem matrix_vec_mul_entry (c : Fin e → Fin r → ℂ) (w : Fin r → ℂ) (i : Fin e) :
    (Matrix.of c *ᵥ w) i = ∑ k, c i k * w k := by
  simp [Matrix.mulVec, dotProduct]

theorem sum_excluding_index (a w : Fin r → ℂ) (j : Fin r) :
    ∑ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' = ∑ k', a k' * w k' - a j * w j := by
  have h : ∀ k', (if k' = j then (0:ℂ) else 1) * a k' * w k' =
      a k' * w k' - (if k' = j then a j * w j else 0) := by
    intro k'; by_cases hk : k' = j
    · subst hk; simp
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k' _ => h k'), Finset.sum_sub_distrib]
  simp

theorem pivot_extraction_identity (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ) :
    extract_column j (fun i k => if k = j then v i else c i k) = v := by
  funext i; simp [extract_column]

theorem elimination_recovers_original (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (c : Fin e → Fin r → ℂ) (v : Fin e → ℂ)
    (h_val_cj_eq_cprime : z v j ≠ 0) (hcz : Matrix.of c *ᵥ z v = 0) :
    column_elimination_update z j (fun i k => if k = j then v i else c i k) = c := by
  funext i k
  simp only [column_elimination_update, pivot_extraction_identity]
  by_cases hk : k = j
  · subst hk
    simp only [eq_self_iff_true, if_true]
    have h1 := congrFun hcz i
    rw [matrix_vec_mul_entry, Pi.zero_apply] at h1
    have h2 : ∑ k', (if k' = k then (0:ℂ) else 1) * (if k' = k then v i else c i k') * z v k' =
        ∑ k', (if k' = k then (0:ℂ) else 1) * c i k' * z v k' := by
      apply Finset.sum_congr rfl; intro k' _; by_cases h : k' = k <;> simp [h]
    rw [h2, sum_excluding_index (c i) (z v) k, h1, zero_sub, neg_neg, mul_div_assoc, div_self h_val_cj_eq_cprime, mul_one]
  · simp [hk]

theorem elimination_update_expanded (z : (Fin e → ℂ) → Fin r → ℂ) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ) (t : ℂ) :
    column_elimination_update z j (m + t • fun i k => if k = j then ξ i else 0) =
      fun i k => if k = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m + t • ξ) k') /
        z (extract_column j m + t • ξ) j else m i k := by
  have hcol : extract_column j (m + t • fun i k => if k = j then ξ i else 0) = extract_column j m + t • ξ := by
    funext i; simp [extract_column]
  funext i k
  simp only [column_elimination_update, hcol]
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true]
    congr 2
    apply Finset.sum_congr rfl; intro k' _
    by_cases h : k' = j <;> simp [h]
  · simp [hk]

theorem elimination_differentiable (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (sym_implies : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (boolean_component_weight : extract_column j m ∈ Ω)
    (h_val_cj_eq_cprime : z (extract_column j m) j ≠ 0) : DifferentiableAt ℂ (column_elimination_update z j) m := by
  have hcol : DifferentiableAt ℂ (extract_column (e := e) j) m := by
    unfold extract_column; fun_prop
  have coeff_complex_height_bound : DifferentiableAt ℂ (fun m => z (extract_column j m)) m :=
    (hz.differentiableAt (sym_implies.mem_nhds boolean_component_weight)).comp m hcol
  have null_space_span_bound_bounded_integral_element : ∀ k', DifferentiableAt ℂ (fun m => z (extract_column j m) k') m :=
    fun k' => differentiableAt_pi.mp coeff_complex_height_bound k'
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro k
  by_cases hk : k = j
  · simp only [column_elimination_update, hk, eq_self_iff_true, if_true, div_eq_mul_inv]
    have hs : DifferentiableAt ℂ (fun m : Fin e → Fin r → ℂ =>
        ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m) k') m :=
      DifferentiableAt.fun_sum fun k' _ => ((differentiableAt_const _).mul (by fun_prop)).mul (null_space_span_bound_bounded_integral_element k')
    exact hs.neg.mul ((null_space_span_bound_bounded_integral_element j).inv h_val_cj_eq_cprime)
  · simp only [column_elimination_update, hk, if_false]
    fun_prop

theorem elimination_directional_derivative_zero (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (sym_implies : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (boolean_component_weight : extract_column j m ∈ Ω) (h_val_cj_eq_cprime : z (extract_column j m) j ≠ 0)
    (existence_of_differentiable_determinant_function : Matrix.of (column_elimination_update z j m) *ᵥ fderiv ℂ z (extract_column j m) ξ = 0) :
    HasDerivAt (fun t : ℂ => column_elimination_update z j (m + t • fun i k => if k = j then ξ i else 0)) 0 0 := by
  have h_extra_45 : HasFDerivAt z (fderiv ℂ z (extract_column j m)) (extract_column j m) :=
    (hz.differentiableAt (sym_implies.mem_nhds boolean_component_weight)).hasFDerivAt
  have has_deriv_at_smul_single : HasDerivAt (fun t : ℂ => extract_column j m + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const ξ).const_add (extract_column j m)
  have one_point_weighted_sum_probabilistic_independence_bounds : HasDerivAt (fun t : ℂ => z (extract_column j m + t • ξ)) (fderiv ℂ z (extract_column j m) ξ) 0 :=
    h_extra_45.comp_hasDerivAt_of_eq 0 has_deriv_at_smul_single (by simp)
  have h_set_eq_2 : ∀ k', HasDerivAt (fun t : ℂ => z (extract_column j m + t • ξ) k') (fderiv ℂ z (extract_column j m) ξ k') 0 :=
    fun k' => hasDerivAt_pi.mp one_point_weighted_sum_probabilistic_independence_bounds k'
  rw [funext (elimination_update_expanded z j m ξ)]
  rw [hasDerivAt_pi]; intro i; rw [hasDerivAt_pi]; intro k
  by_cases hk : k = j
  · simp only [hk, eq_self_iff_true, if_true, Pi.zero_apply]
    have hN : HasDerivAt (fun t : ℂ => ∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m + t • ξ) k')
        (∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (extract_column j m) ξ k') 0 :=
      HasDerivAt.fun_sum (fun k' _ => (h_set_eq_2 k').const_mul _)
    have norm_nonneg_z : z (extract_column j m + (0:ℂ) • ξ) j ≠ 0 := by simpa using h_val_cj_eq_cprime
    have hq := HasDerivAt.div
      (c := fun t : ℂ => -∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m + t • ξ) k')
      (d := fun t : ℂ => z (extract_column j m + t • ξ) j) hN.neg (h_set_eq_2 j) norm_nonneg_z
    beta_reduce at hq
    refine hq.congr_deriv ?_
    simp only [zero_smul, add_zero]
    have h1 := congrFun existence_of_differentiable_determinant_function i
    rw [matrix_vec_mul_entry, Pi.zero_apply] at h1
    have h2 : ∀ k', column_elimination_update z j m i k' * fderiv ℂ z (extract_column j m) ξ k' =
        (if k' = j then (0:ℂ) else 1) * m i k' * fderiv ℂ z (extract_column j m) ξ k' +
        (if k' = j then -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m) k') /
          z (extract_column j m) j * fderiv ℂ z (extract_column j m) ξ j else 0) := by
      intro k'; by_cases h : k' = j
      · subst h; simp [column_elimination_update]
      · simp [column_elimination_update, h]
    rw [Finset.sum_congr rfl (fun k' _ => h2 k'), Finset.sum_add_distrib] at h1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    rw [div_eq_zero_iff]; left
    have e1 : -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m) k') / z (extract_column j m) j *
        fderiv ℂ z (extract_column j m) ξ j * z (extract_column j m) j =
        -(∑ k', (if k' = j then (0:ℂ) else 1) * m i k' * z (extract_column j m) k') * fderiv ℂ z (extract_column j m) ξ j := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h_val_cj_eq_cprime]
    linear_combination (-z (extract_column j m) j) * h1 + e1
  · simp only [hk, if_false, Pi.zero_apply]
    exact hasDerivAt_const _ _

theorem elimination_fderiv_zero (z : (Fin e → ℂ) → Fin r → ℂ) (Ω : Set (Fin e → ℂ)) (sym_implies : IsOpen Ω)
    (hz : DifferentiableOn ℂ z Ω) (j : Fin r) (m : Fin e → Fin r → ℂ) (ξ : Fin e → ℂ)
    (boolean_component_weight : extract_column j m ∈ Ω) (h_val_cj_eq_cprime : z (extract_column j m) j ≠ 0)
    (existence_of_differentiable_determinant_function : Matrix.of (column_elimination_update z j m) *ᵥ fderiv ℂ z (extract_column j m) ξ = 0) :
    fderiv ℂ (column_elimination_update z j) m (fun i k => if k = j then ξ i else 0) = 0 := by
  have hl : HasDerivAt (fun t : ℂ => m + t • fun i k => if k = j then ξ i else 0)
      (fun i k => if k = j then ξ i else 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const (fun i k => if k = j then ξ i else (0:ℂ))).const_add m
  have h1 : HasDerivAt (fun t : ℂ => column_elimination_update z j (m + t • fun i k => if k = j then ξ i else 0))
      (fderiv ℂ (column_elimination_update z j) m (fun i k => if k = j then ξ i else 0)) 0 :=
    (elimination_differentiable z Ω sym_implies hz j m boolean_component_weight h_val_cj_eq_cprime).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact h1.unique (elimination_directional_derivative_zero z Ω sym_implies hz j m ξ boolean_component_weight h_val_cj_eq_cprime existence_of_differentiable_determinant_function)

end

theorem dense_nondegenerate_coefficients_smoothness_elimination_density_3 : dense_nondegenerate_coefficients_smoothness_elimination_density_2 := by
  intro e r Ω z sym_implies hz
  let S : Fin r → Set (Fin e → Fin r → ℂ) := fun j => {m | extract_column j m ∈ Ω ∧ z (extract_column j m) j ≠ 0 ∧
    ∃ ξ : Fin e → ℂ, ξ ≠ 0 ∧ Matrix.of (column_elimination_update z j m) *ᵥ fderiv ℂ z (extract_column j m) ξ = 0}
  have h_ideal_membership_5 : ∀ j, (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (column_elimination_update z j '' S j) = 0 := by
    intro j
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (f' := fun m => (fderiv ℂ (column_elimination_update z j) m).restrictScalars ℝ) (fun m hm => ?_) (fun m hm => ?_)
    · exact ((elimination_differentiable z Ω sym_implies hz j m hm.1 hm.2.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    · obtain ⟨boolean_component_weight, h_val_cj_eq_cprime, ξ, hξ, existence_of_differentiable_determinant_function⟩ := hm
      show LinearMap.det ((fderiv ℂ (column_elimination_update z j) m).restrictScalars ℝ :
        (Fin e → Fin r → ℂ) →ₗ[ℝ] (Fin e → Fin r → ℂ)) = 0
      rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
      refine ⟨fun i k => if k = j then ξ i else 0, ?_, ?_⟩
      · rw [LinearMap.mem_ker]
        exact elimination_fderiv_zero z Ω sym_implies hz j m ξ boolean_component_weight h_val_cj_eq_cprime existence_of_differentiable_determinant_function
      · intro h0; apply hξ; funext i
        have := congrFun (congrFun h0 i) j
        simpa using this
  have hB : (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (Fin e → Fin r → ℂ))
      (⋃ j, column_elimination_update z j '' S j) = 0 := MeasureTheory.measure_iUnion_null h_ideal_membership_5
  have hD : Dense (⋃ j, column_elimination_update z j '' S j)ᶜ :=
    interior_eq_empty_iff_dense_compl.mp (MeasureTheory.Measure.interior_eq_empty_of_null hB)
  refine hD.mono ?_
  intro c hc v boolean_component_weight evaluation_degree_bound_weighted_homogeneity_evaluation_integrality hcz ξ hξ
  by_contra kernel_nonzero
  obtain ⟨j, hj⟩ : ∃ j, z v j ≠ 0 := by
    by_contra h; push_neg at h; exact evaluation_degree_bound_weighted_homogeneity_evaluation_integrality (funext h)
  refine hc (Set.mem_iUnion.mpr ⟨j, fun i k => if k = j then v i else c i k, ⟨?_, ?_, ξ, kernel_nonzero, ?_⟩,
    elimination_recovers_original z j c v hj hcz⟩)
  · rw [pivot_extraction_identity]; exact boolean_component_weight
  · rw [pivot_extraction_identity]; exact hj
  · rw [elimination_recovers_original z j c v hj hcz, pivot_extraction_identity]; exact hξ

end almost_complex_lattice_automorphic.smoothness_elimination_density
