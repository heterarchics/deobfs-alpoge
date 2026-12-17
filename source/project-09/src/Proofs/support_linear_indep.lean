import Proofs.growth_tower_bounds

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings

open MvPolynomial

namespace dual_support_property

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}

theorem support_constrained_linear_independence (S : galois_descent_data_galois_descent_heights β x n) (y : τ → F) (hoff : ∀ l ∉ S.D, y l = 0)
    (htan : ∀ i ∈ S.D, ∑ l, y l * aeval x (pderiv l (S.R i)) = 0) : ∀ l, y l = 0 := by
  have boolean_component_weight : Matrix.mulVec (Matrix.of fun i j : S.D => aeval x (pderiv j.1 (S.R i.1))) (fun j : S.D => y j) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← htan i.1 i.2, Finset.sum_coe_sort S.D (fun j => aeval x (pderiv j (S.R i.1)) * y j)]
    rw [Finset.sum_subset (Finset.subset_univ S.D) (fun l _ hl => by simp [hoff l hl])]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero S.jacobian boolean_component_weight
  intro l
  by_cases hl : l ∈ S.D
  · exact congrFun h0 ⟨l, hl⟩
  · exact hoff l hl

omit [Fintype τ] in
theorem pderiv_vanishes_on_complement_indices (S : galois_descent_data_galois_descent_heights β x n) {i l : τ} (hi : i ∈ S.D) (theta_matrix_eq : β i = true) (h_beta_ne_l : β l = false) :
    pderiv l (S.R i) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h => by simpa [h_beta_ne_l] using S.base i hi theta_matrix_eq l h

theorem support_constrained_linear_independence_variant (S : galois_descent_data_galois_descent_heights β x n) (y : τ → F) (hoff : ∀ l, ¬ (l ∈ S.D ∧ β l = true) → y l = 0)
    (htan : ∀ i ∈ S.D, β i = true → ∑ l, y l * aeval x (pderiv l (S.R i)) = 0) : ∀ l, y l = 0 := by
  intro l
  by_cases hl : l ∈ S.D ∧ β l = true
  swap
  · exact hoff l hl
  set J := Matrix.of fun i j : S.D => aeval x (pderiv j.1 (S.R i.1)) with left_kernel_of_one_minus_eps
  set b : S.D → Bool := fun i => β i.1 with hb
  have distance_triangle_ineq : J.BlockTriangular b := by
    intro i j hij
    have hij' : β j.1 = false ∧ β i.1 = true := by
      revert hij
      simp only [hb]
      cases β j.1 <;> cases β i.1 <;> decide
    simp [left_kernel_of_one_minus_eps, pderiv_vanishes_on_complement_indices S i.2 hij'.2 hij'.1]
  have det_bound_divisibility : (J.toSquareBlock b true).det ≠ 0 := by
    have h := S.jacobian
    rw [distance_triangle_ineq.det] at h
    exact (Finset.prod_ne_zero_iff.mp h) true (Finset.mem_image.mpr ⟨⟨l, hl.1⟩, Finset.mem_univ _, hl.2⟩)
  have boolean_component_weight : Matrix.mulVec (J.toSquareBlock b true) (fun j => y j.1.1) = 0 := by
    funext i
    change ∑ j : {a : S.D // b a = true}, aeval x (pderiv j.1.1 (S.R i.1.1)) * y j.1.1 = 0
    rw [← htan i.1.1 i.1.2 i.2]
    have hsub : ∑ j : {a : S.D // b a = true}, aeval x (pderiv j.1.1 (S.R i.1.1)) * y j.1.1 =
        ∑ a : S.D, if β a.1 = true then aeval x (pderiv a.1 (S.R i.1.1)) * y a.1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_subtype (p := fun a : S.D => b a = true)]
      intro a
      simp [hb]
    rw [hsub, Finset.sum_coe_sort S.D (fun a => if β a = true then aeval x (pderiv a (S.R i.1.1)) * y a else 0)]
    rw [Finset.sum_subset (Finset.subset_univ S.D) (fun a _ ha => by simp [hoff a (fun h => ha h.1)])]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : β a = true
    · simp [ha, mul_comm]
    · simp [ha, hoff a (fun h => ha h.2)]
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero det_bound_divisibility boolean_component_weight
  exact congrFun h0 ⟨⟨l, hl.1⟩, hl.2⟩

theorem partial_derivative_sum_with_false_indices (S : galois_descent_data_galois_descent_heights β x n) {i : τ} (hi : i ∈ S.D) :
    ∑ l, (if β l = false then x l else 0) * aeval x (pderiv l (S.R i)) = 0 := by
  obtain ⟨⟨k, hk⟩, -, -⟩ := S.small i hi
  set w : τ → ℕ := fun l => (Pi.single (β l) 1 : Bool → ℕ) false with hw
  have hk' : (S.R i).IsWeightedHomogeneous w (k false) := by
    intro d hd
    rw [← hk hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
    rfl
  have h := congrArg (aeval x) hk'.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, aeval_X, map_mul, S.zero i hi, smul_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
  cases hl : β l <;> simp [hw, hl]

end dual_support_property

open dual_support_property in
theorem dual_support_property_result : dual_support_property := by
  intro τ F _ _ _ β x n S v boolean_component_weight
  have gen_frame_properties : ∀ s ∉ S.D, β s = false → ∀ l, β l = true → v s l = 0 := by
    intro s hs h_graded_ring_cond
    have h := support_constrained_linear_independence_variant S (fun l => if β l = true then v s l else 0) ?_ ?_
    · intro l hl
      simpa [hl] using h l
    · intro l hl
      by_cases hβ : β l = true
      · have h_log_d_le_e : l ∉ S.D := fun h => hl ⟨h, hβ⟩
        have group_action_jet_smoothness : s ≠ l := fun h => by simp_all
        simp [hβ, (boolean_component_weight s hs).1 l h_log_d_le_e, group_action_jet_smoothness]
      · simp [hβ]
    · intro i hi theta_matrix_eq
      rw [← (boolean_component_weight s hs).2 i hi]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hβ : β l = true
      · simp [hβ]
      · simp [hβ, pderiv_vanishes_on_complement_indices S hi theta_matrix_eq (by simpa using hβ)]
  refine ⟨gen_frame_properties, ?_⟩
  set P := Finset.univ.filter (fun s => s ∉ S.D ∧ β s = false) with hP
  set y : τ → F := fun l => (if β l = false then x l else 0) - ∑ s ∈ P, x s * v s l with hy
  have house_zero_eq_zero_house_function_and_theta_polynomials := support_constrained_linear_independence S y ?_ ?_
  · intro l hl
    have := house_zero_eq_zero_house_function_and_theta_polynomials l
    simp only [hy, hl, ite_true, sub_eq_zero] at this
    exact this
  · intro l hl
    simp only [hy]
    by_cases hβ : β l = false
    · simp only [hβ, ↓reduceIte]
      rw [Finset.sum_eq_single l]
      · simp [(boolean_component_weight l hl).1 l hl]
      · intro s hs group_action_jet_smoothness
        simp [(boolean_component_weight s (Finset.mem_filter.mp hs).2.1).1 l hl, group_action_jet_smoothness]
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl, hβ⟩) h
    · simp only [hβ]
      rw [Finset.sum_eq_zero]
      · simp
      · intro s hs
        have := (Finset.mem_filter.mp hs).2
        simp [gen_frame_properties s this.1 this.2 l (by simpa using hβ)]
  · intro i hi
    simp only [hy, sub_mul, Finset.sum_sub_distrib, partial_derivative_sum_with_false_indices S hi, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_eq_zero fun s hs => by rw [(boolean_component_weight s (Finset.mem_filter.mp hs).2.1).2 i hi, mul_zero]]
    simp

end bounded_height_framework.decomposition_data_divisor_weight_renamings
