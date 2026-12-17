import Proofs.hensel_dvr_implications

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {L : Type} [Field L]

private lemma variable_not_in_span_implies_coeff_in_span {s : Set (Fin 3)} {j : Fin 3} (hj : j ∉ s) {p : quotient_etale_pderiv_vanishing L}
    (h : X j * p ∈ Ideal.span (X '' s : Set (quotient_etale_pderiv_vanishing L))) :
    p ∈ Ideal.span (X '' s : Set (quotient_etale_pderiv_vanishing L)) := by
  rw [mem_ideal_span_X_image] at h ⊢
  intro m hm
  have hm' : Finsupp.single j 1 + m ∈ (X j * p).support := by
    rw [mem_support_iff, coeff_X_mul]
    exact mem_support_iff.mp hm
  obtain ⟨i, hi, kernel_nonzero⟩ := h _ hm'
  have hji : j ≠ i := fun e => hj (e ▸ hi)
  exact ⟨i, hi, by simpa [Finsupp.single_apply, hji] using kernel_nonzero⟩

private lemma cross_product_parametrization (w : Fin 3 → quotient_etale_pderiv_vanishing L)
    (h : w 0 * X 0 + w 1 * X 1 + w 2 * X 2 = 0) :
    ∃ v : Fin 3 → quotient_etale_pderiv_vanishing L,
      w = ![v 1 * X 2 - v 2 * X 1, v 2 * X 0 - v 0 * X 2, v 0 * X 1 - v 1 * X 0] := by
  have pfaffian_as_determinant_of_submatrix : ({X 0, X 1} : Set (quotient_etale_pderiv_vanishing L)) = X '' {0, 1} := by simp
  have h2 : w 2 ∈ Ideal.span ({X 0, X 1} : Set (quotient_etale_pderiv_vanishing L)) := by
    rw [pfaffian_as_determinant_of_submatrix]
    refine variable_not_in_span_implies_coeff_in_span (j := 2) (by simp [Fin.ext_iff]) ?_
    rw [← pfaffian_as_determinant_of_submatrix, Ideal.mem_span_pair]
    exact ⟨-w 0, -w 1, by linear_combination -h⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h2
  have hs1 : ({X 0} : Set (quotient_etale_pderiv_vanishing L)) = X '' {0} := by simp
  have h1 : w 1 + b * X 2 ∈ Ideal.span ({X 0} : Set (quotient_etale_pderiv_vanishing L)) := by
    rw [hs1]
    refine variable_not_in_span_implies_coeff_in_span (j := 1) (by simp) ?_
    rw [← hs1, Ideal.mem_span_singleton']
    exact ⟨-(w 0 + a * X 2), by linear_combination -h - X 2 * hab⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
  have h0 : w 0 + a * X 2 + c * X 1 = 0 := by
    have k_nonneg : (w 0 + a * X 2 + c * X 1) * X 0 = 0 := by
      linear_combination h + X 2 * hab + X 1 * hc
    exact (mul_eq_zero.mp k_nonneg).resolve_right (X_ne_zero 0)
  refine ⟨![b, -a, c], funext fun i => ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination h0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hc
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hab

private lemma row_update_det_ideal_membership (M : Matrix (Fin 3) (Fin 3) (quotient_etale_pderiv_vanishing L)) (i : Fin 3)
    (r : Fin 3 → quotient_etale_pderiv_vanishing L) (h : r ⬝ᵥ X = (M *ᵥ X) i) :
    (M.updateRow i r).det - M.det ∈ Ideal.span (Set.range (M *ᵥ X)) := by
  obtain ⟨v, frame_derivative_formula⟩ := cross_product_parametrization (fun j => r j - M i j) (by
    simp only [dotProduct, mulVec, Fin.sum_univ_three] at h
    linear_combination h)
  have hr : r = fun j => M i j +
      ![v 1 * X 2 - v 2 * X 1, v 2 * X 0 - v 0 * X 2, v 0 * X 1 - v 1 * X 0] j := by
    funext j
    have hj := congrFun frame_derivative_formula j
    rw [← hj]
    ring
  subst hr
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ?_
  fin_cases i
  · refine ⟨![0, -(v 0 * M 2 0 + v 1 * M 2 1 + v 2 * M 2 2),
      v 0 * M 1 0 + v 1 * M 1 1 + v 2 * M 1 2], ?_⟩
    simp [Fin.sum_univ_three, det_fin_three, mulVec, dotProduct, updateRow_apply]
    ring
  · refine ⟨![v 0 * M 2 0 + v 1 * M 2 1 + v 2 * M 2 2, 0,
      -(v 0 * M 0 0 + v 1 * M 0 1 + v 2 * M 0 2)], ?_⟩
    simp [Fin.sum_univ_three, det_fin_three, mulVec, dotProduct, updateRow_apply]
    ring
  · refine ⟨![-(v 0 * M 1 0 + v 1 * M 1 1 + v 2 * M 1 2),
      v 0 * M 0 0 + v 1 * M 0 1 + v 2 * M 0 2, 0], ?_⟩
    simp [Fin.sum_univ_three, det_fin_three, mulVec, dotProduct, updateRow_apply]
    ring

private lemma matrix_row_update_preserves_action (M A' : Matrix (Fin 3) (Fin 3) (quotient_etale_pderiv_vanishing L)) (i : Fin 3)
    (h : A' *ᵥ X = M *ᵥ X) : M.updateRow i (A' i) *ᵥ X = M *ᵥ X := by
  funext k
  by_cases hk : k = i
  · subst hk
    simpa [mulVec, updateRow_apply] using congrFun h k
  · simp [mulVec, updateRow_apply, hk]

private lemma det_diff_in_span_of_equal_action (A A' : Matrix (Fin 3) (Fin 3) (quotient_etale_pderiv_vanishing L))
    (h : A' *ᵥ X = A *ᵥ X) : A'.det - A.det ∈ Ideal.span (Set.range (A *ᵥ X)) := by
  set M₁ := A.updateRow 0 (A' 0)
  set M₂ := M₁.updateRow 1 (A' 1)
  have h₁ : M₁ *ᵥ X = A *ᵥ X := matrix_row_update_preserves_action A A' 0 h
  have h₂ : M₂ *ᵥ X = A *ᵥ X := (matrix_row_update_preserves_action M₁ A' 1 (h.trans h₁.symm)).trans h₁
  have hA' : A' = M₂.updateRow 2 (A' 2) := by
    ext k l
    fin_cases k <;> simp [M₂, M₁, updateRow_apply]
  have s₁ := row_update_det_ideal_membership A 0 (A' 0) (congrFun h 0)
  have s₂ := row_update_det_ideal_membership M₁ 1 (A' 1) (by rw [h₁]; exact congrFun h 1)
  have s₃ := row_update_det_ideal_membership M₂ 2 (A' 2) (by rw [h₂]; exact congrFun h 2)
  rw [h₁] at s₂
  rw [h₂] at s₃
  have hsum := Ideal.add_mem _ (Ideal.add_mem _ s₃ s₂) s₁
  rw [← hA'] at hsum
  convert hsum using 1
  ring

private lemma power_not_in_higher_power_span (e : ℕ) :
    ∏ i : Fin 3, (X i : quotient_etale_pderiv_vanishing L) ^ e ∉
      Ideal.span (Set.range fun i : Fin 3 => (X i : quotient_etale_pderiv_vanishing L) ^ (e + 1)) := by
  have hs : (Set.range fun i : Fin 3 => (X i : quotient_etale_pderiv_vanishing L) ^ (e + 1)) =
      (fun s => monomial s (1 : L)) '' Set.range fun i : Fin 3 => Finsupp.single i (e + 1) := by
    ext p
    simp [X_pow_eq_monomial]
  have hp : ∏ i : Fin 3, (X i : quotient_etale_pderiv_vanishing L) ^ e = monomial (∑ i : Fin 3, Finsupp.single i e) 1 := by
    rw [monomial_sum_one]
    simp [X_pow_eq_monomial]
  intro hmem
  rw [hs, hp, mem_ideal_span_monomial_image] at hmem
  obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hmem (∑ i : Fin 3, Finsupp.single i e) (by simp)
  have hi := hle i
  simp at hi

theorem main_result_188 : determinant_ideal_condition := by
  intro L _ A
  refine ⟨fun A' h => det_diff_in_span_of_equal_action A A' h, fun e he det_bound_divisibility => ?_⟩
  set F := A *ᵥ X
  have coroot_commutes_with_other_e : ∀ i, X i ^ (e + 1) ∈ Ideal.span (Set.range F) := fun i => by
    rw [pow_succ]
    exact Ideal.mul_mem_right _ _ (he i)
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (coroot_commutes_with_other_e i)
  let B : Matrix (Fin 3) (Fin 3) (quotient_etale_pderiv_vanishing L) := Matrix.of c
  have effective_transfer_property_holds : B *ᵥ F = fun i => X i ^ (e + 1) := by
    funext i
    rw [← hc i]
    simp [B, mulVec, dotProduct]
  set J := Ideal.span (Set.range fun i : Fin 3 => (X i : quotient_etale_pderiv_vanishing L) ^ (e + 1))
  have h_bound_cj : ∀ j, B.det * F j ∈ J := by
    intro j
    have hadj : B.det • F = B.adjugate *ᵥ (B *ᵥ F) := by
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hj := congrFun hadj j
    rw [Pi.smul_apply, smul_eq_mul, effective_transfer_property_holds] at hj
    rw [hj]
    simp only [mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hBA : B.det * A.det ∈ J := by
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp det_bound_divisibility
    rw [← hd, Finset.mul_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ (h_bound_cj j)
  let D : Matrix (Fin 3) (Fin 3) (quotient_etale_pderiv_vanishing L) := diagonal fun i => X i ^ e
  have hD : D *ᵥ X = (B * A) *ᵥ X := by
    rw [← mulVec_mulVec, effective_transfer_property_holds]
    funext i
    simp [D, mulVec_diagonal, pow_succ]
  have hdiff := det_diff_in_span_of_equal_action (B * A) D hD
  rw [← mulVec_mulVec, effective_transfer_property_holds, det_mul] at hdiff
  apply power_not_in_higher_power_span (L := L) e
  have hsum := Ideal.add_mem _ hdiff hBA
  simpa [D, det_diagonal] using hsum

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
