module
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

namespace bounded_height_framework.bounded_integral_presentation.integer_matrix_independence

open Matrix Finset
open scoped Nat

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq C]

def embedding_difference_extension (S : Finset C) {α : Type} [Zero α] (y : S → α) : C → α :=
  fun c => if h : c ∈ S then y ⟨c, h⟩ else 0

omit [Fintype C] in
theorem extend_coe_x (S : Finset C) {α : Type} [Zero α] (y : S → α) (c : S) : embedding_difference_extension S y c = y c := by
  simp [embedding_difference_extension]

omit [Fintype C] in
theorem extend_by_zero_outside (S : Finset C) {α : Type} [Zero α] (y : S → α) {c : C} (hc : c ∉ S) :
    embedding_difference_extension S y c = 0 := by
  simp [embedding_difference_extension, hc]

def submatrix_cols {α : Type} (M : Matrix R C α) (S : Finset C) : Matrix R S α := M.submatrix id Subtype.val

omit [Fintype R] in
theorem mat_vec_mul_submatrix {α : Type} [CommRing α] (M : Matrix R C α) (S : Finset C) (y : S → α) :
    M *ᵥ embedding_difference_extension S y = submatrix_cols M S *ᵥ y := by
  funext r
  simp only [mulVec, dotProduct, submatrix_cols, submatrix_apply, id]
  calc ∑ c, M r c * embedding_difference_extension S y c = ∑ c ∈ S, M r c * embedding_difference_extension S y c :=
        (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          simp [extend_by_zero_outside S y hc]).symm
    _ = ∑ c : S, M r c * embedding_difference_extension S y c := (Finset.sum_coe_sort S _).symm
    _ = ∑ c : S, M r c * y c := by simp [extend_coe_x]

def Indep (M : Matrix R C ℤ) (S : Finset C) : Prop :=
  ∀ a : C → ℤ, (∀ c ∉ S, a c = 0) → M *ᵥ a = 0 → a = 0

omit [Fintype R] in
theorem exists_maximal_indep (M : Matrix R C ℤ) : ∃ S, Indep M S ∧ ∀ j ∉ S, ¬ Indep M (insert j S) := by
  classical
  have kernel_nonzero : ((Finset.univ : Finset (Finset C)).filter (Indep M)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha _ => funext fun c => ha c
        (Finset.notMem_empty c)⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image _ Finset.card kernel_nonzero
  refine ⟨S, (Finset.mem_filter.mp hS).2, fun j hj hind => ?_⟩
  have := hmax (insert j S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
  rw [Finset.card_insert_of_notMem hj] at this
  omega

omit [Fintype R] in
theorem dep_col_in_span {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) {j : C}
    (hj : ¬ Indep M (insert j S)) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = submatrix_cols M S *ᵥ w := by
  simp only [Indep, not_forall] at hj
  obtain ⟨a, ha, analytic_at_m, kernel_nonzero⟩ := hj
  set a' := Function.update a j 0 with a'_def
  have ha' : ∀ c ∉ S, a' c = 0 := by
    intro c hc
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp only [a', Function.update_of_ne hcj]
      exact ha c (by simp [hcj, hc])
  have hsplit : a = a j • Pi.single j 1 + a' := by
    funext c
    by_cases hcj : c = j
    · subst hcj; simp [a']
    · simp [a', hcj]
  refine ⟨a j, fun h0 => kernel_nonzero ?_, fun c => -a' c, ?_⟩
  · rw [hsplit, h0, zero_smul, zero_add] at analytic_at_m ⊢
    exact hS a' ha' analytic_at_m
  · have group_morphism_eq_of_hom_eq : embedding_difference_extension S (fun c : S => -a' c) = -a' := by
      funext c
      by_cases hc : c ∈ S
      · simp [embedding_difference_extension, hc]
      · simp [embedding_difference_extension, hc, ha' c hc]
    rw [← mat_vec_mul_submatrix, group_morphism_eq_of_hom_eq, mulVec_neg, eq_neg_iff_add_eq_zero, ← mulVec_smul, ← mulVec_add, ←
        hsplit, analytic_at_m]

omit [Fintype R] [Fintype C] in
theorem extend_single (S : Finset C) {j : C} (hj : j ∈ S) :
    embedding_difference_extension S (Pi.single (⟨j, hj⟩ : S) (1 : ℤ)) = Pi.single j 1 := by
  funext c
  by_cases hc : c ∈ S
  · by_cases hcj : c = j
    · subst hcj; simp [embedding_difference_extension, hc]
    · simp [embedding_difference_extension, hc, hcj, Subtype.ext_iff]
  · have hcj : c ≠ j := fun h => hc (h ▸ hj)
    simp [embedding_difference_extension, hc, hcj]

omit [Fintype R] in
theorem all_cols_in_span {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (j : C) :
    ∃ e : ℤ, e ≠ 0 ∧ ∃ w : S → ℤ, e • (M *ᵥ Pi.single j 1) = submatrix_cols M S *ᵥ w := by
  by_cases hj : j ∈ S
  · refine ⟨1, one_ne_zero, Pi.single ⟨j, hj⟩ 1, ?_⟩
    rw [one_smul, ← mat_vec_mul_submatrix, extend_single S hj]
  · exact dep_col_in_span hS (hmax j hj)

def bilinear_form_matrix (M : Matrix R C ℤ) (S : Finset C) : Matrix S S ℤ := (submatrix_cols M S)ᵀ * submatrix_cols M S

theorem gram_det_nonzero_of_indep {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S) : (bilinear_form_matrix M S).det ≠ 0 :=
    by
  classical
  intro h0
  obtain ⟨y, hy, ih_result_4⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hy
  have h_deriv_approx : submatrix_cols M S *ᵥ y = 0 := by
    have h2 : (submatrix_cols M S *ᵥ y) ⬝ᵥ (submatrix_cols M S *ᵥ y) = 0 := by
      calc (submatrix_cols M S *ᵥ y) ⬝ᵥ (submatrix_cols M S *ᵥ y) = y ⬝ᵥ ((submatrix_cols M S)ᵀ *ᵥ (submatrix_cols M S *ᵥ y)) := by
            rw [dotProduct_mulVec y (submatrix_cols M S)ᵀ, vecMul_transpose]
        _ = y ⬝ᵥ (bilinear_form_matrix M S *ᵥ y) := by rw [bilinear_form_matrix, mulVec_mulVec]
        _ = 0 := by rw [ih_result_4, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp h2
  have h3 := hS (embedding_difference_extension S y) (fun c hc => extend_by_zero_outside S y hc)
    (by rw [mat_vec_mul_submatrix]; exact h_deriv_approx)
  funext c
  simpa [extend_coe_x] using congrFun h3 c

def is_proved (M : Matrix R C ℤ) (S : Finset C) (j : C) : C → ℤ :=
  (bilinear_form_matrix M S).det • Pi.single j 1 -
    embedding_difference_extension S ((bilinear_form_matrix M S).adjugate *ᵥ ((submatrix_cols M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)))

theorem kernel_vector_is_kernel {M : Matrix R C ℤ} {S : Finset C} {j : C} {e : ℤ} (he : e ≠ 0) {w : S → ℤ}
    (hw : e • (M *ᵥ Pi.single j 1) = submatrix_cols M S *ᵥ w) : M *ᵥ is_proved M S j = 0 := by
  have h : e • (M *ᵥ is_proved M S j) = 0 := by
    calc e • (M *ᵥ is_proved M S j)
        = (bilinear_form_matrix M S).det • (e • (M *ᵥ Pi.single j 1)) - submatrix_cols M S *ᵥ ((bilinear_form_matrix M S).adjugate *ᵥ
            ((submatrix_cols M S)ᵀ *ᵥ (e • (M *ᵥ Pi.single j 1)))) := by
          simp only [is_proved, mulVec_sub, mulVec_smul, mat_vec_mul_submatrix, smul_sub]
          rw [smul_comm]
      _ = (bilinear_form_matrix M S).det • (submatrix_cols M S *ᵥ w) - submatrix_cols M S *ᵥ (((bilinear_form_matrix M S).adjugate * bilinear_form_matrix M S) *ᵥ
          w) := by
          rw [hw, bilinear_form_matrix, mulVec_mulVec w (submatrix_cols M S)ᵀ (submatrix_cols M S),
            mulVec_mulVec w ((submatrix_cols M S)ᵀ * submatrix_cols M S).adjugate ((submatrix_cols M S)ᵀ * submatrix_cols M S)]
      _ = 0 := by rw [adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul, sub_self]
  exact (smul_eq_zero.mp h).resolve_left he

theorem kernel_span_from_maximal_indep {M : Matrix R C ℤ} {S : Finset C} (hS : Indep M S)
    (hmax : ∀ j ∉ S, ¬ Indep M (insert j S)) (Λ : Type) [CommRing Λ]
    (hd : IsUnit (((bilinear_form_matrix M S).det : ℤ) : Λ)) (x : C → Λ) (hx : M.map (Int.castRingHom Λ) *ᵥ x = 0) :
    ∃ a : C → Λ, x = ∑ j, a j • fun c => (is_proved M S j c : Λ) := by
  classical
  set f := Int.castRingHom Λ
  set d := (bilinear_form_matrix M S).det
  set b : C → Λ := fun j => if j ∈ S then 0 else x j
  set y : C → Λ := (d : Λ) • x - ∑ j, b j • fun c => (is_proved M S j c : Λ) with h_y_def_2
  have hoff : ∀ c ∉ S, y c = 0 := by
    intro c hc
    have h_basis_ext : ∀ j, (is_proved M S j c : Λ) = if j = c then (d : Λ) else 0 := by
      intro j
      simp only [is_proved, Pi.sub_apply, Pi.smul_apply, extend_by_zero_outside _ _ hc, sub_zero,
          smul_eq_mul,
        Pi.single_apply]
      by_cases hjc : j = c
      · subst hjc; simp [d]
      · simp [hjc, Ne.symm hjc]
    simp only [h_y_def_2, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h_basis_ext, mul_ite,
        mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, b, hc, ite_false]
    ring
  have y_is_n_smul_x : M.map f *ᵥ y = 0 := by
    have boolean_component_weight : ∀ j, M.map f *ᵥ (fun c => (is_proved M S j c : Λ)) = 0 := by
      intro j
      funext r
      have := RingHom.map_mulVec f M (is_proved M S j) r
      obtain ⟨e, he, w, hw⟩ := all_cols_in_span hS hmax j
      rw [kernel_vector_is_kernel he hw] at this
      simpa [f, Function.comp_def] using this.symm
    rw [h_y_def_2, mulVec_sub, mulVec_smul, hx, smul_zero, mulVec_sum]
    simp [mulVec_smul, boolean_component_weight]
  have hyS : y = embedding_difference_extension S (fun c : S => y c) := by
    funext c
    by_cases hc : c ∈ S
    · simp [embedding_difference_extension, hc]
    · rw [hoff c hc, extend_by_zero_outside _ _ hc]
  have hP : submatrix_cols (M.map f) S *ᵥ (fun c : S => y c) = 0 := by rw [← mat_vec_mul_submatrix, ← hyS, y_is_n_smul_x]
  have hG : (bilinear_form_matrix M S).map f = (submatrix_cols (M.map f) S)ᵀ * submatrix_cols (M.map f) S := by
    rw [bilinear_form_matrix, Matrix.map_mul, transpose_map]; rfl
  have det_bound_divisibility : ((bilinear_form_matrix M S).map f).det = f d := by rw [RingHom.map_det]; rfl
  have hy0 : (fun c : S => y c) = 0 := by
    have h1 : ((bilinear_form_matrix M S).map f).adjugate *ᵥ (((bilinear_form_matrix M S).map f) *ᵥ (fun c : S => y c)) = 0 := by
      rw [hG, ← mulVec_mulVec, hP, mulVec_zero, mulVec_zero]
    rw [mulVec_mulVec, adjugate_mul, det_bound_divisibility, smul_mulVec, one_mulVec] at h1
    have hfd : IsUnit (f d) := by simpa [f] using hd
    exact hfd.smul_eq_zero.mp h1
  have hy : y = 0 := by
    rw [hyS, hy0]
    funext c
    simp [embedding_difference_extension]
  obtain ⟨u, hu⟩ := hd
  refine ⟨fun j => (↑u⁻¹ : Λ) * b j, ?_⟩
  have hxd : (d : Λ) • x = ∑ j, b j • fun c => (is_proved M S j c : Λ) := by
    rw [← sub_eq_zero, ← h_y_def_2]; exact hy
  calc x = (↑u⁻¹ : Λ) • ((d : Λ) • x) := by rw [smul_smul, ← hu, Units.inv_mul, one_smul]
    _ = _ := by rw [hxd, Finset.smul_sum]; simp [smul_smul]

def bound (R C : Type) [Fintype R] [Fintype C] (H : ℤ) : ℤ :=
  ((Fintype.card C + 1)! : ℤ) * ((Fintype.card R : ℤ) * (H * H) + 1) ^ (Fintype.card C + 1)

omit [DecidableEq C] in
theorem sum_product_bound_integer_matrix_independence {T : Type} [Fintype T] (f g : T → ℤ) {a b : ℤ} (hf : ∀ t, |f t| ≤ a)
    (hg : ∀ t, |g t| ≤ b) : |∑ t, f t * g t| ≤ Fintype.card T * (a * b) := by
  calc |∑ t, f t * g t| ≤ ∑ t, |f t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : T, a * b := Finset.sum_le_sum fun t _ => by
        rw [abs_mul]; exact mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    _ = _ := by simp

theorem gram_and_kernel_bound {M : Matrix R C ℤ} {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) (S : Finset C) :
    |(bilinear_form_matrix M S).det| ≤ bound R C H ∧ ∀ j c, |is_proved M S j c| ≤ bound R C H := by
  classical
  set Y : ℤ := (Fintype.card R : ℤ) * (H * H) + 1 with hY
  have h_r_bound_le_qy : 1 ≤ Y := by
    have h1 := mul_self_nonneg H
    have h2 : (0 : ℤ) ≤ Fintype.card R := by positivity
    nlinarith
  have gram_det_result : ∀ i j, |bilinear_form_matrix M S i j| ≤ Y := by
    intro i j
    have := sum_product_bound_integer_matrix_independence (fun r => M r i) (fun r => M r j) (fun r => hM r i) (fun r => hM r j)
    simp only [bilinear_form_matrix, mul_apply, transpose_apply, submatrix_cols, submatrix_apply, id]
    linarith
  set s := S.card with hs
  set A : ℤ := (s ! : ℤ) * Y ^ s with hA
  have h_poly_coeff_nonneg : 0 ≤ A := by positivity
  have det_bound_divisibility : |(bilinear_form_matrix M S).det| ≤ A := by
    have := det_le (abv := AbsoluteValue.abs) gram_det_result
    simpa [A, nsmul_eq_mul] using this
  have hadj : ∀ i k, |(bilinear_form_matrix M S).adjugate i k| ≤ A := by
    intro i k
    have he : ∀ a b, |(bilinear_form_matrix M S).updateRow k (Pi.single i 1) a b| ≤ Y := by
      intro a b
      rw [updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs <;> simp <;> linarith
      · exact gram_det_result a b
    have := det_le (abv := AbsoluteValue.abs) he
    rw [adjugate_apply]
    simpa [A, nsmul_eq_mul] using this
  have hq : ∀ j (c : S), |((submatrix_cols M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1)) c| ≤ Y := by
    intro j c
    have := sum_product_bound_integer_matrix_independence (fun r => M r c) (fun r => M r j) (fun r => hM r c) (fun r => hM r j)
    rw [mulVec_single_one]
    simp only [mulVec, dotProduct, transpose_apply, submatrix_cols, submatrix_apply, id, Matrix.col_apply]
    linarith
  have hu : ∀ j (c : S),
      |((bilinear_form_matrix M S).adjugate *ᵥ ((submatrix_cols M S)ᵀ *ᵥ (M *ᵥ Pi.single j 1))) c| ≤ s * (A * Y) := by
    intro j c
    simpa [mulVec, dotProduct] using sum_product_bound_integer_matrix_independence _ _ (fun k => hadj c k) (fun k => hq j k)
  have group_morphism_eq_of_hom_eq : ∀ (y : S → ℤ) (c : C), (∀ k, |y k| ≤ s * (A * Y)) → |embedding_difference_extension S y c| ≤ s * (A * Y) := by
    intro y c hy
    by_cases hc : c ∈ S
    · simpa [embedding_difference_extension, hc] using hy ⟨c, hc⟩
    · rw [extend_by_zero_outside _ _ hc, abs_zero]; positivity
  have h_basis_ext : ∀ j c, |is_proved M S j c| ≤ A + s * (A * Y) := by
    intro j c
    simp only [is_proved, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : |(bilinear_form_matrix M S).det * (Pi.single j (1 : ℤ) : C → ℤ) c| ≤ A := by
      have h0 : |((Pi.single j (1 : ℤ) : C → ℤ) c)| ≤ 1 := by
        rw [Pi.single_apply]; split_ifs <;> simp
      rw [abs_mul]
      nlinarith [abs_nonneg ((bilinear_form_matrix M S).det), abs_nonneg ((Pi.single j (1 : ℤ) : C → ℤ) c)]
    exact (abs_sub _ _).trans (add_le_add h1 (group_morphism_eq_of_hom_eq _ c (hu j)))
  have hsn : s ≤ Fintype.card C := by
    rw [hs]; exact Finset.card_le_univ S
  have v_le_bound_expr : A + s * (A * Y) ≤ bound R C H := by
    have h1 : A + s * (A * Y) ≤ ((s + 1)! : ℤ) * Y ^ (s + 1) := by
      have : ((s + 1)! : ℤ) * Y ^ (s + 1) = (s + 1) * (A * Y) := by
        rw [hA, Nat.factorial_succ, pow_succ]; push_cast; ring
      rw [this]
      nlinarith [mul_nonneg h_poly_coeff_nonneg (sub_nonneg.mpr h_r_bound_le_qy)]
    have h2 : ((s + 1)! : ℤ) * Y ^ (s + 1) ≤ bound R C H := by
      unfold bound
      rw [← hY]
      apply mul_le_mul
      · exact_mod_cast Nat.factorial_le (by omega)
      · exact pow_le_pow_right₀ h_r_bound_le_qy (by omega)
      · positivity
      · positivity
    linarith
  have hsA : 0 ≤ (s : ℤ) * (A * Y) := by positivity
  exact ⟨det_bound_divisibility.trans (by linarith), fun j c => (h_basis_ext j c).trans v_le_bound_expr⟩

omit [DecidableEq C] in
theorem integral_kernel_decomposition (M : Matrix R C ℤ) {H : ℤ} (hM : ∀ r c, |M r c| ≤ H) :
    ∃ (d : ℤ) (v : C → C → ℤ), d ≠ 0 ∧ |d| ≤ bound R C H ∧ (∀ j c, |v j c| ≤ bound R C H) ∧
      (∀ j, M *ᵥ v j = 0) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((d : ℤ) : Λ) → ∀ x : C → Λ,
        M.map (Int.castRingHom Λ) *ᵥ x = 0 → ∃ a : C → Λ, x = ∑ j, a j • fun c => (v j c : Λ) := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_maximal_indep M
  obtain ⟨hd, boolean_component_weight⟩ := gram_and_kernel_bound hM S
  refine ⟨(bilinear_form_matrix M S).det, is_proved M S, gram_det_nonzero_of_indep hS, hd, boolean_component_weight, fun j => ?_,
    fun Λ _ hu x hx => kernel_span_from_maximal_indep hS hmax Λ hu x hx⟩
  obtain ⟨e, he, w, hw⟩ := all_cols_in_span hS hmax j
  exact kernel_vector_is_kernel he hw


end bounded_height_framework.bounded_integral_presentation.integer_matrix_independence
