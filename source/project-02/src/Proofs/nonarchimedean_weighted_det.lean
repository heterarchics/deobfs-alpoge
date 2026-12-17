import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.weighted_submatrix_det_and_nonarchimedean_bound

open Matrix Finset
open scoped Classical

variable {k J : Type} {r : ℕ}

def weighted_submatrix_det_term [Field k] (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ) (p : Fin r → k) (x : (Fin r → J) × Fin r) : ℝ :=
  v ((A.submatrix id x.1).updateCol x.2 p).det * ∏ j ∈ univ.erase x.2, ω (x.1 j)

theorem sup_formula_ratio_decomposition [Field k] (v : k → ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ) (p : Fin r → k) :
    column_update_ratio v A ω p = (⨆ x, weighted_submatrix_det_term v A ω p x) / top_determinant_sup v A ω := rfl

theorem submatrix_update_col_eq_update_col (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h; simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

theorem norm_sum_le_sup [Field k] {v : AbsoluteValue k ℝ} (frame_derivative_formula : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → k)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (frame_derivative_formula _ _).trans (max_le (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi)))

end bounded_height_framework.scheme_height_bounds.binary_tree.weighted_submatrix_det_and_nonarchimedean_bound

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Matrix Finset weighted_submatrix_det_and_nonarchimedean_bound
open scoped Classical

theorem nonarchimedean_vinogradov_implies_value_group : statement_a_implies_c := by
  intro hrows k J _ _ r v A ω frame_derivative_formula hω
  choose h_omega_2 h_c_is_root using hω
  have h_orthogonal_nilpotent : ∀ j, 0 ≤ ω j := fun j => by rw [h_c_is_root j]; exact v.nonneg _
  obtain ⟨-, hR⟩ := hrows k J r A
  obtain ⟨-, hle, -, h_base_case_2, -⟩ := hR v ω h_orthogonal_nilpotent
  have hm : ∃ c, top_determinant_sup v A ω = v c := by
    rcases h_base_case_2 with ⟨σ, hσ⟩ | h0
    · refine ⟨(A.submatrix id σ).det * ∏ j, h_omega_2 (σ j), ?_⟩
      rw [hσ, map_mul, map_prod]
      simp only [h_c_is_root]
    · exact ⟨0, by rw [h0, map_zero]⟩
  refine ⟨hm, fun hpos p t ht => ?_⟩
  obtain ⟨m, alg_hom_result⟩ := hm
  constructor
  · intro h
    rcases isEmpty_or_nonempty ((Fin r → J) × Fin r) with he | kernel_nonzero
    · rw [sup_formula_ratio_decomposition, Real.iSup_of_isEmpty, zero_div]
      exact ht
    obtain ⟨⟨σ, i⟩, hx⟩ := exists_eq_ciSup_of_finite (f := weighted_submatrix_det_term v A ω p)
    set c : k := (∏ j ∈ univ.erase i, h_omega_2 (σ j)) / m with hc
    have hvc : v c = (∏ j ∈ univ.erase i, ω (σ j)) / top_determinant_sup v A ω := by
      rw [hc, map_div₀, map_prod, alg_hom_result]
      simp only [h_c_is_root]
    have key : ∀ y : Fin r → k, ∑ l, c * (A.submatrix id σ).adjugate i l * y l =
        c * ((A.submatrix id σ).updateCol i y).det := by
      intro y
      rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum]
      simp only [mul_assoc]
    have hn : norm_from_origin v A ω (fun l => c * (A.submatrix id σ).adjugate i l) ≤ 1 := by
      refine Real.iSup_le (fun j => ?_) zero_le_one
      rw [key (fun l => A l j), submatrix_update_col_eq_update_col, map_mul, hvc]
      have h1 := hle (Function.update σ i j)
      have h2 : ∏ l, ω (Function.update σ i j l) = ω j * ∏ l ∈ univ.erase i, ω (σ l) := by
        rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [h2] at h1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hpos]
      calc _ = v (A.submatrix id (Function.update σ i j)).det * (ω j * ∏ l ∈ univ.erase i, ω (σ l)) := by ring
        _ ≤ _ := h1
    have hb := h _ hn
    rw [key, map_mul, hvc] at hb
    rw [sup_formula_ratio_decomposition, ← hx, weighted_submatrix_det_term]
    calc _ = (∏ j ∈ univ.erase i, ω (σ j)) / top_determinant_sup v A ω * v ((A.submatrix id σ).updateCol i p).det := by ring
      _ ≤ t := hb
  · intro h a ha
    rcases h_base_case_2 with ⟨σ, hσ⟩ | h0
    swap
    · exact absurd h0 hpos.ne'
    set B := A.submatrix id σ with hB
    have det_bound_divisibility : B.det ≠ 0 := by
      intro h0
      rw [hσ, h0, map_zero, zero_mul] at hpos
      exact lt_irrefl _ hpos
    have h_val_lt_one_12 : 0 < v B.det := v.pos det_bound_divisibility
    have hsup : (⨆ x, weighted_submatrix_det_term v A ω p x) ≤ t * (v B.det * ∏ j, ω (σ j)) := by
      rw [sup_formula_ratio_decomposition, div_le_iff₀ hpos, hσ] at h
      exact h
    have hp : ∀ i, p i = (B.det)⁻¹ * ∑ l, B i l * B.cramer p l := by
      intro i
      have := congrFun (Matrix.mulVec_cramer B p) i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [this, inv_mul_cancel_left₀ det_bound_divisibility]
    have hsum : ∑ i, a i * p i = (B.det)⁻¹ * ∑ l, B.cramer p l * ∑ i, a i * A i (σ l) := by
      calc ∑ i, a i * p i = ∑ i, a i * ((B.det)⁻¹ * ∑ l, B i l * B.cramer p l) :=
            Finset.sum_congr rfl fun i _ => by rw [← hp i]
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
            simp only [hB, Matrix.submatrix_apply, id]
            ring
    have log_height_bound : ∀ l ∈ (univ : Finset (Fin r)), v (B.cramer p l * ∑ i, a i * A i (σ l)) ≤ t * v B.det := by
      intro l _
      have hP : ∏ j, ω (σ j) = ω (σ l) * ∏ j ∈ univ.erase l, ω (σ j) := (Finset.mul_prod_erase univ _ (mem_univ l)).symm
      have hq_inv : 0 < ∏ j ∈ univ.erase l, ω (σ j) := by
        have h3 : 0 < v B.det * ∏ j, ω (σ j) := hσ ▸ hpos
        rw [hP] at h3
        exact pos_of_mul_pos_right (pos_of_mul_pos_right h3 h_val_lt_one_12.le) (h_orthogonal_nilpotent _)
      have h1 : weighted_submatrix_det_term v A ω p (σ, l) ≤ t * (v B.det * ∏ j, ω (σ j)) :=
        (le_ciSup (Finite.bddAbove_range _) (σ, l)).trans hsup
      rw [weighted_submatrix_det_term, hP] at h1
      have h_coeff_eq_15 : v (B.updateCol l p).det ≤ t * v B.det * ω (σ l) := by
        refine le_of_mul_le_mul_right ?_ hq_inv
        calc _ ≤ _ := h1
          _ = _ := by ring
      have h2 : v (∑ i, a i * A i (σ l)) * ω (σ l) ≤ 1 :=
        (le_ciSup (Finite.bddAbove_range _) (σ l)).trans ha
      rw [map_mul, Matrix.cramer_apply]
      calc _ ≤ t * v B.det * ω (σ l) * v (∑ i, a i * A i (σ l)) := mul_le_mul_of_nonneg_right h_coeff_eq_15 (v.nonneg _)
        _ = t * v B.det * (v (∑ i, a i * A i (σ l)) * ω (σ l)) := by ring
        _ ≤ t * v B.det * 1 := mul_le_mul_of_nonneg_left h2 (mul_nonneg ht h_val_lt_one_12.le)
        _ = _ := mul_one _
    have hs := norm_sum_le_sup frame_derivative_formula univ _ (mul_nonneg ht h_val_lt_one_12.le) log_height_bound
    rw [hsum, map_mul, map_inv₀]
    calc _ ≤ (v B.det)⁻¹ * (t * v B.det) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr h_val_lt_one_12.le)
      _ = t := by field_simp

end bounded_height_framework.scheme_height_bounds.binary_tree
