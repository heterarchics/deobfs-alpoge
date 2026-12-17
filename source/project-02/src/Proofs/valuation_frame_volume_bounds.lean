import Proofs.submatrix_determinant_system
import Proofs.nonarchimedean_det_bound_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure

open Module reduced_basis_valuation binary_tree ultraproduct_transfer_framework matrix_step_function_data_structure Matrix

variable {k : Type} [Field k] {M r : ℕ} (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) (Fin M) k) {ω : Fin M → ℝ}

theorem matrix_vector_product_expansion_frame_volume_and_valuation_bounds (A' : Matrix (Fin r) (Fin M) k) (x : eventually_in_submodule r M) (j : Fin M) : submatrix_update_col_det A A' x j = ∑ l, submatrix_adjugate_row A x l * A' l j := by
  rw [submatrix_update_col_det, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

theorem color_count_exp_formula (x : eventually_in_submodule r M) : inverse_weighted_sup v A ω x = (norm_from_origin v A ω (submatrix_adjugate_row A x))⁻¹ := by simp only [inverse_weighted_sup, norm_from_origin, matrix_vector_product_expansion_frame_volume_and_valuation_bounds]

theorem valuation_linear_combination_bound_frame_volume_and_valuation_bounds (a : Fin r → k) (j : Fin M) : v (∑ i, a i * A i j) * ω j ≤ norm_from_origin v A ω a :=
  le_ciSup (f := fun j => v (∑ i, a i * A i j) * ω j) (Set.finite_range _).bddAbove j

theorem valuation_scaling_existence_frame_volume_and_valuation_bounds (hω : ∀ j, ∃ c, c ≠ 0 ∧ ω j = v c) (x : eventually_in_submodule r M) :
    ∃ c, inverse_weighted_sup v A ω x = v c ∧ ∀ j, v (∑ i, (c • submatrix_adjugate_row A x) i * A i j) * ω j ≤ 1 := by
  have : Nonempty (Fin M) := ⟨x.1 x.2⟩
  obtain ⟨j₀, h⟩ := exists_eq_ciSup_of_finite (f := fun j => v (∑ i, submatrix_adjugate_row A x i * A i j) * ω j)
  obtain ⟨c, -, hc⟩ := hω j₀
  have e : inverse_weighted_sup v A ω x = v ((∑ i, submatrix_adjugate_row A x i * A i j₀) * c)⁻¹ := by
    rw [color_count_exp_formula, norm_from_origin, ← h, hc, map_inv₀, map_mul]
  refine ⟨_, e, fun j => ?_⟩
  have h0 : 0 ≤ (norm_from_origin v A ω (submatrix_adjugate_row A x))⁻¹ := by rw [← color_count_exp_formula, e]; exact v.nonneg _
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, map_mul, ← e, color_count_exp_formula, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (valuation_linear_combination_bound_frame_volume_and_valuation_bounds v A _ j) h0).trans inv_mul_le_one

theorem divisor_equiv_exists (first_coord_increases : sigma_type_of_fin_pairs) (hω : ∀ j, 0 < ω j) (hA : LinearIndependent k A) : ∃ σ : Fin r → Fin M,
    (∀ i, 0 < inverse_weighted_sup v A ω (σ, i)) ∧ ∀ a : Fin r → k, ∃ c : Fin r → k, a = ∑ i, c i • submatrix_adjugate_row A (σ, i) ∧
      (norm_from_origin v A ω a ≤ 1 → ∀ i, v (c i) ≤ inverse_weighted_sup v A ω (σ, i)) := by
  obtain ⟨-, hle, -, hmax, hpos⟩ := (first_coord_increases k _ r A).2 v ω fun j => (hω j).le
  have hpos := hpos hA hω
  obtain ⟨σ, hσ⟩ := hmax.resolve_right hpos.ne'
  have hD : 0 < v (A.submatrix id σ).det := pos_of_mul_pos_left (hσ ▸ hpos) (Finset.prod_pos fun j _ => hω _).le
  have hd : (A.submatrix id σ).det ≠ 0 := v.pos_iff.mp hD
  have hn (i : Fin r) : norm_from_origin v A ω (submatrix_adjugate_row A (σ, i)) = v (A.submatrix id σ).det * ω (σ i) := by
    refine le_antisymm (Real.iSup_le (fun j => ?_) (mul_pos hD (hω _)).le) ?_
    · have h1 := hle (Function.update σ i j)
      have h2 : ∏ p, ω (Function.update σ i j p) = ω j * ∏ p ∈ Finset.univ.erase i, ω (σ p) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)])
      rw [h2, hσ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc] at h1
      rw [← matrix_vector_product_expansion_frame_volume_and_valuation_bounds, submatrix_update_col_det, nonarchimedean_det_bound_and_submatrix_update.submatrix_update_col_eq]
      exact le_of_mul_le_mul_right h1 (Finset.prod_pos fun j _ => hω _)
    · have := valuation_linear_combination_bound_frame_volume_and_valuation_bounds v A (ω := ω) (submatrix_adjugate_row A (σ, i)) (σ i)
      rwa [← matrix_vector_product_expansion_frame_volume_and_valuation_bounds, submatrix_update_col_det, nonarchimedean_det_bound_and_submatrix_update.submatrix_update_col_eq, Function.update_eq_self] at this
  refine ⟨σ, fun i => ?_, fun a => ⟨fun i => (∑ l, a l * A l (σ i)) / (A.submatrix id σ).det, ?_, fun ha i => ?_⟩⟩
  · rw [color_count_exp_formula, hn]
    exact inv_pos.mpr (mul_pos hD (hω _))
  · have : (a ᵥ* A.submatrix id σ) ᵥ* (A.submatrix id σ).adjugate = (A.submatrix id σ).det • a := by
      rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    funext l
    have := congrFun this l
    simp only [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, submatrix_apply, id] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, submatrix_adjugate_row, div_mul_eq_mul_div, ← Finset.sum_div, this]
    field_simp
  · rw [color_count_exp_formula, hn, map_div₀, div_le_iff₀ hD, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hD.ne', ← div_eq_mul_inv,
      le_div_iff₀ (hω _)]
    exact (valuation_linear_combination_bound_frame_volume_and_valuation_bounds v A a (σ i)).trans ha

theorem determinant_product_formula_frame_volume_and_valuation_bounds {T : Type} [Fintype T] (c : Matrix (Fin r) T k) (x : Matrix T (Fin r) k) :
    (c * x).det = ∑ a : Fin r → T, (∏ i, c i (a i)) * (x.submatrix a id).det := by
  have h : c * x = fun i => ∑ t, c i t • x t := by
    ext i j
    simp [mul_apply]
  rw [h]
  refine (detRowAlternating.toMultilinearMap.map_sum (fun i t => c i t • x t)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  exact detRowAlternating.toMultilinearMap.map_smul_univ (fun i => c i (a i)) fun i => x (a i)

theorem nonarchimedean_determinant_bound_frame_volume_and_valuation_bounds (frame_derivative_formula : IsNonarchimedean v) (hω : ∀ j, 0 < ω j) {T : Type} [Fintype T] (c : Matrix (Fin r) T k)
    (x : Matrix T (Fin M) k) (u : T → ℝ) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) (hc : ∀ i a, v (c i a) ≤ t * u a)
    (h : ∀ a : Fin r → T, top_determinant_sup v (x.submatrix a id) ω * ∏ i, u (a i) ≤ B) : top_determinant_sup v (c * x) ω ≤ t ^ r * B := by
  refine Real.iSup_le (fun σ => ?_) (by positivity)
  have hW : 0 < ∏ j, ω (σ j) := Finset.prod_pos fun j _ => hω _
  rw [← le_div_iff₀ hW, show (c * x).submatrix id σ = c * x.submatrix id σ from rfl, determinant_product_formula_frame_volume_and_valuation_bounds]
  refine nonarchimedean_det_bound_and_submatrix_update.norm_sum_le_sup frame_derivative_formula _ _ (by positivity) fun a _ => ?_
  have h1 : v (∏ i, c i (a i)) ≤ t ^ r * ∏ i, u (a i) := by
    rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => hc i _
  have h2 : v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j) ≤ top_determinant_sup v (x.submatrix a id) ω :=
    le_ciSup (f := fun σ : Fin r → Fin M => v ((x.submatrix a id).submatrix id σ).det * ∏ j, ω (σ j))
      (Set.finite_range _).bddAbove σ
  rw [le_div_iff₀ hW, map_mul, mul_assoc]
  refine (mul_le_mul h1 h2 (mul_nonneg (v.nonneg _) hW.le) ((v.nonneg _).trans h1)).trans ?_
  rw [mul_assoc, mul_comm (∏ i, u (a i))]
  exact mul_le_mul_of_nonneg_left (h a) (by positivity)

end bounded_height_framework.scheme_height_bounds.main_arithmetic_geometry_results.pairing_pattern_structure
