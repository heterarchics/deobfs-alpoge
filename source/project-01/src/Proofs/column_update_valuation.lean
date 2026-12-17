import Proofs.matrix_lattice_reduction
import Proofs.finite_place_log_valuation

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open NumberField bounded_height_framework_2.field_jacobian_criterion_main bounded_height_framework_2.field_jacobian_criterion_main.main_statement_part_one

namespace column_update_matrix_identities
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def column_update_matrix (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem update_col_mul_vec_entry (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l = (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem column_update_matrix_inverse {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * column_update_matrix i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => column_update_matrix i₀ e u k j) i = _
  rw [update_col_mul_vec_entry]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [column_update_matrix]
      field_simp
    · simp [column_update_matrix, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [column_update_matrix, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem order_determination_from_bounds {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (height_bounded_of_strict : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := finite_place_log_norm_positive_finite_place_product_formula w
  have mv_polynomial_family_pullback_morphism : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul mv_polynomial_family_pullback_morphism.ne' (by positivity), Real.log_zpow, log_valuation_equals_order_times_norm w hy, log_valuation_equals_order_times_norm w hu, height_bounded_of_strict] at a₁
  rw [Real.log_div (by positivity) mv_polynomial_family_pullback_morphism.ne', Real.log_zpow, log_valuation_equals_order_times_norm w hy, log_valuation_equals_order_times_norm w hu, height_bounded_of_strict] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem unit_valuation_equals_inverse_norm {w : FinitePlace F} {u : F} (hu : u ≠ 0) (height_bounded_of_strict : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have transform_neg_I_smul_composition : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := log_valuation_equals_order_times_norm w hu
  rw [height_bounded_of_strict, Int.cast_one, one_mul, finite_place_log_norm_finite_place_product_formula, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 transform_neg_I_smul_composition) h

end column_update_matrix_identities
open column_update_matrix_identities

theorem place_decomposition_implies_spanning : column_update_matrix_identities := by
  intro F ι _ _ _ _ K D W x J u infinite_place_coefficient_data κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, h_witness_10⟩, -, hS, huw, exp_nilpotent_intertiner, house_one_le_one_house_function_and_theta_polynomials⟩ := h₁ w
  have h_u0_le_u := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (h_witness_10 hk)
    obtain ⟨height_bounded_of_strict, hwe⟩ := house_one_le_one_house_function_and_theta_polynomials hk
    have hM := column_update_matrix_inverse he h_u0_le_u
    show (place_transition_matrix (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [place_transition_matrix, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v ratio_le_sum_cross => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [column_update_matrix, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact padic_norm_of_integer_bounded w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (column_update_matrix (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t (κ₁ w).i₀ := by
        intro l
        rw [← update_col_mul_vec_entry (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, unit_valuation_equals_inverse_norm h_u0_le_u height_bounded_of_strict, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (ratio_le_sum_cross _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          order_determination_from_bounds (hx l) h_u0_le_u height_bounded_of_strict (exp_nilpotent_intertiner l).1 (by simpa [hk] using (exp_nilpotent_intertiner l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact ratio_le_sum_cross l
  · have h1 : place_transition_matrix (κ₁ w) (u false) = 1 := by simp [place_transition_matrix, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v ratio_le_sum_cross => ⟨0, by simp, fun l => by simpa using ratio_le_sum_cross l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end bounded_height_framework_2.witt_vector_valuation_filtration
