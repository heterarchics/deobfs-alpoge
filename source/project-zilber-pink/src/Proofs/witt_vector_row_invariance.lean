import Proofs.fiber_degree_bound_chain

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace witt_matrix_row_combination_invariance

variable {p : ℕ} [Fact p.Prime]

def witt_vector_matrix_row_combination {A : Type} (a b c d : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) : Matrix Bool A (witt_vector_over_Zp p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem row_combination_special_case {A : Type} (t : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) :
    matrix_row_swap t w = witt_vector_matrix_row_combination 1 t 0 1 w := by
  funext α l
  cases α <;> simp [matrix_row_swap, matrix_sum_elim_construction, witt_vector_matrix_row_combination]

theorem row_combination_preserves_invertibility {A : Type} {w : Matrix Bool A (witt_vector_over_Zp p)} (hw : matrix_factorization_of_submodule w) {a b c d : witt_vector_over_Zp p}
    (h : IsUnit (a * d - b * c)) : matrix_factorization_of_submodule (witt_vector_matrix_row_combination a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.positive_valuation_set p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold matrix_factorization_of_submodule at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, witt_vector_matrix_row_combination, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have matrix_right_inverse := key true
  have matrix_left_inverse := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at matrix_right_inverse matrix_left_inverse
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * matrix_left_inverse - c.coeff 0 * matrix_right_inverse
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * matrix_right_inverse - b.coeff 0 * matrix_left_inverse
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {ξ : encoding_function_type W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → saturation_set → ZMod (p ^ n)}

theorem row_update_invariance_witt_matrix_row_combination_invariance (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {M M' : Matrix Bool A (witt_vector_over_Zp p)}
    (hM : matrix_factorization_of_submodule M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : witt_vector_over_Zp p) (hαγ : α ≠ γ)
    (h_pos_zero_two : ∀ m, tag_of (fun i => a (α, i)) m ≤ tag_of (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.apply_equiv_x Z M a α γ 0 χ hαγ one_point_weighted_sum_probabilistic_independence_bounds hM (fun m => by simpa using h_pos_zero_two m)
  simpa only [pow_zero, one_mul] using this.symm

theorem scalar_row_multiplication_invariance (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {M M' : Matrix Bool A (witt_vector_over_Zp p)}
    (hM : matrix_factorization_of_submodule M) (a : Bool × Fin n → ℝ≥0) (u : Bool → witt_vector_over_Zp p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u one_point_weighted_sum_probabilistic_independence_bounds hM hu

theorem norm_inequality_true_false (j : Fin n) (m : ℕ) :
    tag_of (fun i => indicator_pair_function j (true, i)) m ≤ tag_of (fun i => indicator_pair_function j (false, i)) m := by
  have hr : tag_of (fun i => indicator_pair_function j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold tag_of indicator_pair_function
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold tag_of indicator_pair_function
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem row_swap_invariance_single (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {w : Matrix Bool A (witt_vector_over_Zp p)}
    (hw : matrix_factorization_of_submodule w) (j : Fin n) {N N' : witt_vector_over_Zp p} (h : IsUnit (N' - N)) :
    ξ Z (matrix_row_swap N w) (indicator_pair_function j) = ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (indicator_pair_function j) := by
  set χ : witt_vector_over_Zp p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have h_chi_2 : IsUnit χ := h.unit⁻¹.isUnit
  rw [row_combination_special_case]
  calc ξ Z (witt_vector_matrix_row_combination 1 N 0 1 w) (indicator_pair_function j) = ξ Z (witt_vector_matrix_row_combination 1 N χ (χ * N') w) (indicator_pair_function j) :=
        row_update_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 0 1 w) hξ one_point_weighted_sum_probabilistic_independence_bounds (row_combination_preserves_invertibility hw (by simp)) _ true false χ (by decide)
          (norm_inequality_true_false j) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (indicator_pair_function j) :=
        scalar_row_multiplication_invariance (M := witt_vector_matrix_row_combination 1 N 1 N' w) hξ one_point_weighted_sum_probabilistic_independence_bounds (row_combination_preserves_invertibility hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [h_chi_2])
          (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination]
            · simp [witt_vector_matrix_row_combination]
              ring)

theorem row_swap_symmetry_witt_matrix_row_combination_invariance_2 (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {w : Matrix Bool A (witt_vector_over_Zp p)}
    {N N' : witt_vector_over_Zp p} (hM : matrix_factorization_of_submodule (witt_vector_matrix_row_combination 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (witt_vector_matrix_row_combination 1 N' 1 N w) a = ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (witt_vector_matrix_row_combination 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩ (fun q => a (!q.1, q.2)) one_point_weighted_sum_probabilistic_independence_bounds hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (witt_vector_matrix_row_combination 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id = witt_vector_matrix_row_combination 1 N' 1 N w := by
    funext α l
    cases α <;> simp [witt_vector_matrix_row_combination]
  rw [hsub]
  congr 1
  funext q
  simp

theorem vector_sum_decomposition (j : Fin n) :
    (indicator_pair_function j + fun q => indicator_pair_function j (!q.1, q.2)) = two_weight_function j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [indicator_pair_function, two_weight_function, add_comm]

theorem row_combination_equals_scalar_invariance (hξ : encoding_properties ζ ξ κ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data (fun ω α => Z α ω)) {w : Matrix Bool A (witt_vector_over_Zp p)}
    (hw : matrix_factorization_of_submodule w) (j : Fin n) {N N' : witt_vector_over_Zp p} (h : IsUnit (N' - N)) (s : witt_vector_over_Zp p) :
    ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (two_weight_function j) = ξ Z (matrix_row_swap s w) (two_weight_function j) := by
  rw [row_combination_special_case]
  calc ξ Z (witt_vector_matrix_row_combination 1 N 1 N' w) (two_weight_function j) = ξ Z (witt_vector_matrix_row_combination 1 N 0 (N' - N) w) (two_weight_function j) :=
        row_update_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 1 N' w) hξ one_point_weighted_sum_probabilistic_independence_bounds (row_combination_preserves_invertibility hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (witt_vector_matrix_row_combination 1 N 0 1 w) (two_weight_function j) :=
        scalar_row_multiplication_invariance (M := witt_vector_matrix_row_combination 1 N 0 1 w) hξ one_point_weighted_sum_probabilistic_independence_bounds (row_combination_preserves_invertibility hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination]
            · simp [witt_vector_matrix_row_combination])
    _ = ξ Z (witt_vector_matrix_row_combination 1 s 0 1 w) (two_weight_function j) :=
        row_update_invariance_witt_matrix_row_combination_invariance (M := witt_vector_matrix_row_combination 1 N 0 1 w) hξ one_point_weighted_sum_probabilistic_independence_bounds (row_combination_preserves_invertibility hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply]
              ring
            · simp [witt_vector_matrix_row_combination, Matrix.updateRow_apply])

end witt_matrix_row_combination_invariance

open witt_matrix_row_combination_invariance in
theorem convolution_shift_property_instance : witt_matrix_row_combination_invariance := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s one_point_weighted_sum_probabilistic_independence_bounds hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : matrix_factorization_of_submodule (witt_vector_matrix_row_combination 1 N 1 N' w) := row_combination_preserves_invertibility hw (by convert h' using 1; ring)
  rw [row_swap_invariance_single hξ one_point_weighted_sum_probabilistic_independence_bounds hw j h', row_swap_invariance_single hξ one_point_weighted_sum_probabilistic_independence_bounds hw j h, row_swap_symmetry_witt_matrix_row_combination_invariance_2 hξ one_point_weighted_sum_probabilistic_independence_bounds hM, ← hξ.add Z _ _ _ one_point_weighted_sum_probabilistic_independence_bounds hM,
    vector_sum_decomposition, row_combination_equals_scalar_invariance hξ one_point_weighted_sum_probabilistic_independence_bounds hw j h' s]

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
