import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

set_option linter.unusedSectionVars false
open Module Matrix galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def int_matrix_to_real_analytic_bounds_quadratic_forms {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast

def quadratic_form_eval_analytic_bounds_quadratic_forms {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ Y *ᵥ x

theorem int_to_real_preserves_mul {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) : int_matrix_to_real_analytic_bounds_quadratic_forms (U * W) = int_matrix_to_real_analytic_bounds_quadratic_forms U * int_matrix_to_real_analytic_bounds_quadratic_forms W := by
  ext i j
  simp [int_matrix_to_real_analytic_bounds_quadratic_forms, Matrix.mul_apply]

theorem quadratic_form_congruence_change_analytic_bounds_quadratic_forms {n : ℕ} (Y A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadratic_form_eval_analytic_bounds_quadratic_forms (Aᵀ * Y * A) x = quadratic_form_eval_analytic_bounds_quadratic_forms Y (A *ᵥ x) := by
  unfold quadratic_form_eval_analytic_bounds_quadratic_forms
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem quadratic_form_single_entry {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    quadratic_form_eval_analytic_bounds_quadratic_forms Y (Pi.single i 1) = Y i i := by
  simp [quadratic_form_eval_analytic_bounds_quadratic_forms]

def uniform_lower_bound_on_diagonal {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U → ∀ i, μ ≤ quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ Pi.single i 1)

def extend_matrix_block (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 s) fun i => Fin.cons 0 (W i))

theorem extend_matrix_preserves_unimodular (s : Fin g → ℤ) {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) : IsUnit (extend_matrix_block s W) := by
  rw [Matrix.isUnit_iff_isUnit_det] at w ⊢
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (extend_matrix_block s W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [extend_matrix_block]
  rw [e]
  simpa [extend_matrix_block] using w

theorem extend_matrix_mul_vector (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (a : ℝ) (y : Fin g → ℝ) :
    int_matrix_to_real_analytic_bounds_quadratic_forms (extend_matrix_block s W) *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ) =
      Fin.cons (a + (fun j => (s j : ℝ)) ⬝ᵥ y) (int_matrix_to_real_analytic_bounds_quadratic_forms W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [int_matrix_to_real_analytic_bounds_quadratic_forms, extend_matrix_block, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def first_row_normalized_analytic_bounds_quadratic_forms (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Fin g → ℝ := fun j => Y 0 j.succ / Y 0 0

def schur_complement_analytic_bounds_quadratic_forms (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Y.submatrix Fin.succ Fin.succ - Y 0 0 • Matrix.vecMulVec (first_row_normalized_analytic_bounds_quadratic_forms Y) (first_row_normalized_analytic_bounds_quadratic_forms Y)

theorem schur_complement_symmetric_analytic_bounds_quadratic_forms {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) : (schur_complement_analytic_bounds_quadratic_forms Y).IsSymm := by
  ext i j
  simp [schur_complement_analytic_bounds_quadratic_forms, Matrix.vecMulVec_apply, s.apply, mul_comm]

theorem quadratic_form_block_decomposition {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0) (a : ℝ)
    (y : Fin g → ℝ) : quadratic_form_eval_analytic_bounds_quadratic_forms Y (Fin.cons a y) = Y 0 0 * (a + first_row_normalized_analytic_bounds_quadratic_forms Y ⬝ᵥ y) ^ 2 + quadratic_form_eval_analytic_bounds_quadratic_forms (schur_complement_analytic_bounds_quadratic_forms Y) y := by
  have e₁ : quadratic_form_eval_analytic_bounds_quadratic_forms (schur_complement_analytic_bounds_quadratic_forms Y) y = quadratic_form_eval_analytic_bounds_quadratic_forms (Y.submatrix Fin.succ Fin.succ) y - Y 0 0 * (first_row_normalized_analytic_bounds_quadratic_forms Y ⬝ᵥ y) ^ 2 := by
    unfold quadratic_form_eval_analytic_bounds_quadratic_forms schur_complement_analytic_bounds_quadratic_forms
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      op_smul_eq_smul, dotProduct_smul, dotProduct_comm y (first_row_normalized_analytic_bounds_quadratic_forms Y)]
    simp only [smul_eq_mul]
    ring
  have e₂ : Y 0 0 * (first_row_normalized_analytic_bounds_quadratic_forms Y ⬝ᵥ y) = ∑ j, Y 0 j.succ * y j := by
    unfold dotProduct first_row_normalized_analytic_bounds_quadratic_forms
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₃ : quadratic_form_eval_analytic_bounds_quadratic_forms Y (Fin.cons a y) = Y 0 0 * a ^ 2 + 2 * a * (∑ j, Y 0 j.succ * y j) +
      quadratic_form_eval_analytic_bounds_quadratic_forms (Y.submatrix Fin.succ Fin.succ) y := by
    have : ∑ j, y j * (Y j.succ 0 * a) = a * ∑ j, Y 0 j.succ * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.apply 0 j.succ]
      ring
    simp only [quadratic_form_eval_analytic_bounds_quadratic_forms, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  rw [e₁, e₃, ← e₂]
  ring

theorem symmetric_matrix_reduction_step {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0)
    {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (t : Fin g → ℝ), IsUnit U ∧ (∀ j, |t j| ≤ 1 / 2) ∧
      ∀ a y, quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ)) =
        Y 0 0 * (a + t ⬝ᵥ y) ^ 2 + quadratic_form_eval_analytic_bounds_quadratic_forms (schur_complement_analytic_bounds_quadratic_forms Y) (int_matrix_to_real_analytic_bounds_quadratic_forms W *ᵥ y) := by
  refine ⟨extend_matrix_block (fun j => -round ((first_row_normalized_analytic_bounds_quadratic_forms Y ᵥ* int_matrix_to_real_analytic_bounds_quadratic_forms W) j)) W,
    (fun j => ((-round ((first_row_normalized_analytic_bounds_quadratic_forms Y ᵥ* int_matrix_to_real_analytic_bounds_quadratic_forms W) j) : ℤ) : ℝ)) + first_row_normalized_analytic_bounds_quadratic_forms Y ᵥ* int_matrix_to_real_analytic_bounds_quadratic_forms W, extend_matrix_preserves_unimodular _ w, fun j => ?_,
    fun a y => ?_⟩
  · have := abs_sub_round ((first_row_normalized_analytic_bounds_quadratic_forms Y ᵥ* int_matrix_to_real_analytic_bounds_quadratic_forms W) j)
    simpa [sub_eq_neg_add] using this
  · rw [extend_matrix_mul_vector, quadratic_form_block_decomposition s m, add_dotProduct, Matrix.dotProduct_mulVec, add_assoc]

theorem dot_product_squared_bound_analytic_bounds_quadratic_forms {t : Fin g → ℝ} (h : ∀ j, |t j| ≤ 1 / 2) (y : Fin g → ℝ) :
    (t ⬝ᵥ y) ^ 2 ≤ g / 4 * y ⬝ᵥ y := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t y
  have b : ∑ j, t j ^ 2 ≤ (g : ℝ) / 4 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h j
          nlinarith [abs_nonneg (t j), sq_abs (t j)]
      _ = g / 4 := by simp; ring
  have c : y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
  rw [c]
  exact a.trans (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem inductive_step_quadratic_form_bound (ih : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → uniform_lower_bound_on_diagonal Y μ →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ x))
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) {μ : ℝ} (p : 0 < μ) (h : uniform_lower_bound_on_diagonal Y μ)
    (a : μ ≤ Y 0 0) (b : Y 0 0 ≤ 2 * μ) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U ∧
      ∀ x, μ * x ⬝ᵥ x ≤ (g + 2) ^ (g + 1) * quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ x) := by
  have m : Y 0 0 ≠ 0 := (p.trans_le a).ne'
  have h' : uniform_lower_bound_on_diagonal (schur_complement_analytic_bounds_quadratic_forms Y) (μ / 2) := fun W w i => by
    obtain ⟨U, t, u, ht, e⟩ := symmetric_matrix_reduction_step s m w
    have k := h U u i.succ
    have : (Pi.single i.succ 1 : Fin (g + 1) → ℝ) = Fin.cons 0 (Pi.single i 1) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
    rw [this, e] at k
    simp only [dotProduct_single, zero_add, mul_one] at k
    have t2 : t i ^ 2 ≤ 1 / 4 := by
      have := ht i
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (p.trans_le a).le]
  obtain ⟨W, w, k⟩ := ih _ (schur_complement_symmetric_analytic_bounds_quadratic_forms s) _ (half_pos p) h'
  obtain ⟨U, t, u, ht, e⟩ := symmetric_matrix_reduction_step s m w
  refine ⟨U, u, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, e]
  generalize x 0 = c
  generalize Fin.tail x = y
  have d : (Fin.cons c y : Fin (g + 1) → ℝ) ⬝ᵥ Fin.cons c y = c ^ 2 + y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [d]
  have k := k y
  have cs := dot_product_squared_bound_analytic_bounds_quadratic_forms ht y
  have residual_vector : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have g_at_base : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have C1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  have main_rank_bound : ((g : ℝ) + 1) ^ g ≤ (g + 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
  generalize quadratic_form_eval_analytic_bounds_quadratic_forms (schur_complement_analytic_bounds_quadratic_forms Y) (int_matrix_to_real_analytic_bounds_quadratic_forms W *ᵥ y) = q at k ⊢
  generalize y ⬝ᵥ y = n at *
  generalize t ⬝ᵥ y = z at *
  have q0 : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos C1) (not_le.1 hq)
    nlinarith [mul_nonneg (half_pos p).le residual_vector]
  have A : c ^ 2 ≤ 2 * (c + z) ^ 2 + g / 2 * n := by nlinarith [sq_nonneg (c + 2 * z)]
  have B : μ * (c + z) ^ 2 ≤ Y 0 0 * (c + z) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have e_base_sequence : 0 ≤ Y 0 0 * (c + z) ^ 2 := mul_nonneg (p.trans_le a).le (sq_nonneg _)
  have D : μ / 2 * n ≤ (g + 2) ^ g * q := k.trans (mul_le_mul_of_nonneg_right main_rank_bound q0)
  have D' := mul_le_mul_of_nonneg_left D (by linarith : (0 : ℝ) ≤ g + 2)
  have E : (2 : ℝ) ≤ (g + 2) ^ g * (g + 2) := by nlinarith
  have E' := mul_le_mul_of_nonneg_right E e_base_sequence
  have A' := mul_le_mul_of_nonneg_left A p.le
  rw [pow_succ ((g : ℝ) + 2)]
  nlinarith

theorem quadratic_form_bound_by_dimension (g : ℕ) : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → uniform_lower_bound_on_diagonal Y μ →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ x) := by
  induction g with
  | zero => exact fun Y _ μ _ _ => ⟨1, isUnit_one, fun x => by simp [quadratic_form_eval_analytic_bounds_quadratic_forms, dotProduct]⟩
  | succ g ih =>
    intro Y s μ p h
    let S : Set ℝ := {v | ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (i : _), IsUnit U ∧
      v = quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ Pi.single i 1)}
    have ne : S.Nonempty := ⟨_, 1, 0, isUnit_one, rfl⟩
    have lb : ∀ v ∈ S, μ ≤ v := by
      rintro _ ⟨U, i, u, rfl⟩
      exact h U u i
    have l : μ ≤ sInf S := le_csInf ne lb
    have h₀ : uniform_lower_bound_on_diagonal Y (sInf S) := fun U u i => csInf_le ⟨μ, lb⟩ ⟨U, i, u, rfl⟩
    obtain ⟨_, ⟨U, i, u, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf S < 2 * sInf S)
    let U₁ := U.submatrix id (Equiv.swap 0 i)
    have u₁ : IsUnit U₁ := by
      rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
      rw [Matrix.det_permute']
      exact (Units.isUnit _).mul u
    have e : int_matrix_to_real_analytic_bounds_quadratic_forms U₁ *ᵥ Pi.single 0 1 = int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ Pi.single i 1 := by
      funext j
      simp [int_matrix_to_real_analytic_bounds_quadratic_forms, U₁]
    have e₀ : ((int_matrix_to_real_analytic_bounds_quadratic_forms U₁)ᵀ * Y * int_matrix_to_real_analytic_bounds_quadratic_forms U₁) 0 0 = quadratic_form_eval_analytic_bounds_quadratic_forms Y (int_matrix_to_real_analytic_bounds_quadratic_forms U *ᵥ Pi.single i 1) := by
      rw [← e, ← quadratic_form_congruence_change_analytic_bounds_quadratic_forms, quadratic_form_single_entry]
    have s₁ : ((int_matrix_to_real_analytic_bounds_quadratic_forms U₁)ᵀ * Y * int_matrix_to_real_analytic_bounds_quadratic_forms U₁).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
    have h₁ : uniform_lower_bound_on_diagonal ((int_matrix_to_real_analytic_bounds_quadratic_forms U₁)ᵀ * Y * int_matrix_to_real_analytic_bounds_quadratic_forms U₁) (sInf S) := fun W w j => by
      rw [quadratic_form_congruence_change_analytic_bounds_quadratic_forms, Matrix.mulVec_mulVec, ← int_to_real_preserves_mul]
      exact h₀ _ (u₁.mul w) j
    obtain ⟨W, w, k⟩ := inductive_step_quadratic_form_bound ih s₁ (p.trans_le l) h₁ (by rw [e₀]; exact h₀ U u i) (by rw [e₀]; exact lt.le)
    refine ⟨U₁ * W, u₁.mul w, fun x => ?_⟩
    have k := k x
    rw [quadratic_form_congruence_change_analytic_bounds_quadratic_forms, Matrix.mulVec_mulVec, ← int_to_real_preserves_mul] at k
    have x0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have c : ((g + 1 : ℕ) : ℝ) + 1 = g + 2 := by push_cast; ring
    rw [c]
    exact (mul_le_mul_of_nonneg_right l x0).trans k

theorem quadratic_form_bound_diagonal_condition (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (s : Y.IsSymm) (μ : ℝ) (m : 0 < μ)
    (h : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U → ∀ i,
      μ ≤ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) i i) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x : Fin g → ℝ,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * x ⬝ᵥ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) *ᵥ x := by
  obtain ⟨U, u, k⟩ := quadratic_form_bound_by_dimension g Y s μ m fun U u i => by
    rw [← quadratic_form_congruence_change_analytic_bounds_quadratic_forms, quadratic_form_single_entry]
    exact h U u i
  refine ⟨U, u, fun x => ?_⟩
  have k := k x
  rw [← quadratic_form_congruence_change_analytic_bounds_quadratic_forms] at k
  exact k

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
