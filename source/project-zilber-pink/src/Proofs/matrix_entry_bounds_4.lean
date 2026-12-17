import Mathlib
import Proofs.theta_series_modular
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex

private lemma matrix_product_entry_bound_matrix_quadratic_form_bounds_3 {n : Type} [Fintype n] {A B : Matrix n n ℝ} {a b : ℝ}
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = Fintype.card n * (a * b) := by simp

private lemma inverse_matrix_entry_bound_symmetric_matrix_foundation {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : IsUnit Y.det) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ Y *ᵥ m)) (i j : Fin g) : |Y⁻¹ i j| ≤ X := by
  set w : Fin g → ℝ := fun k => Y⁻¹ k j with h_w_def
  have hw : Y *ᵥ w = Pi.single j 1 := by
    ext k
    have hk := congrFun (congrFun (mul_nonsing_inv Y hY) k) j
    simp only [mul_apply, one_apply] at hk
    simp only [mulVec, dotProduct, h_w_def, hk, Pi.single_apply]
  have h1 := h w
  rw [hw, dotProduct_single, mul_one] at h1
  have hsq : ∀ k, w k ^ 2 ≤ w ⬝ᵥ w := fun k => by
    have := Finset.single_le_sum (f := fun l => w l * w l) (fun l _ => mul_self_nonneg (w l))
      (Finset.mem_univ k)
    simpa [dotProduct, sq] using this
  have hj : w j ≤ X := by nlinarith [hsq j]
  have hi : w i ^ 2 ≤ X ^ 2 := by nlinarith [hsq i, hsq j]
  exact abs_le_of_sq_le_sq' hi hX |> fun h => abs_le.mpr h

private lemma extended_matrix_entry_bound {g : ℕ} {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) {X : ℝ} (hX : 1 ≤ X)
    (h_p_divides : ∀ i j, ‖τ i j‖ ≤ X) (group_convolution_form : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ τ.map im *ᵥ m))
    (a b : Fin g ⊕ Fin g) : |to_real_block_matrix τ a b| ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 := by
  have hY : (τ.map im).PosDef := hτ.2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_log_height_nonneg_3 : 0 ≤ X := by linarith
  have tau_im_bound : ∀ i j, |τ.map im i j| ≤ X := fun i j => (abs_im_le_norm _).trans (h_p_divides i j)
  have r_expression : ∀ i j, |τ.map re i j| ≤ X := fun i j => (abs_re_le_norm _).trans (h_p_divides i j)
  have h_diag_nonneg : ∀ i j, |(τ.map im)⁻¹ i j| ≤ X :=
    inverse_matrix_entry_bound_symmetric_matrix_foundation ((isUnit_iff_isUnit_det _).mp hY.isUnit) h_log_height_nonneg_3 group_convolution_form
  have h_matrix_bound := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 r_expression h_diag_nonneg
  have h_matrix_entry_bound := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 h_diag_nonneg r_expression
  have h_matrix_product_bound := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 h_matrix_bound r_expression
  simp only [Fintype.card_fin] at h_matrix_bound h_matrix_entry_bound h_matrix_product_bound
  have x_sq_le_cube : X * X ≤ X ^ 3 := by nlinarith
  have x_le_x_cubed : X ≤ X ^ 3 := by nlinarith
  have e1 : (g : ℝ) * (X * X) ≤ g * X ^ 3 := mul_le_mul_of_nonneg_left x_sq_le_cube hg
  have e2 : 0 ≤ (g : ℝ) * X ^ 3 := by positivity
  have g_inverse_lipschitz : 0 ≤ (g : ℝ) ^ 2 * X ^ 3 := by positivity
  have hK : ((g : ℝ) + 1) ^ 2 * X ^ 3 = g ^ 2 * X ^ 3 + 2 * (g * X ^ 3) + X ^ 3 := by ring
  have eventually_property_c_at_top : (g : ℝ) * (g * (X * X) * X) = g ^ 2 * X ^ 3 := by ring
  rw [hK]
  rcases a with i | i <;> rcases b with j | j
  · simp only [to_real_block_matrix, fromBlocks_apply₁₁]
    linarith [h_matrix_bound i j]
  · simp only [to_real_block_matrix, fromBlocks_apply₁₂, Matrix.neg_apply, abs_neg, Matrix.add_apply]
    linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), tau_im_bound i j,
      h_matrix_product_bound i j]
  · simp only [to_real_block_matrix, fromBlocks_apply₂₁]
    linarith [h_diag_nonneg i j]
  · simp only [to_real_block_matrix, fromBlocks_apply₂₂, Matrix.neg_apply, abs_neg]
    linarith [h_matrix_entry_bound i j]

private lemma entry_bounded_by_total_sum {n : Type} [Fintype n] (A : Matrix n n ℝ) (i j : n) :
    |A i j| ≤ ∑ k, ∑ l, |A k l| :=
  (Finset.single_le_sum (f := fun l => |A i l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

private lemma linear_map_entrywise_bound {g : ℕ} (γ : multiplicative_submultiplicative g) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (K : matrix_over g ℝ) (B : ℝ), (∀ a b, |K a b| ≤ B) →
      ∀ a b, |conjugate_by_gamma_group_action_analytic_solution ℝ γ K a b| ≤ G * B := by
  refine ⟨(Fintype.card (Fin g ⊕ Fin g) : ℝ) ^ 2 *
      ((∑ k, ∑ l, |coord_is_special ℝ γ k l|) * ∑ k, ∑ l, |coord_is_special ℝ γ⁻¹ k l|), by positivity,
    fun K B hK a b => ?_⟩
  have h1 := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 (entry_bounded_by_total_sum (coord_is_special ℝ γ)) hK
  have h2 := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 h1 (entry_bounded_by_total_sum (coord_is_special ℝ γ⁻¹)) a b
  simp only [conjugate_by_gamma_group_action_analytic_solution]
  exact h2.trans_eq (by ring)

private lemma quadratic_form_upper_bound_symmetric_matrix_foundation {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} {X : ℝ}
    (hA : ∀ i j, |A i j| ≤ X) (m : Fin g → ℝ) : m ⬝ᵥ A *ᵥ m ≤ g * X * (m ⬝ᵥ m) := by
  have key : ∀ i j, m i * (A i j * m j) ≤ X * (m i ^ 2 + m j ^ 2) / 2 := by
    intro i j
    have h_log_height_nonneg_3 : 0 ≤ X := (abs_nonneg _).trans (hA i j)
    have h1 : |m i * (A i j * m j)| ≤ X * (|m i| * |m j|) := by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (m i), abs_nonneg (m j), hA i j,
        mul_nonneg (abs_nonneg (m i)) (abs_nonneg (m j))]
    have h2 : |m i| * |m j| ≤ (m i ^ 2 + m j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    calc m i * (A i j * m j) ≤ |m i * (A i j * m j)| := le_abs_self _
      _ ≤ X * (|m i| * |m j|) := h1
      _ ≤ X * ((m i ^ 2 + m j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 h_log_height_nonneg_3
      _ = X * (m i ^ 2 + m j ^ 2) / 2 := by ring
  calc m ⬝ᵥ A *ᵥ m = ∑ i, ∑ j, m i * (A i j * m j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, X * (m i ^ 2 + m j ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = g * X * (m ⬝ᵥ m) := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
        simp only [dotProduct, sq]
        ring

private lemma extended_matrix_norm_and_quadratic_bound {g : ℕ} {τ : triplet_structure g}
    (hτ : τ ∈ symm_implies g) {X : ℝ} (hX : 1 ≤ X) (left_kernel_of_one_minus_eps : ∀ a b, |to_real_block_matrix τ a b| ≤ X) :
    (∀ i j, ‖τ i j‖ ≤ ((g : ℝ) + 1) * X ^ 2) ∧
      ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ ((g : ℝ) + 1) * X ^ 2 * (m ⬝ᵥ τ.map im *ᵥ m) := by
  obtain ⟨hsymm, hY⟩ := hτ
  set Y := τ.map im with h_y_def_4
  set R := τ.map re with r_def
  have h_log_height_nonneg_3 : 0 ≤ X := zero_le_one.trans hX
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have differentiability_of_matrix_determinant : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have h_at_a_eq_y : Y⁻¹ * Y = 1 := nonsing_inv_mul Y differentiability_of_matrix_determinant
  have hA : (Y⁻¹).PosDef := hY.inv
  have hRs : Rᴴ = R := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [r_def, ← hsymm.apply i j]
  have h21 : ∀ i j, |Y⁻¹ i j| ≤ X := fun i j => by
    simpa [to_real_block_matrix, h_y_def_4, r_def] using left_kernel_of_one_minus_eps (Sum.inr i) (Sum.inl j)
  have h12 : ∀ i j, |(Y + R * Y⁻¹ * R) i j| ≤ X := fun i j => by
    have h := left_kernel_of_one_minus_eps (Sum.inl i) (Sum.inr j)
    simp [to_real_block_matrix] at h
    have e : (Y + R * Y⁻¹ * R) i j = -(-(R * Y⁻¹ * R) i j + -(τ i j).im) := by
      simp [Matrix.add_apply, h_y_def_4]
    rw [e, abs_neg]
    exact h
  have hd_one_one : ∀ i j, |(R * Y⁻¹) i j| ≤ X := fun i j => by
    simpa [to_real_block_matrix, h_y_def_4, r_def] using left_kernel_of_one_minus_eps (Sum.inl i) (Sum.inl j)
  have hdiag : ∀ i, Y i i ≤ X := fun i => by
    have h0 : 0 ≤ (R * Y⁻¹ * R) i i := by
      have := (hA.posSemidef.conjTranspose_mul_mul_same R).diag_nonneg (i := i)
      rwa [hRs] at this
    have := h12 i i
    rw [Matrix.add_apply] at this
    linarith [le_abs_self (Y i i + (R * Y⁻¹ * R) i i)]
  have h_y_bound_2 : ∀ i j, |Y i j| ≤ X := fun i j => by
    have hcs := hY.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
    simp only [star_trivial, mulVec_single_one, single_dotProduct, one_mul, col_apply] at hcs
    have hi := hdiag i
    have hj := hdiag j
    have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 < Y i i := hY.diag_pos
    have hj0 : 0 < Y j j := hY.diag_pos
    rw [abs_le]
    constructor <;> nlinarith
  have matrix_entry_bound : ∀ i j, |R i j| ≤ g * X ^ 2 := fun i j => by
    have hR : R = R * Y⁻¹ * Y := by rw [mul_assoc, h_at_a_eq_y, mul_one]
    rw [hR]
    have := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 hd_one_one h_y_bound_2 i j
    simpa [sq] using this
  refine ⟨fun i j => ?_, fun m => ?_⟩
  · calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := norm_le_abs_re_add_abs_im _
      _ = |R i j| + |Y i j| := rfl
      _ ≤ g * X ^ 2 + X := add_le_add (matrix_entry_bound i j) (h_y_bound_2 i j)
      _ ≤ ((g : ℝ) + 1) * X ^ 2 := by nlinarith
  · have hm := hA.star_dotProduct_mulVec_mul_le m (Y *ᵥ m)
    have e1 : Y⁻¹ *ᵥ (Y *ᵥ m) = m := by rw [mulVec_mulVec, h_at_a_eq_y, one_mulVec]
    simp only [star_trivial, e1] at hm
    rw [dotProduct_comm (Y *ᵥ m) m] at hm
    have hq : 0 ≤ m ⬝ᵥ Y *ᵥ m := by
      simpa using hY.posSemidef.dotProduct_mulVec_nonneg m
    have hb := quadratic_form_upper_bound_symmetric_matrix_foundation h21 m
    have hs : 0 ≤ m ⬝ᵥ m := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have h_idempotent_eq : X ≤ X ^ 2 := by nlinarith
    have hX2 : (g : ℝ) * X ≤ ((g : ℝ) + 1) * X ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left h_idempotent_eq hg, sq_nonneg X]
    rcases hs.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h3 : m ⬝ᵥ m * (m ⬝ᵥ m) ≤ m ⬝ᵥ m * (g * X * (m ⬝ᵥ Y *ᵥ m)) := by
        calc m ⬝ᵥ m * (m ⬝ᵥ m) ≤ m ⬝ᵥ Y⁻¹ *ᵥ m * (m ⬝ᵥ Y *ᵥ m) := hm
          _ ≤ g * X * (m ⬝ᵥ m) * (m ⬝ᵥ Y *ᵥ m) := mul_le_mul_of_nonneg_right hb hq
          _ = m ⬝ᵥ m * (g * X * (m ⬝ᵥ Y *ᵥ m)) := by ring
      have h4 := le_of_mul_le_mul_left h3 hpos
      nlinarith

private lemma reduction_bound_under_condition (hJ2 : s_unit_equation_bound) {g : ℕ} {c : ℝ} (hc : 0 < c) {τ : triplet_structure g}
    (hτ : hermite_reduction_conditions c τ) : spectral_gap_data (restrict_upper τ) ((1 / 2 + 1 / c + 1 / c ^ 2) * (1 + sum_of_diagonal_imaginary_parts τ)) := by
  obtain ⟨hs, hdiag, hoff, vec_dot_prop, hasFDeriv_re_of_hasDerivAt⟩ := hτ
  have hT : ∀ k, (τ k k).im ≤ sum_of_diagonal_imaginary_parts τ := fun k =>
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (hdiag i))
      (Finset.mem_univ k)
  have valuation_subring_integral : 0 ≤ sum_of_diagonal_imaginary_parts τ := Finset.sum_nonneg fun i _ => hc.le.trans (hdiag i)
  have ha : 0 ≤ 1 / c := by positivity
  have hb : 0 ≤ 1 / c ^ 2 := by positivity
  have hK : 1 / c ^ 2 ≤ (1 / 2 + 1 / c + 1 / c ^ 2) * (1 + sum_of_diagonal_imaginary_parts τ) := by nlinarith
  refine ⟨fun p => ?_, fun m => ?_⟩
  · show ‖τ p.1.1 p.1.2‖ ≤ _
    have h1 := norm_le_abs_re_add_abs_im (τ p.1.1 p.1.2)
    have h2 := hasFDeriv_re_of_hasDerivAt p.1.1 p.1.2
    have h3 : |(τ p.1.1 p.1.2).im| ≤ sum_of_diagonal_imaginary_parts τ * (1 / c) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ hc, mul_comm]
      exact (hoff _ _).trans (hT _)
    nlinarith
  · rw [(hJ2 g).1 τ hs]
    set q := m ⬝ᵥ τ.map im *ᵥ m
    have hmm : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have pfaffian_as_determinant_of_submatrix : c * (m ⬝ᵥ m) ≤ ∑ i, (τ i i).im * m i ^ 2 := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (sub_nonneg.2 (hdiag i)) (sq_nonneg (m i))]
    have hq : c ^ 2 * (m ⬝ᵥ m) ≤ q := by
      have := vec_dot_prop m
      nlinarith
    have zero_character_bounded_denominator : 0 ≤ q := le_trans (by positivity) hq
    calc m ⬝ᵥ m = 1 / c ^ 2 * (c ^ 2 * (m ⬝ᵥ m)) := by field_simp
      _ ≤ 1 / c ^ 2 * q := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hK zero_character_bounded_denominator

private lemma sym_entry_norm_bound {g : ℕ} {v : upper_triangle_function g} {X : ℝ} (h : ∀ p, ‖v p‖ ≤ X) (i j : Fin g) :
    ‖sym v i j‖ ≤ X := by
  simp only [sym, of_apply]
  split_ifs <;> exact h _

theorem growth_height_from_hypotheses_wrapper : growth_height_from_hypotheses := by
  intro hJ2 modular_estimates_2 g
  refine ⟨fun γ => ?_, fun c hc => ⟨_, fun τ hτ => reduction_bound_under_condition hJ2 hc hτ⟩⟩
  obtain ⟨G, hG, normalized_cross_term⟩ := linear_map_entrywise_bound γ
  refine ⟨((g : ℝ) + 1) * ((G + 1) * ((g : ℝ) + 1) ^ 2) ^ 2, fun v boolean_component_weight X hX h_intro_97 => ?_⟩
  have hτ : sym v ∈ symm_implies g := boolean_component_weight
  have h_index_set_def : ∀ a b, |upper_to_real_block v a b| ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 :=
    extended_matrix_entry_bound hτ hX (sym_entry_norm_bound h_intro_97.1) h_intro_97.2
  set X' := (G + 1) * ((g : ℝ) + 1) ^ 2 * X ^ 3 with hX'
  have hk : 1 ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
      (one_le_pow₀ hX)
  have h_x_prime_ge_one : 1 ≤ X' := by rw [hX', mul_assoc]; nlinarith
  obtain ⟨-, hw, -, -⟩ := (hJ2 g).2.2.2 γ v boolean_component_weight
  have j_eq_formula : ∀ a b, |to_real_block_matrix (sym (extend_action γ v)) a b| ≤ X' := by
    intro a b
    have h := normalized_cross_term (upper_to_real_block v) _ h_index_set_def a b
    rw [← ((modular_estimates_2 g).2.2 γ).2 v boolean_component_weight] at h
    calc |to_real_block_matrix (sym (extend_action γ v)) a b| ≤ G * (((g : ℝ) + 1) ^ 2 * X ^ 3) := h
      _ ≤ X' := by rw [hX', mul_assoc]; nlinarith
  obtain ⟨h_p_divides, group_convolution_form⟩ := extended_matrix_norm_and_quadratic_bound hw h_x_prime_ge_one j_eq_formula
  refine ⟨fun p => ?_, fun m => (group_convolution_form m).trans_eq (by rw [hX']; ring)⟩
  have hp : extend_action γ v p = sym (extend_action γ v) p.1.1 p.1.2 := by simp only [sym, of_apply, p.2, dite_true]
  rw [hp]
  exact (h_p_divides _ _).trans_eq (by rw [hX']; ring)

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
