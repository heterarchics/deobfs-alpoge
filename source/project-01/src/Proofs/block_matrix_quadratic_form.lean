import Mathlib
import Proofs.quadratic_form_bounds_8
import Proofs.psd_matrix_bounds
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex

variable {g : ℕ}

private lemma inverse_block_decomposition (τ : valuation_ring_structure g) :
    neg_j_times_tau τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [neg_j_times_tau, cast_to_complex, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma block_matrix_sum_identity (τ : valuation_ring_structure g) :
    cast_to_complex τ + nil_list (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [cast_to_complex, nil_list, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma matrix_product_entry_bound_matrix_quadratic_form_bounds_3 {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma symm_matrix_dot_product_swap_matrix_quadratic_form_bounds {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma block_quadratic_form_expansion {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [symm_matrix_dot_product_swap_matrix_quadratic_form_bounds hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := symm_matrix_dot_product_swap_matrix_quadratic_form_bounds hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    symm_matrix_dot_product_swap_matrix_quadratic_form_bounds hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def constant_sum_bound_expr (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma constant_sum_bound_positivity {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < constant_sum_bound_expr g c c₁ ∧ c₁⁻¹ ≤ constant_sum_bound_expr g c c₁ ∧ g * c₁⁻¹ ≤ constant_sum_bound_expr g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ constant_sum_bound_expr g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ constant_sum_bound_expr g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ constant_sum_bound_expr g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ constant_sum_bound_expr g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ constant_sum_bound_expr g c c₁ ∧ 2 * c₁⁻¹ ≤ constant_sum_bound_expr g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ constant_sum_bound_expr g c c₁ := by
  have hu := inv_pos.2 hc₁
  have ratio_le_sum_cross := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have bound_on_bind_one_pow_height_bound_parameters : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have symplectic_action_implies_matrix_en : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have height_decrease_and_nor_bound_conclusion : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have relation_implies_algebraicity_lie_lattice_entry_bounds : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold constant_sum_bound_expr
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma matrix_entry_bounds_from_constraints {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_bound_92 : ∀ i j, c * |y i j| ≤ d i) (scaled_entry_bound : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have h_bound_w : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (scaled_entry_bound i k) (inv_pos.2 hc₁).le
  have h_w_bound : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (h_bound_w k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    matrix_product_entry_bound_matrix_quadratic_form_bounds_3 (fun k => hx i k) (fun k => h_w_bound k j)
  refine ⟨h_bound_w, h_w_bound, fun i j => ?_, hxW, fun i j => matrix_product_entry_bound_matrix_quadratic_form_bounds_3 (fun k => h_bound_w i k)
    (fun k => hx k j), fun i j => matrix_product_entry_bound_matrix_quadratic_form_bounds_3 (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (h_bound_92 i j) (inv_pos.2 hc).le

private lemma scaled_inequality_transitivity_matrix_quadratic_form_bounds {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma block_matrix_entry_bound_matrix_quadratic_form_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_bound_92 : ∀ i j, c * |y i j| ≤ d i) (scaled_entry_bound : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (constant_sum_bound_expr g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨r_nonneg, -, valuation_compat, valuation_compat_expansion, r_ge_four, -⟩ := constant_sum_bound_positivity (g := g) hc hc₁
  obtain ⟨h_bound_w, -, h_lift_6, hxW, hWx, h_sixth_component⟩ := matrix_entry_bounds_from_constraints hc hc₁ hx hd h_bound_92 scaled_entry_bound
  have moller_character_formula : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_val_lt_one_9 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have ratio_le_sum_cross := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact scaled_inequality_transitivity_matrix_quadratic_form_bounds r_nonneg (inv_pos.2 (moller_character_formula i)).le (h_bound_w i j) (constant_sum_bound_positivity hc hc₁).2.1
  · refine scaled_inequality_transitivity_matrix_quadratic_form_bounds r_nonneg (inv_pos.2 (moller_character_formula i)).le ((hWx i j).trans ?_) valuation_compat
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := moller_character_formula i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine scaled_inequality_transitivity_matrix_quadratic_form_bounds r_nonneg (moller_character_formula i).le ((hxW i j).trans ?_) valuation_compat_expansion
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_val_lt_one_9 i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine scaled_inequality_transitivity_matrix_quadratic_form_bounds r_nonneg (moller_character_formula i).le ((abs_add_le _ _).trans ?_) r_ge_four
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_val_lt_one_9 i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [h_lift_6 i j, h_sixth_component i j]

private lemma block_matrix_norm_bound_matrix_quadratic_form_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_bound_92 : ∀ i j, c * |y i j| ≤ d i) (scaled_entry_bound : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (constant_sum_bound_expr g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨r_nonneg, -, -, -, -, prop_preserved_equiv, valuation_compat_state_2, h_sum_bound_27, -⟩ := constant_sum_bound_positivity (g := g) hc hc₁
  obtain ⟨-, h_w_bound, -, hxW, hWx, h_sixth_component⟩ := matrix_entry_bounds_from_constraints hc hc₁ hx hd h_bound_92 scaled_entry_bound
  have key : ∀ X, X ≤ constant_sum_bound_expr g c c₁ → (constant_sum_bound_expr g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ r_nonneg, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have ratio_le_sum_cross := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((h_sixth_component i j).trans (by linarith))
  · exact key _ ((h_w_bound i j).trans prop_preserved_equiv)
  · have moller_character_formula : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma block_matrix_quadratic_form_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (h_exp_le_val : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (scale_step_degree : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (constant_sum_bound_expr g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨r_nonneg, -, -, -, -, -, -, -, h_r_le_8d, h_constant_sum_bound⟩ := constant_sum_bound_positivity (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [block_quadratic_form_expansion hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have cons_le_sum_pairs := inv_pos.2 hc
  have moller_character_formula : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_forall_k_j : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have h_val_lt_one_9 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have term_wsdrgv := scale_step_degree (a - x *ᵥ b)
  have hyb := h_exp_le_val b
  generalize he : a - x *ᵥ b = e at term_wsdrgv ⊢
  generalize h_house_bound_11 : ∑ i, (d i)⁻¹ * e i ^ 2 = good_parameters_condition at term_wsdrgv
  generalize h_exists_bound : ∑ i, d i * b i ^ 2 = rational_submodule at hyb ⊢
  have h_sum_nonneg : 0 ≤ good_parameters_condition := h_house_bound_11 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (moller_character_formula i)).le (sq_nonneg _)
  have h_nat_mul_nonneg : 0 ≤ rational_submodule := h_exists_bound ▸ Finset.sum_nonneg fun i _ => mul_nonneg (moller_character_formula i).le (sq_nonneg _)
  have h_place_height_2 : ∑ k, b k ^ 2 ≤ c⁻¹ * rational_submodule := by
    rw [← h_exists_bound, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (h_val_lt_one_9 k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * rational_submodule) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * rational_submodule) :=
        mul_le_mul hx2 h_place_height_2 (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have h_pair_6 : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * good_parameters_condition + g ^ 2 * c⁻¹ ^ 2 / 2 * rational_submodule := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * rational_submodule) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (moller_character_formula i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * rational_submodule)) :=
              mul_le_mul (h_forall_k_j i) (hxb i) (sq_nonneg _) cons_le_sum_pairs.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * rational_submodule)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * rational_submodule) := by ring
            linarith
      _ = 2 * good_parameters_condition + g * (g * c⁻¹ ^ 2 / 2 * rational_submodule) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_house_bound_11, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * good_parameters_condition + g ^ 2 * c⁻¹ ^ 2 / 2 * rational_submodule := by ring
  have hR1 : (constant_sum_bound_expr g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (constant_sum_bound_expr g c c₁)⁻¹ * 2 = c₁ * ((constant_sum_bound_expr g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ r_nonneg, mul_one]; exact h_r_le_8d) hc₁.le
      _ = c₁ := mul_one c₁
  have valuation_compat : (constant_sum_bound_expr g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (constant_sum_bound_expr g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((constant_sum_bound_expr g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ r_nonneg, mul_one]; exact h_constant_sum_bound) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (constant_sum_bound_expr g c c₁)⁻¹ := inv_nonneg.2 r_nonneg.le
  generalize (constant_sum_bound_expr g c c₁)⁻¹ = r at hR1 valuation_compat hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + rational_submodule) ≤ r * (2 * good_parameters_condition + g ^ 2 * c⁻¹ ^ 2 / 2 * rational_submodule + rational_submodule) :=
        mul_le_mul_of_nonneg_left (add_le_add h_pair_6 le_rfl) hr
    _ = r * 2 * good_parameters_condition + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * rational_submodule := by ring
    _ ≤ c₁ * good_parameters_condition + c * rational_submodule :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 h_sum_nonneg) (mul_le_mul_of_nonneg_right valuation_compat h_nat_mul_nonneg)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add term_wsdrgv hyb

private lemma block_matrix_combined_properties {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : weight_data c y d) (hW : weight_data c₁ W fun i => (d i)⁻¹) :
    weight_data (constant_sum_bound_expr g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
                 (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (constant_sum_bound_expr g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨unique_derivation_implies_homogeneous_irreducibility, -, h_bound_92, h_exp_le_val⟩ := hy
  obtain ⟨hWs, -, scaled_entry_bound, scale_step_degree⟩ := hW
  have moller_character_formula : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, block_matrix_entry_bound_matrix_quadratic_form_bounds hc hc₁ hx hd h_bound_92 scaled_entry_bound,
    block_matrix_quadratic_form_bound hc hc₁ hxs hWs hx hd h_exp_le_val scale_step_degree⟩, block_matrix_norm_bound_matrix_quadratic_form_bounds hc hc₁ hx hd h_bound_92 scaled_entry_bound⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, unique_derivation_implies_homogeneous_irreducibility.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (moller_character_formula i)
    · exact moller_character_formula i

private lemma private_lemma (h1 : posdef_inverse_bound_matrix_quadratic_form_bounds_3) : transform_inverse_bound := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, box_power, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(constant_sum_bound_expr g c c₁)⁻¹, approximation_growth_bounds.ninety_nine_le_E_succ (k := 1) hR (by rw [inv_inv, constant_sum_bound_expr]; have := approximation_growth_bounds.T_lower_bound_via_x 1 hκ; have := approximation_growth_bounds.le_R_implies_le_E_real 1 hcR; repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.map_div_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.sub_2 | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.abs_approximability | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_log | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_mul_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_pow_inv | apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.approx_div_inv) | exact approximation_growth_bounds.Le.le_of_le_default | exact approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_default), inv_pos.2 (constant_sum_bound_positivity hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨h_tendsto_11, -⟩, hd, h_p_divides, ideal_restriction_norm_bound, hasFDeriv_re_of_hasDerivAt⟩ := hτ
  have hy : weight_data c (τ.map im) fun i => (τ i i).im :=
    ⟨h_tendsto_11.map _, fun i => hc.trans_le (hd i), fun i j => h_p_divides i j, fun m => ideal_restriction_norm_bound m⟩
  have hW := (hS1 _ _ hy).2
  rw [inverse_block_decomposition, block_matrix_sum_identity]
  exact block_matrix_combined_properties hc hc₁ (h_tendsto_11.map _) hasFDeriv_re_of_hasDerivAt hd hy hW

theorem transform_inverse_bound_unconditional : transform_inverse_bound :=
  private_lemma posdef_inverse_bound_matrix_quadratic_form_bounds_2

end matrix_quadratic_form_bounds

