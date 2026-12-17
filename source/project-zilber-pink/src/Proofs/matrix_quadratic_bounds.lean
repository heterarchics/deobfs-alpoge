import Mathlib
import Proofs.height_decay_existence
import Proofs.approximability_algebraic_ops
import Proofs.submodule_approximation
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {g : ℕ}

private lemma inverse_matrix_entry_bound_matrix_quadratic_form_bounds {y : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c) (hy : y.PosDef)
    (h : ∀ m : Fin g → ℝ, c * ∑ i, m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m) (i j : Fin g) : |y⁻¹ i j| ≤ 1 / c := by
  have hu : IsUnit y.det := (Matrix.isUnit_iff_isUnit_det y).mp hy.isUnit
  set w : Fin g → ℝ := fun k => y⁻¹ k j with hw
  have hyw : y *ᵥ w = Pi.single j 1 := by
    ext k
    have := congrFun (congrFun (Matrix.mul_nonsing_inv y hu) k) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Matrix.mulVec, dotProduct, hw, this, Pi.single_apply]
  have hq : w ⬝ᵥ y *ᵥ w = w j := by rw [hyw, dotProduct_single, mul_one]
  have hN := h w
  rw [hq] at hN
  set N := ∑ k, w k ^ 2 with card_def_2
  have hk : ∀ k, w k ^ 2 ≤ N := fun k =>
    Finset.single_le_sum (f := fun k => w k ^ 2) (fun k _ => sq_nonneg (w k)) (Finset.mem_univ k)
  have valuation_bound_submodule_2 : 0 ≤ N := Finset.sum_nonneg fun k _ => sq_nonneg (w k)
  have h1 : c ^ 2 * N ≤ 1 := by
    rcases eq_or_lt_of_le valuation_bound_submodule_2 with h0 | hpos
    · rw [← h0]; norm_num
    · have hsq : (c * N) ^ 2 ≤ N :=
        (pow_le_pow_left₀ (by positivity) hN 2).trans (hk j)
      have : c ^ 2 * N * N ≤ 1 * N := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  have h2 : (c * |w i|) ^ 2 ≤ 1 := by
    rw [mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg c)).trans h1
  have h3 : c * |w i| ≤ 1 := by nlinarith [abs_nonneg (w i), hc]
  show |w i| ≤ 1 / c
  rw [le_div_iff₀ hc]
  linarith [mul_comm c |w i|]

private lemma matrix_product_entry_bound_matrix_quadratic_form_bounds_3 {A B : Matrix (Fin g) (Fin g) ℝ} {α β : ℝ}
    (hA : ∀ i j, |A i j| ≤ α) (hB : ∀ i j, |B i j| ≤ β) (i j : Fin g) :
    |(A * B) i j| ≤ g * (α * β) := by
  rw [Matrix.mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = g * (α * β) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma bounded_norm_under_condition (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, ∀ τ : triplet_structure g, hermite_reduction_conditions c τ → ‖cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im)‖ ≤ K := by
  set β : ℝ := 1 / 2 + 1 / c ^ 2 with hβ
  have beta_ne_zero : 0 ≤ β := by positivity
  refine ⟨β + g * β ^ 2 + g ^ 2 * β ^ 3, fun τ hτ => ?_⟩
  obtain ⟨hs, hdiag, -, hq, hasFDeriv_re_of_hasDerivAt⟩ := hτ
  have hxb : ∀ i j, |(τ.map re) i j| ≤ β := fun i j => by
    have h1 := hasFDeriv_re_of_hasDerivAt i j
    have h2 : 0 ≤ 1 / c ^ 2 := by positivity
    simp only [Matrix.map_apply]
    linarith
  have hyb : ∀ i j, |(τ.map im)⁻¹ i j| ≤ β := fun i j => by
    have h := inverse_matrix_entry_bound_matrix_quadratic_form_bounds (c := c ^ 2) (by positivity) hs.2 (fun m => by
      have h1 : c * ∑ i, m i ^ 2 ≤ ∑ i, (τ i i).im * m i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
      calc c ^ 2 * ∑ i, m i ^ 2 = c * (c * ∑ i, m i ^ 2) := by ring
        _ ≤ c * ∑ i, (τ i i).im * m i ^ 2 := mul_le_mul_of_nonneg_left h1 hc.le
        _ ≤ _ := hq m) i j
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    linarith
  have h_matrix_def : cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
    simp only [cast_to_complex, multiplicative_map_preserves_nilpotent, fromBlocks_add]
    congr 1 <;> abel
  have hxy := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 hxb hyb
  have hyx := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 hyb hxb
  have h_matrix_prod_bound := matrix_product_entry_bound_matrix_quadratic_form_bounds_3 hxy hxb
  have e2 : 0 ≤ (g : ℝ) * β ^ 2 := by positivity
  have g_inverse_lipschitz : 0 ≤ (g : ℝ) ^ 2 * β ^ 3 := by positivity
  rw [h_matrix_def, Matrix.norm_le_iff (by positivity)]
  intro i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Real.norm_eq_abs, Matrix.neg_apply, abs_neg]
  · linarith [hxy i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]
  · linarith [h_matrix_prod_bound i j, show (g : ℝ) * (g * (β * β) * β) = g ^ 2 * β ^ 3 by ring]
  · linarith [hyb i j]
  · linarith [hyx i j, show (g : ℝ) * (β * β) = g * β ^ 2 by ring]

private lemma quadratic_form_bound_matrix_quadratic_form_bounds (A : Matrix (Fin g) (Fin g) ℝ) (w m : Fin g → ℝ) {κ : ℝ}
    (h₁ : ∀ i j, |A i j| ≤ κ * w i) (h₂ : ∀ i j, |A i j| ≤ κ * w j) :
    |m ⬝ᵥ A *ᵥ m| ≤ κ * g * ∑ i, w i * m i ^ 2 := by
  have log_height_bound_2 : ∀ i j, |m i * (A i j * m j)| ≤ κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2) := by
    intro i j
    rw [abs_mul, abs_mul]
    have h2 : 2 * (|m i| * |m j|) ≤ m i ^ 2 + m j ^ 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    have hA := abs_nonneg (A i j)
    have e1 := mul_le_mul_of_nonneg_left h2 hA
    have e2 := mul_le_mul_of_nonneg_right (h₁ i j) (sq_nonneg (m i))
    have g_inverse_lipschitz := mul_le_mul_of_nonneg_right (h₂ i j) (sq_nonneg (m j))
    nlinarith
  calc |m ⬝ᵥ A *ᵥ m| = |∑ i, ∑ j, m i * (A i j * m j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |m i * (A i j * m j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (κ / 2 * (w i * m i ^ 2) + κ / 2 * (w j * m j ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => log_height_bound_2 i j
    _ = κ * g * ∑ i, w i * m i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring


private lemma symmetric_integer_matrix_approximation {c δ η b : ℝ} {τ : triplet_structure g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} (hc : 0 < c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (h_delta_g_le : δ * g ≤ c / 4) (hη : 0 ≤ η) (eta_le_one_2 : η ≤ 1 / 4) (eta_bound_3 : η * (2 * g) ≤ c ^ 2 / 2)
    (hτ : hermite_reduction_conditions c τ) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (hS : S.IsSymm) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (h_im_bound : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) (z : ℂ) (hz : -η ≤ z.im) :
    ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
      hermite_reduction_conditions (c / 8) (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) := by
  obtain ⟨⟨hsym, -⟩, hdiag, hoff, vec_dot_prop, -⟩ := hτ
  set t := z.im with ht
  let B : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun i j => -round ((τ i j).re + z.re * S i j)
  have hB : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [B, hsym.apply i j, hS.apply i j]
  refine ⟨B, hB, ?_⟩
  set τ' := τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ) with hτ'
  have hasFDeriv_im_of_hasDerivAt : ∀ i j, (τ' i j).im = (τ i j).im + t * S i j := by
    intro i j; simp [τ', B, ht]
  have hasFDeriv_re_of_hasDerivAt : ∀ i j, (τ' i j).re = (τ i j).re + z.re * S i j - round ((τ i j).re + z.re * S i j) := by
    intro i j; simp [τ', B]; ring
  have tau_is_symm : τ'.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp [τ', B, hsym.apply i j, hS.apply i j]
  have hy0 : ∀ i, 0 ≤ (τ i i).im := fun i => hc.le.trans (hdiag i)
  have delta_bound : ∀ i, (1 - δ) * (if i ∈ I then (τ i i).im else 0) ≤ S i i ∧
      S i i ≤ (1 + δ) * (if i ∈ I then (τ i i).im else 0) := by
    intro i
    by_cases hi : i ∈ I
    · have h1 := abs_le.mp (h_im_bound i hi i hi)
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) hδ
      simp only [hi, ite_true]
      constructor <;> nlinarith [h1.1, h1.2]
    · simp [hi, hSI i i (Or.inl hi)]
  have h_diag_nonneg_3 : ∀ i, 0 ≤ S i i := fun i => by
    have := (delta_bound i).1
    have : 0 ≤ (1 - δ) * (if i ∈ I then (τ i i).im else 0) :=
      mul_nonneg (by linarith) (by split_ifs <;> simp [hy0])
    linarith
  have imag_lower_bound : ∀ i j, c * |S i j| ≤ 2 * (τ i i).im := by
    intro i j
    by_cases hij : i ∈ I ∧ j ∈ I
    · have h1 : |S i j| ≤ |(τ i j).im| + δ * b := by
        have := h_im_bound i hij.1 j hij.2
        calc |S i j| = |(S i j - (τ i j).im) + (τ i j).im| := by ring_nf
          _ ≤ |S i j - (τ i j).im| + |(τ i j).im| := abs_add_le _ _
          _ ≤ _ := by linarith
      have h2 := mul_le_mul_of_nonneg_left (hI i hij.1) hδ
      have h3 := hoff i j
      have h4 : c * (δ * b) ≤ (τ i i).im := by
        have : c * δ ≤ 1 := by nlinarith
        have hb : 0 ≤ δ * b := by
          by_cases hb : 0 ≤ b
          · positivity
          · nlinarith [abs_nonneg (S i j - (τ i j).im), h_im_bound i hij.1 j hij.2]
        nlinarith [hy0 i]
      nlinarith
    · rw [not_and_or] at hij
      rw [hSI i j hij, abs_zero, mul_zero]
      linarith [hy0 i]
  have h_diag_im_bound : ∀ i, (τ i i).im / 2 ≤ (τ' i i).im := by
    intro i
    rw [hasFDeriv_im_of_hasDerivAt]
    have h1 := (delta_bound i).2
    have h2 : S i i ≤ (5 / 4) * (τ i i).im := by
      by_cases hi : i ∈ I
      · simp only [hi, ite_true] at h1; nlinarith [hy0 i]
      · simp only [hi, ite_false, mul_zero] at h1; linarith [hy0 i]
    nlinarith [mul_le_mul_of_nonneg_right (show -(1 / 4 : ℝ) ≤ t by linarith) (h_diag_nonneg_3 i), hy0 i]
  have h_diag_im_lower_bound : ∀ i, c / 8 ≤ (τ' i i).im := fun i => by linarith [h_diag_im_bound i, hdiag i]
  have h_matrix_def : τ'.map im = τ.map im + t • S := by
    ext i j; simp [hasFDeriv_im_of_hasDerivAt]
  have hq : ∀ m : Fin g → ℝ, c / 8 * ∑ i, (τ' i i).im * m i ^ 2 ≤ m ⬝ᵥ τ'.map im *ᵥ m := by
    intro m
    set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
    set mem_span_singleton_iff_dvd : Fin g → ℝ := fun i => if i ∈ I then m i else 0 with h_def_5
    set Q := ∑ i, (τ i i).im * m i ^ 2 with hQ
    set sum_weighted_sq := ∑ i, w i * m i ^ 2 with weighted_sum_def
    set D := ∑ i, S i i * m i ^ 2 with hD
    let Y : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0
    have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have hwy : ∀ i, w i ≤ (τ i i).im := fun i => by simp only [hw]; split_ifs <;> simp [hy0]
    have sum_nonneg_3 : 0 ≤ sum_weighted_sq := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)
    have h_sum_le_q : sum_weighted_sq ≤ Q := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hwy i) (sq_nonneg _)
    have h_delta_bound_10 : (1 - δ) * sum_weighted_sq ≤ D := by
      rw [weighted_sum_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (delta_bound i).1 (sq_nonneg _)
    have h_d_bound : D ≤ (1 + δ) * sum_weighted_sq := by
      rw [weighted_sum_def, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (delta_bound i).2 (sq_nonneg _)
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (h_diag_nonneg_3 i) (sq_nonneg _)
    have h_sum_im_m_sq : ∑ i, (τ' i i).im * m i ^ 2 = Q + t * D := by
      simp only [hasFDeriv_im_of_hasDerivAt, hQ, hD, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hsplit : m ⬝ᵥ τ'.map im *ᵥ m = m ⬝ᵥ τ.map im *ᵥ m + t * (m ⬝ᵥ S *ᵥ m) := by
      rw [h_matrix_def, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have quadratic_form_decomp : m ⬝ᵥ S *ᵥ m = mem_span_singleton_iff_dvd ⬝ᵥ τ.map im *ᵥ mem_span_singleton_iff_dvd + m ⬝ᵥ (S - Y) *ᵥ m := by
      have : m ⬝ᵥ Y *ᵥ m = mem_span_singleton_iff_dvd ⬝ᵥ τ.map im *ᵥ mem_span_singleton_iff_dvd := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [Y, h_def_5, hi, hj]
      rw [← this, sub_mulVec, dotProduct_sub]; ring
    have hyI : c * sum_weighted_sq ≤ mem_span_singleton_iff_dvd ⬝ᵥ τ.map im *ᵥ mem_span_singleton_iff_dvd := by
      have := vec_dot_prop mem_span_singleton_iff_dvd
      have e : ∑ i, (τ i i).im * mem_span_singleton_iff_dvd i ^ 2 = sum_weighted_sq := Finset.sum_congr rfl fun i _ => by
        by_cases hi : i ∈ I <;> simp [hw, h_def_5, hi]
      rwa [e] at this
    have hE : |m ⬝ᵥ (S - Y) *ᵥ m| ≤ δ * g * sum_weighted_sq := by
      have h_entry_bound : ∀ i j, |(S - Y) i j| ≤ δ * w i ∧ |(S - Y) i j| ≤ δ * w j := by
        intro i j
        by_cases hij : i ∈ I ∧ j ∈ I
        · have h1 := h_im_bound i hij.1 j hij.2
          have teichmuller_lift_one_teichmuller_lift_aggregation : (S - Y) i j = S i j - (τ i j).im := by simp [Y, hij.1, hij.2]
          have h_w_eq_im : w i = (τ i i).im := by simp [hw, hij.1]
          have h_w_eq_im_2 : w j = (τ j j).im := by simp [hw, hij.2]
          rw [teichmuller_lift_one_teichmuller_lift_aggregation, h_w_eq_im, h_w_eq_im_2]
          exact ⟨h1.trans (mul_le_mul_of_nonneg_left (hI i hij.1) hδ),
            h1.trans (mul_le_mul_of_nonneg_left (hI j hij.2) hδ)⟩
        · have h0 := hSI i j (not_and_or.mp hij)
          have teichmuller_lift_one_teichmuller_lift_aggregation : (S - Y) i j = 0 := by simp [Y, hij, h0]
          rw [teichmuller_lift_one_teichmuller_lift_aggregation, abs_zero]
          exact ⟨mul_nonneg hδ (hw0 i), mul_nonneg hδ (hw0 j)⟩
      exact quadratic_form_bound_matrix_quadratic_form_bounds (S - Y) w m (fun i j => (h_entry_bound i j).1) (fun i j => (h_entry_bound i j).2)
    have h_bilinear_bound_2 : |m ⬝ᵥ S *ᵥ m| ≤ 2 / c * g * Q := by
      have h1 : ∀ i j, |S i j| ≤ 2 / c * (τ i i).im := fun i j => by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith [imag_lower_bound i j]
      refine quadratic_form_bound_matrix_quadratic_form_bounds S (fun i => (τ i i).im) m h1 fun i j => ?_
      rw [← hS.apply i j]; exact h1 j i
    have hy := vec_dot_prop m
    rw [h_sum_im_m_sq, hsplit]
    have h_log_height_nonneg_2 : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (hy0 i) (sq_nonneg _)
    have delta_g_bound : δ * g * sum_weighted_sq ≤ c / 4 * sum_weighted_sq := mul_le_mul_of_nonneg_right h_delta_g_le sum_nonneg_3
    rcases le_or_gt 0 t with h0 | h0
    · have quad_bound : 3 * c / 4 * sum_weighted_sq ≤ m ⬝ᵥ S *ᵥ m := by
        rw [quadratic_form_decomp]; linarith [neg_abs_le (m ⬝ᵥ (S - Y) *ᵥ m)]
      have e1 := mul_le_mul_of_nonneg_left quad_bound h0
      have e2 := mul_le_mul_of_nonneg_left h_d_bound h0
      have g_inverse_lipschitz : 0 ≤ t * sum_weighted_sq := mul_nonneg h0 sum_nonneg_3
      have f1 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ c / 8 by positivity)
      have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ1 g_inverse_lipschitz) hc.le
      have l_fixes_vector_c : 0 ≤ c * Q := mul_nonneg hc.le h_log_height_nonneg_2
      have bracket_mul_vec_commute_phi : 0 ≤ c * (t * sum_weighted_sq) := mul_nonneg hc.le g_inverse_lipschitz
      nlinarith
    · have e1 : -(η * |m ⬝ᵥ S *ᵥ m|) ≤ t * (m ⬝ᵥ S *ᵥ m) := by
        have : |t| ≤ η := by rw [abs_of_neg h0]; linarith
        have := mul_le_mul_of_nonneg_right this (abs_nonneg (m ⬝ᵥ S *ᵥ m))
        rw [← abs_mul] at this
        linarith [neg_abs_le (t * (m ⬝ᵥ S *ᵥ m))]
      have e2 : η * |m ⬝ᵥ S *ᵥ m| ≤ c / 2 * Q := by
        calc η * |m ⬝ᵥ S *ᵥ m| ≤ η * (2 / c * g * Q) := mul_le_mul_of_nonneg_left h_bilinear_bound_2 hη
          _ = (η * (2 * g)) / c * Q := by ring
          _ ≤ (c ^ 2 / 2) / c * Q := by gcongr
          _ = c / 2 * Q := by field_simp
      have g_inverse_lipschitz : t * D ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hD0
      nlinarith
  refine ⟨⟨tau_is_symm, ?_⟩, h_diag_im_lower_bound, ?_, hq, ?_⟩
  ·
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun i j => ?_
      simp [hasFDeriv_im_of_hasDerivAt, hsym.apply i j, hS.apply i j]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hpos : 0 < ∑ i, (τ' i i).im * x i ^ 2 :=
        Finset.sum_pos' (fun i _ => mul_nonneg (by linarith [h_diag_im_lower_bound i]) (sq_nonneg _))
          ⟨k, Finset.mem_univ _, mul_pos (by linarith [h_diag_im_lower_bound k])
            (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk)))⟩
      have := hq x
      simp only [star_trivial]
      nlinarith
  · intro i j
    rw [hasFDeriv_im_of_hasDerivAt i j, hasFDeriv_im_of_hasDerivAt i i]
    by_cases hi : i ∈ I
    · have h_first_component_7 := (delta_bound i).1
      simp only [hi, ite_true] at h_first_component_7
      have habs : |(τ i j).im + t * S i j| ≤ |(τ i j).im| + |t| * |S i j| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have h1 := mul_le_mul_of_nonneg_left (imag_lower_bound i j) (abs_nonneg t)
      have h2 := hoff i j
      have h3 : c / 8 * |(τ i j).im + t * S i j| ≤ (τ i i).im / 8 + |t| * (τ i i).im / 4 := by
        nlinarith [abs_nonneg (S i j)]
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at h3
        have f1 := mul_le_mul_of_nonneg_left h_first_component_7 h0
        have f2 := mul_le_mul_of_nonneg_right hδ1 (mul_nonneg h0 (hy0 i))
        nlinarith [hy0 i, mul_nonneg h0 (hy0 i)]
      · rw [abs_of_neg h0] at h3
        have := h_diag_im_bound i
        rw [hasFDeriv_im_of_hasDerivAt] at this
        nlinarith [hy0 i]
    · rw [hSI i j (Or.inl hi), hSI i i (Or.inl hi), mul_zero, add_zero, add_zero]
      have := hoff i j
      nlinarith [abs_nonneg (τ i j).im]
  · intro i j
    rw [hasFDeriv_re_of_hasDerivAt]
    have := abs_sub_round ((τ i j).re + z.re * S i j)
    exact this

private lemma dyadic_partition_existence (d : Fin g → ℝ) {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 1 < C) :
    ∃ j ≤ g, ∀ i, d i < R₀ * C ^ j ∨ R₀ * C ^ (j + 1) ≤ d i := by
  by_contra h
  push Not at h
  choose f hf using fun j : Fin (g + 1) => h j (Nat.lt_succ_iff.mp j.isLt)
  have kernel_nonzero : ∀ j k : Fin (g + 1), j < k → f j ≠ f k := by
    intro j k hjk hfe
    have h1 := (hf j).2
    have h2 := (hf k).1
    rw [hfe] at h1
    have : R₀ * C ^ ((j : ℕ) + 1) ≤ R₀ * C ^ (k : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le (Nat.succ_le_of_lt hjk)) hR₀.le
    linarith
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra j_lt_k
    rcases lt_or_gt_of_ne j_lt_k with hlt | hlt
    · exact kernel_nonzero j k hlt hjk
    · exact kernel_nonzero k j hlt hjk.symm
  have := Fintype.card_le_of_injective f hinj
  simp at this

private lemma norm_of_projection_le_norm_matrix_quadratic_form_bounds (S : Matrix (Fin g) (Fin g) ℝ) : ‖multiplicative_map_preserves_nilpotent S‖ ≤ ‖S‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg _)).2 fun i j => ?_
  rcases i with i | i <;> rcases j with j | j
  · simp [multiplicative_map_preserves_nilpotent]
  · exact Matrix.norm_entry_le_entrywise_sup_norm S
  · simp [multiplicative_map_preserves_nilpotent]
  · simp [multiplicative_map_preserves_nilpotent]

private def imaginary_part_restricted_to_set (I : Finset (Fin g)) (τ : triplet_structure g) : Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (τ i j).im else 0

private lemma restricted_imag_matrix_is_symmetric {c : ℝ} {τ : triplet_structure g} (I : Finset (Fin g)) (hτ : hermite_reduction_conditions c τ) :
    (imaginary_part_restricted_to_set I τ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [imaginary_part_restricted_to_set, Matrix.of_apply, hτ.1.1.apply i j, and_comm]

private lemma restricted_imag_matrix_zero_outside_set {I : Finset (Fin g)} {τ : triplet_structure g} (i j : Fin g) (h : i ∉ I ∨ j ∉ I) :
    imaginary_part_restricted_to_set I τ i j = 0 := by
  simp only [imaginary_part_restricted_to_set, Matrix.of_apply]
  split_ifs with h'
  · tauto
  · rfl

private lemma imag_matrix_approximates_imaginary_part {c a : ℝ} {τ : triplet_structure g} {I : Finset (Fin g)} (hc : 0 < c)
    (ha : 0 ≤ a) (hτ : hermite_reduction_conditions c τ) (h_j_bound_2 : ∀ i ∉ I, (τ i i).im < a) :
    ‖τ.map im - imaginary_part_restricted_to_set I τ‖ ≤ a / c := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Real.norm_eq_abs, le_div_iff₀ hc]
  simp only [imaginary_part_restricted_to_set, Matrix.sub_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs with h
  · simp only [sub_self, abs_zero, zero_mul]
    exact ha
  · rw [sub_zero]
    rcases not_and_or.1 h with hi | hj
    · have h1 := hτ.2.2.1 i j
      have h2 := h_j_bound_2 i hi
      linarith [mul_comm c |(τ i j).im|]
    · have h1 := hτ.2.2.1 j i
      have h2 := h_j_bound_2 j hj
      rw [show (τ j i).im = (τ i j).im by rw [hτ.1.1.apply i j]] at h1
      linarith [mul_comm c |(τ i j).im|]

private lemma trace_lower_bound_via_imaginary_part {δ a b : ℝ} {τ : triplet_structure g} {S : Matrix (Fin g) (Fin g) ℝ}
    {I : Finset (Fin g)} {i₁ : Fin g} (h_delta_nonneg_3 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (ha : 0 ≤ a)
    (ga_le_b : g * a ≤ b) (hI : ∀ i ∈ I, b ≤ (τ i i).im)
    (h_j_bound_2 : ∀ i ∉ I, (τ i i).im < a) (hi₁ : i₁ ∈ I) (hSI : ∀ i j, i ∉ I ∨ j ∉ I → S i j = 0)
    (h_im_bound : ∀ i ∈ I, ∀ j ∈ I, |S i j - (τ i j).im| ≤ δ * b) :
    3 * sum_of_diagonal_imaginary_parts τ ≤ 8 * S.trace := by
  have corollary_Q : 0 ≤ b := le_trans (mul_nonneg (Nat.cast_nonneg g) ha) ga_le_b
  set w : Fin g → ℝ := fun i => if i ∈ I then (τ i i).im else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]
    split_ifs with hi
    · linarith [hI i hi]
    · rfl
  have delta_bound : ∀ i, (1 - δ) * w i ≤ S i i := fun i => by
    by_cases hi : i ∈ I
    · have h1 := h_im_bound i hi i hi
      have h2 := mul_le_mul_of_nonneg_left (hI i hi) h_delta_nonneg_3
      simp only [hw, hi, ↓reduceIte]
      rw [abs_le] at h1
      linarith
    · rw [hSI i i (Or.inl hi)]
      simp [hw, hi]
  have h_im_bound_4 : ∀ i, (τ i i).im ≤ w i + a := fun i => by
    by_cases hi : i ∈ I
    · simp only [hw, hi, ↓reduceIte]
      linarith
    · simp only [hw, hi, ↓reduceIte]
      linarith [h_j_bound_2 i hi]
  have b_le_sum_weights : b ≤ ∑ i, w i := by
    have := Finset.single_le_sum (fun i _ => hw0 i) (Finset.mem_univ i₁)
    simp only [hw, hi₁, ↓reduceIte] at this
    linarith [hI i₁ hi₁]
  have h1 : sum_of_diagonal_imaginary_parts τ ≤ ∑ i, (w i + a) := Finset.sum_le_sum fun i _ => h_im_bound_4 i
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ _i : Fin g, a = g * a := by simp
  have h3 : (1 - δ) * ∑ i, w i ≤ ∑ i, S i i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => delta_bound i
  have h4 : S.trace = ∑ i, S i i := rfl
  have theta_series_eq : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw0 i
  have h5 := mul_le_mul_of_nonneg_right hδ1 theta_series_eq
  linarith

theorem main_existence_result_matrix_quadratic_form_bounds (g : ℕ) (c : ℝ) (hc : 0 < c) : dense_subfield_structure_def g c (c / 8) (c ^ 2 / (4 * (g + 1))) := by
  have hg0 : (0 : ℝ) ≤ g := by positivity
  intro U J₀
  obtain ⟨K₀, hK₀⟩ := bounded_norm_under_condition (g := g) c hc
  obtain ⟨closure_weighted_set, term_rsjbdn, h_approx_9⟩ := submodule_approximation.symmetric_matrix_submodule_approximation U
  set δ : ℝ := c / (4 * (g + 1)) with h_det_eq_11
  have h_delta_nonneg_3 : 0 < δ := by positivity
  set K₁ : ℝ := |K₀| + ‖J₀‖ with hK₁
  have h_nonneg_15 : 0 ≤ K₁ := by positivity
  set R₀ : ℝ := c * K₁ + 1 with h_r0_def
  have hR₀ : 0 < R₀ := by positivity
  have closure_nonneg : 0 ≤ 2 * closure_weighted_set / (c * δ) := by positivity
  set C : ℝ := 2 * closure_weighted_set / (c * δ) + g + 2 with h_c_def_3
  have spectrum_map_comp_3 : 1 < C := by linarith only [closure_nonneg, hg0, h_c_def_3]
  have strong_kernel_prop : (g : ℝ) ≤ C := by linarith only [closure_nonneg, h_c_def_3]
  have h_closure_bound_2 : 2 * closure_weighted_set / c ≤ δ * C := by
    have e : δ * (2 * closure_weighted_set / (c * δ)) = 2 * closure_weighted_set / c := by field_simp
    have h1 : 0 ≤ δ * g := by positivity
    rw [h_c_def_3, mul_add, mul_add, e]
    linarith only [h1, h_delta_nonneg_3]
  refine ⟨g * R₀ * C ^ (g + 1) + 1, ?_⟩
  intro τ hτ hU hR
  have hpos : 0 < sum_of_diagonal_imaginary_parts τ := lt_of_lt_of_le (by positivity) hR
  obtain ⟨i₀⟩ : Nonempty (Fin g) := by
    by_contra kernel_nonzero
    rw [not_nonempty_iff] at kernel_nonzero
    simp [sum_of_diagonal_imaginary_parts] at hpos
  have hc1 : c ≤ 1 := by
    have h2 := hτ.2.2.1 i₀ i₀
    have h1 := hτ.2.1 i₀
    rw [abs_of_pos (by linarith)] at h2
    exact le_of_mul_le_mul_right (by linarith : c * (τ i₀ i₀).im ≤ 1 * (τ i₀ i₀).im) (by linarith)
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image Finset.univ (fun i => (τ i i).im)
    ⟨i₀, Finset.mem_univ _⟩
  have pred_trace : sum_of_diagonal_imaginary_parts τ ≤ g * (τ i₁ i₁).im := by
    calc sum_of_diagonal_imaginary_parts τ = ∑ i, (τ i i).im := rfl
      _ ≤ ∑ _i : Fin g, (τ i₁ i₁).im := Finset.sum_le_sum fun i _ => hi₁ i (Finset.mem_univ _)
      _ = g * (τ i₁ i₁).im := by simp
  have h_det_norm_lower_bound : R₀ * C ^ (g + 1) ≤ (τ i₁ i₁).im := by
    have h1 : (g : ℝ) * (R₀ * C ^ (g + 1)) < g * (τ i₁ i₁).im := by
      have : (g : ℝ) * R₀ * C ^ (g + 1) = g * (R₀ * C ^ (g + 1)) := by ring
      linarith only [this, hR, pred_trace]
    exact (lt_of_mul_lt_mul_left h1 hg0).le
  obtain ⟨j, h_partition_prop, sieve_nonzero_cond⟩ := dyadic_partition_existence (fun i => (τ i i).im) hR₀ spectrum_map_comp_3
  have ha0 : R₀ ≤ R₀ * C ^ j := le_mul_of_one_le_right hR₀.le (one_le_pow₀ spectrum_map_comp_3.le)
  have hba : R₀ * C ^ (j + 1) = C * (R₀ * C ^ j) := by rw [pow_succ]; ring
  have ga_le_b : (g : ℝ) * (R₀ * C ^ j) ≤ R₀ * C ^ (j + 1) := by
    rw [hba]; exact mul_le_mul_of_nonneg_right strong_kernel_prop (by positivity)
  have hb1 : R₀ * C ^ (j + 1) ≤ (τ i₁ i₁).im :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ spectrum_map_comp_3.le (by omega)) hR₀.le) h_det_norm_lower_bound
  have ha : 0 ≤ R₀ * C ^ j := hR₀.le.trans ha0
  set a : ℝ := R₀ * C ^ j with ha_def
  set b : ℝ := R₀ * C ^ (j + 1) with b_def_3
  set I : Finset (Fin g) := Finset.univ.filter fun i => b ≤ (τ i i).im with eq_i_def
  have hI : ∀ i ∈ I, b ≤ (τ i i).im := fun i hi => (Finset.mem_filter.1 hi).2
  have h_j_bound_2 : ∀ i ∉ I, (τ i i).im < a := fun i hi => by
    rcases sieve_nonzero_cond i with h | h
    · exact h
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩) hi
  have i1_in_i : i₁ ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ i₁, hb1⟩
  have hu : J₀ - cast_to_complex τ ∈ U := by simpa using U.neg_mem hU
  obtain ⟨S, h_s_exists, hSI, hSU, hSn⟩ :=
    h_approx_9 I (imaginary_part_restricted_to_set I τ) (restricted_imag_matrix_is_symmetric I hτ) restricted_imag_matrix_zero_outside_set (J₀ - cast_to_complex τ) hu
  have hsplit : multiplicative_map_preserves_nilpotent (imaginary_part_restricted_to_set I τ) - (J₀ - cast_to_complex τ) =
      (cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im)) - J₀ - multiplicative_map_preserves_nilpotent (τ.map im - imaginary_part_restricted_to_set I τ) := by
    ext i k
    rcases i with i | i <;> rcases k with k | k <;> simp [multiplicative_map_preserves_nilpotent]
    ring
  have hdist : ‖multiplicative_map_preserves_nilpotent (imaginary_part_restricted_to_set I τ) - (J₀ - cast_to_complex τ)‖ ≤ 2 * a / c := by
    rw [hsplit]
    have h1 := norm_sub_le (cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im) - J₀) (multiplicative_map_preserves_nilpotent (τ.map im - imaginary_part_restricted_to_set I τ))
    have h2 := norm_sub_le (cast_to_complex τ + multiplicative_map_preserves_nilpotent (τ.map im)) J₀
    have h3 := hK₀ τ hτ
    have h4 := norm_of_projection_le_norm_matrix_quadratic_form_bounds (τ.map im - imaginary_part_restricted_to_set I τ)
    have h5 := imag_matrix_approximates_imaginary_part hc ha hτ h_j_bound_2
    have reduction_coordinate_height_dichotomy : K₁ ≤ a / c := by
      rw [le_div_iff₀ hc]
      linarith only [ha0, h_r0_def, mul_comm K₁ c]
    have h7 : 2 * a / c = a / c + a / c := by ring
    linarith only [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, le_abs_self K₀, hK₁]
  have norm_imag_bound : ‖imaginary_part_restricted_to_set I τ - S‖ ≤ δ * b := by
    have h1 := mul_le_mul_of_nonneg_left hdist term_rsjbdn
    have h2 : closure_weighted_set * (2 * a / c) = 2 * closure_weighted_set / c * a := by ring
    have h3 := mul_le_mul_of_nonneg_right h_closure_bound_2 ha
    have h4 : δ * C * a = δ * b := by rw [hba]; ring
    linarith only [hSn, h1, h2, h3, h4]
  have h_im_bound : ∀ i ∈ I, ∀ k ∈ I, |S i k - (τ i k).im| ≤ δ * b := fun i hi k hk => by
    have := Matrix.norm_entry_le_entrywise_sup_norm (imaginary_part_restricted_to_set I τ - S) (i := i) (j := k)
    rw [Real.norm_eq_abs, Matrix.sub_apply, abs_sub_comm] at this
    simpa [imaginary_part_restricted_to_set, hi, hk] using this.trans norm_imag_bound
  have hδ1 : δ ≤ 1 / 4 := by
    rw [h_det_eq_11, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc1, hg0]
  have h_delta_g_le : δ * g ≤ c / 4 := by
    rw [h_det_eq_11, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc, hg0]
  have eta_le_one_2 : c ^ 2 / (4 * (g + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hc1, hc, hg0]
  have eta_bound_3 : c ^ 2 / (4 * (g + 1)) * (2 * g) ≤ c ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [sq_nonneg c, hg0]
  have h_trace_bound_2 := trace_lower_bound_via_imaginary_part h_delta_nonneg_3.le hδ1 ha ga_le_b hI h_j_bound_2 i1_in_i hSI h_im_bound
  refine ⟨S, hSU, ?_, fun z hz => symmetric_integer_matrix_approximation hc hc1 h_delta_nonneg_3.le hδ1 h_delta_g_le (by positivity) eta_le_one_2 eta_bound_3 hτ
    hI h_s_exists hSI h_im_bound z hz⟩
  have h1 := mul_le_mul_of_nonneg_right eta_le_one_2 hpos.le
  linarith only [h1, h_trace_bound_2, hpos]

theorem height_decay_existence_final : height_decay_existence := fun g c hc R₀ hR _ hcR => ⟨_, _, approximation_growth_bounds.le_E_up_real (approximation_growth_bounds.approx_99_leq_E1 hR (by repeat' first | exact approximation_growth_bounds.Le.le_of_le_R (by with_reducible assumption) | exact approximation_growth_bounds.abs_le_iterated_F.approx_of_leq_R (by with_reducible assumption) (by positivity) | exact approximation_growth_bounds.abs_le_iterated_F.approx_sqrt (by with_reducible assumption) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.abs_le_iterated_F.bounded_of_le | apply approximation_growth_bounds.abs_le_iterated_F.add | apply approximation_growth_bounds.abs_le_iterated_F.mul | apply approximation_growth_bounds.abs_le_iterated_F.pow | apply approximation_growth_bounds.abs_le_iterated_F.bounded_div_instance | apply approximation_growth_bounds.abs_le_iterated_F.sub_2 | apply approximation_growth_bounds.abs_le_iterated_F.implies_X | apply approximation_growth_bounds.abs_le_iterated_F.approx_log | apply approximation_growth_bounds.abs_le_iterated_F.approx_mul_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_pow_inv | apply approximation_growth_bounds.abs_le_iterated_F.approx_div_inv) | exact approximation_growth_bounds.Le.rational_num_bound | exact approximation_growth_bounds.abs_le_iterated_F.rational_num_bound)),
  by positivity, by linarith, by positivity, main_existence_result_matrix_quadratic_form_bounds g c hc⟩

end matrix_quadratic_form_bounds

