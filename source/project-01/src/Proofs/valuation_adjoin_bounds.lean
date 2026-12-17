import Mathlib
set_option autoImplicit false

open IntermediateField Polynomial
namespace ideal_saturation_main_theorems.K.form_preservation_diophantine
variable {k E L ι : Type} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L] {v : AbsoluteValue L ℝ} (nonarchimedean_valuation_sum_bound : IsNonarchimedean v)
include nonarchimedean_valuation_sum_bound

theorem norm_finset_sum_lt_padic_norm_bounds_and_embeddings (s : Finset ι) (f : ι → L) {c : ℝ} (c0 : 0 < c) (h : ∀ j ∈ s, v (f j) < c) : v (∑ j ∈ s, f j) < c :=
  Finset.sum_induction f (fun x => v x < c) (fun a b p q => (nonarchimedean_valuation_sum_bound a b).trans_lt (max_lt p q)) (by rwa [map_zero]) h

theorem norm_finset_sum_le_padic_norm_bounds_and_embeddings (s : Finset ι) (f : ι → L) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ j ∈ s, v (f j) ≤ c) : v (∑ j ∈ s, f j) ≤ c :=
  Finset.sum_induction f (fun x => v x ≤ c) (fun a b p q => (nonarchimedean_valuation_sum_bound a b).trans (max_le p q)) (by rwa [map_zero]) h

theorem abs_value_monomial_bound (s : Finset ι) (f : ι → L) (h : ∀ j ∈ s, ∀ l ∈ s, f j ≠ 0 → v (f j) = v (f l) → l = j) {j : ι} (m : j ∈ s) :
    v (f j) ≤ v (∑ j ∈ s, f j) := by
  classical
  obtain ⟨i, sigma_fst_is_nat_fn, hi⟩ := s.exists_max_image (fun j => v (f j)) ⟨j, m⟩
  refine (hi j m).trans ?_
  by_cases z : f i = 0
  · rw [z, map_zero]; exact v.nonneg _
  have r := norm_finset_sum_lt_padic_norm_bounds_and_embeddings nonarchimedean_valuation_sum_bound (s.erase i) f (v.pos z) fun l term_mul => (hi l (Finset.mem_of_mem_erase term_mul)).lt_of_ne fun e =>
    Finset.ne_of_mem_erase term_mul (h i sigma_fst_is_nat_fn l (Finset.mem_of_mem_erase term_mul) z e.symm)
  have := nonarchimedean_valuation_sum_bound (∑ j ∈ s, f j) (-∑ j ∈ s.erase i, f j)
  rw [← Finset.add_sum_erase s f sigma_fst_is_nat_fn, add_neg_cancel_right, map_neg_eq_map, Finset.add_sum_erase s f sigma_fst_is_nat_fn] at this
  exact (le_max_iff.1 this).resolve_right r.not_ge

theorem product_rule_derivative (ξ : Derivation k L L) {a b : L} (p : v a ≤ 1) (q : v b ≤ 1) (p' : v (ξ a) ≤ 1) (q' : v (ξ b) ≤ 1) : v (ξ (a * b)) ≤ 1 := by
  rw [ξ.leibniz, smul_eq_mul, smul_eq_mul]
  refine (nonarchimedean_valuation_sum_bound _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_one₀ p (v.nonneg _) q'
  · exact mul_le_one₀ q (v.nonneg _) p'

variable {r : L} {m : ℕ} {π : E} (m0 : 0 < m) (e : r ^ m = algebraMap E L π) (poly_f : r ≠ 0) (r1 : v r < 1)
  (un : ∀ a : E, v (algebraMap E L a) < 1 → v (algebraMap E L a) ≤ v r ^ m)
include m0 e poly_f r1 un

theorem basis_enum {a : L} (h : a ∈ E⟮r⟯) : ∃ c : ℕ → E, a = ∑ j ∈ Finset.range m, algebraMap E L (c j) * r ^ j ∧
    (v a ≤ 1 → ∀ j < m, v (algebraMap E L (c j)) ≤ 1) := by
  have equiv_fin_to_finsupp := monic_X_pow_sub_C π m0.ne'
  have z : aeval r (X ^ m - C π) = 0 := by simp [e]
  have h' : a ∈ (E⟮r⟯).toSubalgebra := h
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic ⟨_, equiv_fin_to_finsupp.ne_zero, z⟩, Algebra.adjoin_singleton_eq_range_aeval] at h'
  obtain ⟨P, rfl⟩ := h'
  have d : (P %ₘ (X ^ m - C π)).natDegree < m := by
    have := natDegree_modByMonic_lt P equiv_fin_to_finsupp fun o => by simp [o] at z
    rwa [natDegree_X_pow_sub_C] at this
  have s : aeval r P = ∑ j ∈ Finset.range m, algebraMap E L ((P %ₘ (X ^ m - C π)).coeff j) * r ^ j := by
    rw [← aeval_modByMonic_eq_self_of_root (p := P) z, aeval_eq_sum_range' d]
    simp only [Algebra.smul_def]
  have p0 := v.pos poly_f
  have distance_p1X_2L : ∀ (b : E) (j : ℕ), j < m → v r ^ j ≤ v (algebraMap E L b) → 1 ≤ v (algebraMap E L b) := fun b j l h => not_lt.1 fun c =>
    (h.trans (un b c)).not_gt (pow_lt_pow_right_of_lt_one₀ p0 r1 l)
  have and_subspace_intersection_trivial : ∀ (b b' : E) (j l : ℕ), j < l → l < m → algebraMap E L b' * r ^ l ≠ 0 → v (algebraMap E L b * r ^ j) ≠ v (algebraMap E L b' * r ^ l) := by
    intro b b' j l p q n o
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt p
    rw [map_mul, map_mul, map_pow, map_pow, add_assoc, add_comm j, pow_add, ← mul_assoc] at o
    have o' : v (algebraMap E L (b / b')) = v r ^ (t + 1) := by
      rw [map_div₀, map_div₀, mul_right_cancel₀ (pow_pos p0 j).ne' o, mul_div_cancel_left₀ _ (v.pos (left_ne_zero_of_mul n)).ne']
    exact (distance_p1X_2L _ (t + 1) (by omega) o'.ge).not_gt (o'.trans_lt (pow_lt_one₀ p0.le r1 t.succ_ne_zero))
  refine ⟨_, s, fun o j l => not_lt.1 fun c => ?_⟩
  have t := (abs_value_monomial_bound nonarchimedean_valuation_sum_bound (Finset.range m) (fun j => algebraMap E L ((P %ₘ (X ^ m - C π)).coeff j) * r ^ j) (fun j three_p_pow_j_pos l term_mul n o => by
    rcases lt_trichotomy j l with p | p | p
    · exact absurd o (and_subspace_intersection_trivial _ _ j l p (Finset.mem_range.1 term_mul) (v.ne_zero_iff.1 (o.symm.trans_ne (v.ne_zero n))))
    · exact p.symm
    · exact absurd o.symm (and_subspace_intersection_trivial _ _ l j p (Finset.mem_range.1 three_p_pow_j_pos) n)) (Finset.mem_range.2 l)).trans (s ▸ o)
  have c0 := one_pos.trans c
  rw [map_mul, map_pow, ← le_div_iff₀' c0, one_div, ← map_inv₀, ← map_inv₀] at t
  have := distance_p1X_2L _ j l t
  rw [map_inv₀, map_inv₀, one_le_inv₀ c0] at this
  exact this.not_gt c

theorem composition_bound (ξ : Derivation k L L) (h : ∀ a : E, ξ (algebraMap E L a) ∈ E⟮r⟯ ∧ (v (algebraMap E L a) ≤ 1 → v (ξ (algebraMap E L a)) ≤ 1))
    (hr : ξ r ∈ E⟮r⟯) (hr' : v (ξ r) ≤ 1) {a : L} (upper_half_digit : a ∈ E⟮r⟯) : ξ a ∈ E⟮r⟯ ∧ (v a ≤ 1 → v (ξ a) ≤ 1) := by
  obtain ⟨c, rfl, hc⟩ := basis_enum nonarchimedean_valuation_sum_bound m0 e poly_f r1 un upper_half_digit
  have mem_iterated_kernel_iff := mem_adjoin_simple_self E r
  have w : ∀ j : ℕ, v (r ^ j) ≤ 1 := fun j => (map_pow v r j).trans_le (pow_le_one₀ (v.nonneg r) r1.le)
  have p : ∀ j : ℕ, ξ (r ^ j) ∈ E⟮r⟯ ∧ v (ξ (r ^ j)) ≤ 1 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      refine ⟨?_, product_rule_derivative nonarchimedean_valuation_sum_bound ξ (w j) r1.le ih.2 hr'⟩
      rw [ξ.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (pow_mem mem_iterated_kernel_iff j) hr) (mul_mem mem_iterated_kernel_iff ih.1)
  rw [map_sum ξ]
  refine ⟨sum_mem fun j _ => ?_, fun o => norm_finset_sum_le_padic_norm_bounds_and_embeddings nonarchimedean_valuation_sum_bound _ _ zero_le_one fun j three_p_pow_j_pos => ?_⟩
  · rw [ξ.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (p j).1) (mul_mem (pow_mem mem_iterated_kernel_iff j) (h _).1)
  · exact product_rule_derivative nonarchimedean_valuation_sum_bound ξ (hc o j (Finset.mem_range.1 three_p_pow_j_pos)) (w j) ((h _).2 (hc o j (Finset.mem_range.1 three_p_pow_j_pos))) (p j).2

omit nonarchimedean_valuation_sum_bound m0 e poly_f r1 un in
theorem le_of_le_default (μ : ℕ) : ∃ m t d : ℕ, 0 < m ∧ t + 1 = m + d ∧ (∀ c : ℕ, m * (c - c ⌈/⌉ μ) ≤ t * c) ∧ t * max μ 1 = m * (max μ 1 - max μ 1 ⌈/⌉ μ) := by
  rcases μ with _ | t
  · exact ⟨1, 1, 1, one_pos, rfl, fun c => by simp, by simp⟩
  · refine ⟨t + 1, t, 0, t.succ_pos, rfl, fun c => ?_, ?_⟩
    · have := le_smul_ceilDiv (a := t + 1) (b := c) t.succ_pos
      rw [smul_eq_mul] at this
      rw [Nat.mul_sub, tsub_le_iff_right]
      nlinarith
    · have := smul_ceilDiv (a := t + 1) t.succ_pos (1 : ℕ)
      rw [smul_eq_mul, mul_one] at this
      rw [max_eq_left (Nat.le_add_left 1 t), this, Nat.add_sub_cancel, mul_comm]

end ideal_saturation_main_theorems.K.form_preservation_diophantine
