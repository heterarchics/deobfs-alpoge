module

public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

namespace box_encoding_distance

noncomputable def eval_sparse_power_series (p : ℤ × ℤ) : euclidean_plane := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem integer_pair_to_real_pair_injective : Function.Injective eval_sparse_power_series := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : euclidean_plane => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : euclidean_plane => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem distance_formula_box_encoding_distance (p q : ℤ × ℤ) :
    dist (eval_sparse_power_series p) (eval_sparse_power_series q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [eval_sparse_power_series, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem distance_l1_bound (p q : ℤ × ℤ) :
    dist (eval_sparse_power_series p) (eval_sparse_power_series q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [distance_formula_box_encoding_distance, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem distance_bound_by_m {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (eval_sparse_power_series p) (eval_sparse_power_series q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [distance_formula_box_encoding_distance, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem distance_equals_m {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (eval_sparse_power_series p) (eval_sparse_power_series q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [distance_formula_box_encoding_distance, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def build_triple (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem box_coordinate_monotone (hh : 0 < h) {t t' : ℤ} (h_norm_sq_nonneg : t ≤ t') : build_triple h s t ≤ build_triple h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem box_coordinate_lower_bound (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ build_triple h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem box_coordinate_upper_bound (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : build_triple h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem box_shift_sum_equals_one (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |build_triple h s t - build_triple h s (t + 2)| = 1 := by
  have reduce_polynomial_identity_to_S (s : ℕ) : |build_triple h s t - build_triple h s (t + 2)| = build_triple h (s + 1) t - build_triple h s t := by
    have e : build_triple h s (t + 2) = build_triple h (s + 1) t := by
      unfold build_triple
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (box_coordinate_monotone hh (by omega))), e]
  have hlast : build_triple h h t = build_triple h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [build_triple] using this
  rw [sum_congr rfl fun s _ => reduce_polynomial_identity_to_S s, sum_range_sub fun s => build_triple h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (build_triple h s p.1, build_triple h s p.2)

def field_lifting_and_implicit_function (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem field_lifting_and_implicit_function.sum_le_dist (hh : 0 < h) {p q : ℤ × ℤ} (hpq : field_lifting_and_implicit_function p q) :
    ∑ s ∈ range h, dist (eval_sparse_power_series (box h s p)) (eval_sparse_power_series (box h s q)) ≤ √2 / 2 := by
  have h_k_g_snd : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using box_shift_sum_equals_one hh _
  refine (sum_le_sum fun s _ => distance_l1_bound _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, h_k_g_snd, Int.cast_one, mul_one]

theorem unit_existence_for_update (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, field_lifting_and_implicit_function (p w) (q w) ∨ field_lifting_and_implicit_function (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (eval_sparse_power_series (box h s (p w))) (eval_sparse_power_series (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have h_sieve_weight (w : W) : ∑ s ∈ range h, dist (eval_sparse_power_series (box h s (p w))) (eval_sparse_power_series (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.sum_le_dist hh
    · simpa only [dist_comm] using hw.sum_le_dist hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (eval_sparse_power_series (box h s (p w))) (eval_sparse_power_series (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (eval_sparse_power_series (box h s (p w))) (eval_sparse_power_series (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_sieve_weight w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end box_encoding_distance

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
