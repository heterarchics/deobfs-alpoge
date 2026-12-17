module

public import Proofs.tensor_balance_index

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

namespace box_encoding_distance

noncomputable def valuation_subring_from_prime_ideal_valuation_galois_descent (p : ℤ × ℤ) : grid_pair := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem cyclic_shift_map_is_injective : Function.Injective valuation_subring_from_prime_ideal_valuation_galois_descent := by
  intro p q hpq
  have h0 := congrArg (· 0) hpq
  have h1 := congrArg (· 1) hpq
  simp only [valuation_subring_from_prime_ideal_valuation_galois_descent, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  have e1 : (p.1 : ℝ) = q.1 := by linarith
  have e2 : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)

theorem dist_embedding_formula (p q : ℤ × ℤ) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent p) (valuation_subring_from_prime_ideal_valuation_galois_descent q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp only [valuation_subring_from_prime_ideal_valuation_galois_descent, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Real.dist_eq, sq_abs]
  ring

theorem dist_embedding_upper_bound (p q : ℤ × ℤ) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent p) (valuation_subring_from_prime_ideal_valuation_galois_descent q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  rw [dist_embedding_formula, Real.sqrt_le_iff]
  push_cast
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, div_pow, h2]
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_embedding_bounded_by_m {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent p) (valuation_subring_from_prime_ideal_valuation_galois_descent q) ≤ m := by
  have e1 : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans e1
  rw [dist_embedding_formula, Real.sqrt_le_iff]
  refine ⟨hm, ?_⟩
  nlinarith [sq_abs ((p.1 : ℝ) - q.1), sq_abs ((p.2 : ℝ) - q.2),
    mul_self_le_mul_self (abs_nonneg _) e1, mul_self_le_mul_self (abs_nonneg _) e2]

theorem dist_embedding_equal_coords {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (valuation_subring_from_prime_ideal_valuation_galois_descent p) (valuation_subring_from_prime_ideal_valuation_galois_descent q) = m := by
  have e1 : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have e2 : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_embedding_formula, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), e1, e2,
    add_self_div_two, Real.sqrt_sq (Nat.cast_nonneg m)]

def build_triple (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem monotone_in_t_box_encoding_distance (hh : 0 < h) {t t' : ℤ} (h_norm_sq_nonneg : t ≤ t') : build_triple h s t ≤ build_triple h s t' := by
  unfold build_triple
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem lower_bound_box_encoding_distance (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ build_triple h s t := by
  have : (0 : ℤ) ≤ s := by positivity
  exact Int.le_ediv_of_mul_le (by omega) (by linarith)

theorem upper_bound_box_encoding_distance (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : build_triple h s t ≤ m := by
  have : (s : ℤ) < h := by exact_mod_cast hs
  exact Int.lt_add_one_iff.mp
    (Int.ediv_lt_of_lt_mul (by omega) (show t + 2 * s < (m + 1) * (2 * h) by linarith))

theorem shift_sum_equals_one (hh : 0 < h) (t : ℤ) :
    ∑ s ∈ range h, |build_triple h s t - build_triple h s (t + 2)| = 1 := by
  have e : ∀ s, build_triple h s (t + 2) = build_triple h (s + 1) t := fun s => by
    unfold build_triple; congr 1; push_cast; ring
  have mono : ∀ s, build_triple h s t ≤ build_triple h (s + 1) t := fun s =>
    Int.ediv_le_ediv (by omega) (by push_cast; omega)
  rw [Finset.sum_congr rfl fun s _ => by
    rw [e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono s))]]
  refine (Finset.sum_range_sub (fun s => build_triple h s t) h).trans ?_
  show build_triple h h t - build_triple h 0 t = 1
  unfold build_triple
  rw [show t + 2 * (h : ℤ) = t + 1 * (2 * h) by ring, Int.add_mul_ediv_right _ _ (by omega)]
  simp

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (build_triple h s p.1, build_triple h s p.2)

def matrix_reduction_relation (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem matrix_reduction_relation.box_distance_bound (hh : 0 < h) {p q : ℤ × ℤ} (hpq : matrix_reduction_relation p q) :
    ∑ s ∈ range h, dist (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s p)) (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s q)) ≤ √2 / 2 := by
  refine (Finset.sum_le_sum fun s _ => dist_embedding_upper_bound _ _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Int.cast_sum, Finset.sum_add_distrib]
  rcases hpq with rfl | rfl <;> simp [box, shift_sum_equals_one hh]

theorem nonvanishing_shift_exists (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, matrix_reduction_relation (p w) (q w) ∨ matrix_reduction_relation (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s (p w))) (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s (q w)))
      ≤ √2 / (2 * h) * ∑ w, load w := by
  have hh' : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have key : ∑ s ∈ range h, ∑ w, load w * dist (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s (p w))) (valuation_subring_from_prime_ideal_valuation_galois_descent (box h s (q w)))
      ≤ ∑ s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    rw [Finset.sum_comm, Finset.sum_const, card_range, nsmul_eq_mul]
    calc _ ≤ ∑ w, load w * (√2 / 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (hl w)
          rcases hpq w with h' | h'
          · exact h'.box_distance_bound hh
          · simpa only [dist_comm] using h'.box_distance_bound hh
      _ = h * (√2 / (2 * h) * ∑ w, load w) := by rw [← Finset.sum_mul]; field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') key
  exact ⟨s, mem_range.1 hs, hle⟩

end box_encoding_distance

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
