import Proofs.symm_matrix_units

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.matrix_entry_bounds_2
open Matrix theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule matrix_quadratic_form_bounds

theorem common_denominator_for_rationals {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ m : ι → ℤ, ∀ l, (N : ℚ) * t l = m l := by
  refine ⟨∏ l, (t l).den, Finset.prod_pos fun l _ => (t l).den_pos,
    fun l => (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)) * (t l).num, fun l => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (t l).den) (Finset.mem_univ l)]
  have hb := Rat.mul_den_eq_num (t l)
  push_cast
  linear_combination (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℚ)) * hb

def prod_except {m : ℕ} (D : Fin m → ℕ) (l : Fin m) : ℕ := ∏ l' ∈ Finset.univ.erase l, D l'

theorem prod_except_mul_eq_full_prod {m : ℕ} (D : Fin m → ℕ) (l : Fin m) : D l * prod_except D l = ∏ l', D l' :=
  Finset.mul_prod_erase Finset.univ D (Finset.mem_univ l)

theorem prod_except_bound {m X : ℕ} (D : Fin m → ℕ) (h : ∀ l, D l ≤ X) (l : Fin m) : prod_except D l ≤ (X + 2) ^ m := by
  calc prod_except D l ≤ X ^ (Finset.univ.erase l).card := Finset.prod_le_pow_card _ _ _ fun l' _ => h l'
    _ ≤ (X + 2) ^ (Finset.univ.erase l).card := Nat.pow_le_pow_left (by omega) _
    _ ≤ (X + 2) ^ m := Nat.pow_le_pow_right (by omega) (Finset.card_erase_le.trans (by simp))

def matrix_entry_from_coefficients {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (i : fin_g_coproduct g) :
    Matrix (fin_g_coproduct g) (Fin r) ℤ :=
  Matrix.of fun k j => ∑ p : Fin (m * r), if p.modNat = j then b p * (prod_except D p.divNat : ℤ) * ψ p.divNat i k else 0

def linear_combination_eval_matrix_entry_bounds {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ)
    (w : Matrix (fin_g_coproduct g) (Fin r) R) (i : fin_g_coproduct g) : R :=
  ∑ p : Fin (m * r), ((b p * (prod_except D p.divNat : ℤ) : ℤ) : R) * ∑ k, (ψ p.divNat i k : R) * w k p.modNat

theorem matrix_entry_sum_eq_linear_combination {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ)
    (b : Fin (m * r) → ℤ) (w : Matrix (fin_g_coproduct g) (Fin r) R) (i : fin_g_coproduct g) :
    ∑ k, ∑ j, ((matrix_entry_from_coefficients ψ D b i k j : ℤ) : R) * w k j = linear_combination_eval_matrix_entry_bounds ψ D b w i := by
  simp only [matrix_entry_from_coefficients, linear_combination_eval_matrix_entry_bounds, Matrix.of_apply, Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  calc ∑ k, ∑ j, ∑ p : Fin (m * r),
        ((if p.modNat = j then b p * (prod_except D p.divNat : ℤ) * ψ p.divNat i k else 0 : ℤ) : R) * w k j
      = ∑ k, ∑ p : Fin (m * r), ∑ j,
        ((if p.modNat = j then b p * (prod_except D p.divNat : ℤ) * ψ p.divNat i k else 0 : ℤ) : R) * w k j :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ k, ∑ p : Fin (m * r), ((b p * (prod_except D p.divNat : ℤ) : ℤ) : R) * ((ψ p.divNat i k : R) * w k p.modNat) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by
          rw [Finset.sum_eq_single p.modNat (fun j _ hj => by rw [if_neg (Ne.symm hj)]; simp) (by simp), if_pos rfl]
          push_cast; ring
    _ = _ := Finset.sum_comm

theorem linear_combination_additive {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ)
    (b b' : Fin (m * r) → ℤ) (w : Matrix (fin_g_coproduct g) (Fin r) R) (i : fin_g_coproduct g) :
    linear_combination_eval_matrix_entry_bounds ψ D (b + b') w i = linear_combination_eval_matrix_entry_bounds ψ D b w i + linear_combination_eval_matrix_entry_bounds ψ D b' w i := by
  simp only [linear_combination_eval_matrix_entry_bounds, Pi.add_apply, add_mul, Int.cast_add, Finset.sum_add_distrib]

theorem linear_combination_smul {R : Type} [CommRing R] {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (c : ℤ)
    (b : Fin (m * r) → ℤ) (w : Matrix (fin_g_coproduct g) (Fin r) R) (i : fin_g_coproduct g) :
    linear_combination_eval_matrix_entry_bounds ψ D (c • b) w i = (c : R) * linear_combination_eval_matrix_entry_bounds ψ D b w i := by
  simp only [linear_combination_eval_matrix_entry_bounds, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem linear_combination_left_mult {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (a : matrix_over g ℚ)
    (hc : ∀ l, a * omega_is_good (ψ l) = omega_is_good (ψ l) * a) (w : Matrix (fin_g_coproduct g) (Fin r) ℚ) (i : fin_g_coproduct g) :
    linear_combination_eval_matrix_entry_bounds ψ D b (a * w) i = ∑ i', a i i' * linear_combination_eval_matrix_entry_bounds ψ D b w i' := by
  have step : ∀ l (j : Fin r), ∑ k, (ψ l i k : ℚ) * (a * w) k j = ∑ i', a i i' * ∑ k, (ψ l i' k : ℚ) * w k j := by
    intro l j
    have := congrFun (congrFun (show omega_is_good (ψ l) * (a * w) = a * (omega_is_good (ψ l) * w) by
      rw [← Matrix.mul_assoc, ← hc l, Matrix.mul_assoc]) i) j
    simpa [Matrix.mul_apply, omega_is_good] using this
  simp only [linear_combination_eval_matrix_entry_bounds, step]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring

theorem linear_combination_real_formula {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (hD : ∀ l, 0 < D l)
    (b : Fin (m * r) → ℤ) (v : theta_series_lie_algebra.is_product_function g r ℝ) (i : fin_g_coproduct g) :
    linear_combination_eval_matrix_entry_bounds ψ D b v i = ((∏ l, D l : ℕ) : ℝ) *
      ((of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (omega_is_good (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ *ᵥ
        fun j => (b j : ℝ)) i := by
  simp only [linear_combination_eval_matrix_entry_bounds, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    toR, omega_is_good, Matrix.map_apply, Rat.cast_intCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h_prime_2 : (D p.divNat : ℝ) ≠ 0 := by exact_mod_cast (hD _).ne'
  rw [← prod_except_mul_eq_full_prod D p.divNat]
  push_cast
  field_simp

theorem sum_fin_mul_reindex {M : Type} [AddCommMonoid M] {m r : ℕ} (F : Fin m → Fin r → M) :
    ∑ p : Fin (m * r), F p.divNat p.modNat = ∑ l, ∑ j, F l j := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  rfl

theorem linear_combination_rational_scaling {R : Type} [Field R] [CharZero R] {g r m : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ)
    (φ : Fin r → matrix_over g ℚ) (t : Fin r → Fin m → ℚ) (phi_decomposition : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ))
    (N : ℕ) (n : Fin (m * r) → ℤ) (hn : ∀ p : Fin (m * r), (N : ℚ) * (t p.modNat p.divNat * D p.divNat) = n p)
    (w : Matrix (fin_g_coproduct g) (Fin r) R) (i : fin_g_coproduct g) :
    linear_combination_eval_matrix_entry_bounds ψ D n w i = (N : R) * ((∏ l, D l : ℕ) : R) * ∑ j, ∑ k, ((φ j i k : ℚ) : R) * w k j := by
  have hn' : ∀ p : Fin (m * r), ((n p : ℤ) : R) = (N : R) * ((t p.modNat p.divNat : ℚ) : R) * (D p.divNat : R) :=
    fun p => by
      have := congrArg (Rat.cast : ℚ → R) (hn p)
      push_cast at this
      rw [← this]; ring
  simp only [linear_combination_eval_matrix_entry_bounds, Int.cast_mul, hn', phi_decomposition, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]
  refine (sum_fin_mul_reindex (fun l j => (N : R) * ((t j l : ℚ) : R) * (D l : R) * (((prod_except D l : ℕ) : ℤ) : R) *
    ∑ k, (ψ l i k : R) * w k j)).trans ?_
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← prod_except_mul_eq_full_prod D l]
  push_cast
  ring

theorem matrix_entry_bound_matrix_entry_bounds {g r m X : ℕ} (ψ : Fin m → matrix_over g ℤ) (D : Fin m → ℕ) (b : Fin (m * r) → ℤ) (i : fin_g_coproduct g)
    (hb : ∀ p, |b p| ≤ X) (hψ : ∀ l i k, |ψ l i k| ≤ X) (hD : ∀ l, D l ≤ X) (k : fin_g_coproduct g) (j : Fin r) :
    |matrix_entry_from_coefficients ψ D b i k j| ≤ ((m * r : ℕ) : ℤ) * ((X : ℤ) * ((X : ℤ) + 2) ^ m * X) := by
  simp only [matrix_entry_from_coefficients, Matrix.of_apply]
  have hPe : ∀ l, ((prod_except D l : ℕ) : ℤ) ≤ ((X : ℤ) + 2) ^ m := fun l => by exact_mod_cast prod_except_bound D hD l
  calc |∑ p : Fin (m * r), (if p.modNat = j then b p * (prod_except D p.divNat : ℤ) * ψ p.divNat i k else 0)|
      ≤ ∑ p : Fin (m * r), |(if p.modNat = j then b p * (prod_except D p.divNat : ℤ) * ψ p.divNat i k else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin (m * r), (X : ℤ) * ((X : ℤ) + 2) ^ m * X := Finset.sum_le_sum fun p _ => by
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (prod_except D p.divNat : ℤ) by positivity)]
          exact mul_le_mul (mul_le_mul (hb p) (hPe _) (by positivity) (by positivity)) (hψ _ _ _) (abs_nonneg _)
            (by positivity)
        · simp only [abs_zero]; positivity
    _ = _ := by simp

theorem power_bound_from_linear (R X M : ℕ) (hM : 1 ≤ M) : R * (X * (M * X)) + X + 1 + 2 ≤ (X + 2) ^ (R + 3 + 2) * M := by
  have h1 := nat_pow_two_bound (R + 3) X
  have h2 : X * X ≤ (X + 2) ^ 2 := by nlinarith
  have h3 : X + 3 ≤ 3 * (X + 2) ^ 2 := by nlinarith
  have z_sub_x_ne_zero : M * (X * X) ≤ M * (X + 2) ^ 2 := Nat.mul_le_mul_left M h2
  have h7 : X * (M * X) ≤ (X + 2) ^ 2 * M := by nlinarith
  have h5 : R * (X * (M * X)) ≤ R * ((X + 2) ^ 2 * M) := Nat.mul_le_mul_left R h7
  have reduction_coordinate_height_dichotomy : 3 * (X + 2) ^ 2 ≤ 3 * (X + 2) ^ 2 * M := Nat.le_mul_of_pos_right _ hM
  have h4 : R * (X * (M * X)) + X + 1 + 2 ≤ (R + 3) * (X + 2) ^ 2 * M := by nlinarith
  calc _ ≤ _ := h4
    _ ≤ (X + 2) ^ (R + 3) * (X + 2) ^ 2 * M := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl
    _ = _ := by rw [← pow_add]
