import Proofs.theta_series_torus_lattice

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.matrix_entry_bounds_2
open Matrix theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_height_and_submodule matrix_quadratic_form_bounds
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (automorphic_data_structure_automorphic_equivariance_bounds)

theorem symm_matrix_entry_swap {R : Type} {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : A.IsSymm) (i j : Fin n) : A j i = A i j := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun h.eq i) j

theorem symm_trace_product_as_sum {R : Type} [CommRing R] {n : ℕ} (χ S : Matrix (Fin n) (Fin n) R) (h : χ.IsSymm) :
    (χ * S).trace = ∑ i, ∑ j, χ i j * S i j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symm_matrix_entry_swap h]

theorem int_symm_trace_product_cast {R : Type} [CommRing R] {n : ℕ} (χ : Matrix (Fin n) (Fin n) ℤ) (h : χ.IsSymm)
    (S : Matrix (Fin n) (Fin n) R) : (χ.map (Int.cast : ℤ → R) * S).trace = ∑ i, ∑ j, (χ i j : R) * S i j := by
  rw [symm_trace_product_as_sum _ _ (h.map _)]; rfl

def matrix_unit_entry {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
def sc_from_ack {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℤ := matrix_unit_entry i j - matrix_unit_entry j i

theorem matrix_unit_contraction_gives_entry {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) (w : Matrix (Fin n) (Fin n) R) :
    ∑ a, ∑ b, ((matrix_unit_entry i j a b : ℤ) : R) * w a b = w i j := by
  rw [Finset.sum_eq_single i (fun a _ ha => by simp [matrix_unit_entry, ha]) (by simp),
    Finset.sum_eq_single j (fun b _ hb => by simp [matrix_unit_entry, hb]) (by simp)]
  simp [matrix_unit_entry]

theorem antisym_unit_contraction_gives_difference {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) (w : Matrix (Fin n) (Fin n) R) :
    ∑ a, ∑ b, ((sc_from_ack i j a b : ℤ) : R) * w a b = w i j - w j i := by
  simp only [sc_from_ack, Matrix.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, matrix_unit_contraction_gives_entry]

theorem antisym_unit_entry_bounded {n : ℕ} (i j a b : Fin n) {N : ℤ} (h : 1 ≤ N) : |sc_from_ack i j a b| ≤ N := by
  simp only [sc_from_ack, matrix_unit_entry, Matrix.sub_apply, Matrix.of_apply]
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

theorem symplectic_int_cast_real (g : ℕ) {R : Type} [CommRing R] : (J (Fin g) ℤ).map (Int.cast : ℤ → R) = J (Fin g) R := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;> simp [Matrix.J, Matrix.one_apply, h]

theorem all_ones_entry_bounded {g : ℕ} (i j : fin_g_coproduct g) : |J (Fin g) ℤ i j| ≤ 1 := by
  rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;> simp [Matrix.J, Matrix.one_apply, h]

def commutator_form_matrix {g r : ℕ} (p q : theta_series_lie_algebra.is_product_function g r ℤ) : Matrix (Fin r) (Fin r) ℤ := qᵀ * J (Fin g) ℤ * p - pᵀ * J (Fin g) ℤ * q

theorem commutator_form_cast_compat {g r : ℕ} (p q : theta_series_lie_algebra.is_product_function g r ℤ) :
    (commutator_form_matrix p q).map (Int.cast : ℤ → ℚ) = make_tuple (p.map (Int.cast : ℤ → ℚ)) (q.map Int.cast) := by
  simp only [make_tuple, ← symplectic_int_cast_real g (R := ℚ)]
  ext a b
  simp [commutator_form_matrix, Matrix.mul_apply]

theorem matrix_product_entry_bound_matrix_entry_bounds {l m n : Type} [Fintype m] (A : Matrix l m ℤ) (B : Matrix m n ℤ) (a b : ℤ)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i : l) (k : n) :
    |(A * B) i k| ≤ Fintype.card m * (a * b) := by
  rw [Matrix.mul_apply]
  calc |∑ j, A i j * B j k| ≤ ∑ j, |A i j * B j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : m, a * b := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]; exact mul_le_mul (hA i j) (hB j k) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    _ = Fintype.card m * (a * b) := by simp

theorem bound_linear_combination_matrix_entry {k n : ℕ} (b : Fin k → ℤ) (χ : Fin k → Matrix (Fin n) (Fin n) ℤ) (B C : ℤ)
    (hb : ∀ l, |b l| ≤ B) (hχ : ∀ l i j, |χ l i j| ≤ C) (i j : Fin n) :
    |(∑ l, b l • χ l) i j| ≤ (k : ℤ) * (B * C) := by
  rw [Matrix.sum_apply]
  calc |∑ l, (b l • χ l) i j| ≤ ∑ l, |(b l • χ l) i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin k, B * C := Finset.sum_le_sum fun l _ => by
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul (hb l) (hχ l i j) (abs_nonneg _) ((abs_nonneg _).trans (hb l))
    _ = (k : ℤ) * (B * C) := by simp

theorem inner_product_linear_combination_swap {R : Type} [CommRing R] {n k : ℕ} (b : Fin k → ℤ) (χ : Fin k → Matrix (Fin n) (Fin n) ℤ)
    (w : Matrix (Fin n) (Fin n) R) :
    ∑ i, ∑ j, (((∑ l, b l • χ l) i j : ℤ) : R) * w i j = ∑ l, (b l : R) * ∑ i, ∑ j, (χ l i j : R) * w i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem bracket_is_symmetric {g r : ℕ} (p q : theta_series_lie_algebra.is_product_function g r ℚ) : (make_tuple p q).IsSymm := by
  show (make_tuple p q)ᵀ = make_tuple p q
  simp only [make_tuple, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.J_transpose,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

theorem pairing_add_left_matrix_entry_bounds {g r : ℕ} (p p' q : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple (p + p') q = make_tuple p q + make_tuple p' q := by
  simp only [make_tuple, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add]; abel
theorem pairing_add_right_matrix_entry_bounds {g r : ℕ} (p q q' : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple p (q + q') = make_tuple p q + make_tuple p q' := by
  simp only [make_tuple, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add]; abel
theorem pairing_smul_left_matrix_entry_bounds {g r : ℕ} (c : ℚ) (p q : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple (c • p) q = c • make_tuple p q := by
  simp only [make_tuple, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, smul_sub]
theorem pairing_smul_right_matrix_entry_bounds {g r : ℕ} (c : ℚ) (p q : theta_series_lie_algebra.is_product_function g r ℚ) : make_tuple p (c • q) = c • make_tuple p q := by
  simp only [make_tuple, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_smul, smul_sub]

theorem trace_orthogonality_span {g r : ℕ} (χ : Matrix (Fin r) (Fin r) ℚ) (G : Set (theta_series_lie_algebra.is_product_function g r ℚ))
    (h : ∀ w ∈ G, ∀ w' ∈ G, (χ * make_tuple w w').trace = 0) :
    ∀ w ∈ Submodule.span ℚ G, ∀ w' ∈ Submodule.span ℚ G, (χ * make_tuple w w').trace = 0 := by
  have h1 : ∀ w ∈ G, ∀ w' ∈ Submodule.span ℚ G, (χ * make_tuple w w').trace = 0 := by
    intro w hw w' hw'
    induction hw' using Submodule.span_induction with
    | mem x hx => exact h w hw x hx
    | zero => simp [make_tuple]
    | add x y _ _ hx hy => rw [pairing_add_right_matrix_entry_bounds, Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [pairing_smul_right_matrix_entry_bounds, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
  intro w hw w' hw'
  induction hw using Submodule.span_induction with
  | mem x hx => exact h1 x hx w' hw'
  | zero => simp [make_tuple]
  | add x y _ _ hx hy => rw [pairing_add_left_matrix_entry_bounds, Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [pairing_smul_left_matrix_entry_bounds, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem nat_pow_two_bound (k Y : ℕ) : k ≤ (Y + 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Nat.one_le_pow k (Y + 2) (by omega)
    nlinarith

theorem nat_plus_one_le_pow_of_two_le (m₀ X : ℕ) : 2 * (m₀ * (m₀ * X * X)) + 1 + 2 ≤ (X + 2) ^ (2 * m₀ * m₀ + 3 + 2) := by
  have h1 := nat_pow_two_bound (2 * m₀ * m₀ + 3) X
  have h2 : X * X ≤ (X + 2) ^ 2 := by nlinarith
  have h3 : 1 ≤ (X + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h5 : m₀ * m₀ * (X * X) ≤ m₀ * m₀ * (X + 2) ^ 2 := Nat.mul_le_mul_left _ h2
  have h4 : 2 * (m₀ * (m₀ * X * X)) + 1 + 2 ≤ (2 * m₀ * m₀ + 3) * (X + 2) ^ 2 := by nlinarith
  calc _ ≤ _ := h4
    _ ≤ (X + 2) ^ (2 * m₀ * m₀ + 3) * (X + 2) ^ 2 := Nat.mul_le_mul h1 le_rfl
    _ = _ := by rw [← pow_add]

theorem pow_le_pow_bound (R Y N : ℕ) (hN : 1 ≤ N) : R * (Y * N) + Y * Y + Y + 1 + 2 ≤ (Y + 2) ^ (R + 3 + 2) * N := by
  have h1 := nat_pow_two_bound (R + 3) Y
  have h2 : Y ≤ (Y + 2) ^ 2 := by nlinarith
  have h3 : Y * Y + Y + 3 ≤ 3 * (Y + 2) ^ 2 := by nlinarith
  have h5 : R * (Y * N) ≤ R * ((Y + 2) ^ 2 * N) := Nat.mul_le_mul_left R (Nat.mul_le_mul_right N h2)
  have reduction_coordinate_height_dichotomy : 3 * (Y + 2) ^ 2 ≤ 3 * (Y + 2) ^ 2 * N := Nat.le_mul_of_pos_right _ hN
  have h4 : R * (Y * N) + Y * Y + Y + 1 + 2 ≤ (R + 3) * (Y + 2) ^ 2 * N := by nlinarith
  calc _ ≤ _ := h4
    _ ≤ (Y + 2) ^ (R + 3) * (Y + 2) ^ 2 * N := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl
    _ = _ := by rw [← pow_add]

theorem bound_matrix_monotone {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : bounded_rational_submodule U N) (le : N ≤ N') :
    bounded_rational_submodule U N' := by
  unfold bounded_rational_submodule at h ⊢
  intro x hx
  refine Submodule.span_mono ?_ (h hx)
  rintro A ⟨hA, B, hB, e⟩
  exact ⟨hA, B, fun i j => (hB i j).trans (by exact_mod_cast le), e⟩

theorem rational_finite_set_common_denominator {k : ℕ} (t : Fin k → ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ m : Fin k → ℤ, ∀ l, (N : ℚ) * t l = m l := by
  refine ⟨∏ l, (t l).den, Finset.prod_pos fun l _ => (t l).den_pos,
    fun l => (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)) * (t l).num, fun l => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (t l).den) (Finset.mem_univ l)]
  have hb := Rat.mul_den_eq_num (t l)
  push_cast
  linear_combination (∏ l' ∈ Finset.univ.erase l, ((t l').den : ℚ)) * hb

theorem height_bind_le {r N : ℕ} (W : Submodule ℚ (Matrix (Fin r) (Fin r) ℚ)) (hW : bounded_rational_submodule W N) :
    ∃ χ : Fin (r * r) → Matrix (Fin r) (Fin r) ℤ, (∀ l, (χ l).map (Int.cast : ℤ → ℚ) ∈ W ∧ ∀ i j, |χ l i j| ≤ N) ∧
      W ≤ Submodule.span ℚ (Set.range fun l => (χ l).map (Int.cast : ℤ → ℚ)) := by
  classical
  let T := {B : Matrix (Fin r) (Fin r) ℤ // B.map (Int.cast : ℤ → ℚ) ∈ W ∧ ∀ i j, |B i j| ≤ N}
  let v : T → Matrix (Fin r) (Fin r) ℚ := fun B => B.1.map Int.cast
  obtain ⟨b, hbs, h_deformation, hli⟩ := exists_linearIndependent ℚ (Set.range v)
  have hfin : b.Finite := hli.set_finite_of_isNoetherian
  letI : Fintype b := hfin.fintype
  have hcard : Fintype.card b ≤ r * r := by
    simpa [Module.finrank_matrix] using hli.fintype_card_le_finrank
  let e : b ↪ Fin (r * r) := (Fintype.equivFin b).toEmbedding.trans (Fin.castLEEmb hcard)
  have pick : ∀ x : b, ∃ t : T, v t = x.1 := fun x => hbs x.2
  let χ : Fin (r * r) → Matrix (Fin r) (Fin r) ℤ := fun l =>
    if h : ∃ x, e x = l then (Classical.choose (pick (Classical.choose h))).1 else 0
  have h_chi_property : ∀ x : b, (χ (e x)).map (Int.cast : ℤ → ℚ) = x.1 := by
    intro x
    have h : ∃ y, e y = e x := ⟨x, rfl⟩
    have hy : Classical.choose h = x := e.injective (Classical.choose_spec h)
    have : χ (e x) = (Classical.choose (pick (Classical.choose h))).1 := dif_pos h
    rw [this, hy]
    exact Classical.choose_spec (pick x)
  refine ⟨χ, fun l => ?_, ?_⟩
  · by_cases h : ∃ x, e x = l
    · have : χ l = (Classical.choose (pick (Classical.choose h))).1 := dif_pos h
      rw [this]; exact (Classical.choose (pick (Classical.choose h))).2
    · have : χ l = 0 := dif_neg h
      rw [this]
      refine ⟨?_, fun i j => by simp⟩
      convert W.zero_mem
      ext; simp
  · intro w hw
    have h2 : Submodule.span ℚ {A ∈ W | ∃ B : Matrix (Fin r) (Fin r) ℤ, (∀ i j, |B i j| ≤ N) ∧
        B.map (Int.cast : ℤ → ℚ) = A} ≤ Submodule.span ℚ (Set.range v) :=
      Submodule.span_mono (by rintro A ⟨hA, B, hB, rfl⟩; exact ⟨⟨B, hA, hB⟩, rfl⟩)
    rw [← h_deformation] at h2
    refine Submodule.span_le.2 ?_ (h2 (hW hw))
    intro x hx
    exact Submodule.subset_span ⟨e ⟨x, hx⟩, h_chi_property ⟨x, hx⟩⟩
