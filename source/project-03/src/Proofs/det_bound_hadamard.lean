module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Matrix

variable {L D : ℕ}

private def alternating_sum_with_integer_coefficients {α : Type*} [CommRing α] {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x : Fin L → α) : α :=
  ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * x (prodLift_x i) * (N i : α)

private def block_matrix_construction_gaussian_theta_transformations (C' : Fin L → Fin D → ℤ) {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j => vecCons (w (prodLift_x i)) (fun j' => C' (prodLift_x i) (S j')) j

private def submatrix_det_with_extra_row (C' : Fin L → Fin D → ℤ) {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (i : Fin (k + 1)) : ℤ :=
  (Matrix.of fun a b => C' (prodLift_x (i.succAbove a)) (S b)).det

private def exists_nonsingular_submatrix_height_and_lattice_definitions (C' : Fin L → Fin D → ℤ) (k : ℕ) : Prop :=
  ∃ (R : Fin k → Fin L) (S : Fin k → Fin D), (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0

private theorem block_matrix_det_formula (C' : Fin L → Fin D → ℤ) {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    (block_matrix_construction_gaussian_theta_transformations C' prodLift_x S w).det = alternating_sum_with_integer_coefficients prodLift_x (submatrix_det_with_extra_row C' prodLift_x S) w := by
  rw [det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (block_matrix_construction_gaussian_theta_transformations C' prodLift_x S w).submatrix i.succAbove Fin.succ =
      Matrix.of fun a b => C' (prodLift_x (i.succAbove a)) (S b) := by
    ext a b
    simp [block_matrix_construction_gaussian_theta_transformations]
  rw [h]
  simp [block_matrix_construction_gaussian_theta_transformations, submatrix_det_with_extra_row]

private theorem det_sum_over_single_basis (C' : Fin L → Fin D → ℤ) {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (S : Fin k → Fin D) (w : Fin L → ℤ) :
    ∑ r, (block_matrix_construction_gaussian_theta_transformations C' prodLift_x S (Pi.single r 1)).det * w r =
      alternating_sum_with_integer_coefficients prodLift_x (submatrix_det_with_extra_row C' prodLift_x S) w := by
  simp only [block_matrix_det_formula, alternating_sum_with_integer_coefficients, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

private theorem det_bound_by_hadamard (C' : Fin L → Fin D → ℤ) {H : ℕ}
    (hC : ∀ r d, |C' r d| ≤ H) {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L) (S : Fin k → Fin D)
    (r : Fin L) : |(block_matrix_construction_gaussian_theta_transformations C' prodLift_x S (Pi.single r 1)).det| ≤ factorial_power_bound_height_and_lattice_definitions_4 L H := by
  by_cases hinj : Function.Injective prodLift_x
  · have hk : k + 1 ≤ L := by simpa using Fintype.card_le_of_injective prodLift_x hinj
    have h_p_divides : ∀ i j, AbsoluteValue.abs (block_matrix_construction_gaussian_theta_transformations C' prodLift_x S (Pi.single r 1) i j) ≤
        ((H : ℤ) + 1) := by
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [block_matrix_construction_gaussian_theta_transformations, of_apply, cons_val_zero, AbsoluteValue.abs_apply,
          Pi.single_apply]
        split_ifs
        · simp
        · simp
          positivity
      | succ j =>
        simp only [block_matrix_construction_gaussian_theta_transformations, of_apply, cons_val_succ, AbsoluteValue.abs_apply]
        linarith [hC (prodLift_x i) (S j)]
    have det_bound_divisibility := det_le h_p_divides
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at det_bound_divisibility
    refine det_bound_divisibility.trans ?_
    simp only [factorial_power_bound_height_and_lattice_definitions_4, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have h1 : ((k + 1).factorial : ℤ) ≤ (L.factorial : ℤ) := by
      exact_mod_cast Nat.factorial_le hk
    have h2 : ((H : ℤ) + 1) ^ (k + 1) ≤ ((H : ℤ) + 1) ^ L :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg H : (0 : ℤ) ≤ H)]) hk
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · obtain ⟨i, j, hij, kernel_nonzero⟩ : ∃ i j, prodLift_x i = prodLift_x j ∧ i ≠ j := by
      simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, kernel_nonzero⟩ := hinj
      exact ⟨i, j, hij, kernel_nonzero⟩
    rw [det_zero_of_row_eq kernel_nonzero (by funext b; simp [block_matrix_construction_gaussian_theta_transformations, hij])]
    simp

private theorem nonzero_det_implies_injective {C' : Fin L → Fin D → ℤ} {k : ℕ} {R : Fin k → Fin L}
    {S : Fin k → Fin D} (h : (Matrix.of fun a b => C' (R a) (S b)).det ≠ 0) :
    Function.Injective R := by
  intro a a' h_le_trans
  by_contra kernel_nonzero
  exact h (det_zero_of_row_eq kernel_nonzero (by funext b; simp [h_le_trans]))

private theorem maximal_nonsingular_rank_exists (C' : Fin L → Fin D → ℤ) :
    ∃ k, exists_nonsingular_submatrix_height_and_lattice_definitions C' k ∧ ¬ exists_nonsingular_submatrix_height_and_lattice_definitions C' (k + 1) := by
  by_contra hcon
  push Not at hcon
  have cubic_diophantine_bound_for_helper_fn : ∀ k, exists_nonsingular_submatrix_height_and_lattice_definitions C' k := by
    intro k
    induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, by simp⟩
    | succ k ih => exact hcon k ih
  obtain ⟨R, S, h⟩ := cubic_diophantine_bound_for_helper_fn (L + 1)
  have := Fintype.card_le_of_injective R (nonzero_det_implies_injective h)
  simp at this

private theorem int_to_rat_cast {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L) (N : Fin (k + 1) → ℤ)
    (x : Fin L → ℤ) :
    ((alternating_sum_with_integer_coefficients prodLift_x N x : ℤ) : ℚ) = alternating_sum_with_integer_coefficients prodLift_x N fun r => (x r : ℚ) := by
  simp [alternating_sum_with_integer_coefficients]

private theorem sub_distributive_height_and_lattice_definitions {α : Type*} [CommRing α] {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (x y : Fin L → α) :
    alternating_sum_with_integer_coefficients prodLift_x N (fun r => x r - y r) = alternating_sum_with_integer_coefficients prodLift_x N x - alternating_sum_with_integer_coefficients prodLift_x N y := by
  simp only [alternating_sum_with_integer_coefficients, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem linear_combination_height_and_lattice_definitions {α : Type*} [CommRing α] {k : ℕ} (prodLift_x : Fin (k + 1) → Fin L)
    (N : Fin (k + 1) → ℤ) (A : Fin L → Fin D → α) (t : Fin D → α) :
    alternating_sum_with_integer_coefficients prodLift_x N (fun r => ∑ d, A r d * t d) =
      ∑ d, t d * alternating_sum_with_integer_coefficients prodLift_x N (fun r => A r d) := by
  simp only [alternating_sum_with_integer_coefficients, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem vanishes_on_complement {α : Type*} [CommRing α] {k : ℕ} (l : Fin L)
    (R : Fin k → Fin L) (N : Fin (k + 1) → ℤ) (x : Fin L → α) (hx : ∀ a, x (R a) = 0) :
    alternating_sum_with_integer_coefficients (vecCons l R) N x = x l * N 0 := by
  simp [alternating_sum_with_integer_coefficients, Fin.sum_univ_succ, hx]

theorem integer_kernel_characterization_main : integer_kernel_characterization := by
  intro L D H C' hC
  obtain ⟨k, ⟨R, S, hM⟩, hmax⟩ := maximal_nonsingular_rank_exists C'
  refine ⟨fun l r => (block_matrix_construction_gaussian_theta_transformations C' (vecCons l R) S (Pi.single r 1)).det,
    fun l r => det_bound_by_hadamard C' hC _ S r, fun v => ?_⟩
  simp only [det_sum_over_single_basis]
  have hcol : ∀ l d,
      alternating_sum_with_integer_coefficients (vecCons l R) (submatrix_det_with_extra_row C' (vecCons l R) S) (fun r => C' r d) = 0 := by
    intro l d
    rw [← block_matrix_det_formula]
    by_contra kernel_nonzero
    refine hmax ⟨vecCons l R, vecCons d S, ?_⟩
    convert kernel_nonzero using 2
    ext i j
    cases j using Fin.cases <;> simp [block_matrix_construction_gaussian_theta_transformations]
  have h_deformation : ∀ l (t : Fin D → ℚ), alternating_sum_with_integer_coefficients (vecCons l R) (submatrix_det_with_extra_row C' (vecCons l R) S)
      (fun r => ∑ d, (C' r d : ℚ) * t d) = 0 := by
    intro l t
    rw [linear_combination_height_and_lattice_definitions]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h := congrArg (fun x : ℤ => (x : ℚ)) (hcol l d)
    simp only [int_to_rat_cast, Int.cast_zero] at h
    rw [h, mul_zero]
  constructor
  · intro boolean_component_weight
    set B : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun a b => (C' (R a) (S b) : ℚ) with hB
    have c_pow_le_det : B.det ≠ 0 := by
      have h := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun a b => C' (R a) (S b))
      have is_unit_preserved_under_ring_map : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun a b => C' (R a) (S b)) = B := by
        ext a b
        simp [hB]
      rw [is_unit_preserved_under_ring_map] at h
      rw [← h]
      simpa using hM
    set t₀ := B⁻¹ *ᵥ (fun a => (v (R a) : ℚ)) with ht₀
    have hBt : B *ᵥ t₀ = fun a => (v (R a) : ℚ) := by
      rw [ht₀, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr c_pow_le_det), one_mulVec]
    have hsum : ∀ r, ∑ d, (C' r d : ℚ) * (∑ b, if S b = d then t₀ b else 0) =
        ∑ b, (C' r (S b) : ℚ) * t₀ b := by
      intro r
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [mul_ite]
    refine ⟨fun d => ∑ b, if S b = d then t₀ b else 0, fun r => ?_⟩
    rw [hsum]
    have h_u_in_r : ∀ a, (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) (R a) = 0 := by
      intro a
      have h := congrFun hBt a
      simp only [mulVec, dotProduct, hB, of_apply] at h
      simp [← h]
    have hul := vanishes_on_complement r R (submatrix_det_with_extra_row C' (vecCons r R) S)
      (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) h_u_in_r
    rw [show (fun r' => (v r' : ℚ) - ∑ b, (C' r' (S b) : ℚ) * t₀ b) =
        fun r' => (v r' : ℚ) - ∑ d, (C' r' d : ℚ) * (∑ b, if S b = d then t₀ b else 0) by
      funext r'; rw [hsum], sub_distributive_height_and_lattice_definitions, h_deformation, ← int_to_rat_cast, boolean_component_weight r] at hul
    have hN : (submatrix_det_with_extra_row C' (vecCons r R) S 0 : ℚ) ≠ 0 := by
      have : submatrix_det_with_extra_row C' (vecCons r R) S 0 = (Matrix.of fun a b => C' (R a) (S b)).det := by
        simp [submatrix_det_with_extra_row]
      rw [this]
      exact_mod_cast hM
    have h0 := hul.symm
    simp only [Int.cast_zero, sub_zero] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hN)
  · rintro ⟨t, ht⟩ l
    have h := h_deformation l t
    have boolean_component_weight : (fun r => (v r : ℚ)) = fun r => ∑ d, (C' r d : ℚ) * t d := funext ht
    rw [← boolean_component_weight, ← int_to_rat_cast] at h
    exact_mod_cast h

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
