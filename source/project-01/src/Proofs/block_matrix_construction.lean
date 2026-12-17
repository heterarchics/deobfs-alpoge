module

public import Proofs.symplectic_lattice_reduction_2
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.Round
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2

open Matrix

def lift_mv_poly {R : Type*} {g : ℕ} (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (motive := fun _ => R) (Fin.cases (motive := fun _ => R) a u j)
      (fun i' => Fin.cases (motive := fun _ => R) (v i') (B i') j) i

section Block

variable {R : Type*} {g : ℕ}

@[simp] theorem block_matrix_zero_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    lift_mv_poly a u v B 0 0 = a := by simp [lift_mv_poly]

@[simp] theorem block_matrix_zero_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (j : Fin g) :
    lift_mv_poly a u v B 0 j.succ = u j := by simp [lift_mv_poly]

@[simp] theorem block_matrix_succ_zero (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i : Fin g) :
    lift_mv_poly a u v B i.succ 0 = v i := by simp [lift_mv_poly]

@[simp] theorem block_matrix_succ_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) (i j : Fin g) :
    lift_mv_poly a u v B i.succ j.succ = B i j := by simp [lift_mv_poly]

theorem block_matrix_extensionality_lattice_reduction_congruence {A B : Matrix (Fin (g + 1)) (Fin (g + 1)) R} (h_val_bound_12 : A 0 0 = B 0 0)
    (h0s : ∀ j : Fin g, A 0 j.succ = B 0 j.succ) (hs0 : ∀ i : Fin g, A i.succ 0 = B i.succ 0)
    (hss : ∀ i j : Fin g, A i.succ j.succ = B i.succ j.succ) : A = B := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact h_val_bound_12
  · exact h0s j
  · exact hs0 i
  · exact hss i j

@[simp] theorem block_matrix_submatrix_succ (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (lift_mv_poly a u v B).submatrix Fin.succ Fin.succ = B := by
  ext i j; simp

theorem block_matrix_transpose_lattice_reduction_congruence (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (lift_mv_poly a u v B)ᵀ = lift_mv_poly a v u Bᵀ := by
  apply block_matrix_extensionality_lattice_reduction_congruence <;> intros <;> simp

theorem block_matrix_map_lattice_reduction_congruence {S : Type*} (f : R → S) (a : R) (u v : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (lift_mv_poly a u v B).map f = lift_mv_poly (f a) (fun j => f (u j)) (fun i => f (v i)) (B.map f) := by
  apply block_matrix_extensionality_lattice_reduction_congruence <;> intros <;> simp

theorem block_matrix_mul_lattice_reduction_congruence [CommRing R] (a a' : R) (u v u' v' : Fin g → R) (B B' : Matrix (Fin g) (Fin g) R) :
    lift_mv_poly a u v B * lift_mv_poly a' u' v' B' =
      lift_mv_poly (a * a' + u ⬝ᵥ v') (a • u' + u ᵥ* B') (a' • v + B *ᵥ v') (vecMulVec v u' + B * B') := by
  apply block_matrix_extensionality_lattice_reduction_congruence <;> intros <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply]; try ring)

theorem det_of_block_extension [CommRing R] (a : R) (u : Fin g → R) (B : Matrix (Fin g) (Fin g) R) :
    (lift_mv_poly a u 0 B).det = a * B.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove_zero]

theorem identity_as_block_extension [CommRing R] : (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) R) = lift_mv_poly 1 0 0 1 := by
  apply block_matrix_extensionality_lattice_reduction_congruence
  · simp
  · intro j; simp [one_apply, (Fin.succ_ne_zero j).symm]
  · intro i; simp [one_apply, Fin.succ_ne_zero i]
  · intro i j; simp [one_apply]

theorem diagonal_as_block_extension [CommRing R] (y : R) (d : Fin g → R) :
    diagonal (Fin.cons y d : Fin (g + 1) → R) = lift_mv_poly y 0 0 (diagonal d) := by
  apply block_matrix_extensionality_lattice_reduction_congruence
  · simp
  · intro j; simp [(Fin.succ_ne_zero j).symm]
  · intro i; simp [Fin.succ_ne_zero i]
  · intro i j; simp [diagonal_apply]

end Block

theorem det_commutes_with_int_to_real_map {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) :
    (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) U
  simpa [RingHom.mapMatrix_apply] using h.symm

theorem matrix_mul_commutes_with_int_to_real_map {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) :
    (U * W).map ((↑) : ℤ → ℝ) = U.map ((↑) : ℤ → ℝ) * W.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

theorem congr_mul_assoc {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    congr (U * W) Y = congr W (congr U Y) := by
  simp only [congr, matrix_mul_commutes_with_int_to_real_map, transpose_mul, Matrix.mul_assoc]

theorem posdef_congruence_preserved {n : ℕ} {P Y : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det) (hY : Y.PosDef) :
    (Pᵀ * Y * P).PosDef := by
  have hinj : Function.Injective P.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hP)
  simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same hinj

theorem posdef_congruence_integer_matrix {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosDef) : (congr U Y).PosDef := by
  have det_bound_divisibility : IsUnit (U.map ((↑) : ℤ → ℝ)).det := by
    rw [det_commutes_with_int_to_real_map]; simpa using hU.map (Int.castRingHom ℝ)
  exact posdef_congruence_preserved det_bound_divisibility hY

def neg_j_times_tau {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) : ℝ :=
  (fun i => (x i : ℝ)) ⬝ᵥ Y *ᵥ (fun i => (x i : ℝ))

theorem congr_diagonal_equals_quadratic_form {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    congr U Y i i = neg_j_times_tau Y (fun k => U k i) := by
  simp only [congr, neg_j_times_tau, Matrix.mul_apply, transpose_apply, map_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem posdef_lower_bound_lattice_reduction_congruence {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : Fin n → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : Fin n → ℝ => x ⬝ᵥ Y *ᵥ x :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, fun x => by simp [Subsingleton.elim x 0]⟩
  · obtain ⟨x0, hx0, exists_orthogonal_nilpotent_element⟩ := (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
    have h_norm_x0 : ‖x0‖ = 1 := by simpa using hx0
    have x0_ne_zero : x0 ≠ 0 := fun h => by simp [h] at h_norm_x0
    have hpos : 0 < x0 ⬝ᵥ Y *ᵥ x0 := by simpa using hY.dotProduct_mulVec_pos x0_ne_zero
    refine ⟨_, hpos, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    have h1 := isMinOn_iff.mp exists_orthogonal_nilpotent_element _ hu
    have key : (‖x‖⁻¹ • x) ⬝ᵥ Y *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) := by
      simp [Matrix.mulVec_smul, smul_eq_mul]; ring
    simp only [key] at h1
    calc (x0 ⬝ᵥ Y *ᵥ x0) * ‖x‖ ^ 2 ≤ ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ Y *ᵥ x) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ⬝ᵥ Y *ᵥ x := by field_simp

theorem minimal_congruence_exists {n : ℕ} (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hY : Y.PosDef) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧
      ∀ U' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U'.det → congr U Y 0 0 ≤ congr U' Y 0 0 := by
  obtain ⟨m, hm, map_witt_vector_eq⟩ := posdef_lower_bound_lattice_reduction_congruence Y hY
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = congr 1 Y 0 0 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = ⌈1 + B / m⌉ := ⟨_, rfl⟩
  let s : Set (Fin (n + 1) → ℤ) :=
    {x | (∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ, IsUnit U.det ∧ (fun k => U k 0) = x) ∧ neg_j_times_tau Y x ≤ B}
  have hfin : s.Finite := by
    refine (Fintype.piFinset fun _ => Finset.Icc (-K) K).finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : m * ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B := le_trans (map_witt_vector_eq _) hx.2
    have h2 : |(x i : ℝ)| ≤ ‖(fun k => (x k : ℝ))‖ := by
      have := norm_le_pi_norm (fun k => (x k : ℝ)) i
      simpa [Real.norm_eq_abs] using this
    have h3 : ‖(fun k => (x k : ℝ))‖ ^ 2 ≤ B / m := by
      rw [le_div_iff₀ hm]; linarith
    have h4 : |(x i : ℝ)| ≤ 1 + B / m := by
      nlinarith [abs_nonneg (x i : ℝ), norm_nonneg (fun k => (x k : ℝ))]
    have h5 : |(x i : ℝ)| ≤ (K : ℝ) := by rw [hK]; exact h4.trans (Int.le_ceil _)
    have reduction_coordinate_height_dichotomy : |x i| ≤ K := by exact_mod_cast h5
    exact abs_le.mp reduction_coordinate_height_dichotomy
  have kernel_nonzero : s.Nonempty :=
    ⟨fun k => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) k 0, ⟨1, by simp, rfl⟩,
      by rw [hB, congr_diagonal_equals_quadratic_form]⟩
  obtain ⟨a, ⟨⟨U, hU, rfl⟩, term_qcovee⟩, h_min_image_exists⟩ := Set.exists_min_image s (neg_j_times_tau Y) hfin kernel_nonzero
  refine ⟨U, hU, fun U' hU' => ?_⟩
  rw [congr_diagonal_equals_quadratic_form, congr_diagonal_equals_quadratic_form]
  by_cases h : neg_j_times_tau Y (fun k => U' k 0) ≤ B
  · exact h_min_image_exists _ ⟨⟨U', hU', rfl⟩, h⟩
  · linarith [not_le.mp h]

def lll_reduction_property (g : ℕ) : Prop :=
  ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

theorem lll_base_case : lll_reduction_property 0 := by
  intro Y _
  refine ⟨1, by simp, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  ext i; exact i.elim0

theorem lower_left_corner_of_ldl {g : ℕ} (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ) (hN1 : ∀ i, N i i = 1)
    (hN2 : ∀ i j, j < i → N i j = 0) (j : Fin g) (hj : (j : ℕ) = 0) :
    (Nᵀ * diagonal d * N) j j = d j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [mul_diagonal, hN1]
  · intro k _ hk
    have hlt : j < k := by
      rw [Fin.lt_def, hj]
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext (h.trans hj.symm))
    simp [mul_diagonal, hN2 k j hlt]
  · simp

theorem lll_inductive_step (g : ℕ) (ih : lll_reduction_property g) : lll_reduction_property (g + 1) := by
  intro Y hY
  obtain ⟨upper_sub, h_bound_54, exists_orthogonal_nilpotent_element⟩ := minimal_congruence_exists Y hY
  obtain ⟨eigenvalue_condition_pullback, h_congr⟩ : ∃ eigenvalue_condition_pullback, eigenvalue_condition_pullback = congr upper_sub Y := ⟨_, rfl⟩
  have h_r_bound_le_qy : eigenvalue_condition_pullback.PosDef := by rw [h_congr]; exact posdef_congruence_integer_matrix upper_sub h_bound_54 hY
  obtain ⟨y, h_y_def_5⟩ : ∃ y, y = eigenvalue_condition_pullback 0 0 := ⟨_, rfl⟩
  obtain ⟨r, h_r_def⟩ : ∃ r : Fin g → ℝ, r = fun j => eigenvalue_condition_pullback 0 j.succ := ⟨_, rfl⟩
  obtain ⟨T, newton_map⟩ : ∃ T, T = eigenvalue_condition_pullback.submatrix Fin.succ Fin.succ := ⟨_, rfl⟩
  have hy : 0 < y := by rw [h_y_def_5]; exact h_r_bound_le_qy.diag_pos
  have hsym : ∀ i j, eigenvalue_condition_pullback j i = eigenvalue_condition_pullback i j := fun i j => by simpa using h_r_bound_le_qy.isHermitian.apply i j
  have eigenvalue_pullback_eq : eigenvalue_condition_pullback = lift_mv_poly y r r T := by
    apply block_matrix_extensionality_lattice_reduction_congruence
    · simp [h_y_def_5]
    · intro j; simp [h_r_def]
    · intro i; simp [h_r_def, hsym 0 i.succ]
    · intro i j; simp [newton_map]
  obtain ⟨S, h_s_def_2⟩ : ∃ S : Matrix (Fin g) (Fin g) ℝ, S = T - vecMulVec (y⁻¹ • r) r := ⟨_, rfl⟩
  have hcan : y • (y⁻¹ • r) = r := smul_inv_smul₀ hy.ne' r
  have h_approximation_4 : (lift_mv_poly 1 (-(y⁻¹ • r)) 0 1)ᵀ * eigenvalue_condition_pullback * lift_mv_poly 1 (-(y⁻¹ • r)) 0 1 = lift_mv_poly y 0 0 S := by
    rw [eigenvalue_pullback_eq, block_matrix_transpose_lattice_reduction_congruence, block_matrix_mul_lattice_reduction_congruence, block_matrix_mul_lattice_reduction_congruence]
    have hz : y • -(y⁻¹ • r) + r = 0 := by rw [smul_neg, hcan, neg_add_cancel]
    congr 1
    · simp
    · simp [smul_neg, hcan]
    · simp [smul_neg, hcan]
    · rw [h_s_def_2]
      simp only [transpose_one, one_mulVec, smul_neg, hcan,
        neg_add_cancel, Matrix.mul_one, Matrix.one_mul]
      ext i j; simp [vecMulVec_apply]; ring
  have h_pos_def : (lift_mv_poly y 0 0 S).PosDef := by
    rw [← h_approximation_4]
    refine posdef_congruence_preserved ?_ h_r_bound_le_qy
    rw [det_of_block_extension, det_one, mul_one]; exact isUnit_one
  have hS : S.PosDef := by simpa using h_pos_def.submatrix (Fin.succ_injective g)
  obtain ⟨V, hV, N', d', h_natural_bound, h_natural_bound_2, h_inductive_bound_2, inductive_hypothesis_2, h_degree_bound_61, h_surj_9⟩ := ih S hS
  obtain ⟨index_type_full_coefficient_valuation_bounds, hVr⟩ : ∃ index_type_full_coefficient_valuation_bounds, index_type_full_coefficient_valuation_bounds = V.map ((↑) : ℤ → ℝ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = r ᵥ* index_type_full_coefficient_valuation_bounds := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin g → ℤ, t = fun j => round (-(y⁻¹ * w j)) := ⟨_, rfl⟩
  obtain ⟨tr, pred_trace⟩ : ∃ tr : Fin g → ℝ, tr = fun j => (t j : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, n_def⟩ : ∃ n : Fin g → ℝ, n = tr + y⁻¹ • w := ⟨_, rfl⟩
  have hn : ∀ j, |n j| ≤ 1 / 2 := by
    intro j
    have h := abs_sub_round (-(y⁻¹ * w j))
    have he : n j = -(-(y⁻¹ * w j) - (round (-(y⁻¹ * w j)) : ℝ)) := by
      simp [n_def, pred_trace, ht]
    rw [he, abs_neg]; exact h
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, W = lift_mv_poly 1 t 0 V := ⟨_, rfl⟩
  have h_det_eq_3 : IsUnit W.det := by rw [hW, det_of_block_extension, one_mul]; exact hV
  have det_norm_eq_one : IsUnit (upper_sub * W).det := by rw [det_mul]; exact h_bound_54.mul h_det_eq_3
  have hWr : W.map ((↑) : ℤ → ℝ) = lift_mv_poly 1 tr 0 index_type_full_coefficient_valuation_bounds := by
    rw [hW, hVr, pred_trace]
    apply block_matrix_extensionality_lattice_reduction_congruence <;> intros <;> simp
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, N = lift_mv_poly 1 n 0 N' := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin (g + 1) → ℝ, d = Fin.cons y d' := ⟨_, rfl⟩
  have hQ : N'ᵀ * diagonal d' * N' = index_type_full_coefficient_valuation_boundsᵀ * T * index_type_full_coefficient_valuation_bounds - vecMulVec (y⁻¹ • w) w := by
    rw [← h_surj_9, congr, ← hVr, h_s_def_2, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul,
      mulVec_transpose, hw]
    congr 2
    ext j; simp [vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have h_algebra_map_eq_2 : Nᵀ * diagonal d * N = lift_mv_poly y (y • n) (y • n) (vecMulVec (y • n) n + N'ᵀ * diagonal d' * N') := by
    rw [hN, hd, diagonal_as_block_extension, block_matrix_transpose_lattice_reduction_congruence, block_matrix_mul_lattice_reduction_congruence, block_matrix_mul_lattice_reduction_congruence]
    congr 1
    · simp
    · simp
    · simp
    · ext i j; simp [vecMulVec_apply]
  have q_exists : congr (upper_sub * W) Y = Nᵀ * diagonal d * N := by
    rw [congr_mul_assoc, ← h_congr, h_algebra_map_eq_2]
    change (W.map ((↑) : ℤ → ℝ))ᵀ * eigenvalue_condition_pullback * W.map ((↑) : ℤ → ℝ) = _
    rw [hWr, eigenvalue_pullback_eq, block_matrix_transpose_lattice_reduction_congruence, block_matrix_mul_lattice_reduction_congruence, block_matrix_mul_lattice_reduction_congruence, hQ]
    have norm_sq_bound_2 : y • n = y • tr + w := by rw [n_def, smul_add, smul_inv_smul₀ hy.ne']
    congr 1
    · simp
    · rw [norm_sq_bound_2, hw]; simp
    · rw [norm_sq_bound_2, hw]; simp [mulVec_transpose]
    · rw [Matrix.add_mul, vecMulVec_mul, mulVec_transpose, ← hw]
      ext i j
      simp [vecMulVec_apply, n_def]
      field_simp
      ring
  refine ⟨upper_sub * W, det_norm_eq_one, N, d, ?_, ?_, ?_, ?_, ?_, q_exists⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [hN]
    · simp [hN, h_natural_bound]
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · exact absurd hij (Fin.not_lt_zero _)
    · simp [hN]
    · simp only [hN, block_matrix_succ_succ]; exact h_natural_bound_2 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · simp only [hN, block_matrix_zero_succ]; exact hn j
    · exact absurd hij (Fin.not_lt_zero _)
    · simp only [hN, block_matrix_succ_succ]; exact h_inductive_bound_2 i j (Fin.succ_lt_succ_iff.mp hij)
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hd] using hy
    · simpa [hd] using inductive_hypothesis_2 i
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij
    · simp at hij
    · have hj : (j : ℕ) = 0 := by simp [Fin.val_succ] at hij; omega
      have hle : congr upper_sub Y 0 0 ≤ congr (upper_sub * W) Y j.succ j.succ := by
        have h := exists_orthogonal_nilpotent_element ((upper_sub * W).submatrix id (Equiv.swap 0 j.succ)) (by
          rw [det_permute']; exact IsUnit.mul (by simp) det_norm_eq_one)
        rw [congr_diagonal_equals_quadratic_form, congr_diagonal_equals_quadratic_form]      at h
        rw [congr_diagonal_equals_quadratic_form, congr_diagonal_equals_quadratic_form]
        simpa [Matrix.submatrix_apply, Equiv.swap_apply_left] using h
      rw [← h_congr, ← h_y_def_5, q_exists, h_algebra_map_eq_2, block_matrix_succ_succ, Matrix.add_apply, vecMulVec_apply,
        lower_left_corner_of_ldl N' d' h_natural_bound h_natural_bound_2 j hj] at hle
      have hnj := hn j
      have hsq : n j * n j ≤ 1 / 4 := by
        have := abs_mul_abs_self (n j)
        nlinarith [abs_nonneg (n j)]
      have applied_at_j := inductive_hypothesis_2 j
      simp only [hd, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at hle ⊢
      nlinarith [mul_le_mul_of_nonneg_left hsq hy.le]
    · simp [Fin.val_succ] at hij
    · simp only [hd, Fin.cons_succ]
      exact h_degree_bound_61 i j (by simpa [Fin.val_succ] using hij)

theorem lll_decomposition_exists_lattice_reduction_congruence_2 : lll_decomposition_exists_lattice_reduction_congruence_3 := by
  intro g
  induction g with
  | zero => exact lll_base_case
  | succ g ih => exact lll_inductive_step g ih

end iterated_growth_bounds.entropy_decomposition_matrix_word_quotient_entropy_2
