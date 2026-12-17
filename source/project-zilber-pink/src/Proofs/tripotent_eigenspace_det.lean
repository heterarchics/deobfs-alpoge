import Proofs.peirce_condition_projections
import Proofs.relatively_compact_range

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Finset
section
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H X Y h P : 𝔸}

def eigenspace_of_commutator_shift (H : 𝔸) : Submodule ℂ 𝔸 := LinearMap.ker (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H + LinearMap.id)
theorem eigenspace_membership_characterization : X ∈ eigenspace_of_commutator_shift H ↔ H * X - X * H = -X := add_eq_zero_iff_eq_neg
theorem triple_product_in_null_space_is_zero (c : H * H * H = H) {U V W : 𝔸} (a : U ∈ eigenspace_of_commutator_shift H) (b : V ∈ eigenspace_of_commutator_shift H) (d : W ∈ eigenspace_of_commutator_shift H) : U * V * W = 0 := by
  have k : ∀ U ∈ eigenspace_of_commutator_shift H, ∀ V ∈ eigenspace_of_commutator_shift H, U * V * H = U * V := fun U a V b => by
    have e := eigenspace_membership_characterization.1 b
    have matrix_right_inverse := (indicator_energy_bound c (eigenspace_membership_characterization.1 a)).1
    have matrix_left_inverse := (indicator_energy_bound c e).1
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      U * matrix_left_inverse - matrix_right_inverse * V + (2 : ℂ)⁻¹ • (U * H * e + U * e * (H - 1) - U * e)
  linear_combination (norm := noncomm_ring) U * k V b W d - k U a V b * W + U * V * eigenspace_membership_characterization.1 d
theorem commute_preserved_under_map_simultaneous_diagonalization_lie (c : Commute X Y) : Commute (truncated_expansion X) Y := ((Commute.one_left _).add_left c).add_left ((c.pow_left 2).smul_left _)

theorem valuation_trivial_bound (hh : X * Y - Y * X = h) (hY : h * Y - Y * h = -(Y + Y)) (adjoint_kernel_and_exponential_coordinate_bounds : X * P = 0) (theta_moment_conditions : P * Y = 0) (hP : h * P = P * h)
    (PP : P * P = P) (algebra_tower_analytic_eval : Y * Y * Y = 0) : ∃ p q : 𝔸, (p * p = p ∧ p * P = p) ∧ (q * q = q ∧ q * P = q) ∧ p + q = P * h ∧
      ∀ (t : ℂ) m, Commute m Y → P * (m * (truncated_expansion (-(t • X)) * truncated_expansion (t • Y))) * P =
        P * m * P * (1 - t ^ 2 • p) * P * (1 - t ^ 2 • q) * P := by
  have s1 : X * (Y * P) = P * h := by linear_combination (norm := noncomm_ring) hh * P + Y * adjoint_kernel_and_exponential_coordinate_bounds + hP
  have s2 : X * (Y * (Y * P)) = Y * (P * h) + Y * (P * h) - Y * P - Y * P := by
    linear_combination (norm := noncomm_ring) hh * Y * P + hY * P + Y * s1 + Y * hP
  have cancellation_mod_three : Y * Y * P * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) = 0 := by
    linear_combination (norm := noncomm_ring) X * algebra_tower_analytic_eval * P - hh * Y * Y * P - (hY * Y + Y * hY) * P - Y * Y * hP - Y * s2
  have minimum_exponential_sum_implies_zero_derivative : P * (h * (h * h)) = (3 : ℂ) • (P * (h * h)) - (2 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (6 : ℂ)⁻¹ •
      (X * X * cancellation_mod_three - X * s2 * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1) - s1 * (h + h - 1 - 1) * (h + h + h - 1 - 1 - 1 - 1 - 1 - 1))
  have fin24_to_fin4_integer_table : P * (h * (h * (h * h))) = (7 : ℂ) • (P * (h * h)) - (6 : ℂ) • (P * h) := by
    linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) minimum_exponential_sum_implies_zero_derivative * h + (3 : ℂ) • minimum_exponential_sum_implies_zero_derivative
  have r1 : ∀ z, h * (P * z) = P * (h * z) := fun z => by rw [← mul_assoc, hP, mul_assoc]
  have r2 : ∀ z, P * (P * z) = P * z := fun z => by rw [← mul_assoc, PP]
  have x1 : ∀ z, X * (P * z) = 0 := fun z => by rw [← mul_assoc, adjoint_kernel_and_exponential_coordinate_bounds, zero_mul]
  have c0_prime_bound : ∀ z, X * (Y * (P * z)) = P * (h * z) := fun z => by rw [← mul_assoc Y, ← mul_assoc, s1, mul_assoc]
  refine ⟨(2 : ℂ)⁻¹ • ((3 : ℂ) • (P * h) - P * (h * h)), (2 : ℂ)⁻¹ • (P * (h * h) - P * h), ⟨?_, ?_⟩, ⟨?_, ?_⟩, by module,
    fun t m c => ?_⟩
  any_goals simp only [truncated_expansion, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, hP, PP, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table]
  · module
  · module
  · have one_le_y_x : ∀ z, P * (m * (Y * z)) = 0 := fun z => by rw [← mul_assoc m, c.eq, mul_assoc, ← mul_assoc, theta_moment_conditions, zero_mul]
    simp only [truncated_expansion, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_two, adjoint_kernel_and_exponential_coordinate_bounds, s1, s2, x1, c0_prime_bound, one_le_y_x]
    module
end

variable {κ d ι : Type} [Fintype κ] [DecidableEq κ] [Fintype d] [DecidableEq d]
theorem det_one_minus_scalar_times_idempotent {p : Matrix κ κ ℂ} (h : p * p = p) (τ : ℂ) : (1 - τ • p).det = (1 - τ) ^ p.rank := by
  let b := Module.finBasis ℂ (LinearMap.range (toLin' p))
  obtain ⟨B, C, e1, e2⟩ : ∃ (B : Matrix κ (Fin p.rank) ℂ) (C : Matrix (Fin p.rank) κ ℂ), B * C = p ∧ C * B = 1 :=
    ⟨LinearMap.toMatrix b (Pi.basisFun ℂ κ) (Submodule.subtype _), LinearMap.toMatrix (Pi.basisFun ℂ κ) b (toLin' p).rangeRestrict,
      (LinearMap.toMatrix_comp _ b _ _ _).symm.trans (by
        rw [LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' p),
      (LinearMap.toMatrix_comp b _ b _ _).symm.trans ((congrArg _ (LinearMap.ext (by
        rintro ⟨_, x, rfl⟩
        exact Subtype.ext (show p *ᵥ p *ᵥ x = p *ᵥ x by rw [mulVec_mulVec, h])))).trans (LinearMap.toMatrix_id b))⟩
  generalize p.rank = k at B C e1 e2
  rw [← e1, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, e2,
    show (1 : Matrix (Fin k) (Fin k) ℂ) - τ • 1 = (1 - τ) • 1 by rw [sub_smul, one_smul], det_smul, det_one, mul_one,
    Fintype.card_fin]

theorem determinant_product_formula_for_exponential_products {H : Matrix κ κ ℂ} {X Y h : ι → Matrix κ κ ℂ} {B : Matrix κ d ℂ} {C : Matrix d κ ℂ} (c : H * H * H = H)
    (e1 : B * C = p_minus H) (e2 : C * B = 1) (hX : ∀ a, X a ∈ eigenspace_of_commutator_shift H) (hY : ∀ a, Y a ∈ eigenspace_of_commutator_shift (-H))
    (hh : ∀ a, X a * Y a - Y a * X a = h a ∧ h a * Y a - Y a * h a = -(Y a + Y a))
    (cm : ∀ a b, a ≠ b → Commute (X a) (X b) ∧ Commute (Y a) (Y b) ∧ Commute (X a) (Y b)) :
    ∃ k : ι → ℕ, (∀ a, (p_minus H * h a).trace = k a) ∧ ∀ (t : ι → ℂ) (s : Finset ι),
      (C * (truncated_expansion (-∑ a ∈ s, t a • X a) * truncated_expansion (∑ a ∈ s, t a • Y a)) * B).det = ∏ a ∈ s, (1 - t a ^ 2) ^ k a := by
  classical
  have c' : -H * -H * -H = -H := by linear_combination (norm := noncomm_ring) -c
  have tuple_x : ∀ Z : Matrix d κ ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  have shifted_computable_monotone_is : ∀ Z : Matrix d d ℂ, C * (B * Z) = Z := fun Z => by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
  choose p q p1 q_bracket_bound of_symm_c z using fun a => valuation_trivial_bound (P := p_minus H) (hh a).1 (hh a).2 (indicator_energy_bound c (eigenspace_membership_characterization.1 (hX a))).1 (by
      linear_combination (norm := (simp only [p_plus, p_minus, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (indicator_energy_bound c' (eigenspace_membership_characterization.1 (hY a))).2.1) (by
      have k : Commute (h a) H := by
        rw [← (hh a).1]
        show _ * _ = _ * _
        linear_combination (norm := noncomm_ring) X a * eigenspace_membership_characterization.1 (hY a) - eigenspace_membership_characterization.1 (hX a) * Y a - eigenspace_membership_characterization.1 (hY a) * X a + Y a * eigenspace_membership_characterization.1 (hX a)
      exact (((k.mul_right k).sub_right k).smul_right _).eq) (by rw [← e1, Matrix.mul_assoc, tuple_x])
    (triple_product_in_null_space_is_zero c' (hY a) (hY a) (hY a))
  have dt : ∀ (p : Matrix κ κ ℂ) (τ : ℂ), p * p = p ∧ p * p_minus H = p → (C * ((1 - τ • p) * B)).det = (1 - τ) ^ p.rank :=
    fun p τ k => by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, e2, det_one_sub_mul_comm, Matrix.mul_assoc, e1, smul_mul_assoc, k.2,
        det_one_minus_scalar_times_idempotent k.1]
  refine ⟨fun a => (p a).rank + (q a).rank, fun a => by
    rw [← of_symm_c, trace_add, automorphic_forms_lie_algebra.compact_range_matrix_bounds.idempotent_real_matrix_trace_bound (p1 a).1, automorphic_forms_lie_algebra.compact_range_matrix_bounds.idempotent_real_matrix_trace_bound (q_bracket_bound a).1, Nat.cast_add], fun t s => ?_⟩
  induction s using Finset.induction_on with
  | empty => simp [truncated_expansion, e2]
  | insert a s ha ih =>
    have n : ∀ b ∈ s, b ≠ a := fun b m => ne_of_mem_of_not_mem m ha
    have m1 := neg_mem (sum_mem fun b (_ : b ∈ s) => (eigenspace_of_commutator_shift H).smul_mem (t b) (hX b))
    have double_poly_map := neg_mem ((eigenspace_of_commutator_shift H).smul_mem (t a) (hX a))
    have ad_J_is_idempotent_cubed := sum_mem fun b (_ : b ∈ s) => (eigenspace_of_commutator_shift (-H)).smul_mem (t b) (hY b)
    have galois_division_valuation := (eigenspace_of_commutator_shift (-H)).smul_mem (t a) (hY a)
    have matrix_right_inverse := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).1.smul_left (t b)
    have matrix_left_inverse := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.1.smul_left (t b)
    have unit_shift_lemma := Commute.sum_left s _ _ fun b m => (cm b a (n b m)).2.2.smul_left (t b)
    have pair_four_eq_neg_2 := Commute.sum_left s _ _ fun b m => (cm a b (n b m).symm).2.2.symm.smul_left (t b)
    have := congrArg (fun M => (C * M * B).det) (z a (t a) _ ((commute_preserved_under_map_simultaneous_diagonalization_lie unit_shift_lemma.neg_left).mul_left (commute_preserved_under_map_simultaneous_diagonalization_lie matrix_left_inverse)))
    rw [sum_insert ha, sum_insert ha, prod_insert ha, add_comm (t a • X a), add_comm (t a • Y a), neg_add,
      truncated_expansion_additive (matrix_right_inverse.smul_right _).neg_left.neg_right.eq (triple_product_in_null_space_is_zero c m1 double_poly_map double_poly_map) (triple_product_in_null_space_is_zero c m1 m1 double_poly_map),
      truncated_expansion_additive (matrix_left_inverse.smul_right _).eq (triple_product_in_null_space_is_zero c' ad_J_is_idempotent_cubed galois_division_valuation galois_division_valuation) (triple_product_in_null_space_is_zero c' ad_J_is_idempotent_cubed ad_J_is_idempotent_cubed galois_division_valuation),
      (commute_preserved_under_map_simultaneous_diagonalization_lie (commute_preserved_under_map_simultaneous_diagonalization_lie (pair_four_eq_neg_2.smul_right (t a)).neg_right).symm).mul_mul_mul_comm, ← ih, pow_add, ← dt _ _ (p1 a), ← dt _ _ (q_bracket_bound a),
      mul_comm, ← det_mul, ← det_mul]
    simpa only [← e1, Matrix.mul_assoc, tuple_x, shifted_computable_monotone_is, e2, Matrix.mul_one] using this

end almost_complex_lattice_automorphic.L
