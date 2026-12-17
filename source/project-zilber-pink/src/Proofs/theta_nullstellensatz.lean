import Proofs.theta_series_local_chart
import Proofs.theta_function_analytic_deformation

set_option autoImplicit false

noncomputable section
namespace theta_series_lie_algebra.galois_descent_framework
open Matrix Complex matrix_quadratic_form_bounds

variable {g r : ℕ}

theorem theta_function_decomposition_property (M : ℕ) (k : coefficient_sum_type g r M) : theta_function_decomposition_theta_function_analytic_deformation M fun T => co M T k := by
  let a : Fin g → ℚ := fun j => -(((k.2 (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((k.2 (.inl j) : ℕ) : ℚ) / M
  refine ⟨fun j => ((k.2 (.inr j) : ℕ) : ℤ), fun j => k.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0,
    fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ), fun j => ?_, fun n => ?_,
    fun T => tsum_congr fun n => ?_⟩
  · rcases k with ⟨_ | p, c⟩
    · exact Or.inl rfl
    · simp only [Option.elim]
      split_ifs <;> simp
  · dsimp only
    generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
    rw [ex, Complex.norm_exp]
    simp
  · have key : ∀ u u' : Fin (g + r) → ℂ, u = u' → ∀ x y z : ℂ, x - y = z →
        ex (u ⬝ᵥ T *ᵥ u / 2 + x - y) = ex z * exp (2 * Real.pi * I * (u' ⬝ᵥ T *ᵥ u' / 2)) := by
      rintro u _ rfl x y _ rfl
      rw [ex, ex, ← Complex.exp_add]
      congr 1
      ring
    refine key _ _ (funext fun j => ?_) _ _ _ ?_
    · induction j using Fin.addCases with
      | left i => simp [psi_alpha, sub_eq_add_neg]
      | right j =>
        rcases k with ⟨_ | p, c⟩
        · simp [psi_alpha]
        · simp only [psi_alpha, Fin.addCases_right, Sum.elim_inr, Option.elim]
          split_ifs <;> simp
    · simp [a, b, dotProduct, Fin.sum_univ_add]

theorem bounded_element_subalgebra_membership {c : ℝ} {T : triplet_structure (g + r)} (h : bounded_element_condition c T) : matrix_structured_properties c (1 + g * (1 + g) + g) T := by
  obtain ⟨h0, ⟨h1, h2, h3, h4, h5⟩, reduction_coordinate_height_dichotomy, h7⟩ := h
  have g_at_base : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have g1 : (0 : ℝ) ≤ g * (1 + g) := by positivity
  have hV : ∀ a j, |(((delta_i T).map im)⁻¹ * (twist_unit T).map im) a j| ≤ 1 := fun a j => by
    simpa [abs_ev] using reduction_coordinate_height_dichotomy (.inr a) j
  have submatrix_2 : ∀ (x y : Fin g → ℝ) (B : ℝ), (∀ a, |x a| ≤ 1) → (∀ a, |y a| ≤ B) → |∑ a, x a * y a| ≤ g * B := by
    intro x y B hx hy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (abs_mul (x a) (y a)).le.trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hx a)).trans (hy a))
  have hz : ∀ a j, |(twist_unit T a j).re| ≤ 1 + g := fun a j => by
    have bound_iterated : |(twist_unit T a j).re - ∑ b, (delta_i T a b).re * (((delta_i T).map im)⁻¹ * (twist_unit T).map im) b j| ≤ 1 :=
      reduction_coordinate_height_dichotomy (.inl a) j
    have k_leq_R_bound := abs_le.1 (submatrix_2 _ _ 1 (fun b => (h5 a b).trans (by norm_num)) fun b => hV b j)
    rw [abs_le] at bound_iterated ⊢
    constructor <;> linarith [bound_iterated.1, bound_iterated.2, k_leq_R_bound.1, k_leq_R_bound.2]
  refine ⟨h0.1, fun a b => ?_, h2, h3, h4, _, hV, fun a j => ?_⟩
  · induction a using Fin.addCases with
    | left a =>
      induction b using Fin.addCases with
      | left b => exact (h5 a b).trans (by linarith)
      | right j => exact (hz a j).trans (by linarith)
    | right i =>
      induction b using Fin.addCases with
      | left b =>
        rw [h0.1.apply]
        exact (hz b i).trans (by linarith)
      | right j =>
        have e : (at_5 T i j).re = (T (Fin.natAdd g i) (Fin.natAdd g j)).re +
            2⁻¹ * (∑ a, abs_ev T (.inr a) i * (twist_unit T a j).re + ∑ a, abs_ev T (.inr a) j * (twist_unit T a i).re) := by
          simp [at_5, real_cast_bound_at_level, Matrix.mul_apply, toRows₂, mul_comm, mul_add]
        have bound_iterated := abs_le.1 (h7 i j)
        have k_leq_R_bound := abs_le.1 (submatrix_2 _ _ _ (fun a => reduction_coordinate_height_dichotomy (.inr a) i) fun a => hz a j)
        have card_le_two_pow_T := abs_le.1 (submatrix_2 _ _ _ (fun a => reduction_coordinate_height_dichotomy (.inr a) j) fun a => hz a i)
        rw [abs_le]
        constructor <;> linarith [bound_iterated.1, bound_iterated.2, k_leq_R_bound.1, k_leq_R_bound.2, card_le_two_pow_T.1, card_le_two_pow_T.2]
  · have := mul_nonsing_inv_cancel_left ((delta_i T).map im) ((twist_unit T).map im)
      ((isUnit_iff_isUnit_det _).1 h1.2.isUnit)
    exact (congrFun (congrFun this a) j).symm

theorem hilbert_nullstellensatz_conclusion (h0 : matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.main_subspace_theorem_statement) (hch : matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.weight_distribution_existence) (ha : matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.covering_map_height_bound) : hilbert_nullstellensatz_type := by
  intro g r M δ c ε ι L κ β _ _ _ _ hM hc hε
  obtain ⟨C, hC⟩ := counting_bound_simplified h0 hch ha M hM δ ι L κ β (co M) (theta_function_decomposition_property M) hε hc
    (show (0 : ℝ) ≤ 1 + g * (1 + g) + g by positivity)
  refine ⟨C, fun X S v f R hX h1 h2 hS hA hcard => ?_⟩
  obtain ⟨p, hp, p', hp', hG⟩ := hC X S v f R hX h1 h2 (fun p hp => ⟨bounded_element_subalgebra_membership (hS p hp).1, (hS p hp).2⟩) hA hcard
  obtain ⟨T, d, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := vanishing_implies_Q_holds hG (show 0 < c * c / (g + 1) by positivity)
  refine ⟨p, hp, p', hp', T, d, ⟨fun q => a1 q.1 q.2, fun t ht => ⟨(a7 t ht).1, (a7 t ht).1.submatrix _, ?_⟩⟩,
    a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, fun t ht => (a7 t ht).2.2⟩
  obtain ⟨-, k_leq_R_bound, -, block_matrix_assembly, -⟩ := (hS p hp).1.2.1
  refine matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.perturbation_preserves_positive_definiteness (τ := delta_i p) (mul_pos hc hc) (fun m => le_trans ?_ (block_matrix_assembly m))
    ((a7 t ht).1.submatrix _) fun a b => (a7 t ht).2.1 _ _
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (k_leq_R_bound a) (sq_nonneg _)) hc.le

end theta_series_lie_algebra.galois_descent_framework
