import Proofs.theta_series_quadratic_forms_2
import Proofs.sym2_bilinear_summability
import Proofs.power_series_bounds

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations multivariable_power_series_bounds

variable {g M : ℕ}

theorem exists_bound_for_quadratic_form (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (t : Option (upper_triangle_indices g)) :
    ∃ B, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (periodic_on M ξ)} B fun ξ => M ^ 2 * matrix_entry_with_option (periodic_on M ξ) (scaled_y0 b) t := by
  have key := summability_with_growth_bound (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => prepend_relation (scaled_y0 b) l q.1.1 * prepend_relation (scaled_y0 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [theta_series_expansion_matrix_quadratic_forms_2, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summable_product_times_theta h.2 (scaled_y0 b) []).of_norm
    | some q => simpa using (summable_product_times_theta h.2 (scaled_y0 b) [q.1.1, q.1.2]).of_norm

private theorem is_of_fin_order_when_M_nonzero (hM : M ≠ 0) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : IsOfFinOrder (bilinear_form_evaluation_matrix_quadratic_forms b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, root_of_unity_order_bound_matrix_quadratic_forms b⟩

private theorem phase_map_structure_matrix_quadratic_forms_2.finite_order_element (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.root_of_unity_inner_product b⟩

theorem phase_map_structure_matrix_quadratic_forms_2.null_bound_property (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) :
    ∃ B, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (periodic_on M ξ)} B fun ξ => s.null (periodic_on M ξ) b := by
  refine ⟨_, (((tangent_approximation_property_main g M (s.map b) none).bounded_mul_const (is_of_fin_order_when_M_nonzero hM (s.map b))).bounded_mul_const
    (s.finite_order_element hM b)).congr fun ξ hξ => ?_⟩
  rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case hξ.1, theta_at_none_equals_base hξ.1, Option.elim_none, one_mul]

theorem phase_map_structure_matrix_quadratic_forms_2.scaled_bounded (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (f : Frame g M) :
    ∃ B, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (periodic_on M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (upper_triangle_indices g))) * s.eval_2 (periodic_on M ξ) f := by
  choose B hB using fun q : Option (upper_triangle_indices g) × Option (upper_triangle_indices g) =>
    exists_bound_for_quadratic_form (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have det_bound_divisibility := bounded_order_power_series_expansion.det (F := fun ξ => of fun i j => M ^ 2 * matrix_entry_with_option (periodic_on M ξ) (scaled_y0 (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.finite_order_element hM _
  have h2 : IsOfFinOrder (∏ i, bilinear_form_evaluation_matrix_quadratic_forms (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => is_of_fin_order_when_M_nonzero hM _
  refine ⟨_, (((det_bound_divisibility.bounded_mul_const h2).bounded_mul_const h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * matrix_entry_with_option (periodic_on M ξ) (scaled_y0 (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => matrix_entry_with_option (periodic_on M ξ) (scaled_y0 (s.map (f i))) j := rfl
  rw [e, det_smul, phase_map_structure_matrix_quadratic_forms_2.eval_2, frame_measure_product_factorization hξ, determinant_of_option_matrix]
  simp only [Function.comp]
  ring

end matrix_quadratic_forms_2
