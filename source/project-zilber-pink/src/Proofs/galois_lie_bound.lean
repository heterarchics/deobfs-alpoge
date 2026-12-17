import Proofs.homogeneous_variety_dim
import Proofs.quasi_regular_sequence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
open MvPolynomial Set
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (presentation_data_descent_data_frobenius_lifting theta_specialization affine_substitution proportional_entries_from integer_bounded_by_99 trivial_implication_to faithful_variable_substitution)

theorem box_sum_over_finite_set : product_bound_implication := by
  intro matrix_right_inverse matrix_left_inverse proj_second_component A A' B κ κ' _ _ X X' Y j θ θ' η 𝒯 hl_bound M M' o h Z W z w s
  obtain ⟨𝒮, N⟩ := slice_by_index M M' o h
  have rotated_exponential : ∀ x y, j x y ∈ W → x ∈ X ∧ y ∈ X' := fun x y u => (h x y).1.1 (w.1.choose_spec.2.le u).1
  obtain ⟨z₀, integer_matrix_one⟩ := w.2.1
  obtain ⟨x₀, y₀, rfl⟩ := o z₀
  obtain ⟨⟨a, b⟩, total_scale⟩ := Function.ne_iff.1 (N.ne _ ((h _ _).1.2 (rotated_exponential _ _ integer_matrix_one)))
  obtain ⟨p, e, -⟩ := ((matrix_left_inverse _ _ Y η 𝒮 N).2 (a, b)).1 W w ⟨_, integer_matrix_one, total_scale⟩
  have power_p_minus_one_in_closure : ∃ x ∈ Z, θ x a ≠ 0 := ⟨x₀, s _ _ integer_matrix_one, left_ne_zero_of_mul (((h _ _).2 _).symm.trans_ne total_scale)⟩
  rw [(proj_second_component _ _ Y η 𝒮 N).2 W _ w ⟨_, integer_matrix_one, total_scale⟩, (proj_second_component _ _ X θ 𝒯 M).2 Z a z power_p_minus_one_in_closure]
  have scaling_factor_existence : ∀ x y, proportional_entries_from η (a, b) (j x y) = fun p => proportional_entries_from θ a x p.1 * proportional_entries_from θ' b y p.2 := fun x y => funext fun p => by
    simp only [proportional_entries_from, (h x y).2, mul_div_mul_comm]
  have mp : ∀ G, G ∈ affine_substitution η (a, b) W ↔ ∀ x y, j x y ∈ W → θ x a ≠ 0 ∧ θ' y b ≠ 0 →
      aeval (fun p : κ × κ' => proportional_entries_from θ a x p.1 * proportional_entries_from θ' b y p.2) G = 0 := fun G => ⟨fun u x y v t => scaling_factor_existence x y ▸ u _ ⟨_, ⟨v, ((h x y).2 _).trans_ne
    (mul_ne_zero_iff.2 t)⟩, rfl⟩, fun u => forall_mem_image.2 fun τ v => by
      obtain ⟨x, y, rfl⟩ := o τ
      exact scaling_factor_existence x y ▸ u x y v.1 (mul_ne_zero_iff.1 (((h x y).2 _).symm.trans_ne v.2))⟩
  generalize affine_substitution η (a, b) W = P at p e mp
  have r1 : ∀ x, θ x a ≠ 0 → proportional_entries_from θ a x a = 1 := fun _ t => div_self t
  have r2 : ∀ y, θ' y b ≠ 0 → proportional_entries_from θ' b y b = 1 := fun _ t => div_self t
  obtain ⟨r, m, c, i, D, zero_pos_def, c1, c2, abs_le_one_cases, main_result_step_three⟩ := coeff_is_integral matrix_right_inverse p (a := a) (b := b) fun p => (mp _).2 fun x y _ t => by
    simp only [map_sub, map_mul, aeval_X, r1 x t.1, r2 y t.2, mul_one, one_mul, sub_self]
  obtain ⟨n, H, H1, H2⟩ := of_constant_weight D (a, b)
  replace H2 : ∀ x y, eval (η (j x y)) H ≠ 0 ↔ (θ x a ≠ 0 ∧ θ' y b ≠ 0) ∧
      aeval (fun p : κ × κ' => proportional_entries_from θ a x p.1 * proportional_entries_from θ' b y p.2) D ≠ 0 := fun x y => by rw [H2, ← scaling_factor_existence, (h x y).2, mul_ne_zero_iff, ← (h x y).2 (a, b)]; rfl
  have ev := fun x y (u : j x y ∈ W \ {τ ∈ Y | eval (η τ) H = 0}) => (H2 x y).1 fun v => u.2 ⟨(h _ _).1.2 (rotated_exponential _ _ u.1), v⟩
  refine ⟨m, c, {τ ∈ Y | eval (η τ) H = 0}, ⟨{fun τ => eval (η τ) H}, singleton_subset_iff.2 ⟨n, H, H1, fun _ => trivial, rfl⟩, by simp⟩,
    fun u => zero_pos_def ((mp D).2 fun x y v t => not_not.1 fun d => (H2 x y).2 ⟨t, d⟩ (u v).2), c2.trans (Nat.add_le_add_right
      (((matrix_right_inverse _ _ (((matrix_left_inverse _ _ X θ 𝒯 M).2 a).1 Z z power_p_minus_one_in_closure).1).1 r).2 ⟨i, fun Q u => c1 Q ((mp _).2 fun x y v t => ?_)⟩) m), fun x y u => ?_,
    fun m0 x S u v => ?_⟩
  · have := u _ ⟨x, ⟨s x y v, t.1⟩, rfl⟩
    rw [aeval_rename] at this ⊢
    simpa only [Function.comp_def, r2 y t.2, mul_one] using this
  · obtain ⟨t, d⟩ := ev x y u
    obtain ⟨P', p', q_bracket_bound, pm_identity, ev_negation_identity⟩ := abs_le_one_cases _ (fun G v => (mp G).1 v x y u.1 t) d
    simp only [r1 x t.1, r2 y t.2, mul_one, one_mul] at pm_identity ev_negation_identity
    obtain ⟨f1, f2, l_fixes_vector_c⟩ := fiber_dim_preservation matrix_left_inverse proj_second_component M' p' (rotated_exponential x y u.1).2 t.2 (fun Q v => by
      rw [← (rename_eval_identity Q a (r1 x t.1)).1]
      refine ev_negation_identity _ ((mp _).2 fun x' y' v' t' => ?_)
      rw [(rename_eval_identity Q a (r1 x' t'.1)).2]
      exact v _ ⟨y', ⟨(rotated_exponential x' y' v').2, t'.2⟩, rfl⟩) pm_identity
    refine ⟨_, f1, f2, fun τ v => e.le ⟨(h _ _).1.2 ⟨(rotated_exponential x y u.1).1, v.1⟩, fun G g k g' => ?_⟩, q_bracket_bound.trans l_fixes_vector_c.ge⟩
    rw [funext (h x τ).2]
    exact (main_existence_with_rank g' (θ x) t.1).2 _ (v.2 _ (ev_negation_identity G g) _ (main_existence_with_rank g' (θ x) t.1).1)
  · have t := fun y : S => ev x y (u y.2)
    rw [← Fintype.card_coe]
    refine main_result_step_three m0 S (fun y p => proportional_entries_from θ a x p.1 * proportional_entries_from θ' b y p.2) (fun y y' g => Subtype.ext (v _ y.2 _ y'.2 (rel_from_commuting_products (t y).1.2 (t y').1.2
      fun k => ?_))) (fun y G g => (mp G).1 g x y (u y.2).1 (t y).1) (fun y y' i => ?_) fun y => (t y).2
    · exact mul_left_cancel₀ ((r1 x (t y).1.1).trans_ne one_ne_zero) (congrFun g (a, k))
    · simp only [r2 _ (t _).1.2]
end almost_complex_lattice_automorphic.derivation_basis_structure.is_eisenstein_conjugate
