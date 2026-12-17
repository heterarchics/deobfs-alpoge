module

public import Proofs.flat_instance_coproduct

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.bounded_val_structure
open Flat (eval_subst_valuation)
variable {H : weighted_labeling_data} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def genus_slope_function (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem bound_RG_positive (R G : ℝ) : 0 < genus_slope_function R G := Real.exp_pos _

theorem exp_log_card_le_bound {Q : Type} [Fintype Q] (q : Q → euclidean_plane) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((eval_subst_valuation (Sum.elim (fun v : label_set H.L => H.var_selector h s v) q) - eval_subst_valuation fun v : label_set H.L => H.var_selector h s v) *
      Real.log (Fintype.card Bool) / G) ≤ genus_slope_function R G := by
  have h1 : eval_subst_valuation (Sum.elim (fun v : label_set H.L => H.var_selector h s v) q) ≤ h + Real.pi * R := by
    refine length_bound_via_parameterized_points _ hh hR ?_
    rintro (⟨v, frame_derivative_formula⟩ | p)
    · simp only [label_set, mem_insert, mem_singleton] at frame_derivative_formula
      rcases frame_derivative_formula with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.height_lower_bound_flat_instance_coproduct_construction hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [genus_slope_function, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def transformed_pair_def (P : bounded_val_structure H K') (Z : bounded_val_structure H K) (h s : ℝ) : flat_instance_indexed_norm_entropy_fiber :=
  ((delta_object H K ⊞ Z).flat_instance_construction h s).add_vertex_weight .o fun x => (bool_case_object P h (approximation_step_frobenius_approximation_convergence (delta_object H K) Z h s .o x)).flat_energy F

theorem nonzero_T_propagates {P : bounded_val_structure H K'} (hP : (P.flat_instance_construction h h).T ≠ 0) : ∀ m, (bool_case_object P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [trivial_T_nonzero, hP]

theorem ex_le_transformed_times_bound {P : bounded_val_structure H K'} (hP : (P.flat_instance_construction h h).T ≠ 0) (Z : bounded_val_structure H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.double_indices K ⊞ Z).ex F h s G ≤ (transformed_pair_def F P Z h s).ex F G * genus_slope_function R G := by
  have h1 := ((flat_instance_indexed_norm_entropy_fiber.fiber_extension_preserves_property ((P.double_indices K ⊞ Z).flat_instance_construction h s) .o (approximation_step_frobenius_approximation_convergence (P.double_indices K) Z h s .o) H.d).trans
    (mutual_flat_instance_combinatorics_2 P Z h s).1).ex_upper_bound_probabilistic_independence_bounds_2 F hG
  have h2 := flat_instance_indexed_norm_entropy_fiber.substitution_entropy_lower_bound F ((delta_object H K ⊞ Z).flat_instance_construction h s) (label_set H.L) (approximation_step_frobenius_approximation_convergence (delta_object H K) Z h s) (sum_left_projection_valid _ _ h s) o_in_label_set
    (bool_case_object P h) (nonzero_T_propagates hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (exp_log_card_le_bound _ hG hh hR ?_) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem transformed_ex_le_ex_times_bound {P : bounded_val_structure H K'} (hP : (P.flat_instance_construction h h).T ≠ 0) (Z : bounded_val_structure H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (transformed_pair_def F P Z h s).ex F G ≤ (P.double_indices K ⊞ Z).ex F h s G * genus_slope_function R G := by
  have h1 := flat_instance_indexed_norm_entropy_fiber.substitution_entropy_upper_bound F ((delta_object H K ⊞ Z).flat_instance_construction h s) .o (approximation_step_frobenius_approximation_convergence (delta_object H K) Z h s .o) (bool_case_object P h) (nonzero_T_propagates hP) hG
  have h2 := flat_instance_indexed_norm_entropy_fiber.fiber_entropy_upper_bound F ((P.double_indices K ⊞ Z).flat_instance_construction h s) (label_set H.L) (approximation_step_frobenius_approximation_convergence (P.double_indices K) Z h s) (sum_left_projection_valid _ _ h s) o_in_label_set H.d hG
  exact h1.trans (((mutual_flat_instance_combinatorics_2 P Z h s).2.ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (exp_log_card_le_bound _ hG hh hR fun l => .inl (hd l)) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F _ _))))

theorem transformed_pair_monotone {P : bounded_val_structure H K'} {P' : bounded_val_structure H K''} (frame_derivative_formula : (P.flat_instance_construction h h).flat_energy F ≤ (P'.flat_instance_construction h h).flat_energy F) (Z : bounded_val_structure H K) :
    (transformed_pair_def F P Z h s).structure_dominance_transitive_closure (transformed_pair_def F P' Z h s) := by
  refine witness_criterion id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => eval_real_extension_additive ((delta_object H K ⊞ Z).flat_instance_construction h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := augmented_label.augmented_label_family_surjective x
  rcases a with a | a
  exacts [frame_derivative_formula, le_rfl]

theorem le_comparison_under_bound {P : bounded_val_structure H K'} {P' : bounded_val_structure H K''} (hP : (P.flat_instance_construction h h).T ≠ 0) (frame_derivative_formula : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (genus_slope_function R G ^ 2) (P.double_indices K) (P'.double_indices K) := by
  intro Z
  have hP' : (P'.flat_instance_construction h h).T ≠ 0 := fun h0 => (flat_instance_indexed_norm_entropy_fiber.ex_positive F h hP).not_ge (frame_derivative_formula.trans_eq (ite_eq_left h0))
  have hv' : (P.flat_instance_construction h h).flat_energy F ≤ (P'.flat_instance_construction h h).flat_energy F := by
    rwa [ex, ex, flat_instance_indexed_norm_entropy_fiber.ex, flat_instance_indexed_norm_entropy_fiber.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at frame_derivative_formula
  have h1 := ex_le_transformed_times_bound F (s := s) hP Z hG hh.le hR hd
  have h2 := ((transformed_pair_monotone F (s := s) hv' Z).ex_upper_bound_probabilistic_independence_bounds_2 F hG).trans (transformed_ex_le_ex_times_bound F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (bound_RG_positive R G).le).trans_eq ?_)
  ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.flat_instance_coproduct_construction.bounded_val_structure
