import Proofs.analytic_weierstrass_division
import Proofs.analytic_weierstrass_matrix
import Proofs.vanishing_predicate_transfer
import Proofs.iterated_power_tower
import Proofs.analytic_interpolation_path
import Proofs.symmetric_matrix_foundation_2
import Proofs.weierstrass_l_submodule

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.C
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses matrix_quadratic_form_bounds.noetherian_fiberwise_analysis matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.vanishing_ideal_cone_geometry Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem opaque_prop_from_hypotheses (h_degree_bound_4 : degree_bound_closure_properties_approximation_growth_bounds) (card_fin_func_bound : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2) (rational_modular_growth : rational_point_modular_growth) (h_main_implication : strip_domain_existence) : property_with_bound := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, shifted_cl_index, main_result_104, main_classification_result, secondary_classification_result⟩ δ e V he ⟨𝒢, ideal_dimension_formula, rfl⟩ T S v hT hS hc
  have al := zero_count_main.A.number_field_extension_bound_main
  obtain ⟨F, f1, f2⟩ := finite_subset_determines_variety_analytic_weierstrass 𝒢
  obtain ⟨c, nat_index_eq, pair_two_eq_add⟩ := composition_bound (g := g)
  obtain ⟨X, x1, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T, galois_height_bound_chain⟩ := le_of_le_default al δ e (eval_split_head_tail _ _ ▸ hb)
  have cross_term_matrix : ∀ t, sym (main_result_3_2 (τ t)) = τ t := fun t => sym_is_symm_inv (shifted_cl_index t).1.1
  have hs : ∀ t, main_result_3_2 (τ t) ∈ transcendence_flatness_framework g := fun t => show sym _ ∈ symm_implies g from (cross_term_matrix t).symm ▸ (shifted_cl_index t).1
  have cd : Fintype.card (doubled_fin_pair g) = 16 * g ^ 4 := by simp; ring
  choose k pair_three_eq_mul pair_four_eq_neg using fun n : F => (ideal_dimension_formula n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => main_result_104 p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := fiber_card (φ := fun (n : F) z => eval (rational_theta_series M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    analytic_weierstrass_division_claim al card_fin_func_bound K (y := fun t => main_result_3_2 (τ t)) (continuous_pi fun p => matrix_divisibility_implies_subspace_preservation.matrix_elem _ _)
    (fun t t' h => four_element_fin_vector ((cross_term_matrix t).symm.trans ((congrArg sym h).trans (cross_term_matrix t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (rational_modular_growth g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * rational_theta_series M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X C0prime_lower_bound
      ((h_degree_bound_4 I L _ 0 _ 0).2.2.1 ((h_degree_bound_4 I L b δ 0 0).2.2.2.1 _ _ n.1 secondary_classification_result ((pair_four_eq_neg n).totalDegree_le.trans (pair_three_eq_mul n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [ideal_containment_preserved_under_scaling (pair_four_eq_neg n), cross_term_matrix]
      simp [(shifted_cl_index t).2])
    (fun l a => (h_degree_bound_4 I L b 4 0 0).2.2.2.1 _ (fun (p : finset_inr_univ g) t => τ t p.1.1 p.1.2) (c l a) (fun p => main_classification_result _ _) (nat_index_eq l a)) n0_cubed_le_n
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [pair_two_eq_add, cross_term_matrix, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (bilinear_form_integer_cast_equivalence _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, galois_height_bound_chain,
        ← eval_split_head_tail]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 delta_le_v0_times_2T))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := vanishing_implies_Q_holds (Q := fun d σ => (∀ P ∈ 𝒢, eval (rational_theta_series M σ) P = 0) ∧ peirce_condition (matrix_linear_map_from_coefficients d) (lie_ideal_dimension_bounds σ))
    (fun d z h => ⟨f2 _ h.1, (pair_two_eq_add d z).1 h.2⟩) ((h_main_implication g).1.mem_nhds (hs _)) a3
  rw [cross_term_matrix, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, analytic_path_existence_analytic_germ_subspace _ _ _ this⟩

end approximation_growth_bounds.C
