import Proofs.tower_equidistribution_conjectures

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.finite_strict_complete_distance
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (tree_node_tree_pullback_submodule)

section valuation_log_height_conjectures
variable {L : Type} [valued_complete_lattice L]

private theorem dist_sup_add_le (a a' b b' : L) :
    valued_lattice.join_meet_val_diff (a ⊔ b) (a' ⊔ b') ≤ valued_lattice.join_meet_val_diff a a' + valued_lattice.join_meet_val_diff b b' := by
  have h := valued_lattice.dist_sup_le_dist b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [valued_lattice.triangle_inequality_relation (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), valued_lattice.dist_sup_le_dist a a' b]

private theorem dist_inf_add_le (a a' b b' : L) :
    valued_lattice.join_meet_val_diff (a ⊓ b) (a' ⊓ b') ≤ valued_lattice.join_meet_val_diff a a' + valued_lattice.join_meet_val_diff b b' := by
  have h := valued_lattice.dist_inf_le_dist b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [valued_lattice.triangle_inequality_relation (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), valued_lattice.dist_inf_le_dist a a' b]

private theorem dist_eq_rel_of_le {a b : L} (h : b ≤ a) : valued_lattice.join_meet_val_diff a b = valued_lattice.rel a b := by
  rw [valued_lattice.symmetric_rel_decomposition, valued_lattice.rel_eq_zero_of_le_modular_lattice_metric h, add_zero]

end valuation_log_height_conjectures

theorem prop_hypothesis_b_instance : prop_hypothesis_a := by
  intro _ len tail_span of_target p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, h_tail_span, -⟩ := tail_span p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.distance_p1X_2L.1
    refine lt_of_lt_of_le ?_ S.sizes.cubic_growth_dominance
    have : (0 : ℝ) < Fintype.card (tree_node_tree_pullback_submodule dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  set b : ℝ := (Fintype.card (tree_node_tree_pullback_submodule dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have h_bound_chain : ∀ number_field_bounds_and_valuation_estimates good_points_density, S.X.computable_with_exp_bound P ≤ number_field_bounds_and_valuation_estimates → S.X.computable_with_exp_bound P ≤ good_points_density → number_field_bounds_and_valuation_estimates ≤ S.X.M P → good_points_density ≤ S.X.M P →
      valued_lattice.rel (S.Z.L.lift (number_field_bounds_and_valuation_estimates ⊔ good_points_density)) (S.Z.L.lift number_field_bounds_and_valuation_estimates ⊔ S.Z.L.lift good_points_density) ≤ 2 * η :=
    fun number_field_bounds_and_valuation_estimates good_points_density hx hy h_extra_35 is_step_fn =>
    ((len p (tree_node_tree_pullback_submodule dep) _ S.Ω S.Z.N _ η _ S.X.tomain_structure_unitary_approximation_setup P S.Z.G (normalized_monomial_degree p) S.Z.L number_field_bounds_and_valuation_estimates good_points_density h_extra_35).1
      (hK0.trans hx) (hK0.trans hy) is_step_fn).2
  have key : ∀ x : boolean_formula (move_type ι (ι → ℤ)), x.holds_free_lattice_evaluation valid_params_structure →
      (S.X.computable_with_exp_bound P ≤ x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P) ∧ x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P) ≤ S.X.M P) ∧
      x.eval S.Z.phi_lattice_hom_def ≤ S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) ∧
      valued_lattice.join_meet_val_diff (S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) (x.eval S.Z.phi_lattice_hom_def) + 2 * η ≤
        (e₀ + 2 * η) * expression_node_count x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.computable_with_exp_bound P ≤ extract_node_data S.X.tomain_structure_unitary_approximation_setup P l ∧ extract_node_data S.X.tomain_structure_unitary_approximation_setup P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left h_tail_span⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := of_target p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [boolean_formula.eval, expression_node_count, Nat.cast_one, mul_one]
        rw [dist_eq_rel_of_le hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [boolean_formula.eval, expression_node_count, Nat.cast_one, mul_one]
        rw [show S.Z.phi_lattice_hom_def (.c ω γ) = S.Z.L.lift (extract_node_data S.X.tomain_structure_unitary_approximation_setup P (.c ω γ)) from rfl,
          dist_eq_rel_of_le le_rfl, valued_lattice.rel_eq_zero_of_le_modular_lattice_metric le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨deriv_pair, h_extra_35⟩, h_deriv_on_ratfunc, standard_derivative_on_ratfunc⟩ := ihx hx.1
      obtain ⟨⟨h_pair_2, is_step_fn⟩, monomial_degree_lt, vanishing_on_invertible_R_matrices⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) ⊔
          S.Z.L.lift (y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) ≤
          S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P) ⊔ y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨deriv_pair.trans le_sup_left, sup_le h_extra_35 is_step_fn⟩, (sup_le_sup h_deriv_on_ratfunc monomial_degree_lt).trans hmono, ?_⟩
      have h₁ := h_bound_chain _ _ deriv_pair h_pair_2 h_extra_35 is_step_fn
      rw [← dist_eq_rel_of_le hmono] at h₁
      have h₂ := dist_sup_add_le (S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) (x.eval S.Z.phi_lattice_hom_def)
        (S.Z.L.lift (y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) (y.eval S.Z.phi_lattice_hom_def)
      have h₃ := valued_lattice.triangle_inequality_relation
        (S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P) ⊔ y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)))
        (S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) ⊔ S.Z.L.lift (y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)))
        (x.eval S.Z.phi_lattice_hom_def ⊔ y.eval S.Z.phi_lattice_hom_def)
      simp only [boolean_formula.eval, expression_node_count, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨deriv_pair, h_extra_35⟩, h_deriv_on_ratfunc, standard_derivative_on_ratfunc⟩ := ihx hx.1
      obtain ⟨⟨h_pair_2, is_step_fn⟩, monomial_degree_lt, vanishing_on_invertible_R_matrices⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P)) (y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))
        (hK0.trans h_pair_2)
      refine ⟨⟨le_inf deriv_pair h_pair_2, inf_le_left.trans h_extra_35⟩, ?_, ?_⟩
      · simp only [boolean_formula.eval]
        rw [hinf]
        exact inf_le_inf h_deriv_on_ratfunc monomial_degree_lt
      · have h₂ := dist_inf_add_le (S.Z.L.lift (x.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) (x.eval S.Z.phi_lattice_hom_def)
          (S.Z.L.lift (y.eval (extract_node_data S.X.tomain_structure_unitary_approximation_setup P))) (y.eval S.Z.phi_lattice_hom_def)
        simp only [boolean_formula.eval, expression_node_count, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * expression_node_count K ≤ expression_node_count K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← dist_eq_rel_of_le hle]
  linarith

end bounded_height_framework.power_of_two_bounds_2
