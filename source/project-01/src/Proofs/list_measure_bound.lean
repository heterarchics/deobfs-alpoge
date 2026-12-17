import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data
open bounded_height_framework_2.E (good_polynomial_condition_approximation_framework)
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

private theorem map_sum_ge_element {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (map_sum_ge_element f h).trans (Nat.le_add_left _ _)

private theorem listwise_prime_property_sum {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n} (hS : sieve_structure_sieve_bilinear_intersection_axioms S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.homogeneous_prime_annihilator → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.almost_every_def (sz x * c) (r x)) →
      S.almost_every_def ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (listwise_prime_property_sum hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem main_theorem_22 : main_implication_chain_three_sieve_bilinear_intersection_axioms := by
  intro trivial_opaque_structure_instance house h_dependency_structure box_existence_main chain_2 implication_chain_j A n ι _ _ K dep τ a hK hS V 𝒲 M intro_hypothesis hsum hM h_main_hypothesis_3
    M' hM' h_height_bound_29
  have hL := trivial_opaque_structure_instance K.S
  have hμ : 0 ≤ K.μ := hK.mu_one_nonneg_parameter_bounds_inequalities
  have h_intro_93 : ∀ x ∈ 𝒲, K.S.almost_every_def (expression_node_count x * (4 * K.μ)) fun P =>
      ∀ E, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        valued_lattice.discr_abs_ge_one (A.subgroup_map P (x.eval V.val)) (x.eval fun i => construct_submodule_family K i.y i.s i.t (i.β * K.sig) P E) ≤
          expression_node_count x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : expression_node_count x ≤ K.Q := (map_sum_ge_element expression_node_count hx).trans hsum
    have h_sub_ne_zero : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.hundred_q_pow_i_le_q_pow_j_nat (by norm_num)
    have log_height_upper_bound_height_bounds_and_monotonicity : expression_node_count x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_sub_ne_zero; omega
    have h_kernel_bound_3 := (chain_2 a hK hS).1 V.val (fun i => construct_submodule_family K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (galois_setting.holds_free_lattice_evaluation.mono (fun i hi => ((implication_chain_j a hK hS V).2 i hi).2) (intro_hypothesis x hx)) log_height_upper_bound_height_bounds_and_monotonicity
    exact hL.mono h_kernel_bound_3.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have cubic_diophantine_bound_for_helper_fn := listwise_prime_property_sum hL expression_node_count (4 * K.μ) _ 𝒲 h_intro_93
  have hunit := hL.unit M (K.Q * K.J) hM h_main_hypothesis_3
  have coeff_zero_nonzero := hL.unit M' K.J hM' ((house M' M').2.1.trans h_height_bound_29)
  obtain ⟨P, h_meromorphic_entries, ⟨⟨h_first_component_5, eq_inv_right⟩, h_prop⟩, h_pow_bound_3⟩ :=
    hL.sieve_bilinear_field (hL.and (hL.and (hL.and cubic_diophantine_bound_for_helper_fn hunit) coeff_zero_nonzero) (hL.ne a.q)) (hK.x_lt_card (by
      have h1 : ((𝒲.map expression_node_count).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have left_kernel_of_one_minus_eps : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.q_pow_monotone (i := 1) (j := 20) (by norm_num))
          hK.j_positive.le
        rw [pow_one] at this
        exact this.trans hK.Q_pow20_J_le_mu
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.j_positive.le hK.q_at_least_one
      have h3 : 1 ≤ K.μ := hK.mu_ge_one
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.hundred_q_pow_i_le_q_pow_j (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.q_at_least_100]) hμ
      linarith))
  have hcard := (h_dependency_structure K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((box_existence_main K hK).2 a.F a.canonical_lift_to_function a.indexed_family_indep hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P h_meromorphic_entries
  have h_k_exists_2 : good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, h_meromorphic_entries, h_pow_bound_3, eq_inv_right, h_prop, E, h_k_exists_2.1, fun x hx => ?_⟩
  have hd := h_first_component_5 x hx E h_k_exists_2
  have ratio_le_sum_cross : valued_lattice.val (A.subgroup_map P (x.eval V.val)) = valued_lattice.val (x.eval V.val) := A.preserves_lattice_configuration_box_element P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.q_pow_pos 4) (hK.q_pow_monotone (by norm_num))
  rw [← ratio_le_sum_cross]
  refine (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
