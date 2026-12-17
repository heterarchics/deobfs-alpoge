import Proofs.tower_equidistribution_conjectures

open MvPolynomial

namespace bounded_height_framework.power_of_two_bounds_2

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem p_adic_valuation_lower_bound {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : tree_node_tree_pullback_submodule dep) :
    1 / (p : ℝ) ^ n ≤ monomial_weight p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [monomial_weight]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem p_adic_valuation_lower_bound_nonzero {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : grid_index_type dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ dual_vector_sum_formula p 1 a := by
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : dual_vector_sum_formula p 1 a = ∑ u ∈ a.support, (a u : ℝ) * monomial_weight p u := by
    simp [dual_vector_sum_formula, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero boolean_component_weight)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ monomial_weight p v := p_adic_valuation_lower_bound hn v
    _ ≤ (a v : ℝ) * monomial_weight p v := le_mul_of_one_le_left (weight_positive_graded_ideal_witt_constructions v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * monomial_weight p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * monomial_weight p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (weight_positive_graded_ideal_witt_constructions u).le) (Finsupp.mem_support_iff.2 boolean_component_weight)

variable {K : Type} [Field K]

private theorem membership_preserved_under_opaque_map [Finite ι] (y : tree_truncation_data p ι K) {Q : computable_with_exp_bound K dep} {γ : ℝ}
    (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : alg_ev_map dep K y Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine mem_closed_sublevel_iff.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ + ε) :=
    mem_open_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact mem_open_sublevel_iff.1 (shift_preserves_weighted_ideal_membership (fun _ => zero_le_one) y hQ) a ha

private theorem opaque_map_involution_property (y : tree_truncation_data p ι K) (Q : computable_with_exp_bound K dep) : alg_ev_map dep K y (alg_ev_map dep K (-y) Q) = Q := by
  rw [← teichmuller_add_composition, add_neg_cancel, teichmuller_zero_is_identity_graded_ideal_witt_constructions, AlgHom.id_apply]

private theorem membership_monotone_in_threshold_power_of_two_bounds {Q : computable_with_exp_bound K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : Q ∈ weight_gt_submodule p dep K 1 θ :=
  mem_open_superlevel_iff.2 fun a ha => hθ.trans_le (mem_closed_superlevel_iff.1 h a ha)

private theorem zero_threshold_membership (Q : computable_with_exp_bound K dep) : Q ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep K 1 0 :=
  mem_closed_superlevel_iff.2 fun a _ => weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) a

theorem polynomial_division_existence_proposition : polynomial_division_existence := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have house_one_le_one_house_function_and_theta_polynomials : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]
  rw [house_one_le_one_house_function_and_theta_polynomials]
  generalize int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = alg_ev_map dep (alg_closure_zmod_p_unitary_approximation_setup p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = alg_ev_map dep (alg_closure_zmod_p_unitary_approximation_setup p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (alg_closure_zmod_p_unitary_approximation_setup p) dep y F := by
    rw [hF', constantCoeff_eq, teichmuller_coeff_equals_ev, diameter_zero, Module.End.one_apply]
  generalize ev (alg_closure_zmod_p_unitary_approximation_setup p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, h_det_eq_6⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := h_det_eq_6 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have h_mem_weight_ge : u ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 δ := mem_closed_superlevel_iff.2 fun a ha => h_det_eq_6 ▸ p_adic_valuation_lower_bound_nonzero hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨bounded_rational_scaling, h_bounded_scaling_eq⟩ : ∃ bounded_rational_scaling : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep, bounded_rational_scaling = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have h_im_pos_2 : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * bounded_rational_scaling = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * h_im_pos_2 +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * h_bounded_scaling_eq
  obtain ⟨H', h_prime_eq_c2_t⟩ : ∃ H' : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep,
      H' = ∑ a ∈ bounded_rational_scaling.support.filter (fun a => dual_vector_sum_formula p 1 a ≤ x), monomial a (bounded_rational_scaling.coeff a) := ⟨_, rfl⟩
  obtain ⟨lower_step_map, h_complement_3⟩ : ∃ lower_step_map : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep,
      lower_step_map = ∑ a ∈ bounded_rational_scaling.support.filter (fun a => ¬dual_vector_sum_formula p 1 a ≤ x), monomial a (bounded_rational_scaling.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : bounded_rational_scaling = H' + lower_step_map := by
    rw [h_prime_eq_c2_t, h_complement_3, Finset.sum_filter_add_sum_filter_not]
    exact bounded_rational_scaling.as_sum
  have h_apply_4 : H' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 x := h_prime_eq_c2_t ▸ Submodule.sum_mem _ fun a ha =>
    mem_closed_sublevel_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have h_prod_bound_2 : lower_step_map ∈ weight_gt_submodule p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 x := h_complement_3 ▸ Submodule.sum_mem _ fun a ha =>
    mem_open_superlevel_iff.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + lower_step_map * F' := by
    linear_combination (-1 : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep) * key + F' * hsplit
  refine ⟨alg_ev_map dep (alg_closure_zmod_p_unitary_approximation_setup p) (-y) H', membership_preserved_under_opaque_map (-y) h_apply_4, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, opaque_map_involution_property, ← hF', ← hG', e]
  refine Submodule.add_mem _ (membership_monotone_in_threshold_power_of_two_bounds (hxk.trans_eq (add_zero _).symm)
    (mul_mem_valuation_set_graded_ideal_witt_constructions_3 (pow_mem_valuation_set_graded_ideal_witt_constructions_3 h_mem_weight_ge k) (zero_threshold_membership G'))) ?_
  simpa using mul_mem_valuation_set_mixed_graded_ideal_witt_constructions_3 h_prod_bound_2 (zero_threshold_membership F')

end bounded_height_framework.power_of_two_bounds_2
