import Proofs.filtration_null_space

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

namespace witt_poly_ghost_components

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem ghost_component_of_monomial {v : tree_node_tree_pullback_submodule dep} {k : ℕ} {a : grid_index_type dep} (ha : a ∈ ((X v ^ k : computable_with_exp_bound K dep)).support) :
    degree_2 p 1 a = k * eqn_to_divisor p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem valuation_set_monotone_valuation_set_filtration_properties {γ γ' : ℝ} (h : γ ≤ γ') {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

def witt_index_pair_witt_vector_ghost_component_ball_bounds {n : ℕ} (hn : 0 < n) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(l, 0), hn⟩

theorem ghost_component_witt_poly_normalization {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * eqn_to_divisor p (witt_index_pair_witt_vector_ghost_component_ball_bounds hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [eqn_to_divisor, witt_index_pair_witt_vector_ghost_component_ball_bounds, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem ghost_component_power_support {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : grid_index_type fun _ : ι => n}
    (ha : a ∈ ((X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn l) ^ (p ^ (n - 1) * t) : computable_with_exp_bound K fun _ : ι => n)).support) : degree_2 p 1 a = t := by
  rw [ghost_component_of_monomial ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, ghost_component_witt_poly_normalization, mul_one]

theorem witt_poly_in_bounded_set {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn l) ^ p ^ (n - 1) : computable_with_exp_bound K fun _ : ι => n) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 1 := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [ghost_component_power_support hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem frobenius_on_witt_poly (hn : 0 < n) (l : ν) :
    map_stab p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X l) = X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn l) ^ p ^ (n - 1) := by
  simp [map_stab, teichm_ller_lift, witt_index_pair_witt_vector_ghost_component_ball_bounds, hn]

theorem eval2_coeff_zero_witt_poly (hn : 0 < n) (m : witt_vector_over_Zp p) (a b c : ν) :
    (eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn a) - X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn b) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, teichm_ller_lift, witt_index_pair_witt_vector_ghost_component_ball_bounds, hn]

theorem graded_algebra_nat_mul_absorbs {γ : ℝ} (N : ℕ) {Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) :
    (N : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n) * Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ν => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_power_in_bounded_set (hn : 0 < n) (r : tree_truncation_data p κ (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (main_approximation_existence_e7_padic_matrix_and_dense_action : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k' r := by
  rw [← pow_mul, evaluation_submodule_bounded_height_framework]
  refine ⟨X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn i) ^ (p ^ (n - 1) * t), ⟨mem_closed_superlevel_iff.2 fun a ha => ?_, mem_closed_sublevel_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [ghost_component_power_support hn i t ha]; exact_mod_cast ht
  · rw [ghost_component_power_support hn i t ha]; exact_mod_cast main_approximation_existence_e7_padic_matrix_and_dense_action
  · change ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : κ => n) r (X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end witt_poly_ghost_components

open witt_poly_ghost_components in
theorem opaque_valued_field_theorem : witt_poly_ghost_components := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [frobenius_on_witt_poly hn a, frobenius_on_witt_poly hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn a) - X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn b) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn c) := by
    rw [hr, eval2_coeff_zero_witt_poly hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_coeff_product : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn a) ^ p ^ (n - 1) -
      X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn b) ^ p ^ (n - 1) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn b) ^ p ^ (n - 1) * X (witt_index_pair_witt_vector_ghost_component_ball_bounds hn c) ^ p ^ (n - 1)) := by
    rw [h_coeff_product, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have divisibility_property_for_object : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := witt_poly_in_bounded_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn b
  have hc := witt_poly_in_bounded_set (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | height_of_finite_family_nonneg
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine valuation_set_monotone_valuation_set_filtration_properties ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (graded_algebra_nat_mul_absorbs _ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_power_in_bounded_set hn r i height_of_finite_family_nonneg (k' := k') (by omega))) ?_
    refine valuation_set_monotone_valuation_set_filtration_properties ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (graded_algebra_nat_mul_absorbs _ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub divisibility_property_for_object] at this ⊢
    linarith
end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4.filtration_height_bounds
