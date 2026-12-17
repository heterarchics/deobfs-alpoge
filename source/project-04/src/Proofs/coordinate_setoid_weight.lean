import Proofs.weighted_degree_support
import Proofs.weighted_homogeneous_derivative

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem card_dependent_sigma_eq_sum (r n : ℕ) : Fintype.card (tree_node_tree_pullback_submodule (const_fin_fun r n)) = r * n := by
  let e : tree_node_tree_pullback_submodule (const_fin_fun r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem weight_p_pow_formula (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : grid_index_type (const_fin_fun r (m + 1))) :
    (weight (fun v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) => p ^ v.1.2) a : ℝ) = max_fiber_cardinality p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [max_fiber_cardinality, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, monomial_weight, Pi.one_apply, one_mul, const_fin_fun]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem low_degree_to_alg_closed_weighted_degree_support_3 : low_degree_to_alg_closed_weighted_degree_support_2 := by
  intro nonconstant_polynomial_vanishing_on_independent_tuple_polynomial_vanishing_height_bounds_3 sigma_is_unit low p _ K _ _ _ r m N Q γ hN hp hQ hγ h_log_deriv_mem
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have v_le_bound_expr : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold bound_r_m_N
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have prime_le_pb : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N : ℕ) := mem_closed_sublevel_iff.2 fun a ha => (mem_valuation_set_iff_val_eq.1 hγ a ha).le.trans h_log_deriv_mem
  obtain ⟨ρ, R, hρ, r_nonneg, hRs, leading_coeff_in_ideal, h_eventually_bound⟩ :=
    nonconstant_polynomial_vanishing_on_independent_tuple_polynomial_vanishing_height_bounds_3 p K r m Q N 1 (N + 1) hQ prime_le_pb Nat.one_pos hN (by rw [mul_one]) v_le_bound_expr
  set w : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have h_choose_r : mv_poly_weight_bounded w R (c * ρ) := by
    intro a ha
    have h1 := mem_closed_sublevel_iff.1 h_eventually_bound a ha
    have h2 := weight_p_pow_formula p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, h_min_spec, h_q_2, h_in_vanishing_ideal, h_poly_weight_bounded⟩ := sigma_is_unit p (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) K w _ _ R ρ c hρ r_nonneg hRs leading_coeff_in_ideal h_choose_r
  have find_spec_prop : ∀ a ∈ G.support, max_fiber_cardinality p 1 a ≤ bound_r_m_N r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (h_poly_weight_bounded a ha)
    rw [weight_p_pow_formula p a, card_dependent_sigma_eq_sum, hc] at h1
    unfold bound_r_m_N
    push_cast at h1 ⊢
    have h2 : max_fiber_cardinality p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 h_min_spec
  set G' := weighted_degree_support.comp p _ K (max_fiber_cardinality p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if max_fiber_cardinality p 1 a = max_fiber_cardinality p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', weighted_degree_support.comp, coeff_weightedHomogeneousComponent]
    rfl
  have h_pow_nonneg_2 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have h_in_weight_submodule : G' ∈ weight_eq_submodule p _ K 1 (max_fiber_cardinality p 1 a₀) := by
    refine mem_valuation_set_iff_val_eq.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have h_supported : G' ∈ supported K {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at h_q_2 ⊢
    intro v fatou_component
    obtain ⟨d, hd, h_val_lt_one_11⟩ := (mem_vars_iff_mem_support v).1 fatou_component
    exact h_q_2 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, h_val_lt_one_11⟩)
  have h_ideal_membership_2 : G' ∈ ideal_from_degree_bound p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := weighted_degree_support.comp_mul_decomposition (δ := max_fiber_cardinality p 1 a₀) hγ h_in_vanishing_ideal 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (ideal_from_degree_bound p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (weighted_degree_support.D_in hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, scaled_eval_bound⟩ := low p K r m G' (max_fiber_cardinality p 1 a₀) h_pow_nonneg_2 h_supported h_in_weight_submodule
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (find_spec_prop a₀ ha₀)
  · rw [scaled_eval_bound]
    refine weighted_degree_support.monotone_in_c_weighted_homogeneous_derivative_embedding ?_ Q (weighted_degree_support.derivative_shifts_weighted_homogeneous h_ideal_membership_2 I)
    push_cast
    linarith

end bounded_height_framework.weighted_degree_support
