import Proofs.weighted_degree_support
import Proofs.weighted_homogeneous_derivative

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem support_removal_when_vanishes {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem prime_scaled_inequality_on_valuation {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : tree_node_tree_pullback_submodule (const_fin_fun r n)} (boolean_component_weight : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * monomial_weight p v ≤ monomial_weight p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [monomial_weight, const_fin_fun, boolean_component_weight, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem upper_bound_by_coefficient {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : tree_node_tree_pullback_submodule (const_fin_fun r n)} {a : grid_index_type (const_fin_fun r n)}
    (ha : a y ≠ 0) : monomial_weight p y ≤ dual_vector_sum_formula p 1 a := by
  have h := weighted_sum_additive_in_finsupp (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, weighted_degree_support.witt_vector_single_valuation] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := weighted_degree_support.weight_one_nonneg (p := p) (a.erase y)
  have h3 := weight_positive_graded_ideal_witt_constructions (p := p) y
  nlinarith

theorem combined_hypotheses_implication_holds_weighted_degree_support : combined_hypotheses_implication_weighted_degree_support := by
  intro shift_deriv dvd two ext pow h_ideal_membership_4 h_irreducible_factor_3 noetherian_implies_factorization_opaque p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_delta_le_gamma he hp third_component_6
  classical
  by_contra hnot
  let M : Submonoid (computable_with_exp_bound K (const_fin_fun r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (ideal_from_degree_bound p (c + 2 * δ) Q : Set (computable_with_exp_bound K (const_fin_fun r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_extra_50 => hnot ⟨x, hx, h_extra_50.2, h_extra_50.1⟩
  obtain ⟨q, hq, h_mem_15, q_in_span_2⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 q_in_span_2 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, r_nonneg, hRS, pow_result, h_sign_order_bounds⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_delta_le_gamma he third_component_6
  have h_weighted_support : derivation_membership_criterion_weighted_degree_support p q (ρ * δ) R := by
    refine h_ideal_membership_4 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ pow_result
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_mem_15
  have h_eventually_bound : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have F_a_relation : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_real_cast_bound : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast F_a_relation
    exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h_sign_order_bounds a ha).trans h_real_cast_bound
  obtain ⟨F, h_irreducible_ef, h_ring, h_f_exists⟩ := h_irreducible_factor_3 p K r (m + 1) q R (ρ * δ) hq r_nonneg h_eventually_bound h_weighted_support
  have hF0 : F ≠ 0 := h_irreducible_ef.ne_zero
  have formally_smooth_4 : F ∈ supported K S := dvd _ K S F R r_nonneg hRS h_ring
  have kernel_nonzero : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have chosen_property : F ∈ q := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    have h := h_f_exists a ha 0 (by
      rw [weighted_degree_support.zero_is_zero_graded_ideal_witt_constructions]
      exact div_nonneg (weighted_degree_support.weight_one_nonneg a) hp0.le)
    rwa [diameter_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F chosen_property (support_removal_when_vanishes formally_smooth_4 h))
  obtain ⟨v, cons_le_sum_pairs, h_min_spec⟩ := noetherian_implies_factorization_opaque p K r (m + 1) F h_irreducible_ef
  set G := D p K (Finsupp.single v 1) F with hG
  have h_forall_k_j : dual_vector_sum_formula p 1 (Finsupp.single v 1) = monomial_weight p v := by
    rw [weighted_degree_support.witt_vector_single_valuation, Nat.cast_one, one_mul]
  have h_g_bound : G ∈ q := by
    refine h_f_exists a ha _ ?_
    rw [h_forall_k_j, le_div_iff₀ hp0, mul_comm]
    exact (prime_scaled_inequality_on_valuation cons_le_sum_pairs hy).trans (upper_bound_by_coefficient hay)
  have h_log_height_7 : G ∈ supported K S := shift_deriv p K r (m + 1) S hS _ F formally_smooth_4
  have h_option_equiv_eq : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' kernel_nonzero (dual_vector_sum_formula p 1)
    have h_in_weight_submodule_3 : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (F.support.sup' kernel_nonzero (dual_vector_sum_formula p 1)) :=
      mem_closed_sublevel_iff.2 fun b hb => Finset.le_sup' (dual_vector_sum_formula p 1) hb
    have h_dim_bound_8 := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 (Finsupp.single v 1) h_in_weight_submodule_3
    have h_alg_indep_apply : H ≠ 0 := by
      rintro rfl
      exact h_min_spec (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_alg_indep_apply)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * monomial_weight p u) F H a₁ ha₁ b hb).2
    change dual_vector_sum_formula p 1 a₁ + dual_vector_sum_formula p 1 b ≤ dual_vector_sum_formula p 1 d at hle
    rw [← hH] at hd
    have h_moller_cond := mem_closed_sublevel_iff.1 h_dim_bound_8 d hd
    rw [h_forall_k_j, ht] at h_moller_cond
    have := weighted_degree_support.weight_one_nonneg (p := p) b
    have := weight_positive_graded_ideal_witt_constructions (p := p) v
    linarith
  obtain ⟨H, h_cost, h_alg_indep_apply, h_diff_implies_strict⟩ := two _ K S y F G h_irreducible_ef formally_smooth_4 h_log_height_7 h_option_equiv_eq
  have h_bounded_scaling_eq : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨chosen_property, h_g_bound⟩)) h_cost
  exact h_alg_indep_apply (hout H h_bounded_scaling_eq h_diff_implies_strict)

end bounded_height_framework.weighted_degree_support
