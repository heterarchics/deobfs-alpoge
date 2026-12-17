import Proofs.empty_module_10
import Proofs.homogeneous_poly_involution
import Proofs.weight_submodule_monotone

noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
open bounded_height_framework
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem submodule_ideal_mul_add {S : Submodule K (computable_with_exp_bound K dep)} {γ γ' : ℝ} {x y : computable_with_exp_bound K dep}
    (hx : x ∈ S * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ') :
    x * y ∈ S * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem monotone_lower_bound {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  fun _ hx => weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) h hx

private theorem submodule_mul_le_of_le {M N P Q : Submodule K (computable_with_exp_bound K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem opaque_implication_chain_result_multivariable_degree_bounds : valuation_compatibility_to_polynomial_membership_implication := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold auxiliary_degree_bound_diophantine_complexity_bounds at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have not_indep_x : ∀ l : variable_type_a r, 1 ≤ (fun _ : variable_type_a r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_type_a r => m + 1) :=
    map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have analytic_approx : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (variable_type_a r)
        (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound (p := p) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) not_indep_x (hl.pow (2 * κ + 1)))
  have factorial_degree_bound : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
    weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) (by exact_mod_cast
                                                                                                       (by omega : 2 * (2 * κ + 1) ≤ k)) analytic_approx
  have t_in_weight_le : T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ ((2 * κ + 1) / 2) := by
    refine mem_closed_sublevel_iff.2 fun a ha => ?_
    have h1 := weighted_sum_monotone_in_weights (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [weight_submodule_polynomial_decomposition.constant_scalar_pullout] at h1
    have h2 := mem_closed_sublevel_iff.1 analytic_approx a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (q₁ q₂ : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {V} ⊔ evaluation_submodule_bounded_height_framework p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k (eval_map_fin7_relations p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m) ⊔
        sandwich_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m D N κ k τ 1) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have h_one_le_t_pow : T = algebra_map_embedding p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h) * map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl q₁) +
        V * map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => map_stab p (fun _ : variable_type_a r => m + 1) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl f)) e
      rw [hV, (hU p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : algebra_map_embedding p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m (map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h) ∈
        sandwich_submodule p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m D N κ k τ 1 * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (algebra_map_embedding p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine submodule_mul_le_of_le ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m).1 1 δ P hP
    have h_in_weight_le : map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl q₁) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound not_indep_x (hq₁.rename_isHomogeneous))
    have h_in_weight_submodule_2 : map_stab p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl q₂) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k :=
      weight_submodule_polynomial_decomposition.ball_monotone_membership (fun _ => le_rfl) (by exact_mod_cast
                                                                                                         (by omega : 2 * (2 * κ + 1) -
                                                                                                               (3 * κ + 2) ≤ k))
        (weight_submodule_polynomial_decomposition.weight_eq_subset_weight_le (algebra_map_homogeneous_degree_bound not_indep_x (hq₂.rename_isHomogeneous)))
    rw [h_one_le_t_pow]
    refine add_mem ?_ ?_
    · refine submodule_mul_le_of_le le_sup_right (monotone_lower_bound ?_) (submodule_ideal_mul_add hA h_in_weight_le)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) h_in_weight_submodule_2
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨factorial_degree_bound, t_in_weight_le⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [finsupp_of_map] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_type_a r => m + 1)))) factorial_degree_bound
  · have delta_eq_pderiv : δ ≤ 2 * κ + 1 := by omega
    have delta_bound : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   weight_submodule_polynomial_decomposition.x1_x0_plus_x1_power_division h0 hh delta_eq_pderiv delta_bound
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [choose_witness, finsupp_of_map, submodule_x])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   weight_submodule_polynomial_decomposition.homogeneous_decomposition_of_power h0 hh delta_eq_pderiv delta_bound
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [choose_witness, finsupp_of_map, submodule_x])

end multivariate_polynomial_homogeneous.gaussian_degree_bounds.multivariable_degree_bounds
