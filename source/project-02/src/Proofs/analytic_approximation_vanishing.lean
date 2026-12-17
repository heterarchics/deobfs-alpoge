import Proofs.vanishing_order_bump_functions
import Proofs.degree_bounded_ideals
import Proofs.core_approx_vanishing_order
import Proofs.weighted_function_space
import Proofs.connected_component_order

noncomputable section

open Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core

open core_approximation_spaces.degree_bounded_polynomial_ideal core_approximation_spaces.core_approximation_vanishing_order core_approximation_spaces.weighted_function_space
  core_approximation_spaces.connected_components_and_order_conditions

private lemma eval_shift_identity_analytic_approximation_and_vanishing {m : ℕ} (u : MvPolynomial (Fin m) ℂ) (ξ poly_family : Fin m → ℂ) :
    MvPolynomial.eval (ξ - poly_family) (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (poly_family k)) u) =
      MvPolynomial.eval ξ u := by
  induction u using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p k hp => rw [map_mul, map_mul, hp, map_mul]; simp

private lemma finite_fiber_implies_covering (hL : entropy_admissibility) (hT : graded_valuation_witt_vectors) (hF : zero_set_finiteness) (hP : local_nullstellensatz_with_denominator) (hI : ideal_power_span_degree_bound)
    {n c μ : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (hU : U.valid_branch_chart) (hsep : U.denominator_clearing_pair_valuation_construction c)
    {x : X} (hx : x ∈ U.Ω) (hfin : (U.lift_to_extended_index c x μ).Finite) : U.combinatorial_structure_probabilistic_independence_bounds_2 c x μ := by
  have hS := hL.lintegral_tsum_ite_eq_change_of_vars (n + 1) X U hU
  have hp : ContinuousWithinAt U.p U.Ω x := hS.1 x hx
  have hcont : ∀ f, U.monodromy_around_circle f → ContinuousWithinAt f U.Ω x := fun f hf => hS.2.2.2.2.2.1 f hf x hx
  obtain ⟨-, r, g, hg, hbase⟩ := hF (n + 1) c μ X U hU hsep x hx
  have h_cong_lift : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((c : ℝ) • U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span (hL.weakly_differentiable_of_norm_bounded (n + 1) X U hU).2.2.2.2.2.2.1)
  have infimum_related_value : ∀ i, U.polynomial_growth_holomorphic (g i) := fun i =>
    ((hL.chart_growth_finiteness (n + 1) X U hU).2 _ h_cong_lift).2.2.1 _ (Or.inr (hg i).1)
  obtain ⟨e, u, hu, hrel⟩ := hP (n + 1) r X U g hU infimum_related_value (hbase ▸ hfin) x hx
  refine ⟨2 * ((n + 1) * e), fun l => ?_⟩
  rcases Nat.eq_zero_or_pos (l * μ) with hD | hD
  · refine ⟨fun _ _ => 0, fun _ => zero_in_weighted_space _, fun a _ => funext fun i => ?_⟩
    exact absurd i.2 (by simp [hD])
  have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hD)
  have h_d_zero_one : μ ≤ l * μ := Nat.le_mul_of_pos_left μ hl
  obtain ⟨analytic_approx, iterated_tower_bounds_2, -⟩ := hT (n + 1) (l * μ) X U hU x hx
  have ht_component := (hT (n + 1) μ X U hU x hx).2.1
  choose G hG using fun i => analytic_approx (g i) (hg i).1.1
  have subordinate_pair_2 : ∀ i, core_approx_def U x (l * μ) (g i) (G i) := hG
  have h_in_span_power : ∀ i, G i ∈ Ideal.span (Set.range MvPolynomial.X) ^ μ := fun i => (ht_component (G i)).1
    (vanishing_order_congr (fun z _ => sub_sub_cancel _ _) (core_approx_sub (hg i).2 (vanishing_order_decrease_core_approximation_vanishing_order hp h_d_zero_one (hG i))))
  have h_deformation : Ideal.span (Set.range G) ^ l ≤ Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by
    calc Ideal.span (Set.range G) ^ l ≤ (Ideal.span (Set.range MvPolynomial.X) ^ μ) ^ l :=
          Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 h_in_span_power)) l
      _ = Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) := by rw [← pow_mul, mul_comm]
  set J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := Ideal.span (Set.range MvPolynomial.X) ^ (l * μ) with left_kernel_of_one_minus_eps
  obtain ⟨u', hu'⟩ : ∃ u', u' = MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (U.p x k)) u :=
    ⟨_, rfl⟩
  have h_u_prime_ne_zero : MvPolynomial.constantCoeff u' ≠ 0 := by
    have h := eval_shift_identity_analytic_approximation_and_vanishing u (U.p x) (U.p x)
    rw [sub_self, MvPolynomial.eval_zero, ← hu'] at h
    rw [h]
    exact hu
  obtain ⟨v, frame_derivative_formula⟩ := nonzero_constant_formal_inverse_mod_irrelevant u' h_u_prime_ne_zero (l * μ)
  have hXe : ∀ k, MvPolynomial.X k ^ e ∈ Ideal.span (Set.range G) ⊔ J := by
    intro k
    obtain ⟨a, ha, hk⟩ := hrel k
    choose A hA using fun i => analytic_approx (a i) (ha i)
    have hsum : core_approx_def U x (l * μ) (fun z => ∑ i, a i z * g i z) (∑ i, A i * G i) :=
      vanishing_order_mv_finset_sum Finset.univ fun i _ => vanishing_order_mv_mul hp (hcont _ (hg i).1.1) (hA i) (subordinate_pair_2 i)
    obtain ⟨P, h_p_def_4⟩ : ∃ P, P = u' * MvPolynomial.X k ^ e - ∑ i, A i * G i := ⟨_, rfl⟩
    have hPJ : P ∈ J := (iterated_tower_bounds_2 P).1 (by
      refine vanishing_order_congr (fun z hz => ?_) hsum
      show (∑ i, a i z * g i z) - _ = _
      rw [← hk z hz, h_p_def_4, map_sub, map_mul, hu', eval_shift_identity_analytic_approximation_and_vanishing]
      simp)
    have heq : MvPolynomial.X k ^ e =
        v * ∑ i, A i * G i + (v * P - (u' * v - 1) * MvPolynomial.X k ^ e) := by
      rw [h_p_def_4]; ring
    rw [heq]
    refine Submodule.add_mem_sup ?_ ?_
    · exact Ideal.mul_mem_left _ _
        (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    · exact J.sub_mem (J.mul_mem_left _ hPJ) (J.mul_mem_right _ frame_derivative_formula)
  obtain ⟨ι, h_injective_11, h_bounded_degree⟩ := bounded_degree_monomial_injection n (l * μ)
  have key := hI (n + 1) r e l ((n + 1) * e) G J h_deformation hXe le_rfl
  choose q' hq' hdiff using fun j => key (MvPolynomial.monomial (ι j) 1)
  have finrank_eq_3 : ∀ q ∈ Submodule.span ℂ {h | ∃ (β : Fin r → ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ),
      ∑ i, β i ≤ l ∧ s.totalDegree ≤ (n + 1) * e ∧ h = s * ∏ i, G i ^ β i},
      ∃ F ∈ U.bounded_function_subalgebra (((l * c + 2 * ((n + 1) * e) : ℕ) : ℝ) • U.α), core_approx_def U x (l * μ) F q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨β, s, hβ, hs, rfl⟩ := hh
      refine ⟨_, weight_class_monotone ?_ (indicator_poly_times_product_in_weighted_space (fun i => (hg i).1) β s (U.p x) hs), ?_⟩
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right c hβ) _
      · exact vanishing_order_mv_mul hp (product_powers_continuous_within (fun i => hcont _ (hg i).1.1) β)
          (vanishing_order_mv_congr (fun z hz => (Set.indicator_of_mem hz _).symm) (eval_mv_poly_vanishing_order s))
          (vanishing_order_mv_product_powers hp (fun i => hcont _ (hg i).1.1) subordinate_pair_2 β)
    | zero => exact ⟨_, zero_in_weighted_space _, vanishing_order_zero⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨F₁, hF₁, hT₁⟩ := h₁
      obtain ⟨F₂, hF₂, hT₂⟩ := h₂
      exact ⟨_, weighted_space_additive hF₁ hF₂, vanishing_order_mv_add hT₁ hT₂⟩
    | smul a q _ h =>
      obtain ⟨F, hF, h_mem_t_4⟩ := h
      exact ⟨_, weighted_space_scalar_mult a hF, vanishing_order_mv_smul a h_mem_t_4⟩
  choose F h_norm_bound_3 h_obtain_4 using fun j => finrank_eq_3 (q' j) (hq' j)
  refine ⟨F, h_norm_bound_3, fun a ha => ?_⟩
  have finsum_eq_sum_eval_bound : core_approx_def U x (l * μ) (fun z => ∑ j, a j * F j z) (∑ j, a j • q' j) :=
    vanishing_order_mv_finset_sum Finset.univ fun j _ => vanishing_order_mv_smul (a j) (h_obtain_4 j)
  have h_homogeneous_in_set : U.integral_element_at_point (fun z => ∑ j, a j * F j z) x (l * μ) :=
    vanishing_order_congr (fun z _ => by simp [Finset.sum_apply]) ha
  have h_sum_in_j : ∑ j, a j • q' j ∈ J :=
    (iterated_tower_bounds_2 _).1 (vanishing_order_congr (fun z _ => sub_sub_cancel _ _) (core_approx_sub h_homogeneous_in_set finsum_eq_sum_eval_bound))
  refine monomials_in_irrelevant_power_vanish ι h_injective_11 h_bounded_degree a ?_
  have hsplit : ∑ j, MvPolynomial.monomial (ι j) (a j) =
      ∑ j, a j • q' j + ∑ j, a j • (MvPolynomial.monomial (ι j) 1 - q' j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub, add_sub_cancel, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsplit]
  exact J.add_mem h_sum_in_j (J.sum_mem fun j _ => Submodule.smul_of_tower_mem _ (a j) (hdiff j))

theorem core_five_hypotheses_to_conclusion_analytic_approximation_and_vanishing_2 : core_five_hypotheses_to_conclusion_analytic_approximation_and_vanishing_3 := by
  intro hL hT hF hP hI n c μ X _ U hU hsep x hx hfin
  have left_kernel_of_one_minus_eps := finite_fiber_implies_covering hL hT hF hP hI U hU hsep hx hfin
  exact ⟨left_kernel_of_one_minus_eps, composition_preserves_order_condition hL.lintegral_tsum_ite_eq_change_of_vars hU hx left_kernel_of_one_minus_eps⟩

end bounded_height_framework.height_bound_conjectures_2.Core
