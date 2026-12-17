import Proofs.bounded_height_approximation
import Proofs.measurable_partial_sums

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open scheme_height_bounds scheme_height_bounds.main_approximation_theorem
open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

private theorem volume_estimate_bound_transcendence_main_implications {V M C_valuation_submodule_constructions_2 χ L f d local_chart_independence_structure η A' W V₀ approx_ring_hom_properties consistency_condition_masking_complexity_framework ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_chart_def : 0 ≤ local_chart_independence_structure) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (applied_3 : W ≤ a * (H + 1)) (lt_max_right : approx_ring_hom_properties ≤ consistency_condition_masking_complexity_framework)
    (e1 : local_chart_independence_structure * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (eval_one_neg_three_sum_twelve : ε₂ * (ε₁ + local_chart_independence_structure) * a ≤ ε / 3) (eval_one_plus_three_sum_twelve : ε₂ * local_chart_independence_structure * d ≤ ε)
    (h : V ≤ M * ((C_valuation_submodule_constructions_2 + χ * L) / f + local_chart_independence_structure * η) + A' + (V₀ + ε₂ * (H + 1) + approx_ring_hom_properties) + ε₂ * (η + local_chart_independence_structure * (W + L + 1))) :
    V ≤ V₀ + M * ((C_valuation_submodule_constructions_2 + (χ + ε) * L) / f + ε * H) +
      (M * (local_chart_independence_structure * ε₁ * (a + 1)) + A' + ε₂ + consistency_condition_masking_complexity_framework + ε₂ * (ε₁ + local_chart_independence_structure) * (a + 1)) := by
  have omega1_relation : 0 ≤ M := by linarith
  have exponential_size_bound : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have product_le_exponential : local_chart_independence_structure * η ≤ ε / 3 * H + local_chart_independence_structure * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left exponential_size_bound h_chart_def
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have card_le_two_pow_threshold : M * (local_chart_independence_structure * η) ≤ M * (ε / 3 * H + local_chart_independence_structure * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left product_le_exponential omega1_relation
  have complex_expression_le_bound : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have bound_le_two_pow_threshold : ε₂ * (η + local_chart_independence_structure * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + local_chart_independence_structure) * (a + 1) := by
    have c1 : local_chart_independence_structure * (W + 1) ≤ local_chart_independence_structure * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_chart_def
    have c2 : ε₂ * (η + local_chart_independence_structure * (W + 1)) ≤ ε₂ * ((ε₁ + local_chart_independence_structure) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have matrix_divisibility_implies_subspace_preservation := mul_le_mul_of_nonneg_right eval_one_neg_three_sum_twelve hH
    have four_element_fin_vector : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have poly_struct_invariance : ε₂ * local_chart_independence_structure * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * local_chart_independence_structure ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans eval_one_plus_three_sum_twelve
    have c2 : ε₂ * local_chart_independence_structure * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have p_adic_quotient_comp : (C_valuation_submodule_constructions_2 + (χ + ε) * L) / f = (C_valuation_submodule_constructions_2 + χ * L) / f + ε * L / f := by ring
  rw [p_adic_quotient_comp]
  nlinarith

private theorem small {α : Type} [has_nat_size α] {x : α → ℝ} {y : α → positive_real} (hx : admissible_growth x) (hy : admissible_growth y) :
    ∃ e : α → ℝ, admissible_growth (fun a => mk_positive_real (e a)) ∧ ∀ a, 0 < (y a).val → 0 < e a ∧ e a * x a ≤ (y a).val / 3 :=
  ⟨fun a => (y a).val / (3 * (|x a| + 1)), hy.bounded_ratio_of_bounded_functions (by fun_prop) fun a => by linarith [abs_nonneg (x a)],
    fun a h => ⟨by positivity, by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [le_abs_self (x a)]⟩⟩

theorem implication_chain_h_opaque : implication_chain_h_transcendence_main_implications := by
  intro pl ch ⟨c₁, t₁, deg_lex_monomial_order⟩ ⟨c₂, c₃, t₂, t₃, core⟩ ⟨cN, combined_param, A, eta_T_extended, A_component, t₄, ar⟩
  obtain ⟨f₁, u₁, v₁⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × positive_real) (y := fun p => p.2.2.2.2.2)
    (x := fun p => c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * |combined_param (p.1, p.2.1)|) (by fun_prop) (by fun_prop)
  have w₁ : admissible_growth f₁ := u₁.measurable_val_of_positive_real
  obtain ⟨f₂, sum_problem_instance_parameters, v₂⟩ := small (α := ℕ × ℕ × ℕ × ℕ × ℕ × positive_real) (y := fun p => p.2.2.2.2.2)
    (x := fun p => (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * |combined_param (p.1, p.2.1)| +
      c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * p.2.2.2.1 + 1) (by fun_prop) (by fun_prop)
  have w₂ : admissible_growth f₂ := sum_problem_instance_parameters.measurable_val_of_positive_real
  have w₃ : admissible_growth fun p : ℕ × ℕ × ℕ × ℕ × ℕ × positive_real => A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, mk_positive_real (f₁ p)), mk_positive_real (f₂ p)) :=
    t₄.comp (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (.prod_mk_2
      (finite_sum_measurable.map_nat_indexed (f := fun q : (ℕ × ℕ × ℕ × ℕ × ℕ × positive_real) × ℕ => c₁ (q.1.2.2.2.1, q.2, mk_positive_real (f₁ q.1)))
        (t₁.comp (.prod_mk_2 (by fun_prop) (.prod_mk_2 (by fun_prop) (u₁.comp (by fun_prop))))) (by fun_prop)) sum_problem_instance_parameters)))))
  refine ⟨cN, combined_param, fun p => p.2.2.2.2.1 * (p.2.2.2.2.1 - 1) / 2 *
      (c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1) * f₁ p * (|combined_param (p.1, p.2.1)| + 1)) +
      c₃ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1, p.2.2.2.2.1) + f₂ p + A (p.1, p.2.1, p.2.2.1, p.2.2.2.2.1,
      ∑ s ∈ Finset.range (cN (p.1, p.2.1) + 1), c₁ (p.2.2.2.1, s, mk_positive_real (f₁ p)), mk_positive_real (f₂ p)) +
      f₂ p * (f₁ p + c₂ (p.1, p.2.2.2.1, cN (p.1, p.2.1), p.2.2.1)) * (|combined_param (p.1, p.2.1)| + 1), eta_T_extended, A_component,
    .real_add (.real_add (by fun_prop) w₃) (by fun_prop), fun g n hg => ?_⟩
  obtain ⟨n₀, n₁, N₀, A₀, denominator_bound_bound_expression_positivity, eA, h₀, h₁, hodd, ball_image_subset⟩ := ar g n hg
  refine ⟨N₀, A₀, denominator_bound_bound_expression_positivity, eA, fun J d m ε hm hε => ⟨_, rfl, ?_⟩⟩
  obtain ⟨local_chart_independence_structure, inverse_twelve_k_sq, h_chart_def, construction_bound⟩ := core g d N₀ J hg
  obtain ⟨A', bound_via_sequence_A, hc⟩ := construction_bound m hm
  obtain ⟨p1, e1⟩ := v₁ (g, n, J, d, m, mk_positive_real ε) hε
  obtain ⟨p2, e2⟩ := v₂ (g, n, J, d, m, mk_positive_real ε) hε
  dsimp only at e1 e2 ⊢
  rw [← denominator_bound_bound_expression_positivity, ← eA, ← inverse_twelve_k_sq] at e1 e2 ⊢
  rw [← bound_via_sequence_A]
  generalize f₁ (g, n, J, d, m, mk_positive_real ε) = ε₁ at p1 e1 e2 ⊢
  generalize f₂ (g, n, J, d, m, mk_positive_real ε) = ε₂ at p2 e2 ⊢
  obtain ⟨a, idempotent_commutes_with_a⟩ : ∃ a, a = ∑ s ∈ Finset.range (N₀ + 1), c₁ (d, s, mk_positive_real ε₁) := ⟨_, rfl⟩
  rw [← idempotent_commutes_with_a]
  choose P morphism_evaluation_at_points hP using fun s => deg_lex_monomial_order d s ε₁ p1
  clear denominator_bound_bound_expression_positivity eA inverse_twelve_k_sq bound_via_sequence_A v₁ v₂ w₃ core ar
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, aeval_homogeneous_scaling_span_integrality_transcendence, hV, alg_hom_result⟩ := ball_image_subset F K C hgen
  refine ⟨Y, s, b, V, ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch, ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch.inj, aeval_homogeneous_scaling_span_integrality_transcendence.ne, aeval_homogeneous_scaling_span_integrality_transcendence.upper_range_set_is_closed⟩, aeval_homogeneous_scaling_span_integrality_transcendence.rat.1, aeval_homogeneous_scaling_span_integrality_transcendence.card⟩, aeval_homogeneous_scaling_span_integrality_transcendence.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli homogeneous_submodule_as_span hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [homogeneous_submodule_as_span, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_deformation, hmo⟩ := hP s F hd b ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch.inj, aeval_homogeneous_scaling_span_integrality_transcendence.ne, aeval_homogeneous_scaling_span_integrality_transcendence.upper_range_set_is_closed⟩
  have ha : ∀ j, mv_poly_size (p.2 j) ≤ a := fun j => (morphism_evaluation_at_points s p hp j).trans (idempotent_commutes_with_a ▸ Finset.single_le_sum
    (f := fun s => c₁ (d, s, mk_positive_real ε₁)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by have := aeval_homogeneous_scaling_span_integrality_transcendence.card; omega)))
  have corollary_Q : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_deformation.1; omega)
    (by positivity) aeval_homogeneous_scaling_span_integrality_transcendence hmo (alg_hom_result J m hm r p.1 a p.2 u ha h_deformation ε₂ p2) hR homogeneous_submodule_as_span hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have exponential_inverse_for_level_two : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have x1 : 0 ≤ ε₂ * (local_chart_independence_structure * d) := by positivity
  have C0prime_lower_bound : 0 ≤ ε₂ * ((ε₁ + local_chart_independence_structure) * |A₀|) := by positivity
  have fin := volume_estimate_bound_transcendence_main_implications (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_chart_def hH hε p1 p2 rfl aeval_homogeneous_scaling_span_integrality_transcendence.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end bounded_height_framework.algebraic_independence_bounding
