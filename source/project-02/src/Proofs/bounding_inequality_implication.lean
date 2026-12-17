import Proofs.main_approximation_theorem

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures
open scoped Classical

private theorem extremal_degree_bound {V M C_valuation_submodule_constructions_2 χ L f d local_chart_independence_structure η A' W approx_ring_hom_properties consistency_condition_masking_complexity_framework ε ε₁ ε₂ a H hb : ℝ} (hM : 2 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_chart_def : 0 ≤ local_chart_independence_structure) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (applied_3 : W ≤ a * (H + 1)) (lt_max_right : approx_ring_hom_properties ≤ consistency_condition_masking_complexity_framework)
    (e1 : local_chart_independence_structure * ε₁ * a ≤ ε / 3) (e2 : a ≤ M * (ε / 3)) (eval_one_neg_three_sum_twelve : ε₂ * (ε₁ + local_chart_independence_structure) * a ≤ ε / 3) (eval_one_plus_three_sum_twelve : ε₂ * local_chart_independence_structure * d ≤ ε)
    (h : V ≤ M * ((C_valuation_submodule_constructions_2 + χ * L) / f + local_chart_independence_structure * η) + A' + (W + approx_ring_hom_properties) + ε₂ * (η + local_chart_independence_structure * (W + L + 1))) :
    V ≤ M * ((C_valuation_submodule_constructions_2 + (χ + ε) * L) / f + ε * H) +
      (M * (local_chart_independence_structure * ε₁ * (a + 1)) + A' + a + consistency_condition_masking_complexity_framework + ε₂ * (ε₁ + local_chart_independence_structure) * (a + 1)) := by
  have omega1_relation : 0 ≤ M := by linarith
  have exponential_size_bound : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have product_le_exponential : local_chart_independence_structure * η ≤ ε / 3 * H + local_chart_independence_structure * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left exponential_size_bound h_chart_def
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have card_le_two_pow_threshold : M * (local_chart_independence_structure * η) ≤ M * (ε / 3 * H + local_chart_independence_structure * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left product_le_exponential omega1_relation
  have complex_expression_le_bound : W ≤ M * (ε / 3) * H + a := by
    have := mul_le_mul_of_nonneg_right e2 hH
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

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem final_implication_main : final_implication_main_approximation_theorem := by
  intro pl deg_lex_monomial_order ch core ar g d n ε hg hε
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, ball_image_subset⟩ := ar g n hg
  obtain ⟨local_chart_independence_structure, h_chart_def, construction_bound⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := local_chart_independence_structure * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + local_chart_independence_structure) * |A₀| + local_chart_independence_structure * d) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (|A₀| / (ε / 3))
  choose P hP using fun s => deg_lex_monomial_order d s ε₁ p1
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A', hc⟩ := construction_bound m (by omega)
  refine ⟨m ^ 2 / 2 * (local_chart_independence_structure * ε₁ * (|A₀| + 1)) + A' + |A₀| +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + local_chart_independence_structure) * (|A₀| + 1), ?_⟩
  intro F E K _ _ _ _ _ _ _ _ _ C X R N f γ γ' hFE hd hgen hX hR _ hli homogeneous_submodule_as_span hinf hfin h_product_bound_7
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [homogeneous_submodule_as_span, ((ch K X).1 g m hgen hg (by omega)).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨Y, s, b, e, aeval_homogeneous_scaling_span_integrality_transcendence, alg_hom_result⟩ := ball_image_subset F K C hgen
  obtain ⟨p, hp, r, u, h_deformation, hmo⟩ := hP s F hd b ⟨aeval_homogeneous_scaling_span_integrality_transcendence.branch.inj, aeval_homogeneous_scaling_span_integrality_transcendence.ne, aeval_homogeneous_scaling_span_integrality_transcendence.upper_range_set_is_closed⟩
  have corollary_Q : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_deformation.1; omega)
    (by positivity) hX aeval_homogeneous_scaling_span_integrality_transcendence hmo (alg_hom_result m (by omega) r p.1 p.2 u h_deformation ε₂ p2) hR homogeneous_submodule_as_span ⟨hinf, hfin, h_product_bound_7⟩
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have exponential_inverse_for_level_two : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := by positivity
  have lt_max_right : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := aeval_homogeneous_scaling_span_integrality_transcendence.card; omega))
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hY : 0 ≤ (R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2) * safe_pair_index F) / finrank ℚ F + local_chart_independence_structure * (ε₁ * (ht b + 1)) :=
    add_nonneg (div_nonneg (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (mul_nonneg hχ (pl.plain F).2.2.2.1)) hF.le) (by positivity)
  replace key := key.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (show (m : ℝ) * (m - 1) / 2 ≤ m ^ 2 / 2 by nlinarith) hY) _) _) _)
  have x1 : 0 ≤ ε₂ * (local_chart_independence_structure * d) := by positivity
  have C0prime_lower_bound : 0 ≤ ε₂ * ((ε₁ + local_chart_independence_structure) * |A₀|) := by positivity
  have fin := extremal_degree_bound (M := m ^ 2 / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_chart_def hH hε p1 p2 rfl aeval_homogeneous_scaling_span_integrality_transcendence.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) lt_max_right (by linarith)
    (by rw [div_le_iff₀ (by positivity)] at hm₀
        exact hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
