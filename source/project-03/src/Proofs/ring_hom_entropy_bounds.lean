module
public import Proofs.uniform_approximation_chain
public import Proofs.subgroup_coefficient_avoidance
public import Proofs.generating_extension_lift

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset Real NumberField IsDedekindDomain Module bounded_height_framework.V.algebraic_independence_bounding Height

private lemma ring_hom_finite_rank_inequality {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma eval_degree_bound_ring_hom {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : has_small_degree_annihilator e t) : has_small_degree_annihilator e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma height_shift_bound_entropy_density_shifted_bounds {K : Type} [Field K] [NumberField K] (x : K) : degree_weight_finsupp (x - 1) ≤ degree_weight_finsupp x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold degree_weight_finsupp
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem main_theorem_44 : discriminant_implies_weighted_bound := by
  intro abbrev_polynomial_in_X G quadratic_inequality_bound_group_permutation_cost_bounds_2 r k g ε h_k_le_g place_log_norm_eq inv_g_le_eps K _ _ hK S s u T hT hs hu hS h_mul_le_13 hu_basis h_extra_36
  obtain ⟨K', _, _, φ, v, boolean_component_weight, hgen⟩ := lifting_to_generating_extension_holds K (k + 1) (Fin.cons s u)
  have cons_le_sum_pairs : φ (v 0) = s := by simpa using boolean_component_weight 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using boolean_component_weight j.succ
  obtain ⟨weighted_sum_bound, Q, h_q_lt_two_pow, house_zero_eq_zero_house_function_and_theta_polynomials, hunit⟩ := nsmul_map_descent K K' φ S
  have h_deriv_degree_le : finrank ℚ K' ≤ finrank ℚ K := ring_hom_finite_rank_inequality φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← cons_le_sum_pairs, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have not_bounded_alg_dep : ¬ has_small_degree_annihilator (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply h_extra_36
    convert eval_degree_bound_ring_hom φ _ _ h using 2 with o
    cases o <;> simp [cons_le_sum_pairs, hvs]
  have hQ : ∀ p ∉ Q, valuation_log_val p (v 0) = 0 ∧ ∀ j : Fin k, valuation_log_val p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [cons_le_sum_pairs]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := quadratic_inequality_bound_group_permutation_cost_bounds_2 g k h_k_le_g K' (h_deriv_degree_le.trans (hK.trans place_log_norm_eq))
    (v 0) (fun j => v j.succ) hs' hu' not_bounded_alg_dep Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with h_dim_eq_2
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [h_dim_eq_2]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * degree_weight_finsupp x := fun x => by
    unfold degree_weight_finsupp; rw [← h_dim_eq_2]; field_simp
  have log_height_bound_4 : ∀ j : Fin k, degree_weight_finsupp (v j.succ) = degree_weight_finsupp (u j) := fun j => by rw [← weighted_sum_bound, hvs]
  have hX : 0 ≤ ∑ j, degree_weight_finsupp (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, degree_weight_finsupp (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * degree_weight_finsupp (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← log_height_bound_4]
          have := height_shift_bound_entropy_density_shifted_bounds (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, degree_weight_finsupp (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := inv_g_le_eps
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have nonvanishing_log_representation : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_alg_intro : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, degree_weight_finsupp (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← weighted_sum_bound, cons_le_sum_pairs]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, degree_weight_finsupp (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, degree_weight_finsupp (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk nonvanishing_log_representation) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine abbrev_polynomial_in_X r K' (k + 1) v T (h_deriv_degree_le.trans hK) hT hgen fun j => ?_
    rw [← weighted_sum_bound, boolean_component_weight j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using h_mul_le_13
    · simpa using hu_basis i
  have h_finite_submodule_base : (∑ q ∈ S, ∑ j, (max 0 (valuation_log_val q (u j - 1)) : ℝ) * local_height_weight q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (valuation_log_val p (v j.succ - 1)) : ℝ) * local_height_weight p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := house_zero_eq_zero_house_function_and_theta_polynomials (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, local_height_weight p ≤ (∑ q ∈ S, local_height_weight q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at h_q_lt_two_pow
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine h_finite_submodule_base.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have transfer_prop_a : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, h_alg_intro, hdisc, transfer_prop_a, hQ', hG]

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
