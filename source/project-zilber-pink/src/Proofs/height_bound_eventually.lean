module
public import Proofs.vojta_integral_functional
public import Proofs.subadditivity_log_correction
public import Proofs.weighted_sum_bound
public import Proofs.degree_sum_bounds
public import Proofs.finset_sum_shift_collapse

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds
namespace energy_bounds_and_matrix_moves
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem eventually_h : ∃ c : ℝ, ∀ supported_by_K_only ≥ c, h.word_height_bound supported_by_K_only := by
  classical
  obtain ⟨cF, hcF, hG⟩ := submodule_step_entropy_bounds.entropy_partial_coordinate_bound (h := h)
  obtain ⟨nat_matrix_to_real, hcR, hR⟩ := submodule_step_entropy_bounds.exists_constant_bound_for_weighted_sum_inequality (h := h)
  refine ⟨5 * nat_matrix_to_real + 8 * cF + 1, fun supported_by_K_only supported_by_k_3 => ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have h_iterate_bound_23 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.box_sum_over_finite_set (0, 1) with hF
  have main_upper_bound_expression : h.finite_step_range_condition F := submodule_step_entropy_bounds.integrality_of_special_element E h₀
  have residue_field_alg_inst : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations F (m * sg) := submodule_step_entropy_bounds.divisibility_of_special_element E h₀ hm
  set g : ℤ → ℝ := fun j => h.normalized_degree (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => h.normalized_degree (submodule_step_entropy_bounds.sub_infimum E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => h.normalized_degree (submodule_step_entropy_bounds.sub_infimum E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), h.normalized_degree ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with one_point_weighted_sum_probabilistic_independence_bounds
  set w : ℤ → ℝ := fun j => finite_strict_complete_distance.theta_log_map (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set log_val := Real.log (24 * (sg : ℝ)) with h_log_def
  have threshold_le_u : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := submodule_step_entropy_bounds.degree_bound_sum_inequality hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - nat_matrix_to_real * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - nat_matrix_to_real * sg * log_val ≤
      a (n + 1) := fun n => hR hk E h₀ hW n
  have hD : h.conductor_sum F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j :=
    submodule_step_entropy_bounds.sum_of_step_function_values main_upper_bound_expression residue_field_alg_inst
  have h_reindex_equiv : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, double_sum_collapses_to_single, range_to_ico_sum_shift, ioc_eq_ico_shift]
    symm
    apply sum_ico_extension_vanishing
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact submodule_step_entropy_bounds.step_function_vanishes_outside_range residue_field_alg_inst x (by push_cast at hx ⊢; omega)
  have h_morphism_eval_3 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.conductor_sum (E.z v) := by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [submodule_step_entropy_bounds.sum_of_step_function_values (E.fin v) (hm v), neg_neg]
    set integrated_slice_measure : ℤ → ℝ := fun x => h.normalized_degree ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.normalized_degree ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), integrated_slice_measure (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => integrated_slice_measure (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, double_sum_collapses_to_single, range_to_ico_sum_shift, ioc_eq_ico_shift]
    symm
    apply sum_ico_extension_vanishing
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact submodule_step_entropy_bounds.step_function_vanishes_outside_range (hm v) x (by push_cast at hx ⊢; omega)
  have h_telescope_result : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [submodule_step_entropy_bounds.top_if_divisible E hm, h.height_top_submodule_zero]
  have corollary_Q : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.nonpositive_under_condition _ (submodule_step_entropy_bounds.valuation_of_construction E s _ _)
  have sum_diff_eq : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← h_reindex_equiv]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := threshold_le_u (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have sum_range_bound : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      nat_matrix_to_real * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (nat_matrix_to_real * sg * log_val) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        nat_matrix_to_real * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - nat_matrix_to_real * sg * log_val ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have h_witness_63 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := sum_diff_w_bound w (fun j => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (fun j => submodule_step_entropy_bounds.sub_unit_cardinality_bound _) (-(m : ℤ) - 3)
      (2 * m + 3)
    calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
          apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
      _ ≤ 5 := h5
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have h_log_def : 0 ≤ log_val := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast h_iterate_bound_23
    linarith
  have hc1 : c1 ≤ 4 * sg * log_val := log_inequality_sg h_iterate_bound_23
  have sg_mul_nonneg : 0 ≤ (sg : ℝ) * log_val := mul_nonneg (Nat.cast_nonneg _) h_log_def
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have h_ratio_rewrite : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * log_val)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hcF) (Nat.cast_nonneg _)
  have h_bound_109 : nat_matrix_to_real * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ nat_matrix_to_real * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left h_witness_63 (by positivity)
  have exponential_inverse_for_level_two : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * log_val) := mul_nonneg (by positivity) sg_mul_nonneg
  have cq_ne_zero : 5 * nat_matrix_to_real * ((sg : ℝ) ^ 2 * L2) ≤ supported_by_K_only * ((sg : ℝ) ^ 2 * L2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : (2 * nat_matrix_to_real + 8 * cF) * ((m + 2) * ((sg : ℝ) * log_val)) ≤ supported_by_K_only * ((m + 2) * ((sg : ℝ) * log_val)) :=
    mul_le_mul_of_nonneg_right (by linarith) exponential_inverse_for_level_two
  rw [hD]
  push_cast at h_ratio_rewrite sum_diff_eq sum_range_bound ⊢
  nlinarith [sum_diff_eq, sum_range_bound, h_telescope_result, ha0, corollary_Q, h_morphism_eval_3, h_ratio_rewrite, h_bound_109, sg_mul_nonneg, cq_ne_zero, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation]

end energy_bounds_and_matrix_moves
end additive_combinatorics_sieve.Field
