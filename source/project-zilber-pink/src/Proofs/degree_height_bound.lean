module

public import Proofs.matrix_step_invariance
public import Proofs.valuation_degree_subadditivity
public import Proofs.sub_result_truncation
public import Proofs.degree_sum_bounds
public import Proofs.neron_embedding_fullness
public import Proofs.submodule_map_preimage
public import Proofs.submodule_shift_polynomial

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem degree_bound_with_height {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {k : ℕ} (hk : 1 ≤ k) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k) (h₀ : E.bounded_prime_predicate (0, 1))
    {s : Fin k → ℕ} {W : ℤ → A.M.Sub Unit} (hW : bounded_antitone_word E s W) {m : ℕ}
    (hm : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) (m * s v)) :
    d.D (E.box_sum_over_finite_set (0, 1)) ≤ ∑ v, d.D (E.z v) + 60 * ((∑ v, s v : ℕ) : ℝ) ^ 2 * Real.log (2 * E.H) +
      80 * (m + 2) * (∑ v, s v : ℕ) * Real.log (24 * (∑ v, s v : ℕ)) := by
  classical
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have h_iterate_bound_23 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.box_sum_over_finite_set (0, 1) with hF
  have main_upper_bound_expression : A.finite_step_range_condition F := integrality_of_special_element E
  have residue_field_alg_inst : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations F (m * sg) := divisibility_of_special_element E h₀ hm
  set g : ℤ → ℝ := fun j => d.deg (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => d.deg (sub_infimum E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => d.deg (sub_infimum E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), d.deg ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with one_point_weighted_sum_probabilistic_independence_bounds
  set w : ℤ → ℝ := fun j => finite_strict_complete_distance.theta_log_map (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set log_val := Real.log (24 * (sg : ℝ)) with h_log_def
  have threshold_le_u : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := degree_bound_sum_inequality d E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - 12 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - 36 * sg * log_val ≤
      a (n + 1) := fun n => exists_constant_bound_for_weighted_sum_inequality d hk E h₀ hW n
  have hD : d.D F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := degree_as_negated_step_sum d main_upper_bound_expression residue_field_alg_inst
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
      exact deg_zero_outside_range d residue_field_alg_inst x (by push_cast at hx ⊢; omega)
  have h_morphism_eval_3 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, d.D (E.z v) := by
    simp only [one_point_weighted_sum_probabilistic_independence_bounds]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [degree_as_negated_step_sum d (E.fin v) (hm v), neg_neg]
    set integrated_slice_measure : ℤ → ℝ := fun x => d.deg ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        d.deg ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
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
      exact deg_zero_outside_range d (hm v) x (by push_cast at hx ⊢; omega)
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
    rw [top_if_divisible E hm, d.degree_top_eq_zero_height_and_prime_bounds_2]
  have corollary_Q : b ((m + 3 : ℕ) : ℤ) ≤ 0 := d.nonpos _ (valuation_of_construction E s _ _)
  have sum_diff_eq : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * c1 ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← h_reindex_equiv]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := threshold_le_u (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have sum_range_bound : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (36 * sg * log_val) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        12 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - 36 * sg * log_val ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have h_witness_63 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h := sum_diff_w_bound w (fun j => finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _) (fun j => ?_) (-(m : ℤ) - 3) (2 * m + 3)
    · calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
            apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
        _ ≤ 5 := h
    · calc w j ≤ finite_strict_complete_distance.theta_log_map (⊤ : A.M.Sub Unit) := finite_strict_complete_distance.rank_monotone_in_naturals le_top
        _ = 1 := by rw [approximate_embedding_pairing.rank_top_formula A Unit]; simp
  have hL2 : 0 ≤ L2 := by
    rcases Nat.eq_zero_or_pos E.H with h | h
    · simp [hL2, h]
    · apply Real.log_nonneg
      have : (1 : ℝ) ≤ E.H := by exact_mod_cast h
      linarith
  have h_log_def : 0 ≤ log_val := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast h_iterate_bound_23
    linarith
  have hc1 : c1 ≤ 4 * sg * log_val := log_inequality_sg h_iterate_bound_23
  have sg_mul_nonneg : 0 ≤ (sg : ℝ) * log_val := mul_nonneg (Nat.cast_nonneg _) h_log_def
  have h_ratio_rewrite : ((2 * m + 4 : ℕ) : ℝ) * c1 ≤ ((2 * m + 4 : ℕ) : ℝ) * (4 * sg * log_val) :=
    mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg _)
  have h_bound_109 : 12 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ 12 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left h_witness_63 (by positivity)
  rw [hD]
  push_cast at h_ratio_rewrite sum_diff_eq sum_range_bound ⊢
  nlinarith [sum_diff_eq, sum_range_bound, h_telescope_result, ha0, corollary_Q, h_morphism_eval_3, h_ratio_rewrite, h_bound_109, sg_mul_nonneg]

end additive_combinatorics_sieve
