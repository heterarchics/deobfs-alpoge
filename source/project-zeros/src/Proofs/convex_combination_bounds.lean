module

public import Proofs.box_surjectivity_constructions
public import Proofs.box_lift_integral_sums
public import Proofs.zmod_sieve_equidistribution
public import Proofs.uniform_independence_norm
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.finset_sum_pairing_identities
public import Proofs.independent_family_props

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.convex_set_product_eval_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

private theorem product_family_eval_eq_sum {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → approximation_data_field_sieve_construction w Γ)
    (X : product_finite_type → Γ) : (finite_sum_fold F).Y X = span_of_finset_pairwise Finset.univ fun i => (F i).Y X := by
  unfold finite_sum_fold span_of_finset_pairwise
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem convex_combination_in_convex_set {X' : Type} [MetricSpace X'] [normed_smul_metric_space X'] [katet_metric_space X'] {𝒦 : Set X'}
    (h : convex_hull_like_set 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : span_of_finset_pairwise s u ∈ 𝒦 := by
  unfold span_of_finset_pairwise
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem inner_product_convex_comb {X' : Type} [MetricSpace X'] [normed_smul_metric_space X'] [katet_metric_space X'] {𝒦 : Set X'}
    (h : convex_hull_like_set 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : inner_product_form z (span_of_finset_pairwise s u) = ∑ i ∈ s, inner_product_form z (u i) := by
  have e1 : span_of_finset_pairwise ({()} : Finset Unit) (fun _ => z) = z := by simp [span_of_finset_pairwise]
  have := h.pairing_of_sums_expansion (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem box_sum_sqrt_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.rescale_modulus 1 Q α)] (ha : e.parameter_constraints_modular_lift_approximations 1 Q) (hT : zmod_equidistribution_main.sieve_condition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus 1 Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π)))
    (X : product_finite_type → Box (e.rescale_modulus 1 Q)) (hX : uniform_random_variable X) :
    norm_from_origin ((encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X) ≤
      Real.sqrt (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (st' α) (st' α)) + Fintype.card σ * zmod_equidistribution_main.sieve_decay_power sc 1 := by
  classical
  have h_analytic_at_2 := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
  have h_measure_bound_5 : ∀ π, uniform_random_variable fun o => lifted_coordinate_map e (Q := Q) 1 π (X o) :=
    fun π => composition_preserves_property_predicate_height_bounds (lifted_coordinate_surjective e ha π) X hX
  obtain ⟨U, pairwise_disjoint_x⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, h_theta_3⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => lifted_coordinate_map e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : h_pl_type → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ h_pl_type → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have log_height_div : ∀ α, (x α).step_mean = 0 ∧ stabilizer_of_coloring (fun ω => X ω α) (x α) ∧
      norm_from_origin (x α) ^ 2 ≤ weighted_integral_sum_additive_combinatorics_sieve sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := h_analytic_at_2.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, pairwise_disjoint_x]
        refine ⟨(J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ hu, (J' (e.up π)).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).squared_norm_approx_error_bound w hu)).2
      · have hu := h_measure_bound_5 π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, h_theta_3]
        refine ⟨(h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ hu, ?_, ?_⟩
        · refine stabilizer_of_coloring.mono ((h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ hu) ?_
          intro ω ω' h
          simp only [lifted_coordinate_map, root_continuity_and_factorization.lifted_coordinate, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.rescale_modulus 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((h_approx_cond_12 π).squared_norm_approx_error_bound w hu)).2
    · have hu := h_analytic_at_2.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ hu,
        (J' (e (Sum.inr i))).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).squared_norm_approx_error_bound w hu)).2
  obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family h_analytic_at_2.2 (fun α => ⟨zero_norm_implies_special_property (log_height_div α).1, (log_height_div α).2.1⟩)
  have main_conjunction_third_group_holds : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have h_chi_mul : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using main_conjunction_third_group_holds (Sum.inl (π, 0))
  have h_support_finite_3 : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using main_conjunction_third_group_holds (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using main_conjunction_third_group_holds (Sum.inr i)
  have hf : (encoding_sum_construction e ha (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      span_of_finset_pairwise Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ span_of_finset_pairwise Finset.univ I := by
    show (finite_sum_fold _).Y X ⊞₂ (finite_sum_fold _).Y X = _
    rw [product_family_eval_eq_sum, product_family_eval_eq_sum, pairwise_disjoint_x, h_theta_3, hId]
    rfl
  have h_in_k : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => cone_indep_bounds.box _ (h_chi_mul π) _ (h_support_finite_3 π)
  have hfm : span_of_finset_pairwise Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ span_of_finset_pairwise Finset.univ I ∈ 𝒦 :=
    cone_indep_bounds.box _ (convex_combination_in_convex_set cone_indep_bounds _ h_in_k) _ (convex_combination_in_convex_set cone_indep_bounds _ hIm)
  have hfx : span_of_finset_pairwise Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ span_of_finset_pairwise Finset.univ I = span_of_finset_pairwise Finset.univ x := by
    have h1 := cone_indep_bounds.sum_equality_from_pairing (s := ({()} : Finset Unit))
      (u := fun _ => span_of_finset_pairwise Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ span_of_finset_pairwise Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [span_of_finset_pairwise] using h1
    intro z hz
    rw [Finset.sum_singleton, cone_indep_bounds.add _ (convex_combination_in_convex_set cone_indep_bounds _ h_in_k) _ (convex_combination_in_convex_set cone_indep_bounds _ hIm) z hz,
      inner_product_convex_comb cone_indep_bounds _ hz h_in_k, inner_product_convex_comb cone_indep_bounds _ hz hIm,
      ← e.sum_comp (fun α => inner_product_form z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => cone_indep_bounds.add _ (h_chi_mul π) _ (h_support_finite_3 π) z hz
  have hreg := block_2 h_analytic_at_2.2 (x := x) (y := x) (fun α => ⟨(log_height_div α).1, (log_height_div α).2.1⟩)
    (fun α => ⟨(log_height_div α).1, (log_height_div α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, h_ramification_tower⟩ := hT
  have lam_ge_hundred : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have hsq : norm_from_origin (span_of_finset_pairwise Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (log_height_div α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_min_spec : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have valuation_product_bound : zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2 := by
    rw [valuation_product_bound]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add valuation_subring_integral, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right h_ramification_tower valuation_subring_integral.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := Real.rpow_nonneg valuation_subring_integral.le _
  have hsG := Real.sq_sqrt h_min_spec
  have sqrt_nonneg_6 := Real.sqrt_nonneg G
  have h_det_norm_lower_bound : norm_from_origin (span_of_finset_pairwise Finset.univ x) ^ 2 ≤ (√G + c * zmod_equidistribution_main.sieve_decay_power sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have reduction_coordinate_height_dichotomy : c * zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2 ≤ c ^ 2 * zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg sqrt_nonneg_6 (mul_nonneg hc0 h_kronecker)]
  calc norm_from_origin (span_of_finset_pairwise Finset.univ x) = √(norm_from_origin (span_of_finset_pairwise Finset.univ x) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
    _ ≤ √((√G + c * zmod_equidistribution_main.sieve_decay_power sc 1) ^ 2) := Real.sqrt_le_sqrt h_det_norm_lower_bound
    _ = √G + c * zmod_equidistribution_main.sieve_decay_power sc 1 := Real.sqrt_sq (by positivity)

end spectral_character_approximation.canonical_submodule_pair.convex_set_product_eval_bounds
