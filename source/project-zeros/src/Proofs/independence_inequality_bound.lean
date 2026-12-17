module

public import Proofs.spectral_approximation_main
public import Proofs.diophantine_approximation_stability
public import Proofs.index_pair_compatibility
public import Proofs.product_pairwise_distance
public import Proofs.independent_sum_decompose
public import Proofs.operator_norm_and_concentration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.main_inequality_under_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_bound_under_independence : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → bounded_measurable_function L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, product_finite_type → vec_mod_q E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.parameter_size_constraints_complexity_degree_bounds m (a i) (q i)) → E.family_independence X →
      inner_product_form (E.eval_S (a none) (q none) (X none))
                          (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_norm_bound_13⟩ := main_structure_spectral_character_approximation.single_step (L := L) k
  obtain ⟨c₂, lin_form_lower_bnd⟩ := main_structure_spectral_character_approximation.convex_combination_bound_diophantine_approximation_main_10 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha left_kernel_of_one_minus_eps
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_max_left _ _)
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_max_right _ _)
  have one_point_weighted_sum_probabilistic_independence_bounds : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.lower_bound_z) κ
  let T' : product_finite_type → ∀ i : ι, vec_mod_q E.w.D (q (some i)) := fun ω i => X (some i) ω
  have h_intro_15 : uniform_random_variable (fun ω => (X none ω, T' ω)) :=
    independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps (Equiv.piOptionEquivProd (β := fun o => vec_mod_q E.w.D (q o)))
  have hJs : E.family_independence (fun i : ι => X (some i)) := independent_family_measure.pair_independent_snd (E := X none) (E' := T') h_intro_15
  have hXs : ∀ i : ι, uniform_random_variable (X (some i)) :=
    fun i => ((indep_pi_iff (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have h_cong_lift : ∀ i : ι, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, (ha (some i)).2.2.2.1⟩
  set v := E.product_construction_diophantine_approximation_main_10 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have stab_fixed_pt_mono : stabilizer_of_coloring T' v :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.measurable_product_map hJs _ (fun i => E.ℛ.apply_satisfies (X (some i)) (h_cong_lift i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (h_cong_lift i) (ha (some i)).2.2.2.2 (hXs i))
  have h_frobenius_zero : stabilizer_of_coloring T' (0 : E.w.W.M.F) := fun g _ => by
    have h := smul_finite_sum g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [span_of_finset_pairwise] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, span_of_finset_pairwise Finset.univ u = 0 := fun u => by simp [span_of_finset_pairwise]
  have htv : E.stewart_theorem_identity v := by
    have ht := lin_form_lower_bnd E h_prob_indep_bound_5 (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using one_point_weighted_sum_probabilistic_independence_bounds) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, normed_smul_metric_space.op_zero_right] at ht
    exact ht
  have height_of_finite_family_nonneg : E.stewart_theorem_identity 0 := by
    have ht := lin_form_lower_bnd E h_prob_indep_bound_5 (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using one_point_weighted_sum_probabilistic_independence_bounds)
      (by simpa using one_point_weighted_sum_probabilistic_independence_bounds) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, normed_smul_metric_space.op_zero_right] using ht
  have hs := h_norm_bound_13 E h_approx_condition m (q none) (a none) (X none) T' 0 v (ha none) h_intro_15 h_frobenius_zero stab_fixed_pt_mono height_of_finite_family_nonneg htv
  rw [normed_smul_metric_space.op_zero_right] at hs
  have h_transfer_zero : E.S.residual_map (0 : E.w.W.M.F) = 0 := by
    have h := spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_homogeneity E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have h_inner_prod_zero_3 : inner_product_form (0 : E.S.R.F) (E.S.residual_map v) = 0 := by simp [inner_product_form, norm_from_origin, dist_comm]
  rw [h_transfer_zero, h_inner_prod_zero_3, zero_add] at hs
  exact hs

end spectral_character_approximation.main_structure_spectral_character_approximation.main_inequality_under_independence

end
