module

public import Proofs.le_act_box_mod_quotient
public import Proofs.tower_transform_y_functional
public import Proofs.finset_sum_pairing_identities
public import Proofs.independence_factorization
public import Proofs.independence_norm_bounds
public import Proofs.shift_distance_bounds
public import Proofs.product_span_distance

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.canonical_submodule_pair.box_surjectivity_constructions

theorem measurable_product_map {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ ι : Type} {Z : product_finite_type → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List ι, (∀ i ∈ l, stabilizer_of_coloring Z (u i)) → stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact spectral_character_approximation.zmod_equidistribution_main.independence_norm_misc.holds_for_zero_good_regime_eventual_bounds Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (fixed_set_of_cocycle_nonempty_closed Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem box_pair_injective {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] (e : root_continuity_and_factorization Pl h_pl_type σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.zero_at_special_indices X, e.lower_bound_function X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.is_lo α
  · simpa [root_continuity_and_factorization.lower_bound_function, hα] using congrFun h.2 α
  · simpa [root_continuity_and_factorization.zero_at_special_indices, hα] using congrFun h.1 α

theorem main_bound_with_pair_projection {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn) (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J)
    (h_bound_71 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) :
    corner_distance_structure (perturbed_element_construction 1 e.zero_at_special_indices (encoding_sum_construction e h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
      (perturbed_element_construction 1 e.zero_at_special_indices (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ)) := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_stabilizer_comap : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_sum_bound_3 : (Fintype.card Pl : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
    have e1 : zmod_equidistribution_main.sieve_decay_power sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
    have e2 : zmod_equidistribution_main.sieve_decay_power sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold zmod_equidistribution_main.sieve_decay_power; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (h_stabilizer_comap.trans hσ) (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add valuation_subring_integral _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := Real.rpow_nonneg valuation_subring_integral.le _
  have hfin : (Fintype.card Pl : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ) :=
    h_sum_bound_3.trans (le_mul_of_one_le_right h_kronecker hσ1)
  have hP := product_span_distance_approximation.product_approximation_bound_product_span_distance_approximation h_log_deriv (fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (fun π => (h_approx_cond_12 π).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
    (e₁ := zmod_equidistribution_main.sieve_decay_power sc 1) (Real.rpow_nonneg valuation_subring_integral.le _)
    (fun X hX π => triple_composition_distance_bound.dist_triple_composition_bound ha h_log_deriv main_implication_one_holds_number_theoretic_transfer hT hlo hσ hw hwH term_odirzr sieve_nonzero_cond left_kernel_of_one_minus_eps h_bound_71 hQ pair_second_component J' h_approx_cond_12 X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem main_bound_with_full_pair {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_pl_type] {e : root_continuity_and_factorization Pl h_pl_type σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.rescale_modulus a q α)] [∀ α, NeZero (e.rescale_modulus a Q α)] (ha : e.parameter_constraints_modular_lift_approximations a q) (h_log_deriv : e.parameter_constraints_modular_lift_approximations a Q) (main_implication_one_holds_number_theoretic_transfer : a ≤ 2)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (term_odirzr : 1 ≤ Hn) (sieve_nonzero_cond : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (left_kernel_of_one_minus_eps : 4 ≤ J)
    (h_bound_71 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (pair_second_component : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.field_sieve_data sc (e.rescale_modulus a Q α) (st' α)) (h_approx_cond_12 : ∀ π, w.field_sieve_data sc (Q (e.lo π)) (st' (e.lo π))) :
    corner_distance_structure (single_step 1 e.zero_at_special_indices e.lower_bound_function (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (zmod_equidistribution_main.sieve_decay_power sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have h_analytic_at_2 : ∀ α, uniform_random_variable fun o => X o α := (indep_pi_iff.1 hX).1
  have hXI : mutually_independent fun α o => X o α := (indep_pi_iff.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => X o α with hu
  have stabilizer_fixed_point_3 : ∀ α, stabilizer_of_coloring (fun o => X o α) (u α) := fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (h_analytic_at_2 α)
  have h_is_unit_4 : ∀ α, is_nonpositive_on_special_set (u α) := fun α => zero_implies_vanishing_under_hypothesis w.A.prod ((J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ (h_analytic_at_2 α))
  obtain ⟨K, hK, apply_hg_mem, hKN⟩ := exists_normed_set_containing_family hXI (x := u) fun α => ⟨h_is_unit_4 α, stabilizer_fixed_point_3 α⟩
  have hy : (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J' α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y X =
      span_of_finset_pairwise (Finset.univ.filter fun α => ¬ e.is_lo α) u ⊞₂ span_of_finset_pairwise (Finset.univ.filter fun α => e.is_lo α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.is_lo α) ∪ Finset.univ.filter fun α => e.is_lo α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show span_of_finset_pairwise Finset.univ u = _
    rw [← hK.sum_disjoint_union_cone_finite_sum (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => apply_hg_mem i]
    exact congrArg (span_of_finset_pairwise · u) hU
  have hm : ∀ T : Finset σ, (span_of_finset_pairwise T u).step_mean = 0 := fun T => is_nonpositive_on_special_set.step_mean (hKN _ (hK.finsum_mem_cone fun i _ => apply_hg_mem i))
  have hsplit : uniform_random_variable (shifted_pair (fun o (i : {α // ¬ e.is_lo α}) => X o i) (fun o (i : {α // ¬¬ e.is_lo α}) => X o i)) :=
    independent_family_measure.indep_equiv_map hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.is_lo α) fun α => ZMod (e.rescale_modulus a Q α))
  have hI : Indep (fun o => e.zero_at_special_indices (X o)) (fun o => e.lower_bound_function (X o)) := by
    refine (indep_pair_iff_probabilistic_independence_bounds_3.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.is_lo α
      · simp [root_continuity_and_factorization.zero_at_special_indices, hα]
      · simpa [root_continuity_and_factorization.zero_at_special_indices, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.is_lo α
      · simpa [root_continuity_and_factorization.lower_bound_function, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [root_continuity_and_factorization.lower_bound_function, hα]
  have hx : stabilizer_of_coloring (fun o => e.zero_at_special_indices (X o)) (span_of_finset_pairwise (Finset.univ.filter fun α => ¬ e.is_lo α) u) :=
    measurable_product_map _ u fun α hα => (stabilizer_fixed_point_3 α).mono fun ω ω' h => by
      have hα' : ¬ e.is_lo α := (Finset.mem_filter.1 hα).2
      simpa [root_continuity_and_factorization.zero_at_special_indices, hα'] using congrFun h α
  have hx' : stabilizer_of_coloring (fun o => e.lower_bound_function (X o)) (span_of_finset_pairwise (Finset.univ.filter fun α => e.is_lo α) u) :=
    measurable_product_map _ u fun α hα => (stabilizer_fixed_point_3 α).mono fun ω ω' h => by
      have hα' : e.is_lo α := (Finset.mem_filter.1 hα).2
      simpa [root_continuity_and_factorization.lower_bound_function, hα'] using congrFun h α
  rw [transform_Y_invariant_under_indep_decomp 1 (box_pair_injective e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end spectral_character_approximation.canonical_submodule_pair.main_equidistribution_and_entropy_bounds
