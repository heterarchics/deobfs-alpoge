module

public import Proofs.shear_matrix_equidistribution
import Proofs.list_decoding_bounds
import Proofs.step_projection_volume
import Proofs.normed_cone_structure
import Proofs.projection_orth_decomp
import Proofs.lattice_step_functions
import Proofs.joint_measure_shifts
import Proofs.equidistribution_sieve_bounds
import Proofs.admissible_density_projection
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.group_action_independence
import Proofs.independent_family_props
import Proofs.entropy_distance_bounds
import Proofs.event_probability_bounds
import Proofs.coordinate_dependence_reindex
import Proofs.convolution_measurable_entropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

private theorem nonneg_predicate_height_bounds (τ h : ℝ) : 0 ≤ sqrt_three_tau_power_plus_tau_h τ h := Real.sqrt_nonneg _

private theorem monotone_predicate_height_bounds_2 {τ h h' : ℝ} (hτ : 0 ≤ τ) (hh : h ≤ h') : sqrt_three_tau_power_plus_tau_h τ h ≤ sqrt_three_tau_power_plus_tau_h τ h' := by
  unfold sqrt_three_tau_power_plus_tau_h
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hh hτ]

theorem monotone_predicate_height_bounds_3 {y : approximation_data_field_sieve_construction w Γ} {S Λ Λ' e e' : ℝ} (h : valuation_ordering_property y S Λ e) (hΛ : Λ ≤ Λ') (he : e ≤ e') :
    valuation_ordering_property y S Λ' e' := by
  intro X X' hX hX' τ h0 h1 hτ
  have := h X X' hX hX' τ h0 h1 hτ
  have hk := nonneg_predicate_height_bounds τ S
  nlinarith [mul_le_mul_of_nonneg_right hΛ hk]

theorem pullback_predicate_height_bounds {f : Γ' → Γ} (hf : uniform_fiber_cardinality f) {y : approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e) :
    valuation_ordering_property (preimage_2 f hf y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  refine h _ _ (composition_preserves_property_predicate_height_bounds hf X hX) (composition_preserves_property_predicate_height_bounds hf X' hX') τ h0 h1 ?_
  refine le_trans (modular_update_probability.entropy_monotone_in_event fun o ho => ?_) hτ
  intro hc
  exact ho (by rw [hc])

theorem additive_predicate_height_bounds {y y' : approximation_data_field_sieve_construction w Γ} {S Λ Λ' e e' : ℝ} (h : valuation_ordering_property y S Λ e) (h' : valuation_ordering_property y' S Λ' e') :
    valuation_ordering_property (add y y') S (Λ + Λ') (e + e') := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  have b := h' X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ y'.Y X) (y.Y X' ⊞₂ y'.Y X') ≤ _
  refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  linarith

theorem smul_preserves_property_predicate_height_bounds (c : ℝ≥0) {y : approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e) :
    valuation_ordering_property (y.smul c) S (c * Λ) (c * e) := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (c • y.Y X) (c • y.Y X') ≤ _
  rw [normed_smul_metric_space.dist_smul_nnreal]
  have hc : (0 : ℝ) ≤ c := c.2
  nlinarith [mul_le_mul_of_nonneg_left a hc]

theorem map_preserves_property_predicate_height_bounds (ρ : ℝ≥0) (φ : Γ → Θ) {y : approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ} (hS : Real.log (Fintype.card Θ) ≤ S)
    (h : valuation_ordering_property y S Λ e) : valuation_ordering_property (perturbed_element_construction ρ φ y) S (Λ + 2 * ρ) e := by
  intro X X' hX hX' τ h0 h1 hτ
  have a := h X X' hX hX' τ h0 h1 hτ
  show dist (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o))
    (y.Y X' ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X' o)) ≤ _
  have hp : (probability_x fun o => φ (X o) ≠ φ (X' o)) ≤ τ := by
    refine le_trans (modular_update_probability.entropy_monotone_in_event fun o ho => ?_) hτ
    intro hc
    exact ho (by rw [hc])
  have hN : ∀ Z : product_finite_type → Θ, (Set.range Z).ncard ≤ Fintype.card Θ := fun Z => by
    rw [← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have b : dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X' o)) ≤
      2 * sqrt_three_tau_power_plus_tau_h τ (Real.log (Fintype.card Θ)) := dist_bound_by_agreement_fraction w.A.toadmissible_structure_entropy_decomposition_determinant (Loc.comp hX.1 φ) (Loc.comp hX'.1 φ) (hN _) (hN _) h0 h1 hp
  have hk := monotone_predicate_height_bounds_2 (h := Real.log (Fintype.card Θ)) h0 hS
  refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  rw [normed_smul_metric_space.dist_smul_nnreal]
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left hk (by norm_num))) hρ
  nlinarith

theorem translation_preserves_property (θ : ℝ≥0) {y : approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e) : valuation_ordering_property (scale_tower θ y) S Λ e := by
  intro X X' hX hX' τ h0 h1 hτ
  exact (flow_is_contraction ((y.fix X hX).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) ((y.fix X' hX').coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX'.1) θ).trans
    (h X X' hX hX' τ h0 h1 hτ)

private theorem pairing_symmetry_predicate_height_bounds {Γ₁ Γ₂ : Type} {Z₁ : product_finite_type → Γ₁} {Z₂ : product_finite_type → Γ₂} {u : w.A.M.F}
    (h : stabilizer_of_coloring (shifted_pair Z₁ Z₂) u) : stabilizer_of_coloring (shifted_pair Z₂ Z₁) u :=
  h.mono fun o o' he => by
    simp only [shifted_pair, Prod.mk.injEq] at he ⊢
    exact ⟨he.2, he.1⟩

theorem push_preserves_property [Nonempty Φ] {y : approximation_data_field_sieve_construction w (Γ × Φ)} {S Λ e : ℝ} (h : valuation_ordering_property y S Λ e) : valuation_ordering_property (push y) S Λ e := by
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  obtain ⟨U, hU, hind⟩ := exists_independent_rename Φ (hX.1.shifted_pair hX'.1)
  have hiX : Indep X U := (hind.mono (independent_family_measure.indep_self U) (independent_family_measure.indep_left X X')).symm
  have indep_projection : Indep X' U := (hind.mono (independent_family_measure.indep_self U) (independent_family_measure.indep_right X X')).symm
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hiX⟩
  have h_shifted_pair_indep : uniform_random_variable (shifted_pair X' U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX', hU, indep_projection⟩
  show dist ((push y).Y X) ((push y).Y X') ≤ e + Λ * sqrt_three_tau_power_plus_tau_h τ S
  rw [push_y_evaluates_component y X U h_x_le_u, push_y_evaluates_component y X' U h_shifted_pair_indep]
  have hf : stabilizer_of_coloring (shifted_pair U X) (y.Y (shifted_pair X U)) := pairing_symmetry_predicate_height_bounds (y.fix _ h_x_le_u)
  have hf' : stabilizer_of_coloring (shifted_pair U X') (y.Y (shifted_pair X' U)) := pairing_symmetry_predicate_height_bounds (y.fix _ h_shifted_pair_indep)
  rw [← weighted_triple_approximation.projection_coincidence_under_independence (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind (independent_family_measure.indep_left X X') hf,
    ← weighted_triple_approximation.projection_coincidence_under_independence (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind (independent_family_measure.indep_right X X') hf']
  refine (weighted_triple_approximation.conditional_expectation_is_contraction _ _ _).trans (h _ _ h_x_le_u h_shifted_pair_indep τ g_nonzero_tau hτ1 ?_)
  refine le_trans (modular_update_probability.entropy_monotone_in_event fun o ho => ?_) hpr
  intro hx
  apply ho
  simp only [shifted_pair, hx]

private theorem scaled_rounding_lipschitz {u u' : w.A.M.F} (t : ℝ≥0) (R : ℕ) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u')) ≤ t * dist u u' + 2 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have r1 : dist ((t • u).is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u)) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • u).is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have r2 : dist ((t • u').is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u')) ≤ 1 := by
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos ((t • u').is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • u) (t • u')
  simp only [NNReal.coe_one, one_mul] at c
  rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal] at c
  have h4 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u)) ((t • u).is_rat_trunc (R : ℝ≥0)) ((t • u').is_rat_trunc (R : ℝ≥0))
    (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u'))
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • u)) ((t • u).is_rat_trunc (R : ℝ≥0))]

theorem fiber_product_property {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z : Fin k → approximation_data_field_sieve_construction w Γ} {S Λ e : ℝ} (h : ∀ v, valuation_ordering_property (z v) S Λ e) :
    valuation_ordering_property (to_multilinear_map hν pt t R z) S Λ (e + 2 / t) := by
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := existence_special_eigenvector.1
    rw [e1, e2] at hg
    norm_num at hg
  set E := e + Λ * sqrt_three_tau_power_plus_tau_h τ S with hE
  have hip : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X')) ≤ t * E + 2 := by
    intro v
    have h1 := scaled_rounding_lipschitz (u := (z v).Y X) (u' := (z v).Y X') t R
    have h2 : (t : ℝ) * dist ((z v).Y X) ((z v).Y X') ≤ t * E :=
      mul_le_mul_of_nonneg_left (h v X X' hX hX' τ g_nonzero_tau hτ1 hpr) t.2
    linarith
  have last_component_7 := entropy_decomposition_determinant.matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances (construct_approximating_family hν t R z X) (construct_approximating_family hν t R z X') rfl _ zero_character_bounded_denominator
  have hsum : ∑ v, dist ((construct_approximating_family hν t R z X).z v) ((construct_approximating_family hν t R z X').z v) ≤ k * (t * E + 2) := by
    refine (Finset.sum_le_sum fun v _ => hip v).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  show dist (scaled_equidistributed_point hν pt t R z X) (scaled_equidistributed_point hν pt t R z X') ≤ e + 2 / t + Λ * sqrt_three_tau_power_plus_tau_h τ S
  unfold scaled_equidistributed_point
  rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have hc := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((construct_approximating_family hν t R z X').mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
  have theorem_implies : (0 : ℝ) ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) := NNReal.coe_nonneg _
  calc ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * dist ((construct_approximating_family hν t R z X).mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of
        ((construct_approximating_family hν t R z X').mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of
      ≤ ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) * (k * (t * E + 2)) :=
        mul_le_mul_of_nonneg_left (hc.trans (last_component_7.trans hsum)) theorem_implies
    _ = e + 2 / t + Λ * sqrt_three_tau_power_plus_tau_h τ S := by
        rw [hE]
        push_cast
        field_simp
        ring

end One

section valuation_subring_residue_field

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem product_zmod_property (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {S : ℝ}
    (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) : valuation_ordering_property (injective_reindex ρ q' y) S (2 * ρ) 0 := by
  intro X X' hX hX' τ g_nonzero_tau hτ1 hpr
  obtain ⟨A₁, hA, hind⟩ := exists_independent_rename (∀ α, ZMod (q α)) (hX.1.shifted_pair hX'.1)
  let c : (∀ α, ZMod (q' α)) → ∀ α, ZMod (q α) := fun x α => ((x α).val : ZMod (q α))
  let B : product_finite_type → ∀ α, ZMod (q α) := fun o => A₁ o + c (X o)
  have hB : uniform_random_variable B ∧ Indep B (shifted_pair X X') :=
    Indep.rel_update hA hind fun p => Equiv.addRight (c p.1)
  let A₂ : product_finite_type → ∀ α, ZMod (q α) := fun o => B o - c (X' o)
  have hA₂ : uniform_random_variable A₂ ∧ Indep A₂ (shifted_pair X X') :=
    Indep.rel_update hB.1 hB.2 fun p => Equiv.subRight (c p.2)
  have h_analytic_2 : uniform_random_variable (shifted_pair X A₁) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hA, (hind.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_left X X')).symm⟩
  have h_proper_action_7 : uniform_random_variable (shifted_pair X' A₂) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX', hA₂.1,
      (hA₂.2.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_right X X')).symm⟩
  show dist ((push (product_structure_qprime_q ρ q' y)).Y X) ((push (product_structure_qprime_q ρ q' y)).Y X') ≤ 0 + 2 * ρ * sqrt_three_tau_power_plus_tau_h τ S
  rw [push_y_evaluates_component _ X A₁ h_analytic_2, push_y_evaluates_component _ X' A₂ h_proper_action_7]
  have hf := pairing_symmetry_predicate_height_bounds ((product_structure_qprime_q ρ q' y).fix _ h_analytic_2)
  have hf' := pairing_symmetry_predicate_height_bounds ((product_structure_qprime_q ρ q' y).fix _ h_proper_action_7)
  rw [← weighted_triple_approximation.projection_coincidence_under_independence (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hind (independent_family_measure.indep_left X X') hf,
    ← weighted_triple_approximation.projection_coincidence_under_independence (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hA₂.2 (independent_family_measure.indep_right X X') hf']
  refine (weighted_triple_approximation.conditional_expectation_is_contraction _ _ _).trans ?_
  have second_component_5 : (fun o => zmod_shift_add (A₂ o) (X' o)) = fun o => zmod_shift_add (A₁ o) (X o) := by
    funext o α
    simp only [zmod_shift_add, A₂, B, c, Pi.add_apply, Pi.sub_apply, sub_add_cancel]
  show dist (y.Y (fun o => zmod_shift_add (A₁ o) (X o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A₁ o)
      (y.Y (fun o => zmod_shift_add (A₂ o) (X' o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A₂ o) ≤ _
  rw [second_component_5]
  refine (normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_nnreal]
  have hcard : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
    simp [Fintype.card_pi, ZMod.card]
  have hrange : ∀ Z : product_finite_type → ∀ α, ZMod (q α), (Set.range Z).ncard ≤ Fintype.card (∀ α, ZMod (q α)) := by
    intro Z
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have h_twisted_map_bound : (probability_x fun o => A₁ o ≠ A₂ o) ≤ τ := by
    refine le_trans (modular_update_probability.entropy_monotone_in_event fun o ho => ?_) hpr
    intro hx
    apply ho
    simp only [A₂, B, hx, add_sub_cancel_right]
  have hF := additive_combinatorics_sieve.dist_bound_by_agreement_fraction w.A.toadmissible_structure_entropy_decomposition_determinant hA.1 hA₂.1.1 (hrange A₁) (hrange A₂) g_nonzero_tau hτ1 h_twisted_map_bound
  rw [hcard] at hF
  have hk := monotone_predicate_height_bounds_2 (h := Real.log (∏ α, (q α : ℝ))) g_nonzero_tau hS
  have hρ : (0 : ℝ) ≤ ρ := ρ.2
  calc (ρ : ℝ) * dist (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A₁ o) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => A₂ o)
      ≤ ρ * (2 * sqrt_three_tau_power_plus_tau_h τ (Real.log (∏ α, (q α : ℝ)))) := mul_le_mul_of_nonneg_left hF hρ
    _ ≤ ρ * (2 * sqrt_three_tau_power_plus_tau_h τ S) := by gcongr
    _ = 0 + 2 * ρ * sqrt_three_tau_power_plus_tau_h τ S := by ring

theorem covering_bound_zmod (ρ : ℝ≥0) (y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) (hS' : Real.log (∏ α, (q' α : ℝ)) ≤ S)
    (hq : ∑ α, (q'' α : ℝ) / q' α ≤ 1) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => zmod_shift_add a d) (injective_reindex ρ q' y)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (approximation_data_field_sieve_construction.scaled_cycle ρ : approximation_data_field_sieve_construction w (ZMod (q'' α))))
      (2 * ρ * sqrt_three_tau_power_plus_tau_h (∑ α, (q'' α : ℝ) / q' α) S) :=
  list_decoding_bounds.list_decoding_error_bound_list_decoding_bounds ρ y hS

end valuation_subring_residue_field

end matrix_word_data

end spectral_character_approximation
