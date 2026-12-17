module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
import Proofs.approximation_transfer_2
import Proofs.tower_map_additivity
import Proofs.probabilistic_independence_bounds_4
import Proofs.kernel_equivariance_local
import Proofs.admissible_density_projection
import Proofs.coordinate_dependence_reindex
import Proofs.product_metric_decomp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.product_sum_tower_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem zmod_product_injective_map (q q' : ℕ) [NeZero q] [NeZero q'] :
    uniform_fiber_cardinality fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × ZMod q' // v.1 + ((v.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((d.val : ℕ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, h⟩ := v
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        rw [← h]
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem product_additivity {σ : Type} [Fintype σ] {Γ : σ → Type} {W : ∀ α, product_finite_type → Γ α} (hW : mutually_independent W)
    (hL : Loc fun ω α => W α ω) {u v : σ → w.A.M.F}
    (hu : ∀ α, stabilizer_of_coloring (W α) (u α) ∧ (u α).step_mean = 0) (boolean_component_weight : ∀ α, stabilizer_of_coloring (W α) (v α) ∧ (v α).step_mean = 0) :
    span_of_finset_pairwise Finset.univ u ⊞₂ span_of_finset_pairwise Finset.univ v = span_of_finset_pairwise Finset.univ fun α => u α ⊞₂ v α := by
  have hK : ∀ α, convex_cone_with_addition {y : w.A.M.F | stabilizer_of_coloring (W α) y ∧ y.step_mean = 0} := fun α =>
    { zero := ⟨(fixed_set_of_cocycle_nonempty_closed (W α)).1.zero, step_function_structure_entropy_decomposition_determinant.F_map_mean_zero⟩
      smul := fun c x hx => ⟨(fixed_set_of_cocycle_nonempty_closed (W α)).1.smul c x hx.1, by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hx.2, mul_zero]⟩
      box := fun x hx y hy => ⟨(fixed_set_of_cocycle_nonempty_closed (W α)).1.box x hx.1 y hy.1, by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hx.2, hy.2, add_zero]⟩ }
  have hI : Indep (fun ω α => W α ω) (fun _ : product_finite_type => ()) := by
    refine ⟨hL, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    have h1 : (probability_x fun ω => (fun α => W α ω) = c ∧ (fun _ : product_finite_type => ()) ω = z) = probability_x fun ω => (fun α => W α ω) = c :=
      independent_family_measure.probability_congr (fun ω => by simp)
    have h2 : (probability_x fun ω : product_finite_type => (fun _ : product_finite_type => ()) ω = z) = 1 :=
      independent_family_measure.probability_of_true_event (fun ω => Subsingleton.elim _ _)
    rw [h1, h2, mul_one]
  have h := full_fold_box_metric_identities (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (Z' := fun _ : product_finite_type => ()) hW hI hK
    (fun α x hx => ⟨zero_norm_implies_special_property hx.2, hx.1⟩) (x := u) (x' := v) hu boolean_component_weight (y := 0) (y' := 0)
    ((fixed_set_of_cocycle_nonempty_closed _).1.zero) ((fixed_set_of_cocycle_nonempty_closed _).1.zero)
  exact h.2.2.2

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem pushforward_additivity {Γ Θ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Θ α)] (K : ∀ α, approximation_data_field_sieve_construction w (Γ α))
    (φ : ∀ α, Γ α → Θ α) (ρ : ℝ≥0) (V : product_finite_type → ∀ α, Γ α) (hV : uniform_random_variable V)
    (hφ : mutually_independent fun α o => φ α (V o α)) :
    (approximation_data_field_sieve_construction.iInf_mem_x fun α => perturbed_element_construction ρ (φ α) (K α)).Y V =
      (approximation_data_field_sieve_construction.iInf_mem_x K).Y V ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o α => φ α (V o α)) := by
  obtain ⟨h_weakly_differentiable, v_continuous_on⟩ := (indep_pi_iff (E := fun α o => V o α)).1 hV
  have rank_approx_prop : ∀ α, Loc fun o => φ α (V o α) := hφ.1
  rw [← additive_combinatorics_sieve.product_of_local_spaces w.A hφ rank_approx_prop, probabilistic_independence_bounds.scalar_mul_sum_commutes]
  show span_of_finset_pairwise Finset.univ (fun α => (K α).Y (fun o => V o α) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ α (V o α)) = _
  rw [← product_additivity (W := fun α o => V o α) v_continuous_on hV.1]
  · rfl
  · exact fun α => ⟨(K α).fix _ (h_weakly_differentiable α), (K α).mean _ (h_weakly_differentiable α)⟩
  · intro α
    refine ⟨(fixed_set_of_cocycle_nonempty_closed _).1.smul ρ _ (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (rank_approx_prop α)) (independent_family_measure.loc_composed_measurable _ _)), ?_⟩
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, tow_mean_of_local_zero _ (rank_approx_prop α), mul_zero]

end Pi

section Split

def lift_to_product {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : approximation_data_field_sieve_construction w (ZMod q)) : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
  perturbed_element_construction θ Prod.snd (preimage_2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (zmod_product_injective_map q q') F)

def lift_to_product_symmetric {q q' : ℕ} [NeZero q] [NeZero q'] (θ : ℝ≥0) (F : approximation_data_field_sieve_construction w (ZMod q)) : approximation_data_field_sieve_construction w (ZMod q × ZMod q') :=
  scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (lift_to_product (q' := q') θ F)))

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem product_convex_body_bound (θ : ℝ≥0) {F G : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))} {H : ∀ α, approximation_data_field_sieve_construction w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : product_finite_type → ZMod (q α)) (X' : product_finite_type → ZMod (q' α)), uniform_random_variable (fun o => (Z o, X' o)) →
      dist (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ (step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X' ⊞₂
          (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z ⊞₂ (2 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X') ⊞₂
          θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant Z)) ((G α).Y Z ⊞₂ (H α).Y X') ≤ e α) :
    corner_distance_structure (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' (approximation_data_field_sieve_construction.iInf_mem_x F)))))
      (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x G) (approximation_data_field_sieve_construction.iInf_mem_x H)) (√(∑ α, e α ^ 2)) := by
  have hN : corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x fun α => lift_to_product_symmetric (q' := q' α) θ (F α)) (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.box (G α) (H α))
      (√(∑ α, e α ^ 2)) :=
    corner_distance_structure.iInf_mem_x fun α U hU => h α (fun o => (U o).1) (fun o => (U o).2) hU
  intro V hV
  have h_tendsto_3 : uniform_random_variable fun o => pi_prod_distrib (V o) := composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid pi_prod_distrib) V hV
  obtain ⟨h_dvd_factor, h_surj_4⟩ := (indep_pi_iff (E := fun α o => pi_prod_distrib (V o) α)).1 h_tendsto_3
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable fun o => (V o).1 := composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid V hV
  have hX : uniform_random_variable fun o => (V o).2 := composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid V hV
  obtain ⟨proper_analytic, h_char_eval⟩ := (indep_pi_iff (E := fun α o => (V o).1 α)).1 one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨proper_analytic_action_4, h_not_in_ideal_3⟩ := (indep_pi_iff (E := fun α o => (V o).2 α)).1 hX
  have degree_formula_local_embedding_approximation : (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x G) (approximation_data_field_sieve_construction.iInf_mem_x H)).Y V =
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.box (G α) (H α)).Y (fun o => pi_prod_distrib (V o)) := by
    show span_of_finset_pairwise Finset.univ (fun α => (G α).Y fun o => (V o).1 α) ⊞₂
      span_of_finset_pairwise Finset.univ (fun α => (H α).Y fun o => (V o).2 α) = _
    rw [product_additivity (W := fun α o => pi_prod_distrib (V o) α) h_surj_4 h_tendsto_3.1]
    · rfl
    · exact fun α => ⟨stabilizer_of_coloring.mono ((G α).fix _ (proper_analytic α))
        (independent_family_measure.loc_composed_measurable (fun o => pi_prod_distrib (V o) α) Prod.fst), (G α).mean _ (proper_analytic α)⟩
    · exact fun α => ⟨stabilizer_of_coloring.mono ((H α).fix _ (proper_analytic_action_4 α))
        (independent_family_measure.loc_composed_measurable (fun o => pi_prod_distrib (V o) α) Prod.snd), (H α).mean _ (proper_analytic_action_4 α)⟩
  have ceiling_quotient_formula : (scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' (approximation_data_field_sieve_construction.iInf_mem_x F))))).Y V =
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => lift_to_product_symmetric (q' := q' α) θ (F α)).Y (fun o => pi_prod_distrib (V o)) := by
    rw [show (approximation_data_field_sieve_construction.iInf_mem_x fun α => lift_to_product_symmetric (q' := q' α) θ (F α)) =
      approximation_data_field_sieve_construction.iInf_mem_x fun α => scale_tower θ (perturbed_element_construction θ Prod.fst (single_step 2 Prod.fst Prod.snd (lift_to_product (q' := q' α) θ (F α)))) from rfl,
      ← product_distribution_commutes θ _ _ h_tendsto_3]
    show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ _ = step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant θ _
    congr 1
    rw [pushforward_additivity _ (fun α => Prod.fst) θ _ h_tendsto_3 h_char_eval]
    show (single_step 2 Prod.fst Prod.snd (product_structure_q_qprime θ q' (approximation_data_field_sieve_construction.iInf_mem_x F))).Y V ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun o => (V o).1) = _
    congr 1
    rw [show (approximation_data_field_sieve_construction.iInf_mem_x fun α => single_step 2 Prod.fst Prod.snd (lift_to_product (q' := q' α) θ (F α))) =
      approximation_data_field_sieve_construction.iInf_mem_x fun α => scale_tower 2 (perturbed_element_construction 2 Prod.snd (perturbed_element_construction 2 Prod.fst (lift_to_product (q' := q' α) θ (F α)))) from rfl,
      ← product_distribution_commutes 2 _ _ h_tendsto_3]
    show step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 _ = step_indicator_diff_orthogonal_pair_lattice_steps w.A.toadmissible_structure_entropy_decomposition_determinant 2 _
    congr 1
    rw [pushforward_additivity _ (fun α => Prod.snd) 2 _ h_tendsto_3 h_not_in_ideal_3, pushforward_additivity _ (fun α => Prod.fst) 2 _ h_tendsto_3 h_char_eval,
      show (approximation_data_field_sieve_construction.iInf_mem_x fun α => lift_to_product (q' := q' α) θ (F α)) = approximation_data_field_sieve_construction.iInf_mem_x fun α => perturbed_element_construction θ Prod.snd
        (preimage_2 (fun v : ZMod (q α) × ZMod (q' α) => v.1 + ((v.2.val : ℕ) : ZMod (q α)))
          (zmod_product_injective_map (q α) (q' α)) (F α)) from rfl,
      pushforward_additivity _ (fun α => Prod.snd) θ _ h_tendsto_3 h_not_in_ideal_3]
    rfl
  rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation]
  exact hN _ h_tendsto_3

end Split

end spectral_character_approximation.product_sum_tower_bounds
