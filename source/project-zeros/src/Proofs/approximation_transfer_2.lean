module

public import Proofs.shear_matrix_equidistribution
import Proofs.sl2_approximation
import Proofs.product_metric_decomp
import Proofs.step_projection_volume
import Proofs.projection_orth_decomp
import Proofs.sup_convolution_approximation
import Proofs.step_function_operations
import Proofs.normed_cone_structure
import Proofs.convex_cone_partial_sums
import Proofs.admissible_density_projection
import Proofs.conditional_expectation
import Proofs.independent_rename_partition
import Proofs.independent_family_props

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

theorem corner_distance_structure.preimage_2 {f : Γ' → Γ} (hf : uniform_fiber_cardinality f) {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure (preimage_2 f hf y) (preimage_2 f hf y') e := by
  intro X hX
  exact h _ (composition_preserves_property_predicate_height_bounds hf X hX)

theorem corner_distance_structure.add {y y' z z' : approximation_data_field_sieve_construction w Γ} {e e' : ℝ} (h : corner_distance_structure y y' e) (h' : corner_distance_structure z z' e') :
    corner_distance_structure (add y z) (add y' z') (e + e') := by
  intro X hX
  show dist (y.Y X ⊞₂ z.Y X) (y'.Y X ⊞₂ z'.Y X) ≤ e + e'
  exact (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem corner_distance_structure.smul (c : ℝ≥0) {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure (y.smul c) (y'.smul c) (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

theorem corner_distance_structure.perturbed_element_construction (ρ : ℝ≥0) (φ : Γ → Θ) {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure (perturbed_element_construction ρ φ y) (perturbed_element_construction ρ φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o))
    (y'.Y X ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => φ (X o)) ≤ e
  refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

theorem corner_distance_structure.push [Nonempty Φ] {y y' : approximation_data_field_sieve_construction w (Γ × Φ)} {e : ℝ} (h : corner_distance_structure y y' e) : corner_distance_structure (push y) (push y') e := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename Φ hX.1
  have hex : ∃ U : product_finite_type → Φ, uniform_random_variable (shifted_pair X U) := ⟨U, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hind.symm⟩⟩
  show dist (pushforward_map_predicate_height_bounds y X) (pushforward_map_predicate_height_bounds y' X) ≤ e
  simp only [pushforward_map_predicate_height_bounds, dif_pos hex]
  exact (sieve_projection_bounds.conditional_expectation_is_contraction X _ _).trans (h _ hex.choose_spec)

theorem corner_distance_structure.scale_tower (θ : ℝ≥0) {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure (scale_tower θ y) (scale_tower θ y') e := by
  intro X hX
  exact (entropy_decomposition_determinant.probabilistic_independence_bounds.flow_is_contraction ((y.fix X hX).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) ((y'.fix X hX).coloring_stabilizer_with_local_implies_exists_coloring_stabilizer hX.1) θ).trans (h X hX)

theorem corner_distance_structure.single_step (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → Φ) {y y' : approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : corner_distance_structure y y' e) :
    corner_distance_structure (single_step ρ φ ψ y) (single_step ρ φ ψ y') e :=
  corner_distance_structure.scale_tower ρ (corner_distance_structure.perturbed_element_construction ρ ψ (corner_distance_structure.perturbed_element_construction ρ φ h))

end One

section valuation_subring_residue_field

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

private theorem chinese_remainder_surjective_first_order {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zmod_shift_add a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // zmod_shift_add a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [zmod_shift_add]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [zmod_shift_add] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

private theorem chinese_remainder_surjective_second_order {q' : σ → ℕ} [∀ α, NeZero (q' α)] :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zmod_shift_add a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zmod_shift_add a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [zmod_shift_add]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zmod_shift_add] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

private theorem crt_scaling_preserves_approximation (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {e : ℝ} (h : corner_distance_structure y y' e) : corner_distance_structure (product_structure_q_qprime θ q' y) (product_structure_q_qprime θ q' y') e := by
  intro V hV
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).1 (V o).2 := hV.comp chinese_remainder_surjective_first_order
  show dist (y.Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2)
    (y'.Y (fun o => zmod_shift_add (V o).1 (V o).2) ⊞₂ θ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) ≤ e
  refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

private theorem crt_map_preserves_approximation (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {e : ℝ} (h : corner_distance_structure y y' e) : corner_distance_structure (product_structure_qprime_q ρ q' y) (product_structure_qprime_q ρ q' y') e := by
  intro V hV
  have hu : uniform_random_variable fun o => zmod_shift_add (V o).2 (V o).1 := hV.comp chinese_remainder_surjective_second_order
  show dist (y.Y (fun o => zmod_shift_add (V o).2 (V o).1) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2)
    (y'.Y (fun o => zmod_shift_add (V o).2 (V o).1) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (V o).2) ≤ e
  refine (entropy_decomposition_determinant.normed_smul_metric_space.op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h _ hu

theorem corner_distance_structure.push_product_fst_snd (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {e : ℝ}
    (h : corner_distance_structure y y' e) : corner_distance_structure (push_product_fst_snd θ q' y) (push_product_fst_snd θ q' y') e :=
  corner_distance_structure.push (corner_distance_structure.single_step 2 Prod.fst Prod.snd (crt_scaling_preserves_approximation θ q' h))

theorem corner_distance_structure.injective_reindex (ρ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] {y y' : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))}
    {e : ℝ} (h : corner_distance_structure y y' e) : corner_distance_structure (injective_reindex ρ q' y) (injective_reindex ρ q' y') e :=
  corner_distance_structure.push (crt_map_preserves_approximation ρ q' h)

end valuation_subring_residue_field

section step_function_structure_matrix_step_filtration_foundations

variable {Γ : Type} [Fintype Γ] {k : ℕ}

private theorem truncation_lipschitz_bound (y y' : w.A.M.F) (t : ℝ≥0) (R : ℕ) :
    dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y')) ≤ t * dist y y' + 2 := by
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have inverse_complexity_factor : ∀ u : w.A.M.F, dist (u.is_rat_trunc (R : ℝ≥0)) (matrix_step_filtration_foundations.trunc_id_of_bounded R u) ≤ 1 := by
    intro u
    have h1 := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta (δ := 1) (θ := 0) one_pos (u.is_rat_trunc (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c : dist ((t • y).is_rat_trunc (R : ℝ≥0)) ((t • y').is_rat_trunc (R : ℝ≥0)) ≤ t * dist y y' := by
    have h := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (R : ℝ≥0)).dist_le_mul (t • y) (t • y')
    simp only [NNReal.coe_one, one_mul] at h
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal] at h
    exact h
  have h4 := dist_triangle4 (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ((t • y).is_rat_trunc (R : ℝ≥0)) ((t • y').is_rat_trunc (R : ℝ≥0))
    (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y'))
  linarith [dist_comm (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • y)) ((t • y).is_rat_trunc (R : ℝ≥0)), inverse_complexity_factor (t • y), inverse_complexity_factor (t • y')]

theorem corner_distance_structure.to_multilinear_map {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) {z z' : Fin k → approximation_data_field_sieve_construction w Γ} {e : ℝ} (h : ∀ v, corner_distance_structure (z v) (z' v) e) :
    corner_distance_structure (to_multilinear_map hν pt t R z) (to_multilinear_map hν pt t R z') (e + 2 / t) := by
  classical
  intro X hX
  have hm : top_val (w.A.M.Sub Unit) = 1 := submodule_index_one w.A
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by exact_mod_cast ht
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have theorem_implies : (0 : ℝ) < k * t := mul_pos transition_matrix_existence height_of_finite_family_nonneg
  have almost_every : ∀ v, dist (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X)) (matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z' v).Y X)) ≤ t * e + 2 :=
    fun v => (truncation_lipschitz_bound _ _ t R).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (h v X hX) t.2) 2)
  obtain ⟨hg, -⟩ := existence_special_eigenvector
  have zero_character_bounded_denominator : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = construct_approximating_family hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = construct_approximating_family hν t R z' X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have h_fixed_point_3 : ∀ v, D.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have d_prime_z_eq_truncate : ∀ v, D'.z v = matrix_step_filtration_foundations.trunc_id_of_bounded R (t • (z' v).Y X) := fun v => by rw [hD']; rfl
  have moller_column_decomposition := matrix_step_filtration_foundations.eval_pairing_le_sum_of_distances D D' hgg _ zero_character_bounded_denominator
  have modular_difference_expression_derivative : ∑ v, dist (D.z v) (D'.z v) ≤ k * (t * e + 2) := by
    calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * e + 2) :=
          Finset.sum_le_sum fun v _ => by rw [h_fixed_point_3, d_prime_z_eq_truncate]; exact almost_every v
      _ = k * (t * e + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_poly_expr := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (D.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (variable_radius_two : Fin k → approximation_data_field_sieve_construction w Γ) (formal_derivative_coefficientwise : matrix_step_filtration_foundations.matrix_step_function_data_structure w.A.M k), formal_derivative_coefficientwise = construct_approximating_family hν t R variable_radius_two X →
      (matrix_word_data.to_multilinear_map hν pt t R variable_radius_two).Y X = ((k : ℝ≥0) * t)⁻¹ • (formal_derivative_coefficientwise.mk_step_function_data.support_pair ((pt.1 : ℚ), (pt.2 : ℚ))).is_rat_of := by
    intro variable_radius_two formal_derivative_coefficientwise hx
    rw [hx]
    rfl
  rw [hY z D hD, hY z' D' hD', entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_nnreal]
  have h_in_base_range : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) = e + 2 / t := by
    field_simp
  rw [h_in_base_range]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (t * e + 2)) :=
        mul_le_mul_of_nonneg_left (h_poly_expr.trans (moller_column_decomposition.trans modular_difference_expression_derivative)) (inv_nonneg.mpr theorem_implies.le)
    _ = e + 2 / t := h5

end step_function_structure_matrix_step_filtration_foundations

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

theorem corner_distance_structure.iInf_mem_x {F F' : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {e : σ → ℝ} (h : ∀ α, corner_distance_structure (F α) (F' α) (e α)) :
    corner_distance_structure (approximation_data_field_sieve_construction.iInf_mem_x F) (approximation_data_field_sieve_construction.iInf_mem_x F') (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h_analytic_at_2 : (∀ α, uniform_random_variable fun o => X o α) ∧ mutually_independent fun α o => X o α :=
    (indep_pi_iff (E := fun α o => X o α)).mp hX
  have hsq := additive_combinatorics_sieve.product_distance_squared w.A h_analytic_at_2.2 (fun α => (F α).Y fun o => X o α) (fun α => (F' α).Y fun o => X o α)
    (fun α => ⟨(F α).fix _ (h_analytic_at_2.1 α), (F α).mean _ (h_analytic_at_2.1 α)⟩)
    (fun α => ⟨(F' α).fix _ (h_analytic_at_2.1 α), (F' α).mean _ (h_analytic_at_2.1 α)⟩)
  show dist (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α)
    (span_of_finset_pairwise Finset.univ fun α => (F' α).Y fun o => X o α) ≤ Real.sqrt (∑ α, e α ^ 2)
  calc dist (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α)
        (span_of_finset_pairwise Finset.univ fun α => (F' α).Y fun o => X o α)
      = Real.sqrt (dist (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α)
          (span_of_finset_pairwise Finset.univ fun α => (F' α).Y fun o => X o α) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = Real.sqrt (∑ α, dist ((F α).Y fun o => X o α) ((F' α).Y fun o => X o α) ^ 2) := by rw [hsq]
    _ ≤ Real.sqrt (∑ α, e α ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (h α _ (h_analytic_at_2.1 α)) 2)

end Pi

end matrix_word_data

end spectral_character_approximation
