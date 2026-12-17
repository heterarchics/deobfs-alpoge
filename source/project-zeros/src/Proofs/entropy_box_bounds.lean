module

public import Proofs.box_lift_integral_sums
public import Proofs.cell_distance_bound
public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.cone_lower_bounds
public import Proofs.multidim_sieve_data

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties.entropy_inner_product_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.global_zeta_properties

theorem entropy_of_box_equals_log_sum {σ : Type} [Fintype σ] [DecidableEq σ] {M : σ → ℕ} [∀ α, NeZero (M α)] {X : product_finite_type → spectral_character_approximation.canonical_submodule_pair.Box M}
    (hX : uniform_random_variable X) : H X = ∑ α, Real.log (M α) := by
  rw [hX.H]
  simp only [spectral_character_approximation.canonical_submodule_pair.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
  exact Real.log_prod fun α _ => by exact_mod_cast NeZero.ne (M α)

theorem card_sigma_le_sc_T {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Pl h_pl_type σ : Type} [Fintype σ] {e : root_continuity_and_factorization Pl h_pl_type σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H₀ : ℝ} (hC : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H₀) :
    (Fintype.card σ : ℝ) ≤ sc.T := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  refine hC.card_le.trans ?_
  calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    _ = sc.T := Real.rpow_one _

theorem entropy_sum_le_sc_T_sq {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] {H₀ : ℝ} (hC : sieve_data_structure_multidimensional_sieve c sc g e st m l L q₀ N Q H₀) {Z : product_finite_type → spectral_character_approximation.canonical_submodule_pair.Box N} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {X : product_finite_type → spectral_character_approximation.canonical_submodule_pair.Box Q} (hX : uniform_random_variable X) : H Z + H X ≤ sc.T ^ 2 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h_continuous_3 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ analytic_approx
  have h_val_integrality : ∀ α, Real.log (N α) ≤ Real.log (Q α) := fun α => by
    have valuation_bound_submodule_2 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h1 := hC.q_lower_bound α
    have h2 : (N α : ℝ) * 1 ≤ N α * sc.T ^ c := mul_le_mul_of_nonneg_left h_continuous_3 valuation_bound_submodule_2.le
    exact Real.log_le_log valuation_bound_submodule_2 (by linarith)
  have hQ : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_q_bound_4 α
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : ∑ α, Real.log (N α) ≤ ∑ α, Real.log (Q α) := Finset.sum_le_sum fun α _ => h_val_integrality α
  have hc := card_sigma_le_sc_T hC
  have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h4 : sc.T * (sc.T / 100) * 2 ≤ sc.T ^ 2 := by nlinarith
  rw [entropy_of_box_equals_log_sum one_point_weighted_sum_probabilistic_independence_bounds, entropy_of_box_equals_log_sum hX]
  linarith

theorem lower_bound_on_inner_product {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Pl h_pl_type σ : Type} [Fintype σ] [DecidableEq σ]
    (e : root_continuity_and_factorization Pl h_pl_type σ) (st : σ → ℕ → ℝ → ℝ≥0) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)]
    (J : ∀ α, w.field_sieve_data sc (Q α) (st α)) (u : ℤ) (Z : product_finite_type → spectral_character_approximation.canonical_submodule_pair.Box N) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (B : partition_block) (h_omega_bound_2 : B.Is Z) {o : ℝ}
    (proper_action_hyp : ∀ B' : product_finite_type → spectral_character_approximation.canonical_submodule_pair.Box Q, uniform_random_variable (shifted_pair B' Z) →
      dist ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) ⊞₂
          kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
        ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ o)
    (htop : ∀ B' : product_finite_type → spectral_character_approximation.canonical_submodule_pair.Box Q, uniform_random_variable B' → H Z + H B' ≤ sc.T ^ 2) :
    -(∑ α, single_weight_integral_sum sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) - sc.T * o ≤
      inner_product_form ((step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z) (B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) := by
  have ker_eq_block : Setoid.ker Z = B.block_to_move := h_omega_bound_2
  obtain ⟨E, I', hd, hE, aux_hypothesis_2⟩ := exists_power_r_divisors (spectral_character_approximation.canonical_submodule_pair.Box Q) B.I
  have proper_analytic_data_4 : uniform_random_variable (loc_action B.g E) := hE.loc_action B.g
  have etale_lifting_3 : (⟨B.g, I'⟩ : partition_block).Is (loc_action B.g E) := by
    have := is_preserved_under_move aux_hypothesis_2 B.g
    simpa [partition_block.move, partition_block.identity_basis] using this
  have h_analytic_5 : Setoid.ker (loc_action B.g E) = (⟨B.g, I'⟩ : partition_block).block_to_move := etale_lifting_3
  have w_closure_le : (partition_block.identity_basis B.I).Is (loc_action B.g⁻¹ Z) := by
    have := is_preserved_under_move h_omega_bound_2 B.g⁻¹
    rwa [move_inverse_eq_default] at this
  have hind : Indep (loc_action B.g E) Z := by
    have h1 := (indep_of_disjoint_index_sets (is_implies_depends_on_independent_family_measure_3 aux_hypothesis_2) (is_implies_depends_on_independent_family_measure_3 w_closure_le) hd.symm).loc_action B.g
    rwa [rename_involutive] at h1
  have hP : uniform_random_variable (shifted_pair (loc_action B.g E) Z) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨proper_analytic_data_4, one_point_weighted_sum_probabilistic_independence_bounds, hind⟩
  have hsplit : (partition_block.mk B.g (B.I ∪ I')).matrix_split_data B ⟨B.g, I'⟩ := modular_pair_constructions.disjoint_union_pairing B.g hd
  set B' := loc_action B.g E with hB'
  set W := w.A.toadmissible_structure_entropy_decomposition_determinant with hW
  set B₀ : partition_block := partition_block.mk B.g (B.I ∪ I') with hB₀
  set B₂ : partition_block := ⟨B.g, I'⟩ with hB₂
  set F := kernel_quotient_path_construction W B' with hF
  set x := (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).Y Z with hx
  set y := (lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u).Y (fun o => zmod_shift_add (B' o) (Z o)) with hy
  have h_log_bound_41 := hsplit.two_element_finset (W := W)
  have h_equiv_boundary : B.top W = kernel_quotient_path_construction W Z := by
    show W.F (path_x.F B.block_to_move) = W.F (path_x.F (Setoid.ker Z))
    rw [ker_eq_block]
  have h_preimage_top_2 : B₂.top W = F := by
    show W.F (path_x.F B₂.block_to_move) = W.F (path_x.F (Setoid.ker B'))
    rw [h_analytic_5]
  have h_tag_negate_eq : B.tag_negate W = F ⊞₂ B₀.tag_negate W := by rw [h_log_bound_41.2.2, h_preimage_top_2]
  have h_lift_preserves_pair : B₀.top W = kernel_quotient_path_construction W (shifted_pair B' Z) := by rw [h_log_bound_41.1, h_equiv_boundary, h_preimage_top_2, op_commutativity, (indep_pair_map_add_and_orthogonal hind).1]
  have h_norm_sq_le : norm_from_origin (B₀.top W) ^ 2 ≤ sc.T ^ 2 := by
    rw [h_lift_preserves_pair, norm_sq_W_eq_H hP.1]
    have h1 := entropy_pair_subadditivity proper_analytic_data_4.1 one_point_weighted_sum_probabilistic_independence_bounds.1
    have h2 := htop B' proper_analytic_data_4
    linarith
  have h_stabilizer_35 : stabilizer_of_coloring Z x := (step_intersection e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) u N).fix Z one_point_weighted_sum_probabilistic_independence_bounds
  have hxB : B.is_pull_family x := stabilizer_of_coloring.on h_stabilizer_35 (Eq.symm ker_eq_block).le
  have hx0 : B₀.is_pull_family x := hsplit.on hxB
  have zmod_two_2 : B₂.is_pull_family F := by
    have := (partition_block.top_tree_pullback_submodule (W := W) B₂).1
    rwa [h_preimage_top_2] at this
  have hF0 : B₀.is_pull_family F := hsplit.symm.on zmod_two_2
  have h_le_two_s_minus_t : B₀.tag_negate W ⊞₂ B₀.top W = 0 := modular_pair_constructions.add_top_eq_zero B₀
  have bound_add_diophantine_approximation_bounds_7 : inner_product_form (B₀.tag_negate W) (x ⊞₂ F) = inner_product_form (B₀.tag_negate W) x + inner_product_form (B₀.tag_negate W) F :=
    valid_params_probabilistic_independence_bounds.weight_self_box_sum h_le_two_s_minus_t (modular_pair_constructions.top_apply_eq hx0).symm (modular_pair_constructions.top_apply_eq hF0).symm
  have h_red : norm_from_origin (B₀.tag_negate W) ≤ sc.T := by
    have h1 := (antipodal_properties h_le_two_s_minus_t).1
    have h2 := norm_nonneg_normed_cone_structure_3 (B₀.tag_negate W)
    have hT : (0 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    rw [h1] at h_norm_sq_le
    nlinarith
  have hxF : inner_product_form x F = 0 := by
    rw [inner_symm_normed_cone_structure]
    have := modular_pair_constructions.indep_add_left_cancels hind (loc_implies_of_construction proper_analytic_data_4.1) (W_Z_satisfies_predicate proper_analytic_data_4.1) (fixed_set_of_cocycle_nonempty_closed Z).1.zero h_stabilizer_35
    simpa using this
  have h1 : inner_product_form x F + inner_product_form x (B₀.tag_negate W) ≤ inner_product_form x (B.tag_negate W) := by
    rw [h_tag_negate_eq]
    exact additive_pairing x F _
  have hd' := proper_action_hyp B' hP
  have hlip := cross_inner_product_approx (B₀.tag_negate W) (y ⊞₂ F) (x ⊞₂ F)
  have hnd : norm_from_origin (B₀.tag_negate W) * dist (y ⊞₂ F) (x ⊞₂ F) ≤ sc.T * o :=
    mul_le_mul h_red hd' dist_nonneg (by linarith [sc.sc_T_lower_bound])
  have h2 : inner_product_form (B₀.tag_negate W) y + inner_product_form (B₀.tag_negate W) F ≤ inner_product_form (B₀.tag_negate W) (y ⊞₂ F) := additive_pairing _ _ _
  have hV : uniform_random_variable fun o => zmod_shift_add (B' o) (Z o) := matrix_word_data.composition_preserves_property_predicate_height_bounds box_pair_to_product_map _ hP
  have hS : uniform_random_variable fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) :=
    matrix_word_data.composition_preserves_property_predicate_height_bounds (e.box_translation_preserves_uniform_fiber_cardinality u) _ hV
  have co_intertwining : ∀ α, uniform_random_variable fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α :=
    ((indep_pi_iff (E := fun α o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α)).1 hS).1
  set f : σ → w.A.M.F := fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y fun o => e.rel_update u (zmod_shift_add (B' o) (Z o)) α with hf
  have hyf : y = span_of_finset_pairwise Finset.univ f := rfl
  have h4 : ∑ α, inner_product_form (B₀.tag_negate W) (f α) ≤ inner_product_form (B₀.tag_negate W) y := by
    rw [hyf]
    exact pairing_finset_sum _ Finset.univ f
  have h5 : ∀ α, -single_weight_integral_sum sc.n (st α) - 100 * sc.e * sc.T ^ 2 ≤ inner_product_form (B₀.tag_negate W) (f α) := fun α => by
    rw [inner_symm_normed_cone_structure]
    exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_b w (J α) (co_intertwining α) B₀ h_norm_sq_le
  have reduction_coordinate_height_dichotomy : ∑ α, (-single_weight_integral_sum sc.n (st α) - 100 * sc.e * sc.T ^ 2) ≤ ∑ α, inner_product_form (B₀.tag_negate W) (f α) :=
    Finset.sum_le_sum fun α _ => h5 α
  have h7 : ∑ α, (-single_weight_integral_sum sc.n (st α) - 100 * sc.e * sc.T ^ 2) =
      -(∑ α, single_weight_integral_sum sc.n (st α)) - Fintype.card σ * (100 * sc.e * sc.T ^ 2) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have z_sub_x_ne_zero : inner_product_form x (B₀.tag_negate W) = inner_product_form (B₀.tag_negate W) x := inner_symm_normed_cone_structure _ _
  have h_sub_ne_zero := (abs_le.1 hlip).2
  linarith

end spectral_character_approximation.global_zeta_properties.entropy_inner_product_bounds
