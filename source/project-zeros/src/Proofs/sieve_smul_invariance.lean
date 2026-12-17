module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.index_restriction_decomposition
public import Proofs.uniform_random_var_equiv

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


private theorem seminorm_smul_commute {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    (y : h.W.M.F) : S.residual_map (g • y) = g • S.residual_map y := by
  refine step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq (D := Set.univ) dense_univ fun a _ => ?_
  show (step_function_structure_entropy_decomposition_determinant.map_step_function _ _ _ _).step a = (finite_strict_complete_distance.lift_filter_from_submodule (S.extend_y_to_sum_type.hom g) (S.extend_y_to_sum_type.is_pow_of_succ g Unit) (step_function_structure_entropy_decomposition_determinant.map_step_function _ _ _ _)).step a
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, finite_strict_complete_distance.isometry_step_commutes, step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  exact S.commutes_with_action_lattice_configuration_box_element g (y.step a)

private theorem seminorm_smul_invariant {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    (z : S.R.F) : norm_from_origin (g • z) = norm_from_origin z := by
  have h0 : g • (0 : S.R.F) = 0 := finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation (S.extend_y_to_sum_type.hom g) (S.extend_y_to_sum_type.is_pow_of_succ g Unit)
  unfold norm_from_origin
  conv_lhs => rw [← h0]
  exact _root_.dist_smul g z 0

private theorem inner_product_smul_invariant {h : masking_structure L} {c : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} (S : dense_embedding_data h c p) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
    (z z' : S.R.F) : inner_product_form (g • z) (g • z') = inner_product_form z z' := by
  unfold inner_product_form
  rw [seminorm_smul_invariant, seminorm_smul_invariant, _root_.dist_smul]

omit [NumberField L] [IsGalois ℚ L] in
private theorem smul_distributes_over_finset_sum_sieve_major_arc_estimate (A : admissible_structure_entropy_decomposition_determinant L) {σ : Type} (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (s : Finset σ) (u : σ → A.M.F) :
    g • span_of_finset_pairwise s u = span_of_finset_pairwise s fun i => g • u i := by
  unfold span_of_finset_pairwise
  induction s.toList with
  | nil => simp only [List.map_nil, List.foldr_nil]; rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_fixes_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, ih]

open Classical in
theorem sieve_swap_invariance (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    (E.w.elementary_row_map 1 (X x) fun o => (0 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o) = X x ∧ ∀ u : 𝓞 L,
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)))) = norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) ∧
      norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)))) = norm_from_origin (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) ∧
      inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)))) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o)))) =
        inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F (t z).1)) q X)) (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q X)) := by
  intro κ
  refine ⟨0, ?_⟩
  intro E _ ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _ hm1 _ hmn _ hF hF' _ hxy _ _ ht _ _ _ _ _ _ h_sieve_bound_4 left_kernel_of_one_minus_eps _ _
    _ _ _
  refine ⟨?_, fun u => ?_⟩
  · funext o
    simp only [zero_mul, add_basis_repr_to_zmod, encode_zero_field_valuation_galois, add_zero]
  let b := E.w.basis_poly_term 1
  let Φ : (∀ z, vec_mod_q E.w.D (q z)) ≃ (∀ z, vec_mod_q E.w.D (q z)) :=
    { toFun := fun v => Function.update v x (v x + basis_repr_to_zmod b (q x) (u * lift_vec_to_O b (v y)))
      invFun := fun v => Function.update v x (v x - basis_repr_to_zmod b (q x) (u * lift_vec_to_O b (v y)))
      left_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz]
      right_inv := fun v => by
        funext z
        by_cases hz : z = x
        · subst hz; simp [Function.update_of_ne (Ne.symm hxy)]
        · simp [Function.update_of_ne hz] }
  set X' := Function.update X x (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o) with hX'
  have hW : (fun o z => X' z o) = fun o => Φ (fun z => X z o) := by
    funext o z
    by_cases hz : z = x
    · subst hz; simp [X', Φ, add_basis_repr_to_zmod, b]
    · simp [X', Φ, Function.update_of_ne hz]
  have hJ' : uniform_random_variable (fun o z => X' z o) := by
    rw [hW]; exact independent_family_measure.indep_equiv_map left_kernel_of_one_minus_eps Φ
  obtain ⟨g, hg⟩ := uniform_random_variable.conj left_kernel_of_one_minus_eps hJ'
  have h_cond : ∀ z, loc_action g (X z) = X' z := fun z => by
    funext o
    exact congrFun (congrFun hg o) z
  have hU : ∀ z, uniform_random_variable (X z) := (indep_pi_iff.1 left_kernel_of_one_minus_eps).1
  have hsum : ∀ a : ι → bounded_measurable_function L, (∀ z, chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (a z)) → E.product_construction_diophantine_approximation_main_10 a q X' = g • E.product_construction_diophantine_approximation_main_10 a q X := by
    intro a ha
    unfold main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10
    rw [smul_distributes_over_finset_sum_sieve_major_arc_estimate]
    congr 1
    funext z
    rw [← h_cond z]
    exact (E.ℛ.eqv (ha z) (h_sieve_bound_4 z) g (X z) (hU z)).symm
  have h_cong_lift : ∀ f : quotient_valid_sections L, (∀ τ j, f τ j ≤ m) → chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word f) := fun f hf =>
    ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E hf⟩
  have h1 := hsum (fun z => E.mk_word (F (t z).1)) fun z => h_cong_lift _ (hF.2.2 _ (ht z).1)
  have h2 := hsum (fun z => E.mk_word (F' (t z).2)) fun z => h_cong_lift _ (hF'.2.2 _ (ht z).2)
  rw [h1, h2, seminorm_smul_commute, seminorm_smul_commute, seminorm_smul_invariant, seminorm_smul_invariant, inner_product_smul_invariant]
  exact ⟨rfl, rfl, rfl⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_major_arc_estimate

end
