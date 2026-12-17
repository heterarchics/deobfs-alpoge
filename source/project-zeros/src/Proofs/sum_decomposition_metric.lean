module
public import Proofs.bootstrap_iteration
public import Proofs.product_type_equivalence
public import Proofs.predicate_height_bounds
public import Proofs.finset_sum_pairing_identities
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_bootstrap_existence

def sum_decomposition_prop : Prop :=
  ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {P : σ → grid_function_type} {q : ℕ} [NeZero q]
    {D R o ε : ℝ}, zmod_equidistribution_main.sieve_condition sc → Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ ε →
    (∀ b j k, P (d (Sum.inr b)) j k = 0) →
    (∀ b, ∃ ζ : structure_with_cell_distance_bound w sc q ((P (d (Sum.inr b))).iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) →
    approximation_data_admissible_function_sieve w sc h η (fun a => P (d (Sum.inl a))) (fun _ => q) D R o ε →
    Nonempty (approximation_data_admissible_function_sieve w sc h η P (fun _ => q) D R o (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T))

theorem product_metric_dist_bound_sieve_support_decay_approximation {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {ι : Type} (s : Finset ι)
    (u v : ι → X) : dist (span_of_finset_pairwise s u) (span_of_finset_pairwise s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (op_lipschitz _ _ _ _).trans (add_le_add le_rfl ih)

theorem zero_matrix_bilinear_form {P : grid_function_type} (hP : ∀ j k, P j k = 0) (n : ℕ) (h η : ℝ) :
    weighted_integral_sum_additive_combinatorics_sieve n (P.iterative_join h η) (P.iterative_join h η) = 0 := by
  have hs : P.iterative_join h η = fun _ _ => 0 := by
    funext j μ
    simp [grid_function_type.iterative_join, hP]
  simp [hs, weighted_integral_sum_additive_combinatorics_sieve]

theorem zero_matrix_y_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {P : grid_function_type} {h η : ℝ}
    (hP : ∀ j k, P j k = 0) {ζ : structure_with_cell_distance_bound w sc q (P.iterative_join h η)} (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) (X : product_finite_type → ZMod q)
    (hX : uniform_random_variable X) : norm_from_origin (ζ.Y X) ≤ 1 / Real.sqrt sc.T := by
  have h1 := hζ.sq_norm_eq_integral_sq X hX
  rw [zero_matrix_bilinear_form hP, sub_zero] at h1
  have h2 : norm_from_origin (ζ.Y X) ^ 2 ≤ 1 / sc.T := (le_abs_self _).trans h1
  calc norm_from_origin (ζ.Y X) ≤ |norm_from_origin (ζ.Y X)| := le_abs_self _
    _ ≤ Real.sqrt (1 / sc.T) := Real.abs_le_sqrt h2
    _ = 1 / Real.sqrt sc.T := by rw [one_div, Real.sqrt_inv, one_div]

theorem sum_decomposition_property_holds : sum_decomposition_prop := by
  intro w sc h η σ σ' σ'' _ _ _ _ _ _ d P q _ D R o ε hT hq hε hP0 hcell st
  classical
  choose ζ₂ hζ₂ using hcell
  let C : σ → Type := fun α => structure_with_cell_distance_bound w sc q ((P α).iterative_join h η)
  let Z : ∀ s, C (d s) := fun s =>
    match s with
    | .inl a => st.ζ a
    | .inr b => ζ₂ b
  let ζ : ∀ α, C α := Equiv.piCongrLeft C d Z
  have hζ : ∀ s, ζ (d s) = Z s := fun s => Equiv.piCongrLeft_apply_apply C d Z s
  have good : ∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α) := by
    intro α
    obtain ⟨s, rfl⟩ := d.surjective α
    rw [hζ]
    cases s with
    | inl a => exact st.good a
    | inr b => exact hζ₂ b
  refine ⟨{ ζ := ζ, good := good, y := zmod_equidistribution_main.lift_from_left_summand d.symm st.y, rat := predicate_preserved_under_map _ st.rat, Z_satisfies_relation := ?_ }⟩
  intro X hX
  obtain ⟨h_det_unit, h_not_in_ideal_3⟩ := (indep_pi_iff (E := fun α ω => X ω α)).1 hX
  let x : σ → w.A.M.F := fun α => (ζ α).Y (fun o => X o α)
  have hx : ∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_coloring (fun o => X o α) (x α) :=
    fun α => ⟨zero_norm_implies_special_property ((ζ α).mean _ (h_det_unit α)), (ζ α).fix _ (h_det_unit α)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_normed_set_containing_family h_not_in_ideal_3 hx
  let x0 : σ → w.A.M.F := fun α => Sum.elim (fun _ => x α) (fun _ => 0) (d.symm α)
  have h_x_ne_zero : ∀ α ∈ Finset.univ, x0 α ∈ K := by
    intro α _
    simp only [x0]
    cases d.symm α with
    | inl _ => exact hxK α
    | inr _ => exact hK.zero
  have e1 : span_of_finset_pairwise Finset.univ x0 = span_of_finset_pairwise Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    refine hK.sum_equality_from_pairing h_x_ne_zero (fun a _ => hxK _) fun z _ => ?_
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    simp [x0, inner_zero_right_normed_cone_structure_3]
  let X' : product_finite_type → Box fun _ : σ' => q := fun o => (zmod_equidistribution_main.pi_zmod_sum_equiv_prod d.symm (fun _ => q) (X o)).1
  have hX' : uniform_random_variable X' := composition_preserves_property_predicate_height_bounds (zmod_equidistribution_main.fst_proj_is_add_hom d.symm) X hX
  have box_extension_bound := st.Z_satisfies_relation X' hX'
  have existence_special_eigenvector : (approximation_data_field_sieve_construction.iInf_mem_x fun a => (st.ζ a).toapproximation_data_field_sieve_construction).Y X' = span_of_finset_pairwise Finset.univ fun a : σ' => x (d (Sum.inl a)) := by
    show span_of_finset_pairwise _ _ = _
    refine finset_sum_congr_modular_pair_constructions fun a _ => ?_
    simp only [x, hζ]
    rfl
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_j_bound_2 : ∀ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b))) ≤ 1 / Real.sqrt sc.T := by
    intro b
    have hb := zero_matrix_y_bound (hP0 b) (good (d (Sum.inr b))) _ (h_det_unit (d (Sum.inr b)))
    simp only [x0, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [dist_comm]
    exact hb
  have hsum : ∑ α, dist (x0 α) (x α) ≤ (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sum_type]
    have hl : ∀ a : σ', dist (x0 (d (Sum.inl a))) (x (d (Sum.inl a))) = 0 := by
      intro a
      simp [x0]
    simp only [hl, Finset.sum_const_zero, zero_add]
    calc ∑ b : σ'', dist (x0 (d (Sum.inr b))) (x (d (Sum.inr b)))
        ≤ ∑ _b : σ'', 1 / Real.sqrt sc.T := Finset.sum_le_sum fun b _ => h_j_bound_2 b
      _ = (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card σ : ℝ) = Fintype.card σ' + Fintype.card σ'' := by
    rw [← Fintype.card_congr d, Fintype.card_sum]
    push_cast
    ring
  have h1 : ε * Real.sqrt (Fintype.card σ') ≤ ε * Real.sqrt (Fintype.card σ) := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hε
    rw [hcard]
    linarith [(Nat.cast_nonneg (Fintype.card σ'') : (0 : ℝ) ≤ _)]
  have h2 : (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) ≤
      (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ'') with hb | hb
    · simp [hb]
    · have hn : 1 ≤ Real.sqrt (Fintype.card σ) := by
        rw [Real.one_le_sqrt, hcard]
        have : (1 : ℝ) ≤ Fintype.card σ'' := by exact_mod_cast hb
        linarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _)]
      calc (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T)
          = (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * 1 := by ring
        _ ≤ (Fintype.card σ'' : ℝ) / Real.sqrt sc.T * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
  show dist (st.y.Y X') (span_of_finset_pairwise Finset.univ x) ≤ _
  rw [existence_special_eigenvector] at box_extension_bound
  calc dist (st.y.Y X') (span_of_finset_pairwise Finset.univ x)
      ≤ dist (st.y.Y X') (span_of_finset_pairwise Finset.univ x0) + dist (span_of_finset_pairwise Finset.univ x0) (span_of_finset_pairwise Finset.univ x) :=
        dist_triangle _ _ _
    _ ≤ ε * Real.sqrt (Fintype.card σ') + (Fintype.card σ'' : ℝ) * (1 / Real.sqrt sc.T) := by
        refine add_le_add ?_ ((product_metric_dist_bound_sieve_support_decay_approximation _ _ _).trans hsum)
        rw [e1]
        exact box_extension_bound
    _ ≤ (ε + (Fintype.card σ'' : ℝ) / Real.sqrt sc.T) * Real.sqrt (Fintype.card σ) := by
        rw [add_mul]
        exact add_le_add h1 h2

end spectral_character_approximation.sieve_bootstrap_existence.sieve_support_decay_approximation
