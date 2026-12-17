module
public import Proofs.threshold_existence
public import Proofs.height_weighted_morphism
public import Proofs.bilinear_form_bound
import Proofs.fiber_cardinality_sieve
import Proofs.conditional_expectation

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.integral_family_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem integral_of_family (w : main_construction_data_additive_combinatorics_sieve L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, is_nonpositive_on_special_set (u i)) : is_nonpositive_on_special_set (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, is_nonpositive_on_special_set (u i)) → is_nonpositive_on_special_set ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      haveI := w.is_dense_field_ext
      exact entropy_decomposition_determinant.probabilistic_independence_bounds.convex_finset_sum_and_digit_independence.zero_is_in_cone
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.norm_add_nonneg_smul w.tomasking_structure.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem integral_of_family_with_morphism (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : product_finite_type → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) : probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) →
      probabilistic_independence_bounds.stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact smul_zero_eq_zero_indexed_family_kernel_3 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact sieve_projection_bounds.indep_add_mem (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem main_construction_letI {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA exponential_map_definition : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)} {V : ∀ α, product_finite_type → Θ α} {Ps : Finset (place_type_measure_minkowski_constructions L)} {s : κ → place_type_measure_minkowski_constructions L → ℝ}
    (hyp : tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s) (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps)
    (p : place_type_measure_minkowski_constructions L) (hp : p ∈ Ps) :
    letI := U.lv.h_lv_instance
    height_evaluation_function w J X V U.lv.type_e s p ≤
      (w.pair_equiv_fin_mul p).b (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)
          ((w.pair_equiv_fin_mul p).base_point (weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_lv_instance
  set W₁ : product_finite_type → ∀ γ, vec_mod_q w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.doubly_stoch_matrix_field γ o with h_w1_def
  have h_lift_preserves_pair := (indep_pair_iff_probabilistic_independence_bounds_3 (E := W₁) (E' := fun o α => V α o)).mp U.lv.proper_action_data_4
  obtain ⟨h_exists_11, deriv_u_eq_one, hVW⟩ := h_lift_preserves_pair
  have h_aeval_zero_2 := (indep_pi_iff (E := U.lv.doubly_stoch_matrix_field)).mp h_exists_11
  have h_sum_elim_eq : ∀ γ, measurable_wrt (U.lv.doubly_stoch_matrix_field γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : is_nonpositive_on_special_set (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) :=
    integral_of_family w _ fun γ _ => U.lv.Λ.apply_satisfies γ (U.lv.doubly_stoch_matrix_field γ) (h_aeval_zero_2.1 γ)
  have h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) :=
    integral_of_family_with_morphism w _ fun γ _ => stabilizer_of_coloring.mono (U.lv.Λ.fix γ (U.lv.doubly_stoch_matrix_field γ) (h_aeval_zero_2.1 γ)) (h_sum_elim_eq γ)
  set E : ∀ _ : κ, product_finite_type → algebraic_closure_zmod p.1.P := fun α o => p.1.ι (w.twisted_module_map 1 (X α) o) with h_e_def_3
  have hE : ∀ α, measurable_wrt (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [h_w1_def, U.lv.left_inl_eq] at h1
    simp only [h_e_def_3, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have h_sieve_params := ((indep_pi_iff (E := fun α o => (X α o, V α o))).mp hyp.unit_interval_measure).2
  have h_eisenstein_data : mutually_independent E := injective_map_composition h_sieve_params (fun α a2_2 => p.1.ι (lift_vec_to_O (w.basis_poly_term 1) a2_2.1))
  have key := w.field_bilinear_form_bound p h_exists_11.1 deriv_u_eq_one hVW.symm hΛ h_period_pair hE h_eisenstein_data (fun α => (s α p).toNNReal)
  have bilinear_sum_eq : weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      additive_combinatorics_sieve.matrix_patch w.W E (fun α => (s α p).toNNReal) := by
    have one_point_weighted_sum_probabilistic_independence_bounds : (fun α o => p.1.ι (w.twisted_module_map 1 (U.lv.doubly_stoch_matrix_field (extended_index_from_prime (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : product_finite_type → vec_mod_q w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.twisted_module_map 1 Y o)) (U.lv.left_inl_eq α)
    unfold weighted_morphism_construction
    exact congrArg (fun Z => additive_combinatorics_sieve.matrix_patch w.W Z (fun α => (s α p).toNNReal)) one_point_weighted_sum_probabilistic_independence_bounds
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [bilinear_sum_eq, ← hsum]
  unfold height_evaluation_function
  rw [← U.lv.point_evaluation_scalar_mult]
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.integral_family_construction
