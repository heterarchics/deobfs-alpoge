module
public import Proofs.threshold_existence
public import Proofs.height_evaluation
public import Proofs.bilinear_form_log_bound
import Proofs.uniform_fiber_cardinality
import Proofs.lipschitz_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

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

theorem integral_of_family_with_morphism (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : saturation_set → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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
      exact sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

open Classical in
theorem main_construction_letI {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {iA commuting_subalgebra_def : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join)}
    {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
    {X : ∀ α, saturation_set → uniform_ball w.D (q α)} {V : ∀ α, saturation_set → Θ α} {Ps : Finset (transcendental_witness L)} {s : κ → transcendental_witness L → ℝ}
    (hyp : tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s) (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps)
    (p : transcendental_witness L) (hp : p ∈ Ps) :
    letI := U.lv.h_lv_instance
    height_evaluation_function w J X V U.lv.pure_shimura_bounds_composite_structure s p ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field)
          ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_lv_instance
  set W₁ : saturation_set → ∀ γ, uniform_ball w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) := fun o γ => U.lv.doubly_stoch_matrix_field γ o with h_w1_def
  have h_lift_preserves_pair := (indep_pair_iff_probabilistic_independence_bounds_3 (E := W₁) (E' := fun o α => V α o)).mp U.lv.proper_action_data_2
  obtain ⟨h_exists_11, deriv_u_eq_one, hVW⟩ := h_lift_preserves_pair
  have h_aeval_zero_2 := (indep_pi_iff (E := U.lv.doubly_stoch_matrix_field)).mp h_exists_11
  have h_sum_elim_eq : ∀ γ, measurable_wrt (U.lv.doubly_stoch_matrix_field γ) W₁ := fun γ o o' h => congrFun h γ
  have hΛ : is_nonpositive_on_special_set (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) :=
    integral_of_family w _ fun γ _ => U.lv.Λ.valid_implies_well_formed γ (U.lv.doubly_stoch_matrix_field γ) (h_aeval_zero_2.1 γ)
  have h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) :=
    integral_of_family_with_morphism w _ fun γ _ => stabilizer_of_coloring.mono (U.lv.Λ.fix γ (U.lv.doubly_stoch_matrix_field γ) (h_aeval_zero_2.1 γ)) (h_sum_elim_eq γ)
  set E : ∀ _ : κ, saturation_set → algebraic_closure_zmod p.1.P := fun α o => p.1.ι (w.twisted_module_map 1 (X α) o) with h_e_def_2
  have hE : ∀ α, measurable_wrt (E α) W₁ := by
    intro α o o' h
    have h1 := congrFun h (Sum.inl α)
    simp only [h_w1_def, U.lv.left_inl_eq] at h1
    simp only [h_e_def_2, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have h_sieve_params := ((indep_pi_iff (E := fun α o => (X α o, V α o))).mp hyp.equiv_extension_preserves_injectivity).2
  have h_eisenstein_data : mutually_independent E := composition_preserves_property_additive_combinatorics_sieve h_sieve_params (fun α a2_2 => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) a2_2.1))
  have key := w.field_bilinear_form_bound p h_exists_11.1 deriv_u_eq_one hVW.symm hΛ h_period_pair hE h_eisenstein_data (fun α => (s α p).toNNReal)
  have bilinear_sum_eq : weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ 0 α)) (fun α => (s α p).toNNReal) =
      additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W E (fun α => (s α p).toNNReal) := by
    have one_point_weighted_sum_probabilistic_independence_bounds : (fun α o => p.1.ι (w.twisted_module_map 1 (U.lv.doubly_stoch_matrix_field (extended_index_from_prime (n := sc.n) ⟨p, hp⟩ 0 α)) o)) = E := by
      funext α o
      exact congrArg (fun Y : saturation_set → uniform_ball w.D (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inl α)) =>
        p.1.ι (w.twisted_module_map 1 Y o)) (U.lv.left_inl_eq α)
    unfold weighted_morphism_construction
    exact congrArg (fun Z => additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z (fun α => (s α p).toNNReal)) one_point_weighted_sum_probabilistic_independence_bounds
  have hsum : ∑ α, ((s α p).toNNReal : ℝ) * Real.log (Fintype.card (Θ α)) =
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hyp.weights α p).1]
  rw [bilinear_sum_eq, ← hsum]
  unfold height_evaluation_function
  rw [← U.lv.eq_scaled_up]
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.integral_family_construction
