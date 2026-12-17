module
public import Proofs.height_evaluation
public import Proofs.bilinear_form_log_bound
public import Proofs.zmod_lift_equidistribution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem preserved_under_sum_sum_preservation_properties_2 (w : main_construction_data_additive_combinatorics_sieve L) {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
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

theorem preserved_under_sum_sum_preservation_properties_3 (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : saturation_set → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (hu : ∀ i ∈ s, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) : probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  intro g hg
  rw [smul_finite_sum]
  unfold span_of_finset_pairwise
  congr 1
  exact List.map_congr_left fun i hi => hu i (Finset.mem_toList.1 hi) g hg

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.sum_preservation_properties

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_construction_result_main_construction_bounds {c c₂ cF : ℕ} (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ)
    (hC : tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s) (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps) (p : transcendental_witness L) :
    letI := U.lv.h_lv_instance
    height_evaluation_function w J X V U.lv.pure_shimura_bounds_composite_structure s p ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (weighted_morphism_construction w p X fun α => (s α p).toNNReal)) +
        ∑ α, s α p * Real.log (Fintype.card (Θ α)) := by
  letI := U.lv.h_lv_instance
  have hu := indep_pair_iff_probabilistic_independence_bounds_3.mp U.lv.proper_action_data_2
  have hW := indep_pi_iff.mp hu.1
  have h_sum_elim_eq : ∀ γ, measurable_wrt (U.lv.doubly_stoch_matrix_field γ) (fun o γ' => U.lv.doubly_stoch_matrix_field γ' o) := fun γ o o' h => congrFun h γ
  have hΛ : is_nonpositive_on_special_set (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) :=
    sum_preservation_properties.preserved_under_sum_sum_preservation_properties_2 w _ fun γ _ => U.lv.Λ.valid_implies_well_formed γ _ (hW.1 γ)
  have h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring (fun o γ' => U.lv.doubly_stoch_matrix_field γ' o) (U.lv.Λ.scaled_y0 U.lv.doubly_stoch_matrix_field) :=
    sum_preservation_properties.preserved_under_sum_sum_preservation_properties_3 w _ fun γ _ => (U.lv.Λ.fix γ _ (hW.1 γ)).mono (h_sum_elim_eq γ)
  have hE : ∀ α, measurable_wrt (fun o => p.1.ι (w.twisted_module_map 1 (X α) o)) (fun o γ' => U.lv.doubly_stoch_matrix_field γ' o) := by
    intro α o o' h
    have h1 : X α o = X α o' := by
      have h2 : U.lv.doubly_stoch_matrix_field (Sum.inl α) o = U.lv.doubly_stoch_matrix_field (Sum.inl α) o' := congrFun h (Sum.inl α)
      rwa [U.lv.left_inl_eq] at h2
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have h_eisenstein_data : mutually_independent (fun α o => p.1.ι (w.twisted_module_map 1 (X α) o)) := by
    refine additive_combinatorics_sieve.mutually_independent.equidistribution_transfer_additive_combinatorics_sieve (indep_pi_iff.mp hC.equiv_extension_preserves_injectivity).2 fun α o o' h => ?_
    have h1 : X α o = X α o' := congrArg Prod.fst h
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have key := main_construction_data_additive_combinatorics_sieve.field_bilinear_form_bound w p hu.1.1 hu.2.1 hu.2.2.symm hΛ h_period_pair hE h_eisenstein_data (fun α => (s α p).toNNReal)
  have hs : ∀ α, ((s α p).toNNReal : ℝ) = s α p := fun α => Real.coe_toNNReal _ (hC.weights α p).1
  simp only [hs] at key
  unfold height_evaluation_function weighted_morphism_construction
  rw [← U.lv.eq_scaled_up]
  exact key

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.main_construction_bounds
