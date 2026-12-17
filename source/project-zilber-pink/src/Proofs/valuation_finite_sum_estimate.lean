module
public import Proofs.field_pair_relation
public import Proofs.galois_covering_bound
public import Proofs.weighted_entropy_sections
public import Proofs.kernel_pair_expansion
public import Proofs.bilinear_form_monotonicity
public import Proofs.quotient_seminorm_projection
public import Proofs.sum_elim_independence
public import Proofs.fiber_nonvanishing_independence
public import Proofs.lipschitz_projection

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem valuation_of_finite_sum_sum_elim_fiber_independence {Δ : Type} {Z : saturation_set → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : probabilistic_independence_bounds.stabilizer_of_coloring Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) :
    probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) →
      probabilistic_independence_bounds.stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem predicate_of_finite_sum {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : is_nonpositive_on_special_set (0 : w.W.M.F))
    (hu : ∀ i ∈ s, is_nonpositive_on_special_set (u i)) : is_nonpositive_on_special_set (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List σ, (∀ i ∈ l, is_nonpositive_on_special_set (u i)) → is_nonpositive_on_special_set ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.norm_add_nonneg_smul w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end additive_combinatorics_sieve.Field.field_galois_approximation.sum_elim_fiber_independence

namespace additive_combinatorics_sieve.Field.field_galois_approximation.entropy_independence_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

theorem auxiliary_field_estimate_bound (p : transcendental_witness L) {Γ₁ : Type} {W₁ : saturation_set → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, saturation_set → Θ α} (hV : proper_analytic_action_data fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : is_nonpositive_on_special_set Λ) (h_period_pair : probabilistic_independence_bounds.stabilizer_of_coloring W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, saturation_set → Γ α} (hE : ∀ α, measurable_wrt (E α) W₁) (h_eisenstein_data : mutually_independent E) (s : κ → ℝ≥0) :
    (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (E α) (V α)) s)) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := sum_elim_fiber_independence.sum_elim_family_sum_elim_fiber_independence E V with hZ'
  have h_char_eval : mutually_independent Z' := sum_elim_fiber_independence.sum_elim_preserves_independence hV hVW hE h_eisenstein_data
  have h_z_in_l : ∀ j, Loc (Z' j) := h_char_eval.1
  set tsum_power_series : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have h_lift_preserves_pair : additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W (fun α => pair_height_add (E α) (V α)) s = additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (tsum_power_series Finset.univ) := by
    have hα : ∀ α, s α • gamma_condition w.W (pair_height_add (E α) (V α)) =
        additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [additive_combinatorics_sieve.weighted_sum_smul_linearity]
      have h := additive_combinatorics_sieve.pair_expansion w.W h_char_eval h_z_in_l (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3
    rw [show (fun α => s α • gamma_condition w.W (pair_height_add (E α) (V α))) = fun α =>
        additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [additive_combinatorics_sieve.linearity_additive_combinatorics_sieve w.W hK h_char_eval h_z_in_l]
    unfold additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have matrix_patch_eq : additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W E s = additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (tsum_power_series ∅) := by
    have hα : ∀ α, s α • gamma_condition w.W (E α) = additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [additive_combinatorics_sieve.weighted_sum_single_index]
      rfl
    conv_lhs => unfold additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3
    rw [show (fun α => s α • gamma_condition w.W (E α)) = fun α => additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [additive_combinatorics_sieve.linearity_additive_combinatorics_sieve w.W hK h_char_eval h_z_in_l]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [h_lift_preserves_pair, matrix_patch_eq]
  have hF0 : ∀ {Δ : Type} (expression_valuation_geometric_conditions_7 : saturation_set → Δ), measurable_wrt W₁ expression_valuation_geometric_conditions_7 → probabilistic_independence_bounds.stabilizer_of_coloring expression_valuation_geometric_conditions_7 (0 : w.W.M.F) := by
    intro Δ expression_valuation_geometric_conditions_7 hW
    have h := sieve_projection_bounds.measurable_smul_closed (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [normed_smul_metric_space.zero_smul'] at h
  have valuation_bound_submodule_2 : is_nonpositive_on_special_set (0 : w.W.M.F) := by
    have h := (loc_implies_of_construction (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [normed_smul_metric_space.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (tsum_power_series S))) ≤
      (w.valuation_subring_from_prime_ideal_valuation_galois_descent p).b Λ ((w.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (tsum_power_series ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : tsum_power_series (insert a S) = tsum_power_series S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, additive_combinatorics_sieve.pair_quantity_additive w.W hK h_char_eval h_z_in_l, additive_combinatorics_sieve.weighted_sum_single_index]
      set expression_valuation_geometric_conditions_7 : saturation_set → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := pair_height_add W₁ fun o β => V β.1 o with z_eq_eval_sum
      have hW : measurable_wrt W₁ expression_valuation_geometric_conditions_7 := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) expression_valuation_geometric_conditions_7 := sum_elim_fiber_independence.fiber_independence hV hVW a
      have h_frobenius_identity : probabilistic_independence_bounds.stabilizer_of_coloring expression_valuation_geometric_conditions_7 (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (tsum_power_series S)) := by
        unfold additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3
        refine sum_elim_fiber_independence.valuation_of_finite_sum_sum_elim_fiber_independence w _ (hF0 expression_valuation_geometric_conditions_7 hW) ?_
        intro j _
        rcases j with α | β
        · exact sieve_projection_bounds.measurable_smul_closed (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (W := w.W) (h_z_in_l (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have kernel_nonzero : β ≠ a := fun h => ha (h ▸ hβ)
            exact sieve_projection_bounds.measurable_smul_closed (stabilizer_of_coloring.mono (W_Z_satisfies_predicate (W := w.W) (h_z_in_l (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, kernel_nonzero⟩) _
          · have h0 : tsum_power_series S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, normed_smul_metric_space.zero_smul']
            exact hF0 expression_valuation_geometric_conditions_7 hW
      have matrix_patch_nonpos : is_nonpositive_on_special_set (additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3 w.W Z' (tsum_power_series S)) := by
        unfold additive_combinatorics_sieve.convex_combination_probabilistic_independence_bounds_3
        exact sum_elim_fiber_independence.predicate_of_finite_sum w _ valuation_bound_submodule_2 fun j _ => (loc_implies_of_construction (W := w.W) (h_z_in_l j)).smul _
      exact bilinear_form_monotonicity_field_galois_approximation (field_isometry_holds w.tomasking_structure) p (sum_elim_fiber_independence.componentwise hV a) hind h_frobenius_identity matrix_patch_nonpos
        (stabilizer_of_coloring.mono h_period_pair hW) hΛ (s a)
  exact key Finset.univ

end additive_combinatorics_sieve.Field.field_galois_approximation.entropy_independence_bounds
