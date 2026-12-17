module

public import Proofs.lattice_eval_norm_properties
import Proofs.coupling_lipschitz_estimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

open normed_smul_metric_space
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
def step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable (𝒰 : Ultrafilter I) (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_unit_dilation A) ≤ ε
namespace valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation
variable (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N)
theorem ultrafilter_bounded_implies_convergence {x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} (h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) :
    step_function_props fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := ultrafilter_limit_structure.continuous_step_bound_is_cauchy U h
open Classical in
def limit_of_bounded_antitone (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : step_function_structure_entropy_decomposition_determinant N :=
  if h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x then step_function_structure_entropy_decomposition_determinant.of_fintype_sum (fun a => ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b) (U.ultrafilter_bounded_implies_convergence h) else 0
variable {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}
theorem ultrafilter_limit_step_eq_iInf (h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (a : ℝ) : (U.limit_of_bounded_antitone x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  rw [limit_of_bounded_antitone, dite_eq_left h]
private theorem ultrafilter_limit_is_limit (h : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : ultrafilter_limit_structure.limit_structure U x (U.limit_of_bounded_antitone x) := ⟨h, U.ultrafilter_limit_step_eq_iInf h⟩
private theorem limit_of_eventually_constant {z : step_function_structure_entropy_decomposition_determinant N} (h : ultrafilter_limit_structure.limit_structure U x z) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x ∧ U.limit_of_bounded_antitone x = z := ⟨h.membership_implies_cauchy, (U.ultrafilter_limit_is_limit h.membership_implies_cauchy).unique_2 h⟩
theorem ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : U.limit_of_bounded_antitone x = U.limit_of_bounded_antitone y := by
  by_cases hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x
  · exact (U.limit_of_eventually_constant ((U.ultrafilter_limit_is_limit hx).congr h)).2.symm
  · have hy : ¬ step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y := fun hy => hx (ultrafilter_limit_structure.ultrafilter_approximable.congr hy (h.mono fun _ e => e.symm))
    rw [limit_of_bounded_antitone, limit_of_bounded_antitone, dite_eq_right hx, dite_eq_right hy]
theorem inner_product_tendsto (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) :
    Tendsto (fun i => inner_product_form (x i) (y i)) 𝒰 (𝓝 (inner_product_form (U.limit_of_bounded_antitone x) (U.limit_of_bounded_antitone y))) := (U.ultrafilter_limit_is_limit hx).inner_product_tendsto (U.ultrafilter_limit_is_limit hy)
theorem distance_tendsto (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.limit_of_bounded_antitone x) (U.limit_of_bounded_antitone y))) := (U.ultrafilter_limit_is_limit hx).distance_tendsto (U.ultrafilter_limit_is_limit hy)
theorem tendsto_evaluation_at_limit (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : Tendsto (fun i => poly_resultant (x i)) 𝒰 (𝓝 (poly_resultant (U.limit_of_bounded_antitone x))) :=
  (U.ultrafilter_limit_is_limit hx).tendsto_evaluation_at_limit
theorem norm_tendsto (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : Tendsto (fun i => (x i).step_mean) 𝒰 (𝓝 (U.limit_of_bounded_antitone x).step_mean) :=
  (U.ultrafilter_limit_is_limit hx).norm_tendsto
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_monotone_is_lipschitz (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).is_unit_dilation A = x i) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.approximable_implies_cauchy (h : ∀ ε > 0, ∃ y, step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x := ultrafilter_limit_structure.ultrafilter_approximable.approximable_implies_cauchy h
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.bounded_respects {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L' i)} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).C_measure_equals = (x i).C_measure_equals) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x' := ultrafilter_limit_structure.ultrafilter_approximable.bounded_respects hx h
theorem _root_.entropy_decomposition_determinant.step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable.constant_measure_implies_cauchy {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).C_measure_equals = μ) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x := ultrafilter_limit_structure.ultrafilter_approximable.constant_measure_implies_cauchy h
theorem ultrafilter_limit_add (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => x i ⊞₂ y i) ∧ U.limit_of_bounded_antitone (fun i => x i ⊞₂ y i) = U.limit_of_bounded_antitone x ⊞₂ U.limit_of_bounded_antitone y :=
  U.limit_of_eventually_constant ((U.ultrafilter_limit_is_limit hx).box (U.ultrafilter_limit_is_limit hy))
theorem ultralim_smul (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => t i • x i) ∧ U.limit_of_bounded_antitone (fun i => t i • x i) = τ • U.limit_of_bounded_antitone x := U.limit_of_eventually_constant ((U.ultrafilter_limit_is_limit hx).smul ht)
theorem ultrafilter_limit_apply_conv (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => (x i).is_unit_translation (c i)) ∧
      U.limit_of_bounded_antitone (fun i => (x i).is_unit_translation (c i)) = (U.limit_of_bounded_antitone x).is_unit_translation γ := U.limit_of_eventually_constant ((U.ultrafilter_limit_is_limit hx).is_unit_translation hc)
theorem ultraprod_const_map_cls (S : ∀ i, L i) :
    step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S i)) ∧ U.limit_of_bounded_antitone (fun i => step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S i)) = step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U.cls S) :=
  U.limit_of_eventually_constant (.is_unit_of_is_unit_submodule U S)
theorem ultraprod_const_real (c : ℝ) : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 (fun i => (step_function_structure_entropy_decomposition_determinant.const c : step_function_structure_entropy_decomposition_determinant (L i))) ∧
    U.limit_of_bounded_antitone (fun _ => step_function_structure_entropy_decomposition_determinant.const c) = step_function_structure_entropy_decomposition_determinant.const c := U.limit_of_eventually_constant (.const U c)
theorem ultralim_val_commutes (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) (A : ℝ≥0) : U.limit_of_bounded_antitone (fun i => (x i).is_unit_dilation A) = (U.limit_of_bounded_antitone x).is_unit_dilation A :=
  (U.limit_of_eventually_constant ((U.ultrafilter_limit_is_limit hx).is_unit_dilation A)).2
theorem ultraprod_morphism_commutes {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {N' : Type u} [valued_complete_lattice N'] (U' : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (boolean_component_weight : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x) : step_function_structure_entropy_decomposition_determinant.ball_map F hV hT (U.limit_of_bounded_antitone x) = U'.limit_of_bounded_antitone fun i => step_function_structure_entropy_decomposition_determinant.ball_map (f i) (boolean_component_weight i) (ht i) (x i) :=
  (U'.limit_of_eventually_constant ((U.ultrafilter_limit_is_limit hx).ball_map U' f boolean_component_weight ht F hV hT hF)).2.symm
theorem ultraprod_morphism_single_source {L₀ : Type*} [valued_complete_lattice L₀] (f : ∀ i, L₀ →o L i) (boolean_component_weight : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : step_function_structure_entropy_decomposition_determinant L₀) :
    step_function_structure_entropy_decomposition_determinant.ball_map F hV hT z = U.limit_of_bounded_antitone fun i => step_function_structure_entropy_decomposition_determinant.ball_map (f i) (boolean_component_weight i) (ht i) z :=
  (U.limit_of_eventually_constant (.ultrafilter_limit_map_single f boolean_component_weight ht F hV hT hF z)).2.symm
theorem exists_g_matching_F_H (C : ℝ) (_h : ∀ i, top_val (L i) ≤ C) : ∃ lim : (∀ i, step_function_structure_entropy_decomposition_determinant (L i)) → step_function_structure_entropy_decomposition_determinant N,
    ∀ x y, (∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_unit_dilation A) ≤ ε ∧ dist (y i) ((y i).is_unit_dilation A) ≤ ε) →
      inner_product_form (lim x) (lim y) = ultrafilter_limit_ennreal 𝒰 (fun i => inner_product_form (x i) (y i)) ∧ lim (fun i => x i ⊞₂ y i) = lim x ⊞₂ lim y ∧
      ∀ a, (lim x).step a = ⨅ b ∈ Set.Iio a, U.cls fun i => (x i).step b := by
  refine ⟨U.limit_of_bounded_antitone, fun x y h => ?_⟩
  have hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.1
  have hy : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 y := fun ε hε => (h ε hε).imp fun _ e => e.mono fun _ e => e.2
  exact ⟨(ultrafilter_val_eq_of_equiv (U.inner_product_tendsto hx hy)).symm, (U.ultrafilter_limit_add hx hy).2, U.ultrafilter_limit_step_eq_iInf hx⟩
end valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation

end entropy_decomposition_determinant
