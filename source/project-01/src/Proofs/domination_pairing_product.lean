module

public import Proofs.lift_measure_construction
import Proofs.measurable_independence

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open normed_smul_metric_space probabilistic_independence_bounds renaming_stabilizer_and_projections
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def computable_binary_composition_computable_function_closure_5 (x : (product_finite_type → Γ) → W.M.F) (y : (product_finite_type → Δ) → W.M.F) (E : product_finite_type → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem swap_pairing_independence {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : product_finite_type → Γ} {B : product_finite_type → Δ} {A' : product_finite_type → Γ'} {B' : product_finite_type → Δ'}
    (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) (computable_pair_computable_function_closure_5_2 A' B'))) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A A') (computable_pair_computable_function_closure_5_2 B B')) := h.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (product_finite_type → Γ) → W.M.F} {y y' : (product_finite_type → Δ) → W.M.F}
theorem product_mmf_equivalence_preservation (hx : Eqv x) (hy : Eqv y) : Eqv (computable_binary_composition_computable_function_closure_5 x y) := fun g E hE => by
  have u : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [computable_binary_composition_computable_function_closure_5, smul_add_2, hx g _ u.computable_fst_computable_function_closure_5, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem almost_leq_limit {xs : ℕ → (product_finite_type → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, proper_analytic_action_data E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, proper_analytic_action_data L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (infop_continuous.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.indep_pair_add_translation id).computable_fst_computable_function_closure_5) ((box E hE.computable_fst_computable_function_closure_5).congr fun n => (h n E E' hE).symm)
theorem le_scaling_cancellation {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem le_agreement_substitution {x'' : (product_finite_type → Γ) → W.M.F} (h : Le x x') (e : ∀ E, proper_analytic_action_data E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem le_reindexing_forward (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (e.toEquiv.prodCongr e.toEquiv)))
theorem le_reindexing_backward (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using le_reindexing_forward e.symm h
end Limits

variable [W.IsDense]
theorem product_mmf_of_independent_marginals (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) {A : product_finite_type → Γ} {B : product_finite_type → Δ} (u : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A B)) : is_nonpositive_on_special_set (x A ⊞₂ y B) :=
  (norm_and_null_independent_shift u.indep_pair_indep (hx.phi_satisfies_property _ u.computable_fst_computable_function_closure_5) (hx.eqv.holds_operator_norm_indicator_properties u.computable_fst_computable_function_closure_5) (hy.eqv.holds_operator_norm_indicator_properties u.snd)).2 (hy.phi_satisfies_property _ u.snd)
theorem product_mmf_satisfies (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) : eqv_and_measurable_structure (computable_binary_composition_computable_function_closure_5 x y) :=
  ⟨product_mmf_equivalence_preservation hx.eqv hy.eqv, fun E hE => product_mmf_of_independent_marginals hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem product_mmf_bilinear_exchange_law (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : Eqv y') {A A' : product_finite_type → Γ} {B B' : product_finite_type → Δ}
    (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) (computable_pair_computable_function_closure_5_2 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  exact (pythagorean_independent_families ind (hx.phi_satisfies_property _ u.computable_fst_computable_function_closure_5) (hy.phi_satisfies_property _ u.snd) (product_mmf_of_independent_marginals hx hy u)
    ((hx.eqv.holds_operator_norm_indicator_properties u.computable_fst_computable_function_closure_5).mono (relation_left_projection A B)) ((hy.eqv.holds_operator_norm_indicator_properties u.snd).mono (relation_right_projection A B))
    ((hx'.holds_operator_norm_indicator_properties u'.computable_fst_computable_function_closure_5).mono (relation_left_projection A' B')) ((hy'.holds_operator_norm_indicator_properties u'.snd).mono (relation_right_projection A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem product_mmf_monotone (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (computable_binary_composition_computable_function_closure_5 x y) (computable_binary_composition_computable_function_closure_5 x' y') := fun E E' hE => by
  have cross := swap_pairing_independence (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (product_mmf_bilinear_exchange_law hx hy hx' hy' (hE.indep_pair_add_translation id)).trans (.trans ?_ (product_mmf_bilinear_exchange_law hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.computable_fst_computable_function_closure_5) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem product_mmf_marginal_projection (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : eqv_and_measurable_structure y') {A A' : product_finite_type → Γ} {B B' : product_finite_type → Δ}
    (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A B) (computable_pair_computable_function_closure_5_2 A' B'))) :
    proj_onto_config_range (computable_pair_computable_function_closure_5_2 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := swap_pairing_independence h
  have fix : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 A A') (x A ⊞₂ x' A') := (product_mmf_equivalence_preservation hx.eqv hx').holds_operator_norm_indicator_properties cross.computable_fst_computable_function_closure_5
  have fix' : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 B B') (y B ⊞₂ y' B') := (product_mmf_equivalence_preservation hy.eqv hy'.eqv).holds_operator_norm_indicator_properties cross.snd
  rw [product_mmf_bilinear_exchange_law hx hy hx' hy'.eqv h, add2_comm,
    proj_add_independent_right cross.indep_pair_indep.symm (measurable_self _) (product_mmf_of_independent_marginals hy hy' cross.snd) fix' fix]
  exact katet_metric_space.proj_of_mem_eq_self ((config_range_nonempty_closed _).1.cone_is_star_convex (config_range_nonempty_closed _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem marginal_shift_invariance (A A' : product_finite_type → Γ) (u : W.M.F) : proj_onto_config_range (computable_pair_computable_function_closure_5_2 (fun ω => A ω + A' ω) A') u = proj_onto_config_range (computable_pair_computable_function_closure_5_2 A A') u :=
  barycenter_well_defined (relation_composition_right (fun c : Γ × Γ => (c.1 + c.2, c.2)) (computable_pair_computable_function_closure_5_2 A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem rpow_le_iff_le (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) (hx' : Eqv x') (hy' : eqv_and_measurable_structure y') (h : Le (computable_binary_composition_computable_function_closure_5 x y) (computable_binary_composition_computable_function_closure_5 x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := integer_module_rank_bound (Δ × Δ) hA.1
  have all : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A fun ω => (B ω).1) (computable_pair_computable_function_closure_5_2 A' fun ω => (B ω).2)) :=
    swap_pairing_independence (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨hA, (hB :), ind.symm⟩ : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 A A') B))
  have indicator_weighted_sum_circuit_complexity_encoding : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (computable_pair_computable_function_closure_5_2 (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (computable_pair_computable_function_closure_5_2 A' fun ω => (B ω).2)) :=
    all.indep_pair_add_translation id
  rw [← product_mmf_marginal_projection hx hy hx' hy' all, ← product_mmf_marginal_projection hx hy hx' hy' indicator_weighted_sum_circuit_complexity_encoding, marginal_shift_invariance]
  have fixed := h _ _ all
  exact congrArg (proj_onto_config_range (computable_pair_computable_function_closure_5_2 A A')) fixed

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
