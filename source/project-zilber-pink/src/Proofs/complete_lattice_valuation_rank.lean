module
public import Proofs.approximable_lattice
import Proofs.lattice_valuation_conv
import Proofs.modular_lattice_metric_2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace transfer_structure_embedding_tower_proportionality
theorem exists_isLUB_2 (S : Set (transfer_structure_embedding_tower_proportionality Λ M)) : ∃ b, IsLUB S b := cauchy_approximation_convergence.submodule_set_has_lub S
instance : SupSet (transfer_structure_embedding_tower_proportionality Λ M) := ⟨fun S => (exists_isLUB_2 S).choose⟩
instance : CompleteLattice (transfer_structure_embedding_tower_proportionality Λ M) := completeLatticeOfSup _ fun S => (exists_isLUB_2 S).choose_spec
theorem measure_modular_identity (x y : transfer_structure_embedding_tower_proportionality Λ M) : rank_in_subset (x ⊔ y) + rank_in_subset (x ⊓ y) = rank_in_subset x + rank_in_subset y :=
  cauchy_approximation_convergence.measure_modular_identity isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem rank_strictly_monotone : StrictMono (rank_in_subset : transfer_structure_embedding_tower_proportionality Λ M → ℝ) := cauchy_approximation_convergence.rank_strictly_monotone
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem analytic_function_degree_monotone (a : ℕ → transfer_structure_embedding_tower_proportionality Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => rank_in_subset (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rank_in_subset (a n)) atTop (𝓝 (rank_in_subset b)) := cauchy_approximation_convergence.analytic_function_degree_monotone a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem antitone_seq_has_inf_and_converges (a : ℕ → transfer_structure_embedding_tower_proportionality Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => rank_in_subset (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rank_in_subset (a n)) atTop (𝓝 (rank_in_subset b)) := cauchy_approximation_convergence.antitone_seq_has_inf_and_converges a h
private theorem bot_eval_is_bot_complete_lattice_valuation_rank_3 (s : OnePoint K) : (⊥ : transfer_structure_embedding_tower_proportionality Λ M).1 s = ⊥ :=
  le_antisymm (@bot_le (transfer_structure_embedding_tower_proportionality Λ M) _ _ ⟨fun _ => ⊥, cauchy_approximation_convergence.const_sub_is_bounded ⊥⟩ s) bot_le
theorem bot_val_is_zero : rank_in_subset (⊥ : transfer_structure_embedding_tower_proportionality Λ M) = 0 :=
  (congrArg finite_strict_complete_distance.theta_log_map (bot_eval_is_bot_complete_lattice_valuation_rank_3 _)).trans (valued_complete_lattice.val_bot (L := M.Sub Unit))
instance : valued_complete_lattice (transfer_structure_embedding_tower_proportionality Λ M) where
  val := rank_in_subset
  val_add_modular := measure_modular_identity
  strict := rank_strictly_monotone
  up := analytic_function_degree_monotone
  down := antitone_seq_has_inf_and_converges
  val_bot := bot_val_is_zero

theorem elem_val_eq (s : OnePoint K) (x : transfer_structure_embedding_tower_proportionality Λ M) : val (x.1 s) = val x := cauchy_approximation_convergence.elem_val_eq x s
theorem top_eval_is_top_complete_lattice_valuation_rank_3 (s : OnePoint K) : (⊤ : transfer_structure_embedding_tower_proportionality Λ M).1 s = ⊤ :=
  le_antisymm le_top (@le_top (transfer_structure_embedding_tower_proportionality Λ M) _ _ ⟨fun _ => ⊤, cauchy_approximation_convergence.const_sub_is_bounded ⊤⟩ s)
theorem bot_eval_is_bot_v2 (s : OnePoint K) : (⊥ : transfer_structure_embedding_tower_proportionality Λ M).1 s = ⊥ := bot_eval_is_bot_complete_lattice_valuation_rank_3 s
theorem val_eq_M_val : lift_sum_formula (transfer_structure_embedding_tower_proportionality Λ M) = M.lift_sum_formula := congrArg finite_strict_complete_distance.theta_log_map (top_eval_is_top_complete_lattice_valuation_rank_3 OnePoint.infty)
def ev (s : OnePoint K) : transfer_structure_embedding_tower_proportionality Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem inf_tendsto (x y : transfer_structure_embedding_tower_proportionality Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  cauchy_approximation_convergence.cofinite_tendsto_val (cauchy_approximation_convergence.glb_implies_approximate_meet isGLB_pair)
theorem sup_dist_char_pointwise (x y : transfer_structure_embedding_tower_proportionality Λ M) (ε : ℝ) : valued_lattice.D1_lt_d x y ≤ ε ↔ ∀ s, valued_lattice.D1_lt_d (x.1 s) (y.1 s) ≤ ε :=
  by
  have e s : valued_lattice.D1_lt_d (x.1 s) (y.1 s) = val x + val y - 2 * val (x.1 s ⊓ y.1 s) := by
    rw [valued_lattice.formula_modular_lattice_metric, elem_val_eq, elem_val_eq]
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  simp only [valued_lattice.formula_modular_lattice_metric x, e]
  refine ⟨fun h s => ?_, fun h => le_of_tendsto (((inf_tendsto x y).const_mul 2).const_sub _) (.of_forall h)⟩
  have := valued_lattice.val_monotone_modular_lattice_metric_4 (le_inf ((inf_le_left : x ⊓ y ≤ x) s) ((inf_le_right : x ⊓ y ≤ y) s))
  rw [elem_val_eq] at this
  linarith
theorem gen_val_equals_val (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : val (gen Λ f 𝔟 h) = 𝔟.rank_in_subset :=
  cauchy_approximation_convergence.at_val_eq_cauchy_approximation_convergence_3 (Λ := Λ) 𝔟 f OnePoint.infty
theorem gen_preserves_meet (f : ℕ) {𝔟 approx_extension : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    gen Λ f (𝔟.good_map_inter approx_extension) (h.good_map_inter h') = gen Λ f 𝔟 h ⊓ gen Λ f approx_extension h' :=
  (cauchy_approximation_convergence.approximate_meet_implies_glb (x := gen Λ f 𝔟 h) (y := gen Λ f approx_extension h') (m := gen Λ f _ (h.good_map_inter h'))
    (cauchy_approximation_convergence.meet_tendsto_zero h h' f)).unique isGLB_pair
theorem gen_preserves_join (f : ℕ) {𝔟 approx_extension : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension.bdd_above_condition) :
    gen Λ f (𝔟.min_add_x approx_extension) (h.min_add_x h') = gen Λ f 𝔟 h ⊔ gen Λ f approx_extension h' :=
  (cauchy_approximation_convergence.approximate_join_implies_lub (x := gen Λ f 𝔟 h) (y := gen Λ f approx_extension h') (j := gen Λ f _ (h.min_add_x h'))
    (cauchy_approximation_convergence.join_tendsto_zero h h' f)).unique isLUB_pair
set_option linter.unusedSectionVars false in
theorem gen_succ_pull_eq_gen_complete_lattice_valuation_rank_3 (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pull_scales_by_q Λ).2.1.2 h) = gen Λ f 𝔟 h :=
      Subtype.ext (cauchy_approximation_convergence.pull_at_shifted_index 𝔟 f)
set_option linter.unusedSectionVars false in
theorem const_sub_is_bounded (S : M.Sub Unit) : approximable_matrix_step_filtration_foundations Λ fun _ => S := cauchy_approximation_convergence.const_sub_is_bounded S
def ring_hom_agreement_on_vanishing_elements (Λ : chain_threshold_structure K) (S : M.Sub Unit) : transfer_structure_embedding_tower_proportionality Λ M := ⟨_, const_sub_is_bounded S⟩
theorem preserves_meet (S T : M.Sub Unit) : ring_hom_agreement_on_vanishing_elements Λ (S ⊓ T) = ring_hom_agreement_on_vanishing_elements Λ S ⊓ ring_hom_agreement_on_vanishing_elements Λ T :=
  (cauchy_approximation_convergence.approximate_meet_implies_glb (x := ring_hom_agreement_on_vanishing_elements Λ S) (y := ring_hom_agreement_on_vanishing_elements Λ T) (m := ring_hom_agreement_on_vanishing_elements Λ (S ⊓ T))
    (tendsto_const_nhds.congr fun _ => (valued_lattice.dist_self_eq_zero_modular_lattice_metric _).symm)).unique isGLB_pair
theorem preserves_join_complete_lattice_valuation_rank (S T : M.Sub Unit) : ring_hom_agreement_on_vanishing_elements Λ (S ⊔ T) = ring_hom_agreement_on_vanishing_elements Λ S ⊔ ring_hom_agreement_on_vanishing_elements Λ T :=
  (cauchy_approximation_convergence.approximate_join_implies_lub (x := ring_hom_agreement_on_vanishing_elements Λ S) (y := ring_hom_agreement_on_vanishing_elements Λ T) (j := ring_hom_agreement_on_vanishing_elements Λ (S ⊔ T))
    (tendsto_const_nhds.congr fun _ => (valued_lattice.dist_self_eq_zero_modular_lattice_metric _).symm)).unique isLUB_pair
theorem map_sub_top_eq_top : ring_hom_agreement_on_vanishing_elements Λ (⊤ : M.Sub Unit) = ⊤ := le_antisymm le_top fun _ => le_top
theorem map_sub_bot_eq_bot : ring_hom_agreement_on_vanishing_elements Λ (⊥ : M.Sub Unit) = ⊥ := le_antisymm (fun _ => bot_le) bot_le
def unit_submodule_bounded_lattice_hom (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) : BoundedLatticeHom (M.Sub Unit) (transfer_structure_embedding_tower_proportionality Λ M) where
  toFun := ring_hom_agreement_on_vanishing_elements Λ
  map_sup' := preserves_join_complete_lattice_valuation_rank
  map_inf' := preserves_meet
  map_top' := map_sub_top_eq_top
  map_bot' := map_sub_bot_eq_bot

theorem le_of_rel_tendsto_zero {x y : transfer_structure_embedding_tower_proportionality Λ M} (h : Tendsto (fun s => valued_lattice.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := cauchy_approximation_convergence.le_of_rel_tendsto_zero h fun _ => le_rfl
theorem exists_lifting_for {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : transfer_structure_embedding_tower_proportionality Λ M, ∀ᶠ s in cofinite, valued_lattice.D1_lt_d (c.1 s) (g s) ≤ ε) :
    ∃ c : transfer_structure_embedding_tower_proportionality Λ M, Tendsto (fun s => valued_lattice.D1_lt_d (c.1 s) (g s)) cofinite (𝓝 0) :=
  cauchy_approximation_convergence.exists_lifting_for h
theorem common_generator_approximation (x y : transfer_structure_embedding_tower_proportionality Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    valued_lattice.D1_lt_d x (gen Λ f 𝔞 ha) ≤ ε ∧ valued_lattice.D1_lt_d y (gen Λ f 𝔟 hb) ≤ ε :=
  let ⟨f, 𝔞, 𝔟, ha, hb⟩ := cauchy_approximation_convergence.approx_common_step x y hε
  ⟨f, 𝔞, 𝔟, ha.1, hb.1, (sup_dist_char_pointwise _ _ _).2 ha.2, (sup_dist_char_pointwise _ _ _).2 hb.2⟩

end transfer_structure_embedding_tower_proportionality
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
