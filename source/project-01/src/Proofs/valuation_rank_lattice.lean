module

public import Proofs.approximable_basis_lattice
import Proofs.cauchy_approximation_convergence
import Proofs.lattice_val_pair_ineq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] [Infinite K] {Λ : chain_threshold_structure K} {M : finite_strict_complete_distance.{0} K}

namespace iteration_data
theorem exists_isLUB_2 (S : Set (iteration_data Λ M)) : ∃ b, IsLUB S b := cauchy_approximation_convergence.exists_lub_of_set S
instance : SupSet (iteration_data Λ M) := ⟨fun S => (exists_isLUB_2 S).choose⟩
instance : CompleteLattice (iteration_data Λ M) := completeLatticeOfSup _ fun S => (exists_isLUB_2 S).choose_spec
theorem rank_modular_law_complete_lattice_valuation_rank (x y : iteration_data Λ M) : rank_in_subset (x ⊔ y) + rank_in_subset (x ⊓ y) = rank_in_subset x + rank_in_subset y :=
  cauchy_approximation_convergence.rank_modular_law_complete_lattice_valuation_rank isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem rank_strictly_monotone : StrictMono (rank_in_subset : iteration_data Λ M → ℝ) := cauchy_approximation_convergence.rank_strictly_monotone
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem monotone_seq_has_limit_complete_lattice_valuation_rank (a : ℕ → iteration_data Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => rank_in_subset (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rank_in_subset (a n)) atTop (𝓝 (rank_in_subset b)) := cauchy_approximation_convergence.monotone_seq_has_limit_complete_lattice_valuation_rank a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem antitone_seq_has_limit_complete_lattice_valuation_rank (a : ℕ → iteration_data Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => rank_in_subset (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rank_in_subset (a n)) atTop (𝓝 (rank_in_subset b)) := cauchy_approximation_convergence.antitone_seq_has_limit_complete_lattice_valuation_rank a h
private theorem bot_eval_is_bot_complete_lattice_valuation_rank_2 (s : OnePoint K) : (⊥ : iteration_data Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le : (⊥ : iteration_data Λ M) ≤ ⟨_, cauchy_approximation_convergence.unit_submodule_is_le_all ⊥⟩) s)
theorem bottom_submodule_card_is_zero : rank_in_subset (⊥ : iteration_data Λ M) = 0 := by rw [rank_in_subset, bot_eval_is_bot_complete_lattice_valuation_rank_2, finite_strict_complete_distance.val_bot_eq_zero_matroid_filtration_valuation]
instance : valued_complete_lattice (iteration_data Λ M) where
  val := rank_in_subset
  val_add_lattice := rank_modular_law_complete_lattice_valuation_rank
  strict := rank_strictly_monotone
  up := monotone_seq_has_limit_complete_lattice_valuation_rank
  down := antitone_seq_has_limit_complete_lattice_valuation_rank
  val_bot := bottom_submodule_card_is_zero

theorem x1_val_eq (s : OnePoint K) (x : iteration_data Λ M) : val (x.1 s) = val x := cauchy_approximation_convergence.x1_val_eq x s
theorem top_eval_is_top_complete_lattice_valuation_rank_2 (s : OnePoint K) : (⊤ : iteration_data Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := iteration_data Λ M) (a := ⟨_, cauchy_approximation_convergence.unit_submodule_is_le_all ⊤⟩) s)
theorem bot_eval_is_bot_v2 (s : OnePoint K) : (⊥ : iteration_data Λ M).1 s = ⊥ := bot_eval_is_bot_complete_lattice_valuation_rank_2 s
theorem val_eq_M_val : top_val (iteration_data Λ M) = M.top_val := congrArg finite_strict_complete_distance.r_log_bound (top_eval_is_top_complete_lattice_valuation_rank_2 OnePoint.infty)
def ev (s : OnePoint K) : iteration_data Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_inf_of_pair (x y : iteration_data Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  cauchy_approximation_convergence.distance_tendsto_val (cauchy_approximation_convergence.glb_pair_implies_tendsto_zero isGLB_pair)
theorem dist_le_iff_pointwise (x y : iteration_data Λ M) (ε : ℝ) : valued_lattice.discr_abs_ge_one x y ≤ ε ↔ ∀ s, valued_lattice.discr_abs_ge_one (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (valued_lattice.sub_map_distance_le (ev s).monotone (x1_val_eq s) x y).trans h, fun h => ?_⟩
  simp only [valued_lattice.val_pair_formula, x1_val_eq] at h ⊢
  exact le_of_tendsto' (((tendsto_inf_of_pair x y).const_mul 2).const_sub (val x + val y)) h
theorem gen_val_eq_basis_val (f : ℕ) (𝔟 : integral_element_structure M) (h : 𝔟.bdd_above_condition) : val (gen Λ f 𝔟 h) = 𝔟.rank_in_subset := cauchy_approximation_convergence.at_val_eq_cauchy_approximation_convergence_2 𝔟 f _
theorem gen_inf_distributes (f : ℕ) {𝔟 approx_extension_2 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension_2.bdd_above_condition) :
    gen Λ f (𝔟.combine_x approx_extension_2) (h.combine_x h') = gen Λ f 𝔟 h ⊓ gen Λ f approx_extension_2 h' :=
  IsGLB.unique (cauchy_approximation_convergence.meet_approx_is_glb (x := gen Λ f 𝔟 h) (y := gen Λ f approx_extension_2 h') (cauchy_approximation_convergence.meet_approx_tendsto_zero h h' f)) isGLB_pair
theorem gen_sup_distributes (f : ℕ) {𝔟 approx_extension_2 : integral_element_structure M} (h : 𝔟.bdd_above_condition) (h' : approx_extension_2.bdd_above_condition) :
    gen Λ f (𝔟.merge_two_families approx_extension_2) (h.merge_two_families h') = gen Λ f 𝔟 h ⊔ gen Λ f approx_extension_2 h' :=
  IsLUB.unique (cauchy_approximation_convergence.tendsto_zero_implies_lub_pair (x := gen Λ f 𝔟 h) (y := gen Λ f approx_extension_2 h') (cauchy_approximation_convergence.join_approx_tendsto_zero h h' f)) isLUB_pair
set_option linter.unusedSectionVars false in
theorem pull_preserves_algebra_map_witt_vector_filtration_main (f : ℕ) {𝔟 : integral_element_structure M} (h : 𝔟.bdd_above_condition) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pull_scales Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (cauchy_approximation_convergence.pull_at_succ_eq_at 𝔟 f)
set_option linter.unusedSectionVars false in
theorem unit_submodule_is_le_all (S : M.Sub Unit) : approximable_matrix_step_filtration_foundations Λ fun _ => S := cauchy_approximation_convergence.unit_submodule_is_le_all S
def const_nat_is_pred (Λ : chain_threshold_structure K) (S : M.Sub Unit) : iteration_data Λ M := ⟨_, unit_submodule_is_le_all S⟩
theorem unit_submodule_map_inf (S T : M.Sub Unit) : const_nat_is_pred Λ (S ⊓ T) = const_nat_is_pred Λ S ⊓ const_nat_is_pred Λ T :=
  (cauchy_approximation_convergence.meet_approx_is_glb (by simp [const_nat_is_pred, valued_lattice.dist_self_eq_zero_modular_lattice_metric])).unique isGLB_pair
theorem unit_submodule_map_sup (S T : M.Sub Unit) : const_nat_is_pred Λ (S ⊔ T) = const_nat_is_pred Λ S ⊔ const_nat_is_pred Λ T :=
  (cauchy_approximation_convergence.tendsto_zero_implies_lub_pair (by simp [const_nat_is_pred, valued_lattice.dist_self_eq_zero_modular_lattice_metric])).unique isLUB_pair
theorem unit_submodule_map_top : const_nat_is_pred Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (top_eval_is_top_complete_lattice_valuation_rank_2 s).symm
theorem unit_submodule_map_bot : const_nat_is_pred Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (bot_eval_is_bot_v2 s).symm
def unit_submodule_bounded_lattice_hom (Λ : chain_threshold_structure K) (M : finite_strict_complete_distance.{0} K) : BoundedLatticeHom (M.Sub Unit) (iteration_data Λ M) where
  toFun := const_nat_is_pred Λ
  map_sup' := unit_submodule_map_sup
  map_inf' := unit_submodule_map_inf
  map_top' := unit_submodule_map_top
  map_bot' := unit_submodule_map_bot

theorem rel_squeeze {x y : iteration_data Λ M} (h : Tendsto (fun s => valued_lattice.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := cauchy_approximation_convergence.rel_squeeze h fun _ => le_rfl
theorem surj_units_and_elements {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : iteration_data Λ M, ∀ᶠ s in cofinite, valued_lattice.discr_abs_ge_one (c.1 s) (g s) ≤ ε) :
    ∃ c : iteration_data Λ M, Tendsto (fun s => valued_lattice.discr_abs_ge_one (c.1 s) (g s)) cofinite (𝓝 0) := cauchy_approximation_convergence.surj_units_and_elements h
theorem exists_gen_approximation (x y : iteration_data Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    valued_lattice.discr_abs_ge_one x (gen Λ f 𝔞 ha) ≤ ε ∧ valued_lattice.discr_abs_ge_one y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := cauchy_approximation_convergence.common_approximation_index x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (dist_le_iff_pointwise ..).2 ha.2, (dist_le_iff_pointwise ..).2 hb.2⟩

end iteration_data
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
