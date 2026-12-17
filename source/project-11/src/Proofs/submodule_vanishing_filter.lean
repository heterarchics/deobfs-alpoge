module

public import Proofs.matrix_prime_defect
import Proofs.finite_set_lattice_ops
import Proofs.block_matrix_injectivity
import Proofs.modular_lattice_step_metric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace adelic_structure
variable {A : adelic_structure} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_in_step_set (A : adelic_structure) : (⊤ : A.M.Sub Unit) ∈ A.step_family := A.toadmissible_structure_entropy_decomposition_determinant.top_in_step_set
theorem bot_in_step_set (A : adelic_structure) : (⊥ : A.M.Sub Unit) ∈ A.step_family := A.toadmissible_structure_entropy_decomposition_determinant.bot_in_step_set
theorem filter_implies_vanishing {U : A.M.Sub Unit} (h : U ∈ A.step_family) : A.sub_module_closure_inductive U := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.gen h
theorem bot_vanishing : A.sub_module_closure_inductive (⊥ : A.M.Sub ι) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot ι
theorem top_vanishing : A.sub_module_closure_inductive (⊤ : A.M.Sub ι) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top ι
theorem vanishing_inter {S S' : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊓ S') := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.inf h h'
theorem vanishing_sup {S S' : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊔ S') := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.sup h h'
theorem vanishing_map_forward (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (S.map t : A.M.Sub κ) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.map t h
theorem vanishing_map_backward (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (S.reindex_T t : A.M.Sub ι) :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.comap t h
theorem vanishing_integer_map (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (psi_bot_comap t S) :=
  vanishing_inter h (vanishing_map_backward _ bot_vanishing)
theorem vanishing_product {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (sub_equiv_congr S S') :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_sum h h'
theorem vanishing_finite_family {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.sub_module_closure_inductive (S j)) :
    A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S : A.M.Sub (ι × J)) := matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.Sub_prod h
theorem generic_iInf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.sub_module_closure_inductive (S j)) : A.sub_module_closure_inductive (⨅ j, S j) :=
  finite_strict_complete_distance.inf_of_finite_set_preserves_property (Set.finite_range _) (Set.forall_mem_range.2 h)
theorem vanishing_pi_subunit {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) : A.sub_module_closure_inductive (matrix_step_filtration_foundations.singletons_iInf U) :=
  generic_iInf fun j => vanishing_map_backward _ (h j)
theorem act_preserves (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive ((A.act.hom g).app ι S) := h.base_tag_true g

theorem induction_principle_submodule_elimination_and_entropy {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.step_family, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ), A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      P ι S → P κ S' → P (ι ⊕ κ) (sub_equiv_congr S S'))
    (dg_deg_bot_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι), A.sub_module_closure_inductive S → P ι S → P κ (bounded_equiv e S))
    (h_zero_locus_prop : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.sub_module_closure_inductive S →
      Function.Injective g.mulVec → P ι S → P κ (mapped_sub g S))
    (h_k_g_snd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.sub_module_closure_inductive S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (invariant_x S))
    {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : P ι S := by
  have closed : submodule_property_class fun ι _ (S : A.M.Sub ι) => A.sub_module_closure_inductive S ∧ P ι S :=
    { top := ⟨top_vanishing, step ⊤ A.top_in_step_set⟩
      sum := fun h h' => ⟨vanishing_product h.1 h'.1, hsum _ _ h.1 h'.1 h.2 h'.2⟩
      perm := fun e _ h => ⟨vanishing_map_forward _ h.1, dg_deg_bot_eq e _ h.1 h.2⟩
      mapped_sub := fun g _ hg h => ⟨vanishing_map_forward _ h.1, h_zero_locus_prop g _ h.1 hg h.2⟩
      flat := fun h => ⟨vanishing_map_backward _ h.1, (h_k_g_snd _ h.1 h.2).1⟩
      invariant_x := fun h => ⟨vanishing_map_forward _ h.1, (h_k_g_snd _ h.1 h.2).2⟩ }
  exact (closed.span_from_unit_satisfies_Q (fun U hU => ⟨filter_implies_vanishing hU, step U hU⟩) h).2

variable {y z : A.M.F}
theorem finite_step_range_condition.is_unit_of_finite_step_cover {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.sub_module_closure_inductive S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.finite_step_range_condition y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ top_vanishing, e ▸ bot_vanishing, hs _ e]
theorem finite_step_range_condition.is_unit_step_domination (hz : A.finite_step_range_condition z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.finite_step_range_condition y :=
  finite_step_range_condition.is_unit_of_finite_step_cover hz.1 (Set.forall_mem_range.2 hz.2) h
theorem finite_step_range_condition.zero_2 : A.finite_step_range_condition 0 :=
  finite_step_range_condition.is_unit_of_finite_step_cover Set.finite_empty (by simp) fun a => by rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.ite_one_zero {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) :=
  finite_step_range_condition.is_unit_of_finite_step_cover (Set.finite_singleton S) (by simpa using h) fun a => by rw [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.smul (h : A.finite_step_range_condition y) (ξ : ℝ≥0) : A.finite_step_range_condition (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul']; exact finite_step_range_condition.zero_2
  · exact h.is_unit_step_domination fun a => .inr (.inr ⟨_, (step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hξ y a).symm⟩)
theorem finite_step_range_condition.bounded_shift (h : A.finite_step_range_condition y) (c : ℝ) : A.finite_step_range_condition (y.bounded_shift c) :=
  h.is_unit_step_domination fun _ => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.truncate_step (h : A.finite_step_range_condition y) (a : ℝ≥0) : A.finite_step_range_condition (y.truncate_step a) :=
  h.is_unit_step_domination fun b => by rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]; split_ifs <;> simp
theorem finite_step_range_condition.quantize_step (h : A.finite_step_range_condition y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.finite_step_range_condition (y.quantize_step δ θ hδ) :=
  h.is_unit_step_domination fun _ => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.map_scalar_mult (h : A.finite_step_range_condition y) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.finite_step_range_condition (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) :=
  ⟨(h.1.image ((A.act.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => act_preserves g (h.2 a)⟩
theorem finite_step_range_condition.box (h : A.finite_step_range_condition y) (h' : A.finite_step_range_condition z) : A.finite_step_range_condition (y ⊞₂ z) :=
  ⟨step_function_structure_entropy_decomposition_determinant.add_preserves_finite_range h.1 h'.1, step_function_structure_entropy_decomposition_determinant.add_preserves_membership_in_closed_set (𝒟 := {S | A.sub_module_closure_inductive S}) (fun _ => finite_strict_complete_distance.sup_of_finite_set_preserves_property)
    (fun _ => finite_strict_complete_distance.inf_of_finite_set_preserves_property) h.1 h'.1 h.2 h'.2⟩
theorem eventually_of_truncation {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    ∀ᶠ I : Finset pair_index_type_entropy_decomposition_determinant in atTop, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) ι S := by
  induction h with
  | gen h =>
    obtain ⟨x, a, ⟨I, hx⟩, rfl⟩ := h
    filter_upwards [eventually_ge_atTop I] with I' hI' using .gen ⟨x, a, ⟨I, hx⟩, hx.support_monotone_admissible_path_inner_product hI', rfl⟩
  | bot ι => exact .of_forall fun _ => .bot ι
  | inf _ _ h h' => filter_upwards [h, h'] with I h h' using h.inf h'
  | sup _ _ h h' => filter_upwards [h, h'] with I h h' using h.sup h'
  | map t _ h => filter_upwards [h] with I h using h.map t
  | comap t _ h => filter_upwards [h] with I h using h.comap t
theorem finite_step_range_condition.implies_exists (h : A.finite_step_range_condition y) :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, ∀ I' ⊇ I, ∀ a, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I') Unit (y.step a) := by
  have all : ∀ᶠ I : Finset pair_index_type_entropy_decomposition_determinant in atTop, ∀ S ∈ Set.range y.step, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) Unit S :=
    (eventually_all_finite h.1).2 (Set.forall_mem_range.2 fun a => eventually_of_truncation (h.2 a))
  obtain ⟨I, hI⟩ := eventually_atTop.1 all
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩

variable (P : Nat.Primes)
theorem step_commutes_with_red (y : A.M.F) (a : ℝ) : (A.res_functorial_map P y).step a = A.red P (y.step a) := rfl
theorem proj_smul_x (ξ : ℝ≥0) (y : A.M.F) : A.res_functorial_map P (ξ • y) = ξ • A.res_functorial_map P y := step_function_structure_entropy_decomposition_determinant.projection_smul _ _ _ ξ y
theorem proj_translation (y : A.M.F) (c : ℝ) : A.res_functorial_map P (y.bounded_shift c) = (A.res_functorial_map P y).bounded_shift c := rfl
theorem proj_dilation (y : A.M.F) (a : ℝ≥0) : A.res_functorial_map P (y.truncate_step a) = (A.res_functorial_map P y).truncate_step a :=
  step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_4 _ _ _ a y
theorem projection_commutes_with_map_lattice_configuration_box_element (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.res_functorial_map P (y.quantize_step δ θ hδ) = (A.res_functorial_map P y).quantize_step δ θ hδ := rfl
theorem equivariant_under_to (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) : A.res_functorial_map P (A.toadmissible_structure_entropy_decomposition_determinant.map_scalar_mult g y) = (A.res P).map_scalar_mult g (A.res_functorial_map P y) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.commutes_with_action_lattice_configuration_box_element P g Unit (y.step a))
theorem F_eq_res_F {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : A.res_functorial_map P (A.F x) = (A.res P).F x :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.projection_commutes_with_F_embedding P x a h)
theorem commutes_with_submodule_elimination_and_entropy (S : A.M.Sub Unit) : A.res_functorial_map P (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) = step_function_structure_entropy_decomposition_determinant.ite_one_zero (A.red P S) := step_function_structure_entropy_decomposition_determinant.map_commutes_with_orthogonal_pair_lattice_steps_2 _ _ _ S
theorem map_preserves_lattice_configuration_box_element_2 (y : A.M.F) : (A.res_functorial_map P y).C_measure_equals = y.C_measure_equals := step_function_structure_entropy_decomposition_determinant.map_measure_preserved _ _ _ y
theorem projection_preserves_mean_and_support (y : A.M.F) : (A.res_functorial_map P y).step_mean = y.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ y
theorem map_preserves_lattice_configuration_box_element_4 (y : A.M.F) : norm_from_origin (A.res_functorial_map P y) = norm_from_origin y := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ y y).2
theorem map_is_lipschitz_one_lattice_configuration_box_element : LipschitzWith 1 (A.res_functorial_map P) := step_function_structure_entropy_decomposition_determinant.projection_lipschitz_one _ (A.preserves_lattice_configuration_box_element P) (A.red_preserves_top_submodule_elimination_and_entropy_2 P)
theorem distance_increases_under_map_lattice_configuration_box_element (y z : A.M.F) : inner_product_form y z ≤ inner_product_form (A.res_functorial_map P y) (A.res_functorial_map P z) := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ y z).1
theorem preserved_under_submodule_elimination_and_entropy_2 {y : A.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.res_functorial_map P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.red_preserves_top_submodule_elimination_and_entropy_2 P),
    (congrArg (A.red P) h.2.2).trans (step_function_structure_entropy_decomposition_determinant.map_bot_is_bot_orthogonal_pair_lattice_steps _ (A.preserves_lattice_configuration_box_element P))⟩

end adelic_structure
end entropy_decomposition_determinant
