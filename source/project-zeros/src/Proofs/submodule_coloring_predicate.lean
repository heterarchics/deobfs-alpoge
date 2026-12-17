module

public import Proofs.matrix_prime_defect
import Proofs.subobject_sup_inf_closure
import Proofs.submodule_elimination_coproduct
import Proofs.step_function_lattice_metric

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_in (A : matroid_structure_entropy_decomposition_determinant_3) : (⊤ : A.M.Sub Unit) ∈ A.step_family := A.toadmissible_structure_entropy_decomposition_determinant.top_in
theorem bot_in (A : matroid_structure_entropy_decomposition_determinant_3) : (⊥ : A.M.Sub Unit) ∈ A.step_family := A.toadmissible_structure_entropy_decomposition_determinant.bot_in
theorem base_case_is_good {U : A.M.Sub Unit} (h : U ∈ A.step_family) : A.sub_module_closure_inductive U := .gen h
theorem bottom_submodule_is_good : A.sub_module_closure_inductive (⊥ : A.M.Sub ι) := .bot ι
theorem top_submodule_is_good : A.sub_module_closure_inductive (⊤ : A.M.Sub ι) := .top ι
theorem good_closed_under_meet {S S' : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊓ S') := h.inf h'
theorem good_closed_under_join {S S' : A.M.Sub ι} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') : A.sub_module_closure_inductive (S ⊔ S') := h.sup h'
theorem good_closed_under_matrix_map (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (S.map t : A.M.Sub κ) :=
  h.map t
theorem good_closed_under_matrix_preimage (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.sub_module_closure_inductive S) :
    A.sub_module_closure_inductive (S.preimage_2 t : A.M.Sub ι) :=
  h.comap t
theorem good_closed_under_integer_matrix (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive (psi_bot_comap t S) :=
  h.inf (.comap _ (.bot _))
theorem good_closed_under_sum_type {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.sub_module_closure_inductive S) (h' : A.sub_module_closure_inductive S') :
    A.sub_module_closure_inductive (add_bounded_sub_properties S S') :=
  h.sum_submodule h'
theorem sub_preserves {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.sub_module_closure_inductive (S j)) :
    A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S : A.M.Sub (ι × J)) := .iInf_mem_x h
theorem filter_map_iInf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.sub_module_closure_inductive (S j)) :
    A.sub_module_closure_inductive (⨅ j, S j) := by
  have := Fintype.ofFinite J; exact Finset.inf_univ_eq_iInf S ▸ .finset_inf_mem _ fun j _ => h j
theorem fintype_submodule_property {U : ι → A.M.Sub Unit} (h : ∀ j, A.sub_module_closure_inductive (U j)) : A.sub_module_closure_inductive (matrix_step_filtration_foundations.singletons_iInf U) :=
  filter_map_iInf fun j => (h j).comap _
theorem good_closed_under_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : A.sub_module_closure_inductive ((A.act.hom g).app ι S) :=
  h.base_tag_true g
theorem good_predicate_induction_principle {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.step_family, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      P ι S → P κ S' → P (ι ⊕ κ) (add_bounded_sub_properties S S'))
    (dg_deg_bot_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.sub_module_closure_inductive S → P ι S → P κ (equiv_index e S))
    (h_zero_locus_prop : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.sub_module_closure_inductive S →
      Function.Injective g.mulVec → P ι S → P κ (g_S_bound g S))
    (h_k_g_snd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.sub_module_closure_inductive S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (submodule_map_sum_elim_zero S))
    {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) : P ι S := by
  have hQ : submodule_property_class fun ι [Fintype ι] S => A.sub_module_closure_inductive S ∧ P ι S :=
    ⟨⟨top_submodule_is_good, step _ A.toadmissible_structure_entropy_decomposition_determinant.top_in⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.sum_submodule b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, dg_deg_bot_eq e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, h_zero_locus_prop g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨a.comap _, (h_k_g_snd _ a p).1⟩, fun ⟨a, p⟩ => ⟨a.map _, (h_k_g_snd _ a p).2⟩⟩
  exact (hQ.Q_from_generated_by_Q_subsets (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem finite_step_range_condition.of_finite_step_set {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.sub_module_closure_inductive S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.finite_step_range_condition y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  rcases h a with e | e | e <;> simp [e]),
  fun a => by rcases h a with e | e | e <;> simp_all [top_submodule_is_good, bottom_submodule_is_good]⟩
theorem finite_step_range_condition.of_step_refinement (hz : A.finite_step_range_condition z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.finite_step_range_condition y := finite_step_range_condition.of_finite_step_set hz.1 (Set.forall_mem_range.2 hz.2) h
theorem finite_step_range_condition.zero_2 : A.finite_step_range_condition 0 := finite_step_range_condition.of_finite_step_set Set.finite_empty (by simp) fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs <;> simp
theorem finite_step_range_condition.of_submodule {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : A.finite_step_range_condition (step_function_structure_entropy_decomposition_determinant.of_submodule S) :=
  finite_step_range_condition.of_finite_step_set (Set.finite_singleton S) (by simpa) fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.indicator_step_value]; aesop
theorem finite_step_range_condition.smul (h : A.finite_step_range_condition y) (ξ : ℝ≥0) : A.finite_step_range_condition (ξ • y) := h.of_step_refinement fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]; split_ifs <;> simp
  · exact .inr (.inr ⟨_, (step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hξ y a).symm⟩)
theorem finite_step_range_condition.translate_step (h : A.finite_step_range_condition y) (c : ℝ) : A.finite_step_range_condition (y.translate_step c) :=
  h.of_step_refinement fun a => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.is_rat_trunc (h : A.finite_step_range_condition y) (a : ℝ≥0) : A.finite_step_range_condition (y.is_rat_trunc a) := h.of_step_refinement fun a => by
  rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]; aesop
theorem finite_step_range_condition.quantize_step (h : A.finite_step_range_condition y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.finite_step_range_condition (y.quantize_step δ θ hδ) :=
  h.of_step_refinement fun a => .inr (.inr ⟨_, rfl⟩)
theorem finite_step_range_condition.cyclic_permutation (h : A.finite_step_range_condition y) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : A.finite_step_range_condition (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).base_tag_true g⟩
theorem finite_step_range_condition.box (h : A.finite_step_range_condition y) (h' : A.finite_step_range_condition z) : A.finite_step_range_condition (y ⊞₂ z) := ⟨step_function_structure_entropy_decomposition_determinant.step_range_finite_of_addition h.1 h'.1,
  step_function_structure_entropy_decomposition_determinant.step_of_addition_in_closed_set (fun _ => finite_strict_complete_distance.sup_closed_under_property) (fun _ => finite_strict_complete_distance.inf_closed_under_property) h.1 h'.1 h.2 h'.2⟩
theorem eventually_approximation_property_submodule_elimination_and_entropy {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    ∀ᶠ I : Finset pair_index_type_entropy_decomposition_determinant in atTop, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) ι S := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact eventually_atTop.2 ⟨I, fun J left_kernel_of_one_minus_eps => .gen ⟨x, a, ⟨I, on⟩, on.support_mono_union left_kernel_of_one_minus_eps, e⟩⟩
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ a b => exact (a.and b).mono fun _ c => c.1.inf c.2
  | sup _ _ a b => exact (a.and b).mono fun _ c => c.1.sup c.2
  | map t _ a => exact a.mono fun _ c => c.map t
  | comap t _ a => exact a.mono fun _ c => c.comap t
theorem finite_step_range_condition.exists_index_set (h : A.finite_step_range_condition y) :
    ∃ I : Finset pair_index_type_entropy_decomposition_determinant, ∀ I' ⊇ I, ∀ a, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I') Unit (y.step a) := by
  have key : ∀ U ∈ Set.range y.step, ∀ᶠ I in atTop, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) Unit U := by
    rintro _ ⟨a, rfl⟩; exact eventually_approximation_property_submodule_elimination_and_entropy (h.2 a)
  obtain ⟨I, hI⟩ := eventually_atTop.1 (h.1.eventually_all.2 key)
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
theorem red_step_commutes (y : A.M.F) (a : ℝ) : (A.field_map P y).step a = A.red P (y.step a) := rfl
theorem commutes_with_smul (ξ : ℝ≥0) (y : A.M.F) : A.field_map P (ξ • y) = ξ • A.field_map P y :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps _ _ _ ξ y
theorem proj_translation (y : A.M.F) (c : ℝ) : A.field_map P (y.translate_step c) = (A.field_map P y).translate_step c := rfl
theorem proj_dilation (y : A.M.F) (a : ℝ≥0) : A.field_map P (y.is_rat_trunc a) = (A.field_map P y).is_rat_trunc a :=
  step_function_structure_entropy_decomposition_determinant.f_commutes_with _ _ _ a y
theorem projection_commutes_with_map_lattice_configuration_box_element (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.field_map P (y.quantize_step δ θ hδ) = (A.field_map P y).quantize_step δ θ hδ := rfl
theorem restriction_commutes_with_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : A.M.F) :
    A.field_map P (A.toadmissible_structure_entropy_decomposition_determinant.cyclic_permutation g y) = (A.res P).cyclic_permutation g (A.field_map P y) :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => A.commutes_with_action_lattice_configuration_box_element P g Unit _)
theorem commutes_with_F {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) : A.field_map P (A.F x) = (A.res P).F x := A.res_map_compatibility P h
theorem commutes_with_submodule_construction (S : A.M.Sub Unit) : A.field_map P (step_function_structure_entropy_decomposition_determinant.of_submodule S) = step_function_structure_entropy_decomposition_determinant.of_submodule (A.red P S) :=
  step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ S
theorem map_preserves_lattice_configuration_box_element_2 (y : A.M.F) : (A.field_map P y).pushforward_measure = y.pushforward_measure := step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ y
theorem restriction_preserves_invariants (y : A.M.F) : (A.field_map P y).step_mean = y.step_mean := step_function_structure_entropy_decomposition_determinant.map_preserves_mean _ _ _ y
theorem map_preserves_lattice_configuration_box_element_4 (y : A.M.F) : norm_from_origin (A.field_map P y) = norm_from_origin y := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ y y).2
theorem restriction_is_contraction : LipschitzWith 1 (A.field_map P) := step_function_structure_entropy_decomposition_determinant.map_lipschitz_one _ (A.preserves_lattice_configuration_box_element P) (A.red_preserves_top_submodule_elimination_and_entropy_4 P)
theorem integral_monotone_in_distance (y z : A.M.F) : inner_product_form y z ≤ inner_product_form (A.field_map P y) (A.field_map P z) :=
  (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ y z).1
theorem preserved_under_submodule_elimination_and_entropy_4 {y : A.M.F} {R : ℕ} (h : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations y R) : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (A.field_map P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.red_preserves_top_submodule_elimination_and_entropy_4 P),
  (congrArg (A.red P) h.2.2).trans (step_function_structure_entropy_decomposition_determinant.f_maps_bot_to_bot_orthogonal_pair_lattice_steps _ (A.preserves_lattice_configuration_box_element P))⟩
end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
