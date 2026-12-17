module

public import Proofs.determinant_lipschitz_norm

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

private theorem modular_lattice_distrib {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem pow_unit_id (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.mem_sub_pow.1 h (), fun h => Sub.mem_sub_pow.2 fun _ => h⟩

def block_diagonal_matrix_house_bound_infrastructure (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.iInf_mem_x T).preimage_2 (ite_choice R fun p : ι × J => (p.1, (), p.2))

private theorem prod_submodule_as_map (T : J → M.Sub ι) :
    block_diagonal_matrix_house_bound_infrastructure T = (Sub.iInf_mem_x T).map (ite_choice R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (by rw [diagonal_matrix_mul]; exact diagonal_matrix_id) (by rw [diagonal_matrix_mul]; exact diagonal_matrix_id)
    _).symm

theorem pi_submodule_lift_mem {T : J → M.Sub ι} {x} : x ∈ (block_diagonal_matrix_house_bound_infrastructure T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [block_diagonal_matrix_house_bound_infrastructure, Sub.sub_comap_of_linearMap_mem, Sub.mem_sub_iSup]
  rfl

theorem prod_submodule_inf (S T : J → M.Sub ι) : block_diagonal_matrix_house_bound_infrastructure S ⊓ block_diagonal_matrix_house_bound_infrastructure T = block_diagonal_matrix_house_bound_infrastructure fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, pi_submodule_lift_mem, forall_and]

theorem pi_sub_lift_monotone {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : block_diagonal_matrix_house_bound_infrastructure S ≤ block_diagonal_matrix_house_bound_infrastructure T :=
  Sub.le_iff_forall_b_le.2 fun _ hx => pi_submodule_lift_mem.2 fun j => Sub.le_iff_forall_b_le.1 (h j) (pi_submodule_lift_mem.1 hx j)

theorem sup_iSup_submodule (S T : J → M.Sub ι) : block_diagonal_matrix_house_bound_infrastructure S ⊔ block_diagonal_matrix_house_bound_infrastructure T = block_diagonal_matrix_house_bound_infrastructure fun j => S j ⊔ T j := by
  rw [prod_submodule_as_map, prod_submodule_as_map, prod_submodule_as_map, ← Sub.l_modular_identity, Sub.pi_sup_distrib]

theorem iSup_pow_eq_map (U : J → M.Sub Unit) : (Sub.iInf_mem_x U).diagonal_product ι = block_diagonal_matrix_house_bound_infrastructure fun j => (U j).pow ι := by
  ext x
  simp only [Sub.mem_kernel_matrix_iff, Sub.mem_sub_iSup, pi_submodule_lift_mem, Sub.mem_sub_pow]
  exact forall_comm

theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_4.Hom.hom_commutes_iSup {N : matroid_structure_entropy_decomposition_determinant_4.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (block_diagonal_matrix_house_bound_infrastructure T) = block_diagonal_matrix_house_bound_infrastructure fun j => φ.app ι (T j) := by
  rw [prod_submodule_as_map, prod_submodule_as_map, φ.graded_component_homomorphism_compat, φ.hom_map_sSup]
end matroid_structure_entropy_decomposition_determinant_4.Sub

namespace strict_complete_distance
variable {R : Type} [CommRing R] {M : strict_complete_distance.{u} R} {κ : Type} [Fintype κ] {A B : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem lift_pow_unit_mem (U : (M.quotient_submodule A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.quotient_submodule A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun i => (H i).2⟩⟩
end strict_complete_distance

namespace finite_strict_complete_distance.filtration_x
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) {ι : Type} [Fintype ι]
open matroid_structure_entropy_decomposition_determinant_4.Sub normed_smul_metric_space

def gen_set_at_j (S : C.to_onnf_abbrev.Sub ι) : M.Sub (ι × Unit × Fin C.n) := strict_complete_distance.lift S
theorem lift_sub_le_iff {S T : C.to_onnf_abbrev.Sub ι} : C.gen_set_at_j S ≤ C.gen_set_at_j T ↔ S ≤ T := strict_complete_distance.lift_le_of_uniform_bound
theorem lift_sub_injective : Function.Injective (C.gen_set_at_j (ι := ι)) := strict_complete_distance.lift_injective_product_matroid_lift
theorem lift_sub_inf (S T : C.to_onnf_abbrev.Sub ι) : C.gen_set_at_j (S ⊓ T) = C.gen_set_at_j S ⊓ C.gen_set_at_j T := strict_complete_distance.lift_preserves_inf_product_matroid_lift S T
theorem lift_sub_sup (S T : C.to_onnf_abbrev.Sub ι) : C.gen_set_at_j (S ⊔ T) = C.gen_set_at_j S ⊔ C.gen_set_at_j T := strict_complete_distance.lift_preserves_sup_product_matroid_lift S T

theorem chain_complement_eq_pi_lift (S : M.Sub ι) :
    C.gen_set_at_j (C.chain_order_hom ι S) = block_diagonal_matrix_house_bound_infrastructure fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.lift_chain_hom_mem S x).trans pi_submodule_lift_mem.symm

theorem chain_succ_le_castSucc (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  sub_pow_mono (C.difference_lower_bound j)

theorem chain_complement_distrib_inf {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.chain_order_hom ι (S ⊓ T) = C.chain_order_hom ι S ⊓ C.chain_order_hom ι T := by
  apply C.lift_sub_injective
  rw [lift_sub_inf, chain_complement_eq_pi_lift, chain_complement_eq_pi_lift, chain_complement_eq_pi_lift, prod_submodule_inf]
  congr 1
  funext j
  exact modular_lattice_distrib (C.chain_succ_le_castSucc j) (h j.castSucc) (h j.succ)

theorem invariant_under_c_map_filtration_chain_constructions_2 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (C.chain_module_map x) (C.chain_module_map y) = step_function_structure_entropy_decomposition_determinant.joint_step_measure x y := by
  refine (step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b => ?_).symm
  rw [step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula]
  show val (C.chain_order_hom Unit (x.step a) ⊓ C.chain_order_hom Unit (y.step b)) = _
  rw [← C.chain_complement_distrib_inf fun j => by rw [pow_unit_id]; exact h j b]
  exact (C.exists_order_hom_chain Unit).choose_spec.1 _

theorem invariant_under_c_map_filtration_chain_constructions_3 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    inner_product_form (C.chain_module_map x) (C.chain_module_map y) = inner_product_form x y := by
  rw [step_function_structure_entropy_decomposition_determinant.invariant_x, step_function_structure_entropy_decomposition_determinant.invariant_x, C.invariant_under_c_map_filtration_chain_constructions_2 x h]

open Classical in
def conditional_constant_selector (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem conditional_selector_lower_bound (p) (j : Fin C.n) : C.c j.succ ≤ C.conditional_constant_selector p j := by
  unfold conditional_constant_selector; split_ifs <;> simp [C.difference_lower_bound j]
theorem conditional_selector_upper_bound (p) (j : Fin C.n) : C.conditional_constant_selector p j ≤ C.c j.castSucc := by
  unfold conditional_constant_selector; split_ifs <;> simp [C.difference_lower_bound j]
theorem conditional_selector_true_case {p} {j : Fin C.n} (h : p j) : C.conditional_constant_selector p j = C.c j.castSucc := by
  simp [conditional_constant_selector, h]
theorem conditional_selector_false_case {p} {j : Fin C.n} (h : ¬p j) : C.conditional_constant_selector p j = C.c j.succ := by
  simp [conditional_constant_selector, h]

def color_indicator (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.to_onnf_abbrev.Sub ι :=
  strict_complete_distance.lift_to_power C.succ_le_castSucc_chain (rel_C_L_finite _ _) (block_diagonal_matrix_house_bound_infrastructure fun j => (C.conditional_constant_selector p j).pow ι)

private theorem congruent_on_equivalent_predicates {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.color_indicator ι p = C.color_indicator ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem maps_top : C.gen_set_at_j (⊤ : C.to_onnf_abbrev.Sub ι) = block_diagonal_matrix_house_bound_infrastructure fun j => (C.c j.castSucc).pow ι :=
  strict_complete_distance.lift_top_x.trans (iSup_pow_eq_map _)
theorem maps_bot : C.gen_set_at_j (⊥ : C.to_onnf_abbrev.Sub ι) = block_diagonal_matrix_house_bound_infrastructure fun j => (C.c j.succ).pow ι :=
  strict_complete_distance.lift_bot_x.trans (iSup_pow_eq_map _)

theorem of_decomposition_filtration_chain_constructions (p : Fin C.n → Prop) :
    C.gen_set_at_j (C.color_indicator ι p) = block_diagonal_matrix_house_bound_infrastructure fun j => (C.conditional_constant_selector p j).pow ι := by
  rw [gen_set_at_j, color_indicator, strict_complete_distance.lift_formula, iSup_pow_eq_map, iSup_pow_eq_map, prod_submodule_inf, sup_iSup_submodule]
  congr 1
  funext j
  rw [inf_eq_left.2 (sub_pow_mono (C.conditional_selector_upper_bound p j)), sup_eq_left.2 (sub_pow_mono (C.conditional_selector_lower_bound p j))]

theorem pow_identity (p : Fin C.n → Prop) : (C.color_indicator Unit p).pow ι = C.color_indicator ι p := by
  apply C.lift_sub_injective
  ext x
  rw [C.of_decomposition_filtration_chain_constructions, pi_submodule_lift_mem]
  refine (strict_complete_distance.lift_pow_unit_mem (C.color_indicator Unit p) x).trans ?_
  simp only [show strict_complete_distance.lift (C.color_indicator Unit p) = _ from C.of_decomposition_filtration_chain_constructions p, pi_submodule_lift_mem, pow_unit_id, mem_sub_pow]
  exact forall_comm

theorem symmetric_join_eq_U_K (p q : Fin C.n → Prop) :
    C.color_indicator ι p ⊔ C.color_indicator ι q = C.color_indicator ι fun j => p j ∨ q j := by
  apply C.lift_sub_injective
  rw [lift_sub_sup, of_decomposition_filtration_chain_constructions, of_decomposition_filtration_chain_constructions, of_decomposition_filtration_chain_constructions, sup_iSup_submodule]
  congr 1
  funext j
  rw [← pow_sup_distrib_submodule_lattice_operations]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [conditional_constant_selector, hp, hq, C.difference_lower_bound j]

theorem inf_distributes_filtration_chain_constructions (p q : Fin C.n → Prop) :
    C.color_indicator ι p ⊓ C.color_indicator ι q = C.color_indicator ι fun j => p j ∧ q j := by
  apply C.lift_sub_injective
  rw [lift_sub_inf, of_decomposition_filtration_chain_constructions, of_decomposition_filtration_chain_constructions, of_decomposition_filtration_chain_constructions, prod_submodule_inf]
  congr 1
  funext j
  rw [← pow_inf_distrib]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [conditional_constant_selector, hp, hq, C.difference_lower_bound j]

theorem all_true_is_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.color_indicator ι p = ⊤ := by
  apply C.lift_sub_injective
  rw [of_decomposition_filtration_chain_constructions, maps_top]
  simp [conditional_constant_selector, h]
theorem all_false_is_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.color_indicator ι p = ⊥ := by
  apply C.lift_sub_injective
  rw [of_decomposition_filtration_chain_constructions, maps_bot]
  simp [conditional_constant_selector, h]

theorem finset_sup_decomposition_filtration_chain_constructions (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.color_indicator ι (· = j) = C.color_indicator ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.all_false_is_bot fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, symmetric_join_eq_U_K, bot_sup_eq] <;>
      exact C.congruent_on_equivalent_predicates fun j => by aesop

theorem split_by_cover (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.chain_order_hom ι S = C.chain_order_hom ι S ⊓ C.color_indicator ι p ⊔ C.chain_order_hom ι S ⊓ C.color_indicator ι q := by
  apply C.lift_sub_injective
  rw [lift_sub_sup, lift_sub_inf, lift_sub_inf, chain_complement_eq_pi_lift, of_decomposition_filtration_chain_constructions, of_decomposition_filtration_chain_constructions, prod_submodule_inf, prod_submodule_inf,
    sup_iSup_submodule]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.conditional_selector_true_case h, C.chain_succ_le_castSucc j]

def step_function_of_vector (v : Fin C.n → ℝ) : C.to_onnf_abbrev.F := step_function_structure_entropy_decomposition_determinant.min_add_x Finset.univ (fun j => C.color_indicator Unit (· = j)) v (by
  simpa using (C.finset_sup_decomposition_filtration_chain_constructions (ι := Unit) Finset.univ fun _ => True).trans
    (C.all_true_is_top fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem step_function_step_eq_threshold (v : Fin C.n → ℝ) (a : ℝ) :
    (C.step_function_of_vector v).step a = C.color_indicator Unit fun j => a ≤ v j := by
  rw [step_function_of_vector, step_function_structure_entropy_decomposition_determinant.sup_of_le_step_formula, finset_sup_decomposition_filtration_chain_constructions]
  exact C.congruent_on_equivalent_predicates fun j => by simp

theorem step_function_step_eq_threshold_general (v : Fin C.n → ℝ) (a : ℝ) :
    (rank_of_pow_sub_def ι (C.step_function_of_vector v)).step a = C.color_indicator ι fun j => a ≤ v j := by
  rw [sub_module_step_eq_pow_step, step_function_step_eq_threshold, pow_identity]

theorem threshold_sets_are_complementary {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.color_indicator ι fun j => a ≤ v j) (C.color_indicator ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [inf_distributes_filtration_chain_constructions]
    exact C.all_false_is_bot fun j h => (e j).1 h.2 h.1
  · rw [symmetric_join_eq_U_K]
    exact C.all_true_is_top fun j => (em _).imp id fun h => (e j).2 h

theorem step_functions_of_v_and_neg_v_are_complementary (v : Fin C.n → ℝ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (C.step_function_of_vector v) (C.step_function_of_vector fun j => -v j) :=
  step_function_structure_entropy_decomposition_determinant.neg_relation_dense_criterion ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step_function_step_eq_threshold, step_function_step_eq_threshold]
    exact C.threshold_sets_are_complementary ha

theorem generalized_step_functions_complementary (v : Fin C.n → ℝ) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (rank_of_pow_sub_def ι (C.step_function_of_vector v)) (rank_of_pow_sub_def ι (C.step_function_of_vector fun j => -v j)) :=
  step_function_structure_entropy_decomposition_determinant.neg_relation_dense_criterion ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step_function_step_eq_threshold_general, step_function_step_eq_threshold_general]
    exact C.threshold_sets_are_complementary ha

theorem generalized_step_complement_with_sub (v : Fin C.n → ℝ) (S : M.Sub ι) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι (C.step_function_of_vector v)) (rank_of_pow_sub_def ι (C.step_function_of_vector fun j => -v j)) (C.chain_order_hom ι S) := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.equality_characterization (C.generalized_step_functions_complementary v)]
  intro a _
  rw [step_function_step_eq_threshold_general, step_function_step_eq_threshold_general]
  exact C.split_by_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem step_complement_with_sub_unit (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (C.step_function_of_vector v) (C.step_function_of_vector fun j => -v j) (C.chain_order_hom Unit S) := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.equality_characterization (C.step_functions_of_v_and_neg_v_are_complementary v)]
  intro a _
  rw [step_function_step_eq_threshold, step_function_step_eq_threshold]
  exact C.split_by_cover S fun j => (le_total a (v j)).imp id neg_le_neg

theorem step_function_unique_by_bounds {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.chain_module_map V = C.step_function_of_vector v := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)
  rw [step_function_step_eq_threshold]
  show C.chain_order_hom Unit (V.step a) = _
  apply C.lift_sub_injective
  rw [chain_complement_eq_pi_lift, of_decomposition_filtration_chain_constructions]
  congr 1
  funext j
  simp only [pow_unit_id]
  by_cases hj : a ≤ v j
  · simp [conditional_constant_selector, hj, (h₁ j).trans (V.anti hj), C.difference_lower_bound j]
  · simpa [conditional_constant_selector, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem group_action_fixes_step_function {G : Type} [Group G] {a : group_action_on_matroid G M} {b : group_action_on_matroid G C.to_onnf_abbrev}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, strict_complete_distance.lift ((b.hom g).app ι S) = (a.hom g).app _ (strict_complete_distance.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.to_module_map g (C.step_function_of_vector v) = C.step_function_of_vector v := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun c => ?_)
  rw [group_action_on_matroid.step_eval_eq, step_function_step_eq_threshold]
  apply C.lift_sub_injective
  rw [of_decomposition_filtration_chain_constructions, gen_set_at_j, hb, show strict_complete_distance.lift (C.color_indicator Unit _) = _ from C.of_decomposition_filtration_chain_constructions _, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_commutes_iSup]
  congr 1
  funext j
  rw [matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_pow]
  congr 1
  unfold conditional_constant_selector
  split_ifs <;> exact ha g _
end finite_strict_complete_distance.filtration_x

end entropy_decomposition_determinant
