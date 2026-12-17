module

public import Proofs.spectral_projection_lipschitz

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem sub_pow_unit_id (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => mem_sub_pow.trans ⟨fun h => h (), fun h _ => h⟩

def main_existence_theorem_homogeneous_approximation_4 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.Sub_prod T).reindex_T (if_then_pick R fun p : ι × J => (p.1, (), p.2))

theorem submodule_pi_lift_mem {T : J → M.Sub ι} {x} : x ∈ (main_existence_theorem_homogeneous_approximation_4 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  sub_comap_of_linearMap_mem.trans mem_sub_iSup

theorem pi_sub_lift_inf (S T : J → M.Sub ι) : main_existence_theorem_homogeneous_approximation_4 S ⊓ main_existence_theorem_homogeneous_approximation_4 T = main_existence_theorem_homogeneous_approximation_4 fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [submodule_inf_carrier, Submodule.mem_inf, submodule_pi_lift_mem, forall_and]

theorem pi_sub_lift_mono {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : main_existence_theorem_homogeneous_approximation_4 S ≤ main_existence_theorem_homogeneous_approximation_4 T := sub_comap_mono _ (submodule_iinf_mono h)

theorem pi_sub_lift_sup (S T : J → M.Sub ι) : main_existence_theorem_homogeneous_approximation_4 S ⊔ main_existence_theorem_homogeneous_approximation_4 T = main_existence_theorem_homogeneous_approximation_4 fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (pi_sub_lift_mono fun _ => le_sup_left) (pi_sub_lift_mono fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (submodule_pi_lift_mem.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, submodule_pi_lift_mem.2 ha, fun p => b p.2.2 p.1, submodule_pi_lift_mem.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem submodule_pi_lift_pow_eq (U : J → M.Sub Unit) : (Sub.Sub_prod U).row_at_label ι = main_existence_theorem_homogeneous_approximation_4 fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [mem_kernel_matrix_iff, mem_sub_iSup, submodule_pi_lift_mem, mem_sub_pow]
    exact forall_comm

theorem _root_.entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_pi_sub_lift {N : matroid_structure_entropy_decomposition_determinant_2.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (main_existence_theorem_homogeneous_approximation_4 T) = main_existence_theorem_homogeneous_approximation_4 fun j => φ.app ι (T j) := by
  rw [main_existence_theorem_homogeneous_approximation_4, φ.reindex_t_app, φ.hom_commutes_with_sInf, main_existence_theorem_homogeneous_approximation_4]
end matroid_structure_entropy_decomposition_determinant_2.Sub

namespace strict_complete_distance
variable {R : Type} [CommRing R] {M : strict_complete_distance.{u} R} {κ : Type} [Fintype κ] {A B : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem lift_pow_mem_iff (U : (M.c_smul_formula A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.c_smul_formula A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_pow.2 fun i => (hx i).2⟩⟩
end strict_complete_distance

namespace finite_strict_complete_distance.filtration_x
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) {ι : Type} [Fintype ι]
open matroid_structure_entropy_decomposition_determinant_2.Sub normed_smul_metric_space

def gen_set_at_j (S : C.subring_of_pairs.Sub ι) : M.Sub (ι × Unit × Fin C.n) := strict_complete_distance.lift S
theorem lift_sub_le_iff {S T : C.subring_of_pairs.Sub ι} : C.gen_set_at_j S ≤ C.gen_set_at_j T ↔ S ≤ T := strict_complete_distance.lift_le_of_bound
theorem lift_sub_injective : Function.Injective (C.gen_set_at_j (ι := ι)) := strict_complete_distance.tensor_product_lift_injective
theorem lift_sub_inf (S T : C.subring_of_pairs.Sub ι) : C.gen_set_at_j (S ⊓ T) = C.gen_set_at_j S ⊓ C.gen_set_at_j T := strict_complete_distance.lift_inf_2 S T
theorem lift_sub_sup (S T : C.subring_of_pairs.Sub ι) : C.gen_set_at_j (S ⊔ T) = C.gen_set_at_j S ⊔ C.gen_set_at_j T := strict_complete_distance.lift_sup_2 S T

theorem lift_eq_iInf (S : M.Sub ι) :
    C.gen_set_at_j (C.filtration_order_embedding ι S) = main_existence_theorem_homogeneous_approximation_4 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (C.filtration_embedding_membership S x).trans submodule_pi_lift_mem.symm

theorem c_succ_pow_le_c_castSucc_pow (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := submodule_unit_pow_mono (C.chain_antitone j)

theorem inf_distrib {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.filtration_order_embedding ι (S ⊓ T) = C.filtration_order_embedding ι S ⊓ C.filtration_order_embedding ι T := by
  refine C.lift_sub_injective ?_
  rw [lift_sub_inf, lift_eq_iInf, lift_eq_iInf, lift_eq_iInf, pi_sub_lift_inf]
  refine congrArg main_existence_theorem_homogeneous_approximation_4 (funext fun j => ?_)
  have l := C.c_succ_pow_le_c_castSucc_pow (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem map_eq_filtration_chain_constructions_2 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (C.step_chart_map x) (C.step_chart_map y) = step_function_structure_entropy_decomposition_determinant.joint_step_measure x y :=
  step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => by
    rw [step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula]
    exact (C.map_gen_x.length_preserved_by_graded Unit _).symm.trans
      (congrArg r_log_bound (C.inf_distrib fun j => by rw [sub_pow_unit_id]; exact h j b))

theorem map_eq_filtration_chain_constructions_3 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    inner_product_def (C.step_chart_map x) (C.step_chart_map y) = inner_product_def x y := by rw [step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, step_function_structure_entropy_decomposition_determinant.up_n_eq_low_iff, C.map_eq_filtration_chain_constructions_2 x h]

open Classical in
def witt_vector_theorem_hypotheses_conclusion (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem intermediate_sub_le_castSucc (p) (j : Fin C.n) : C.c j.succ ≤ C.witt_vector_theorem_hypotheses_conclusion p j := by
  rw [witt_vector_theorem_hypotheses_conclusion]; split_ifs; exacts [C.chain_antitone j, le_rfl]
theorem intermediate_sub_ge_succ (p) (j : Fin C.n) : C.witt_vector_theorem_hypotheses_conclusion p j ≤ C.c j.castSucc := by
  rw [witt_vector_theorem_hypotheses_conclusion]; split_ifs; exacts [le_rfl, C.chain_antitone j]
theorem intermediate_sub_eq_castSucc {p} {j : Fin C.n} (h : p j) : C.witt_vector_theorem_hypotheses_conclusion p j = C.c j.castSucc := ite_eq_left h
theorem intermediate_sub_eq_succ {p} {j : Fin C.n} (h : ¬p j) : C.witt_vector_theorem_hypotheses_conclusion p j = C.c j.succ := ite_eq_right h

def index_var (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.subring_of_pairs.Sub ι :=
  strict_complete_distance.project_x C.filtration_succ_le_castSucc (rank_relation_finite _ _) (main_existence_theorem_homogeneous_approximation_4 fun j => (C.witt_vector_theorem_hypotheses_conclusion p j).pow ι)

theorem closure_top_eq_a_pow : C.gen_set_at_j (⊤ : C.subring_of_pairs.Sub ι) = main_existence_theorem_homogeneous_approximation_4 fun j => (C.c j.castSucc).pow ι :=
  strict_complete_distance.lift_top_2.trans (submodule_pi_lift_pow_eq _)
theorem bot_sub_eq_pow_succ : C.gen_set_at_j (⊥ : C.subring_of_pairs.Sub ι) = main_existence_theorem_homogeneous_approximation_4 fun j => (C.c j.succ).pow ι :=
  strict_complete_distance.g_lift_bottom_is_bottom.trans (submodule_pi_lift_pow_eq _)

theorem sub_of_pred_eq_pow (p : Fin C.n → Prop) : C.gen_set_at_j (C.index_var ι p) = main_existence_theorem_homogeneous_approximation_4 fun j => (C.witt_vector_theorem_hypotheses_conclusion p j).pow ι := by
  refine (strict_complete_distance.lift_galois_connection_eq_inf_sup _).trans ?_
  rw [submodule_pi_lift_pow_eq, submodule_pi_lift_pow_eq, inf_eq_left.2 (pi_sub_lift_mono fun j => submodule_unit_pow_mono (C.intermediate_sub_ge_succ p j)),
    sup_eq_left.2 (pi_sub_lift_mono fun j => submodule_unit_pow_mono (C.intermediate_sub_le_castSucc p j))]

theorem pow_unit_sub_eq_sub (p : Fin C.n → Prop) : (C.index_var Unit p).pow ι = C.index_var ι p := by
  refine C.lift_sub_injective (matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => (strict_complete_distance.lift_pow_mem_iff _ x).trans ?_)
  change (∀ i, _ ∈ (C.gen_set_at_j (C.index_var Unit p)).1) ↔ _
  simp only [sub_of_pred_eq_pow, submodule_pi_lift_mem, mem_sub_pow, forall_const]
  exact forall_comm

theorem sub_sup_eq_or (p q : Fin C.n → Prop) : C.index_var ι p ⊔ C.index_var ι q = C.index_var ι fun j => p j ∨ q j := by
  refine C.lift_sub_injective ?_
  rw [lift_sub_sup, sub_of_pred_eq_pow, sub_of_pred_eq_pow, sub_of_pred_eq_pow, pi_sub_lift_sup]
  refine congrArg main_existence_theorem_homogeneous_approximation_4 (funext fun j => ?_)
  rw [← pow_sup_eq]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [witt_vector_theorem_hypotheses_conclusion, hp, hq, C.chain_antitone j]

theorem sub_inf_eq_and (p q : Fin C.n → Prop) : C.index_var ι p ⊓ C.index_var ι q = C.index_var ι fun j => p j ∧ q j := by
  refine C.lift_sub_injective ?_
  rw [lift_sub_inf, sub_of_pred_eq_pow, sub_of_pred_eq_pow, sub_of_pred_eq_pow, pi_sub_lift_inf]
  refine congrArg main_existence_theorem_homogeneous_approximation_4 (funext fun j => ?_)
  rw [← submodule_unit_pow_inf_distrib]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [witt_vector_theorem_hypotheses_conclusion, hp, hq, C.chain_antitone j]

theorem sub_of_true_eq_top {p : Fin C.n → Prop} (h : ∀ j, p j) : C.index_var ι p = ⊤ :=
  C.lift_sub_injective (by simp only [sub_of_pred_eq_pow, closure_top_eq_a_pow, C.intermediate_sub_eq_castSucc (h _)])
theorem sub_of_false_eq_bot {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.index_var ι p = ⊥ :=
  C.lift_sub_injective (by simp only [sub_of_pred_eq_pow, bot_sub_eq_pow_succ, C.intermediate_sub_eq_succ (h _)])

theorem sub_iSup_eq_mem_and_pred (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.index_var ι (· = j) = C.index_var ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.sub_of_false_eq_bot]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, sub_sup_eq_or]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem sub_cover_by_pred_partition (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.filtration_order_embedding ι S = C.filtration_order_embedding ι S ⊓ C.index_var ι p ⊔ C.filtration_order_embedding ι S ⊓ C.index_var ι q := by
  refine le_antisymm (C.lift_sub_le_iff.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [lift_sub_sup, lift_sub_inf, lift_sub_inf, lift_eq_iInf, sub_of_pred_eq_pow, sub_of_pred_eq_pow, pi_sub_lift_inf, pi_sub_lift_inf, pi_sub_lift_sup]
  refine pi_sub_lift_mono fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.c_succ_pow_le_c_castSucc_pow j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.intermediate_sub_eq_castSucc e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.intermediate_sub_eq_castSucc e]))

def stepFunction_of_vec (v : Fin C.n → ℝ) : C.subring_of_pairs.F := step_function_structure_entropy_decomposition_determinant.merge_two_families Finset.univ (fun j => C.index_var Unit (· = j)) v (by
  simpa [C.sub_of_true_eq_top] using C.sub_iSup_eq_mem_and_pred (ι := Unit) Finset.univ fun _ => True)

theorem step_of_vec_step_eq_le (v : Fin C.n → ℝ) (a : ℝ) : (C.stepFunction_of_vec v).step a = C.index_var Unit fun j => a ≤ v j := by
  rw [stepFunction_of_vec, step_function_structure_entropy_decomposition_determinant.sup_of_le_step_formula, sub_iSup_eq_mem_and_pred]; simp

theorem lifted_step_of_vec_step_eq_le (v : Fin C.n → ℝ) (a : ℝ) : (sub_module_finite_indexed ι (C.stepFunction_of_vec v)).step a = C.index_var ι fun j => a ≤ v j := by
  rw [sub_module_step_eq_pow_step, step_of_vec_step_eq_le, pow_unit_sub_eq_sub]

theorem isCompl_step_neg_step {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.index_var ι fun j => a ≤ v j) (C.index_var ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, sub_inf_eq_and]
    exact C.sub_of_false_eq_bot fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, sub_sup_eq_or]
    exact C.sub_of_true_eq_top fun j => (le_total a (v j)).imp_right neg_le_neg

theorem stepFunction_neg_pair (v : Fin C.n → ℝ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (C.stepFunction_of_vec v) (C.stepFunction_of_vec fun j => -v j) :=
  step_function_structure_entropy_decomposition_determinant.dual_of_dense_complement ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [step_of_vec_step_eq_le, step_of_vec_step_eq_le]; exact C.isCompl_step_neg_step ha

theorem lifted_stepFunction_neg_pair (v : Fin C.n → ℝ) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (sub_module_finite_indexed ι (C.stepFunction_of_vec v)) (sub_module_finite_indexed ι (C.stepFunction_of_vec fun j => -v j)) :=
  step_function_structure_entropy_decomposition_determinant.dual_of_dense_complement ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [lifted_step_of_vec_step_eq_le, lifted_step_of_vec_step_eq_le]; exact C.isCompl_step_neg_step ha

theorem symmetric_pair_satisfies_property (v : Fin C.n → ℝ) (S : M.Sub ι) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι (C.stepFunction_of_vec v)) (sub_module_finite_indexed ι (C.stepFunction_of_vec fun j => -v j)) (C.filtration_order_embedding ι S) :=
  ((C.lifted_stepFunction_neg_pair v).stab_iff_stabilizes_all_pi _).2 fun a _ => by
    rw [lifted_step_of_vec_step_eq_le, lifted_step_of_vec_step_eq_le]
    exact C.sub_cover_by_pred_partition S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem symmetric_pair_satisfies_property_unit (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (C.stepFunction_of_vec v) (C.stepFunction_of_vec fun j => -v j) (C.filtration_order_embedding Unit S) :=
  ((C.stepFunction_neg_pair v).stab_iff_stabilizes_all_pi _).2 fun a _ => by
    rw [step_of_vec_step_eq_le, step_of_vec_step_eq_le]
    exact C.sub_cover_by_pred_partition S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem step_function_equals_transformed_vector {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.step_chart_map V = C.stepFunction_of_vec v := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun a => C.lift_sub_injective ?_)
  rw [step_of_vec_step_eq_le, sub_of_pred_eq_pow]
  refine (C.lift_eq_iInf _).trans (congrArg main_existence_theorem_homogeneous_approximation_4 (funext fun j => ?_))
  simp only [sub_pow_unit_id]
  rcases le_or_gt a (v j) with e | e
  · rw [C.intermediate_sub_eq_castSucc e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.chain_antitone j)]
  · rw [C.intermediate_sub_eq_succ e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem group_action_fixes_transformed_vector {G : Type} [Group G] {a : group_action_on_matroid G M} {b : group_action_on_matroid G C.subring_of_pairs}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, strict_complete_distance.lift ((b.hom g).app ι S) = (a.hom g).app _ (strict_complete_distance.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.to_module_map g (C.stepFunction_of_vec v) = C.stepFunction_of_vec v := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun t => C.lift_sub_injective ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.gen_set_at_j _) = C.gen_set_at_j _
  rw [step_of_vec_step_eq_le, sub_of_pred_eq_pow, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_pi_sub_lift]
  refine congrArg main_existence_theorem_homogeneous_approximation_4 (funext fun j => ?_)
  rw [matroid_structure_entropy_decomposition_determinant_2.Hom.hom_commutes_with_pow, witt_vector_theorem_hypotheses_conclusion, apply_ite ((a.hom g).app Unit), ha, ha]
end finite_strict_complete_distance.filtration_x

end entropy_decomposition_determinant
