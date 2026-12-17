module
public import Proofs.mass_distribution_step_fn
public import Proofs.matrix_right_invertibility
import Proofs.measure_lattice_identities
import Proofs.submodule_lattice_preserve
import Proofs.submodule_relation_properties
import Proofs.empty_module_7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.preimage_2 t ∈ 𝒲 ι
theorem matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} (𝒰 : Set (M.Sub Unit)) :
    matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation fun ι _ => {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive 𝒰 ι S} :=
  ⟨fun ι _ => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot ι, fun _ a _ b => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.inf a b, fun _ a _ b => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sup a b,
    fun t _ a => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.map t a, fun t _ b => matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.comap t b⟩
theorem finite_strict_complete_distance.sublattice_via {M : finite_strict_complete_distance.{u} R} (𝒰 : Set (M.Sub Unit)) : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation fun ι _ => M.compatible_subring_structure 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.compatible_subring_structure 𝒰 ι ↔ ∃ B, (M.place_hom_to_valuation 𝒰).app ι B = A :=
    (M.range_char_membership 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.place_hom_to_valuation 𝒰).hom_map_bot_hom_submodule_lattice_action_3⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.place_hom_to_valuation 𝒰).hom_map_inf_hom_submodule_lattice_action_3 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.place_hom_to_valuation 𝒰).hom_map_sup_hom_submodule_lattice_action_3 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.place_hom_to_valuation 𝒰).eval_map_commutes_group_action_estimates t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.place_hom_to_valuation 𝒰).reindex_t_app t B⟩

namespace matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲)
include c
private theorem top_in_sublattice (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem product_sublattice_membership {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A ∈ 𝒲 (ι × J) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.of_special_T]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (top_in_sublattice c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def scaled_lattice_module : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation

namespace matroid_structure_entropy_decomposition_determinant_4.Sub
variable {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem swap_indicator_identity {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = ite_choice R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [ite_choice]
    · simp [ite_choice, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem unit_pair_indicator_identity :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = ite_choice R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [ite_choice]
    · simp [ite_choice, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem mem_product_submodule_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.pair_map_from_product T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.pair_map_from_product T = iInf_mem_x (fun _ : κ => S) ⊓ (iInf_mem_x fun _ : ι => T).preimage_2 (ite_choice R Prod.swap) := by
    rw [pair_map_from_product, swap_indicator_identity]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr mem_sub_iSup (sub_comap_of_linearMap_mem.trans mem_sub_iSup)))
private theorem inf_pow_distribution (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (iInf_mem_x fun i => V i ⊓ U) = iInf_mem_x V ⊓ U.pow (Unit × κ) := by
  rw [pi_inf_distrib V fun _ => U]
  congr 1
  refine Sub.ext fun x => (mem_sub_iSup.trans ?_).trans mem_sub_pow.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem tensor_product_swap (S : M.Sub ι) (T : M.Sub κ) :
    T.pair_map_from_product S = (S.pair_map_from_product T).preimage_2 fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [swap_indicator_identity]
  exact Sub.ext fun x =>
    mem_product_submodule_iff.trans (and_comm.trans ((sub_comap_of_linearMap_mem (f := Prod.swap)).trans mem_product_submodule_iff).symm)
open Classical in
theorem tensorProduct_unit_reindex (S : M.Sub ι) (U : M.Sub Unit) :
    S.pair_map_from_product U = (S ⊓ U.pow ι).preimage_2 fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [unit_pair_indicator_identity]
  refine Sub.ext fun x => mem_product_submodule_iff.trans (Iff.trans ?_
    (sub_comap_of_linearMap_mem.trans (Submodule.mem_inf.trans (and_congr Iff.rfl mem_sub_pow))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end matroid_structure_entropy_decomposition_determinant_4.Sub

namespace finite_strict_complete_distance
variable {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem rank_invariant_under_equiv_matroid_filtration_valuation_2 (e : κ ≃ ι) (X : M.Sub κ) :
    theta_log_map (M := M) (X.preimage_2 (ite_choice R e)) = theta_log_map X := by
  classical
  have a : ite_choice R e.symm * ite_choice R e = 1 := by rw [diagonal_matrix_mul, e.self_comp_symm, diagonal_matrix_id]
  have b : ite_choice R e * ite_choice R e.symm = 1 := by rw [diagonal_matrix_mul, e.symm_comp_self, diagonal_matrix_id]
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 a b]
  refine le_antisymm (rank_map_leq _ X) ?_
  calc theta_log_map X = theta_log_map ((X.map (ite_choice R e.symm)).map (ite_choice R e)) := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, b, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ _ := rank_map_leq _ _
private theorem comap_symm_x (S : M.Sub ι) (T : M.Sub κ) :
    theta_log_map (M := M) (T.pair_map_from_product S) = theta_log_map (M := M) (S.pair_map_from_product T) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.tensor_product_swap, matroid_structure_entropy_decomposition_determinant_4.Sub.swap_indicator_identity]
  exact rank_invariant_under_equiv_matroid_filtration_valuation_2 (Equiv.prodComm ι κ) _
private theorem rank_tensorProduct_unit_eq_rank_inter (S : M.Sub ι) (U : M.Sub Unit) :
    theta_log_map (M := M) (S.pair_map_from_product U) = theta_log_map (M := M) (S ⊓ U.pow ι) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.tensorProduct_unit_reindex, matroid_structure_entropy_decomposition_determinant_4.Sub.unit_pair_indicator_identity]
  exact rank_invariant_under_equiv_matroid_filtration_valuation_2 (Equiv.prodPUnit ι).symm _
end finite_strict_complete_distance

def finite_strict_complete_distance.Indep (M : finite_strict_complete_distance.{u} R) (𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ w_sets κ,
    finite_strict_complete_distance.theta_log_map (M := M) (S.pair_map_from_product T) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map T

namespace finite_strict_complete_distance.Indep
variable {M : finite_strict_complete_distance.{u} R} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 w_sets) : M.Indep w_sets 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← comap_symm_x, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation w_sets)
include h c c'
theorem indep_rank_mul {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w_sets Unit) :
    finite_strict_complete_distance.theta_log_map (M := M) (S ⊓ U.pow ι) = finite_strict_complete_distance.theta_log_map S * finite_strict_complete_distance.theta_log_map U := by
  rw [← rank_tensorProduct_unit_eq_rank_inter]
  exact h S hS U hU
private theorem indep_map_inter_commute {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ w_sets Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    have hx' := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.1 (Submodule.mem_inf.1 hx).2
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [mulVec_apply_x, Finset.sum_apply]
  refine rank_antisymm_matroid_filtration_valuation_3 le (le_of_eq ?_)
  have e1 := rank_map_decomposition t (A ⊓ U.pow μ)
  have e2 := rank_map_decomposition t A
  rw [inf_right_comm, indep_rank_mul h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    indep_rank_mul h c c' hA hU] at e1
  rw [indep_rank_mul h c c' (c.map t A hA) hU]
  linear_combination e1 - finite_strict_complete_distance.theta_log_map U * e2
private theorem indep_aux_pair : independent_sublattice_pair (matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation.scaled_lattice_module c) (matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation.scaled_lattice_module c') := by
  refine ⟨c.bot Unit, matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation.top_in_sublattice c Unit, c'.bot Unit, matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation.top_in_sublattice c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.ext fun x => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, finite_strict_complete_distance.val_unfold] using indep_rank_mul h c c' hU hV
theorem indep_submatrix_inter_distrib (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ w_sets Unit) : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => V i ⊓ U) = matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v V ⊓ U.pow ι := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_as_map_composition, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_as_map_composition, matroid_structure_entropy_decomposition_determinant_4.Sub.inf_pow_distribution]
  exact indep_map_inter_commute h c c' (matroid_structure_entropy_decomposition_determinant_4.ring_like_structure_on_relation.product_sublattice_membership c hV) hU _
variable {y y' z z' : M.F} (hm : M.lift_sum_formula = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ w_sets Unit)
include hm hy hz
theorem coupling_with_convolution (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w_sets Unit) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (y ⊞₂ z) (y' ⊞₂ z') = ((step_function_structure_entropy_decomposition_determinant.joint_step_measure y y').prod (step_function_structure_entropy_decomposition_determinant.joint_step_measure z z')).map fun p => p.1 + p.2 :=
  (indep_aux_pair h c c').coupling_with_convolution hy hz hy' hz'
theorem indep_dist_pythagorean (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w_sets Unit)
    (h0 : y.step_mean = y'.step_mean) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (indep_aux_pair h c c').indep_dist_pythagorean hy hz hy' hz' hm h0
end finite_strict_complete_distance.Indep

theorem product_multiplicativity_entropy_decomposition_determinant.indep_2 {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {K : Type} [Field K]
    {M : finite_strict_complete_distance.{u} K} {Q : path_x N → Prop} {F : path_x N → M.F} (h : product_multiplicativity_entropy_decomposition_determinant Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set Q F I) ι S})
      fun ι _ => {S | matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end entropy_decomposition_determinant
