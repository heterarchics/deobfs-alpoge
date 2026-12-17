module

public import Proofs.mass_distribution_step_fn
public import Proofs.matrix_right_inverse
import Proofs.independent_sublattice_measure
import Proofs.lattice_valuation_preservation
import Proofs.submodule_rel_tendsto
import Proofs.empty_module_17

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

structure matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.reindex_T t ∈ 𝒲 ι
theorem matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} (𝒰 : Set (M.Sub Unit)) : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation fun ι _ => {S | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive 𝒰 ι S} :=
  ⟨fun ι _ => .bot ι, fun _ hA _ hB => .inf hA hB, fun _ hA _ hB => .sup hA hB, fun t _ h => .map t h,
    fun t _ h => .comap t h⟩
theorem finite_strict_complete_distance.closure_system_from_set_alt {M : finite_strict_complete_distance.{u} R} (𝒰 : Set (M.Sub Unit)) : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation fun ι _ => M.approximable_set_matroid_filtration_valuation 𝒰 ι := by
  have lift : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.approximable_set_matroid_filtration_valuation 𝒰 ι ↔ ∃ B, (M.place_hom_to_valuation 𝒰).app ι B = A :=
    (M.mem_range_iff_mem 𝒰).symm
  refine ⟨fun ι _ => lift.2 ⟨⊥, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_bot_hom_submodule_lattice_action_2 _⟩, fun _ hA _ hB => ?_, fun _ hA _ hB => ?_, fun t _ hA => ?_,
    fun t _ hA => ?_⟩ <;> obtain ⟨A, rfl⟩ := lift.1 hA
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_inf_hom_submodule_lattice_action_2 _ A B⟩
  · obtain ⟨B, rfl⟩ := lift.1 hB
    exact lift.2 ⟨_, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_sup_hom_submodule_lattice_action_2 _ A B⟩
  · exact lift.2 ⟨_, matroid_structure_entropy_decomposition_determinant_2.Hom.graded_component_homomorphism_compat _ t A⟩
  · exact lift.2 ⟨_, matroid_structure_entropy_decomposition_determinant_2.Hom.reindex_t_app _ t A⟩

namespace matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲)
include c
private theorem top (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix ι ι R) _ (c.bot ι)
private theorem Sub_prod {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι} (h : ∀ j, A j ∈ 𝒲 ι) :
    matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod A ∈ 𝒲 (ι × J) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_eq_inf_map]
  exact Finset.inf_induction (c.top _) c.inf fun j _ => c.comap _ _ (h j)
private def closure_system_sublattice : Sublattice (M.Sub Unit) := ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation

namespace matroid_structure_entropy_decomposition_determinant_2.Sub
variable {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
private theorem tensor_submodule_membership {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rel_prod_x T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr mem_sub_iSup (mem_sub_comap.trans ?_)
  rw [matrix_vecMul_of_selection_matrix Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact mem_sub_iSup
open Classical in
theorem swap_comap (S : M.Sub ι) (T : M.Sub κ) :
    T.rel_prod_x S = (S.rel_prod_x T).reindex_T fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 :=
  sub_ext_iff_mem fun x => by
    refine Iff.trans ?_ mem_sub_comap.symm
    rw [matrix_vecMul_of_selection_matrix Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact tensor_submodule_membership.trans (and_comm.trans (tensor_submodule_membership (x := fun k => x k.swap)).symm)
open Classical in
theorem unit_comap (S : M.Sub ι) (U : M.Sub Unit) :
    S.rel_prod_x U = (S ⊓ U.pow ι).reindex_T fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 :=
  sub_ext_iff_mem fun x => by
    refine Iff.trans ?_ mem_sub_comap.symm
    rw [matrix_vecMul_of_selection_matrix (fun i => (i, ())) _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
    exact tensor_submodule_membership.trans (and_congr ⟨fun h => h (), fun h _ => h⟩ (mem_sub_pow (x := fun i => x (i, ()))).symm)

private theorem biunion_inf_unit_distributes (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (Sub_prod fun i => V i ⊓ U) = Sub_prod V ⊓ U.pow (Unit × κ) :=
  sub_ext_iff_mem fun x => by
    simp only [mem_submodule_inf_iff, mem_sub_iSup, mem_sub_pow, forall_and, Prod.forall]
    exact and_congr Iff.rfl ⟨fun h _ => h, fun h => h ()⟩
end matroid_structure_entropy_decomposition_determinant_2.Sub

namespace finite_strict_complete_distance
variable {M : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem rank_invariant_under_permutation_matrix (e : κ ≃ ι) (t : Matrix κ ι R) (h₁ : ∀ k, t k (e k) = 1)
    (h₀ : ∀ k i, i ≠ e k → t k i = 0) (X : M.Sub κ) : log_cubed_bound (M := M) (X.reindex_T t) = log_cubed_bound X := by
  have surjective_cover : (X.reindex_T t).map t = X := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_ext_iff_mem fun y => by
    simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matrix_vecMul_of_selection_matrix e t h₁ h₀]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa using hy, by simp⟩⟩
  have ker : X.reindex_T t ⊓ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t ⊥ = ⊥ := bot_unique fun x hx => matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.2 <| by
    have := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff.1 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap.1 hx.2)
    rw [matrix_vecMul_of_selection_matrix e t h₁ h₀] at this
    exact funext fun i => by simpa using congrFun this (e.symm i)
  rw [entropy_map_add_comap t, surjective_cover, ker, val_bot_eq_zero_matroid_filtration_valuation, add_zero]
open Classical in
private theorem rank_prod_sub_symm (S : M.Sub ι) (T : M.Sub κ) : log_cubed_bound (M := M) (T.rel_prod_x S) = log_cubed_bound (M := M) (S.rel_prod_x T) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.swap_comap]
  exact rank_invariant_under_permutation_matrix (Equiv.prodComm ι κ) _ (fun k => by simp) (fun k i h => ite_eq_right fun e => h (by simp [e])) _
open Classical in
private theorem rank_combine_with_unit_submodule (S : M.Sub ι) (U : M.Sub Unit) :
    log_cubed_bound (M := M) (S.rel_prod_x U) = log_cubed_bound (M := M) (S ⊓ U.pow ι) := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.unit_comap]
  exact rank_invariant_under_permutation_matrix (Equiv.prodPUnit ι).symm _ (fun k => by simp)
    (fun k i h => ite_eq_right fun e => h (by simp [e])) _

end finite_strict_complete_distance

def finite_strict_complete_distance.Indep (M : finite_strict_complete_distance.{u} R) (𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ w_sets κ,
    finite_strict_complete_distance.log_cubed_bound (M := M) (S.rel_prod_x T) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound T

namespace finite_strict_complete_distance.Indep
variable {M : finite_strict_complete_distance.{u} R} {𝒲 w_sets : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type} [Fintype ι]
  [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 w_sets) : M.Indep w_sets 𝒲 := fun T hT S hS => by
  rw [rank_prod_sub_symm, h S hS T hT, mul_comm]
variable (h : M.Indep 𝒲 w_sets) (c : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation 𝒲) (c' : matroid_structure_entropy_decomposition_determinant_2.ring_like_structure_on_relation w_sets)
include h c c'
theorem indep_unit_intersection {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ w_sets Unit) :
    finite_strict_complete_distance.log_cubed_bound (M := M) (S ⊓ U.pow ι) = finite_strict_complete_distance.log_cubed_bound S * finite_strict_complete_distance.log_cubed_bound U := by
  rw [← rank_combine_with_unit_submodule, h S hS U hU]
theorem indep_matrix_sub_intersection (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ w_sets Unit) : matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v (fun i => V i ⊓ U) = matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v V ⊓ U.pow ι := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_eq_map, matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image_eq_map, matroid_structure_entropy_decomposition_determinant_2.Sub.biunion_inf_unit_distributes]
  generalize (fun j (p : Unit × κ) => v j p.2 : Matrix ι (Unit × κ) R) = t
  have hS := c.Sub_prod hV
  refine rank_antisymm_matroid_filtration_valuation_2 (le_inf (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono t inf_le_left)
    ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono t inf_le_right).trans (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_map_le t U))) ?_
  have h₁ := entropy_map_add_comap (M := M) t (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod V ⊓ U.pow _)
  rw [inf_right_comm, h.indep_unit_intersection c c' hS hU, h.indep_unit_intersection c c' (c.inf _ hS _ (c.comap t _ (c.bot ι))) hU,
    entropy_map_add_comap t (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod V)] at h₁
  rw [h.indep_unit_intersection c c' (c.map t _ hS) hU]
  linarith
private theorem indep_aux_antisymm : independent_sublattice_pair (L := M.Sub Unit) c.closure_system_sublattice c'.closure_system_sublattice :=
  ⟨c.bot _, c.top _, c'.bot _, c'.top _, fun U hU V hV => by
    simpa only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_pow_unit_eq_id, val_unfold] using h.indep_unit_intersection c c' hU hV⟩
variable {y y' z z' : M.F} (hm : M.top_val = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ w_sets Unit)
include hm hy hz
theorem indep_pairing_additive (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w_sets Unit) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (y ⊞₂ z) (y' ⊞₂ z') = ((step_function_structure_entropy_decomposition_determinant.joint_step_measure y y').prod (step_function_structure_entropy_decomposition_determinant.joint_step_measure z z')).map fun p => p.1 + p.2 :=
  (h.indep_aux_antisymm c c').indep_pairing_additive hy hz hy' hz'
theorem indep_distance_pythagorean (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ w_sets Unit)
    (h0 : y.step_mean = y'.step_mean) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (h.indep_aux_antisymm c c').indep_distance_pythagorean hy hz hy' hz' hm h0
end finite_strict_complete_distance.Indep

theorem product_multiplicativity_entropy_decomposition_determinant.indep_pair_indep {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K}
    {Q : path_x N → Prop} {F : path_x N → M.F} (h : product_multiplicativity_entropy_decomposition_determinant Q F) {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set Q F I) ι S}) fun ι _ => {S | matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set Q F I') ι S} :=
  fun S hS T hT => h I I' hd S T hS hT

end entropy_decomposition_determinant
