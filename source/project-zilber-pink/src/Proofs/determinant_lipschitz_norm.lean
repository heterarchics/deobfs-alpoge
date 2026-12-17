module

public import Proofs.scaled_product_modules
import Proofs.interval_submodule_maps
import Proofs.chain_submodule_lifting
import Proofs.submodule_determinant_lift
import Proofs.quotient_module_lift_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open normed_smul_metric_space
namespace chain_transfer_class
variable (d : chain_transfer_class M N)
@[simp] theorem step_eval_eq (x : M.F) (a : ℝ) : (d.to_module_map x).step a = d.to_onnf_abbrev Unit (x.step a) := rfl
include d in
theorem lift_sum_formula : N.lift_sum_formula = M.lift_sum_formula := by
  rw [finite_strict_complete_distance.lift_sum_formula, finite_strict_complete_distance.lift_sum_formula, ← d.quotient_top_decomposition Unit, d.length_preserved_by_graded]
theorem determinant_bot_eq_bot : d.to_onnf_abbrev ι ⊥ = ⊥ := by
  by_contra kernel_nonzero
  have hlt := val_strictMono_x (bot_lt_iff_ne_bot.2 kernel_nonzero)
  simp only [d.length_preserved_by_graded, rank_bot_zero, lt_self_iff_false] at hlt
theorem determinant_map_equiv [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : d.to_onnf_abbrev κ (A.map t) = (d.to_onnf_abbrev ι A).map t :=
  chain_submodule_lifts.determinant_map_equiv d h' A
theorem determinant_prod_distributes {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.to_onnf_abbrev (ι × J) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => d.to_onnf_abbrev ι (A j) :=
  chain_submodule_lifts.determinant_prod_distributes d A
theorem determinant_lipschitz_one : LipschitzWith 1 d.to_module_map :=
  step_function_structure_entropy_decomposition_determinant.map_lipschitz_one (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit)
theorem determinant_increases_distance (x y : M.F) : fin_sum_inclusion x y ≤ fin_sum_inclusion (d.to_module_map x) (d.to_module_map y) :=
  (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) x y).1
theorem determinant_preserves_norm (x : M.F) : p_adic_norm_formula (d.to_module_map x) = p_adic_norm_formula x :=
  (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) x x).2
theorem determinant_preserves_first_component (x : M.F) : (d.to_module_map x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_measure (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) x
theorem determinant_preserves_second_component (x : M.F) : (d.to_module_map x).step_mean = x.step_mean :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_mean (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) x
theorem equivariant_map_smul (t : ℝ≥0) (x : M.F) : d.to_module_map (t • x) = t • d.to_module_map x :=
  step_function_structure_entropy_decomposition_determinant.map_smul_orthogonal_pair_lattice_steps (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) t x
theorem determinant_zero : d.to_module_map 0 = 0 :=
  step_function_structure_entropy_decomposition_determinant.map_zero_orthogonal_pair_lattice_steps (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit)
theorem equivariant_map_additive {x y : M.F} (h : fin_sum_inclusion (d.to_module_map x) (d.to_module_map y) = fin_sum_inclusion x y) :
    d.to_module_map (x ⊞₂ y) = d.to_module_map x ⊞₂ d.to_module_map y :=
  step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_add_hom (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) x y h
theorem determinant_preserves_relation {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (e : dist (d.to_module_map x) (d.to_module_map x') = dist x x') :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map x) (d.to_module_map x') :=
  step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair.map_step_function (d.to_onnf_abbrev Unit) (d.length_preserved_by_graded Unit) (d.quotient_top_decomposition Unit) h e
end chain_transfer_class

namespace filtration_x
variable (C : M.filtration_x)
theorem triangle_inequality_gsm (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  chain_submodule_lifts.triangle_inequality_gsm C j
theorem comorphism_inter_preserved (S T : M.Sub ι) : theta_log_map (C.chain_order_hom ι S ⊓ C.chain_order_hom ι T) =
    ∑ j, theta_log_map (interval_submodule_map (C.triangle_inequality_gsm j) ι S ⊓ interval_submodule_map (C.triangle_inequality_gsm j) ι T) :=
  chain_submodule_lifts.comorphism_inter_preserved C S T
theorem chain_complex_hom_existence : ∃ φ : (finite_strict_complete_distance.iInf_mem_x fun j => M.interval_module _ _ (C.triangle_inequality_gsm j)).tomatroid_structure_entropy_decomposition_determinant_4.Hom C.to_onnf_abbrev.tomatroid_structure_entropy_decomposition_determinant_4,
    preserves_length φ ∧ ∀ ι [Fintype ι] (S : M.Sub ι),
      φ.app ι (matroid_structure_entropy_decomposition_determinant_4.pi_submodule_lift_algebraic_endomorphism_submodule fun j => interval_submodule_map (C.triangle_inequality_gsm j) ι S) = C.chain_order_hom ι S :=
  chain_submodule_lifts.chain_complex_hom_existence C
theorem pi_group_action_lift {G : Type} [Group G] (a : group_action_on_matroid G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : group_action_on_matroid G C.to_onnf_abbrev, C.map_gen_x.cone_group_action_compat a b ∧
      ∀ g ι [Fintype ι] S, strict_complete_distance.lift ((b.hom g).app ι S) = (a.hom g).app _ (strict_complete_distance.lift S) :=
  chain_submodule_lifts.pi_group_action_lift C a h
theorem approximation_preserved_under_map_chain_submodule_lifts {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hc : ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (C.c j)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (C.chain_module_map n) (C.chain_module_map n') :=
  chain_submodule_lifts.approximation_preserved_under_map_chain_submodule_lifts C h hc
end filtration_x

section section_start_5
variable {b a : M.Sub Unit} (h : b ≤ a)
open interval_module_maps
@[simp] theorem step_commutes_with_lift (x : M.F) (c : ℝ) : (lattice_homomorphism_construction h x).step c = interval_submodule_map h Unit (x.step c) := rfl
theorem map_is_surjective_matroid_filtration_valuation : Function.Surjective (interval_submodule_map h ι) :=
  fun T => ⟨gen_set_at_j T, submodule_interval_inverse_left_inv T⟩
theorem map_le_iff_matroid_filtration_valuation {S T : M.Sub ι} :
    interval_submodule_map h ι S ≤ interval_submodule_map h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← lift_sub_le_iff, of_interval_module_maps, of_interval_module_maps]
  exact ⟨fun l => le_sup_left.trans l, fun l => sup_le l le_sup_right⟩
theorem map_preserves_meet_matroid_filtration_valuation {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    interval_submodule_map h ι (S ⊓ T) = interval_submodule_map h ι S ⊓ interval_submodule_map h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono h)
  apply lift_sub_injective
  rw [lift_sub_inf, of_interval_module_maps, of_interval_module_maps, of_interval_module_maps, sup_eq_left.2 hb,
    inf_inf_distrib_right, sup_comm _ (b.pow ι), sup_comm _ (b.pow ι), sup_inf_assoc_of_le _ hb]
theorem map_preserves_join_matroid_filtration_valuation {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    interval_submodule_map h ι (S ⊔ T) = interval_submodule_map h ι S ⊔ interval_submodule_map h ι T := by
  apply lift_sub_injective
  rw [lift_sub_sup, of_interval_module_maps, of_interval_module_maps, of_interval_module_maps, inf_eq_left.2 hT, sup_comm S T,
    sup_inf_assoc_of_le S hT, sup_comm T, sup_sup_distrib_right]
theorem map_map_le_map (t : Matrix κ ι R) (S : M.Sub ι) :
    (interval_submodule_map h ι S).map t ≤ interval_submodule_map h κ (S.map t) := by
  rw [← lift_sub_le_iff, map_matrix_interval_module_maps, of_interval_module_maps, of_interval_module_maps, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity]
  exact sup_le (sup_le (le_sup_of_le_left (le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t inf_le_left)
    ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t inf_le_right).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps t a))))
    (le_sup_of_le_right (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps t b))) le_sup_right
theorem map_map_eq_map (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    interval_submodule_map h κ (S.map t) = (interval_submodule_map h ι S).map t := by
  refine le_antisymm ?_ (map_map_le_map h t S)
  rw [← lift_sub_le_iff, map_matrix_interval_module_maps, of_interval_module_maps, of_interval_module_maps, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t le_sup_left)) _
theorem fact_b_le_a_instance_matroid_filtration_valuation_3 (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (lattice_homomorphism_construction h x) (lattice_homomorphism_construction h y) = step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation b a x) (step_function_structure_entropy_decomposition_determinant.lift_zmod_equidistribution_approximation b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [rel_via_interval_sub_equiv, rel_via_interval_sub_equiv]
  exact step_function_structure_entropy_decomposition_determinant.gauge_preserved _ _ _ (fun c e => (interval_sub_equiv h).map_inf c e) _ _
theorem map_is_lipschitz_matroid_filtration_valuation : LipschitzWith 1 (lattice_homomorphism_construction h) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [lattice_homomorphism_construction] using step_function_structure_entropy_decomposition_determinant.dist_lipschitz_sqrt (interval_submodule_map h Unit) 1 (interval_val_lipschitz h) (interval_map_preserves_top h Unit)
      (interval_map_preserves_bot h Unit) x y
end section_start_5
end finite_strict_complete_distance

end entropy_decomposition_determinant
