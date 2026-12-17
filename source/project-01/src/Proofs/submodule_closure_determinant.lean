module

public import Proofs.submodule_pi_lift_kronecker

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub finite_strict_complete_distance
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section submodule_morphism
variable (d : submodule_morphism M N)
theorem projection_commutes_with_matrix_map [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.subring_of_pairs κ (A.map t) = (d.subring_of_pairs ι A).map t := by
  refine (rank_antisymm_matroid_filtration_valuation_2 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.length_preserved_by_graded, rank_map_eq_rank_of_ker_trivial (sub_comap_bot_eq_bot h), rank_map_eq_rank_of_ker_trivial (sub_comap_bot_eq_bot h), d.length_preserved_by_graded]

theorem projection_commutes_with_pi_sub {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.subring_of_pairs (ι × J) (Sub.Sub_prod A) = Sub.Sub_prod fun j => d.subring_of_pairs ι (A j) := by
  refine rank_antisymm_matroid_filtration_valuation_2 (fun x hx => Sub.mem_sub_iSup.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.Sub_prod A ≤ (A j).reindex_T (if_then_pick R fun i => (i, j)) := fun y hy => sub_comap_of_linearMap_mem.2 (Sub.mem_sub_iSup.1 hy j)
    exact sub_comap_of_linearMap_mem.1 (d.le_comap _ _ ((d.subring_of_pairs _).mono le hx))
  · simp only [d.length_preserved_by_graded, entropy_pi_eq_sum]

end submodule_morphism

section section_start_3
variable {b a : M.Sub Unit} {h : b ≤ a}
def gen_set_at_j (X : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : M.Sub ι := alg_indep_elim (strict_complete_distance.lift X)

theorem lift_sub_inf (X Y : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : gen_set_at_j (X ⊓ Y) = gen_set_at_j X ⊓ gen_set_at_j Y :=
  (congrArg alg_indep_elim (strict_complete_distance.lift_inf_2 X Y)).trans (inf_chain_submodule_lifts _ _)

theorem lift_sub_sup (X Y : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : gen_set_at_j (X ⊔ Y) = gen_set_at_j X ⊔ gen_set_at_j Y :=
  (congrArg alg_indep_elim (strict_complete_distance.lift_sup_2 X Y)).trans (sup_chain_submodule_lifts _ _)

theorem closure_top_eq_a_pow : gen_set_at_j (⊤ : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) = a.pow ι := (congrArg alg_indep_elim strict_complete_distance.lift_top_2).trans (comap_prod_x a)

theorem bot_sub_eq_pow_succ : gen_set_at_j (⊥ : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) = b.pow ι := (congrArg alg_indep_elim strict_complete_distance.g_lift_bottom_is_bottom).trans (comap_prod_x b)

theorem closure_map_matrix (t : Matrix κ ι R) (X : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) :
    gen_set_at_j (X.map t : (M.quotient_module_matroid_filtration_valuation b a h).Sub κ) = (gen_set_at_j X).map t ⊔ b.pow κ :=
  (congrArg alg_indep_elim (lift_map_matrix_product_matroid_lift_2 t X)).trans (by rw [sup_chain_submodule_lifts, induced_map_commutes_with_map, comap_prod_x, gen_set_at_j])

theorem closure_comap_matrix (t : Matrix κ ι R) (X : (M.quotient_module_matroid_filtration_valuation b a h).Sub κ) :
    gen_set_at_j (X.reindex_T t : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) = (gen_set_at_j X).reindex_T t ⊓ a.pow ι :=
  (congrArg alg_indep_elim (lift_kronecker_map_eq_inf t X)).trans (by rw [inf_chain_submodule_lifts, comap_matrix, comap_prod_x, gen_set_at_j])

theorem closure_ge_b_pow (X : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : b.pow ι ≤ gen_set_at_j X :=
  (comap_prod_x b).symm.trans_le (monotone_chain_submodule_lifts (lift_lower_bound_chain_submodule_lifts X))

theorem closure_le_a_pow (X : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : gen_set_at_j X ≤ a.pow ι :=
  (monotone_chain_submodule_lifts (lift_upper_bound_chain_submodule_lifts X)).trans_eq (comap_prod_x a)

theorem closure_decomposition (X : (M.quotient_module_matroid_filtration_valuation b a h).Sub ι) : r_log_bound X = r_log_bound (gen_set_at_j X) - r_log_bound (M := M) (b.pow ι) := by
  rw [gen_set_at_j, antitone_seq_converges, ← comap_prod_x, antitone_seq_converges]
  exact lift_subtraction X

theorem closure_of_restrict_eq_meet_join (S : M.Sub ι) : gen_set_at_j (quotient_subspace_map h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg alg_indep_elim (strict_complete_distance.lift_galois_connection_eq_inf_sup _)).trans (by rw [sup_chain_submodule_lifts, inf_chain_submodule_lifts, map_inverse, comap_prod_x, comap_prod_x])
end section_start_3

variable (C : M.filtration_x)
theorem chain_antitone (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def span_power (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.subring_of_pairs.Sub ι) : M.Sub (ι × Unit × Fin C.n) := strict_complete_distance.lift X

variable {C} in
theorem lift_le_of_bound {X Y : C.subring_of_pairs.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := strict_complete_distance.lift_le_of_bound

variable {C} in
theorem lift_injective_chain_submodule_lifts {X Y : C.subring_of_pairs.Sub ι} (h : lift C X = lift C Y) : X = Y := strict_complete_distance.tensor_product_lift_injective h

theorem lift_inf_2 (X Y : C.subring_of_pairs.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := strict_complete_distance.lift_inf_2 X Y

theorem lift_sup_2 (X Y : C.subring_of_pairs.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := strict_complete_distance.lift_sup_2 X Y

theorem lift_top_2 : lift C (⊤ : C.subring_of_pairs.Sub ι) = main_existence_theorem_homogeneous_approximation_4 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  strict_complete_distance.lift_top_2.trans (submodule_pi_lift_pow_eq _)

theorem g_lift_bottom_is_bottom : lift C (⊥ : C.subring_of_pairs.Sub ι) = main_existence_theorem_homogeneous_approximation_4 fun j : Fin C.n => (C.c j.succ).pow ι :=
  strict_complete_distance.g_lift_bottom_is_bottom.trans (submodule_pi_lift_pow_eq _)

theorem lift_map_eq_decompose (S : M.Sub ι) : lift C (C.filtration_order_embedding ι S) = main_existence_theorem_homogeneous_approximation_4 (span_power C S) :=
  sub_ext_iff_mem fun x => (C.filtration_embedding_membership S x).trans submodule_pi_lift_mem.symm

theorem rank_lift_decomposition_chain_submodule_lifts_2 {X : C.subring_of_pairs.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = main_existence_theorem_homogeneous_approximation_4 Y) :
    r_log_bound X = ∑ j, (r_log_bound (Y j) - r_log_bound (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← sum_chain_submodule_lifts, ← sum_chain_submodule_lifts, ← h, ← submodule_pi_lift_pow_eq]
  exact lift_subtraction X

theorem rank_meet_lift_decomposition (S T : M.Sub ι) : r_log_bound (C.filtration_order_embedding ι S ⊓ C.filtration_order_embedding ι T) =
    ∑ j, (r_log_bound (span_power C S j ⊓ span_power C T j) - r_log_bound (M := M) ((C.c j.succ).pow ι)) :=
  rank_lift_decomposition_chain_submodule_lifts_2 C (by rw [lift_inf_2, lift_map_eq_decompose, lift_map_eq_decompose, pi_sub_lift_inf])

theorem rank_meet_lift_alternate (S T : M.Sub ι) : r_log_bound (C.filtration_order_embedding ι S ⊓ C.filtration_order_embedding ι T) =
    ∑ j, r_log_bound (quotient_subspace_map (chain_antitone C j) ι S ⊓ quotient_subspace_map (chain_antitone C j) ι T) := by
  rw [rank_meet_lift_decomposition]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [closure_decomposition, lift_sub_inf, closure_of_restrict_eq_meet_join, closure_of_restrict_eq_meet_join, span_power, span_power]

theorem exists_action_lift {G : Type} [Group G] (a : finite_strict_complete_distance.group_action_on_matroid G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : finite_strict_complete_distance.group_action_on_matroid G C.subring_of_pairs, C.map_gen_x.equivariant_submodule_morphism a b ∧
      ∀ g ι [Fintype ι] S, strict_complete_distance.lift ((b.hom g).app ι S) = (a.hom g).app _ (strict_complete_distance.lift S) := by
  obtain ⟨b, hb⟩ := a.togroup_action_on_matroid.lift_3 C.filtration_succ_le_castSucc (fun g => by simp only [Hom.hom_commutes_with_sInf, h])
    (fun g => by simp only [Hom.hom_commutes_with_sInf, h])
  refine ⟨⟨b, fun g => rel_preserving_hom_is_isomorphism fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.hom_is_group_hom g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine lift_injective_chain_submodule_lifts ((lift_map_eq_decompose C _).trans (Eq.trans ?_ (hb g ι (C.filtration_order_embedding ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.filtration_order_embedding ι S))
  rw [lift_map_eq_decompose, hom_map_pi_sub_lift]
  simp only [span_power, Hom.hom_map_sup_hom_submodule_lattice_action_2, Hom.hom_map_inf_hom_submodule_lattice_action_2, Hom.hom_commutes_with_pow, h]
  rfl

theorem rank_diag_eq (S : M.Sub ι) : r_log_bound (C.filtration_order_embedding ι S) = r_log_bound S := C.map_gen_x.length_preserved_by_graded ι S

theorem compl_lift_preserved_chain_submodule_lifts_2 {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.filtration_order_embedding Unit X) (C.filtration_order_embedding Unit Y) := by
  have sup : C.filtration_order_embedding Unit X ⊔ C.filtration_order_embedding Unit Y = ⊤ := by
    refine top_unique (lift_le_of_bound.1 ?_)
    rw [lift_top_2, lift_sup_2, lift_map_eq_decompose, lift_map_eq_decompose, ← pi_sub_lift_sup]
    refine pi_sub_lift_mono fun j => ?_
    simp only [span_power, sub_pow_unit_eq_id]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (valued_complete_lattice.val_nonpos_eq_bot ?_), codisjoint_iff.2 sup⟩
  have h₁ := modular_law (C.filtration_order_embedding Unit X) (C.filtration_order_embedding Unit Y)
  have h₂ := modular_law X Y
  have h₃ : r_log_bound (⊤ : C.subring_of_pairs.Sub Unit) = r_log_bound (⊤ : M.Sub Unit) :=
    (congrArg r_log_bound (C.map_gen_x.map_top_is_top _)).symm.trans (rank_diag_eq C ⊤)
  rw [sup, rank_diag_eq, rank_diag_eq] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, val_bot_eq_zero_matroid_filtration_valuation] at h₂
  rw [val_unfold]
  linarith

theorem chain_equiv_preserved {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hc : ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (C.c j)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (C.step_chart_map n) (C.step_chart_map n') := by
  have atoms : {a : ℝ | 0 < n.ad_equiv_t_scalar_action {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.ad_equiv_t_scalar_action) measurable_id
  refine step_function_structure_entropy_decomposition_determinant.dual_of_dense_complement (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.ad_equiv_t_scalar_action {a} = 0 := by simpa using ha
  exact compl_lift_preserved_chain_submodule_lifts_2 C (h.ker_range_is_compl ha) fun j => (h.stab_iff_stabilizes_all_pi _).1 (hc j) a ha
end chain_submodule_lifts

end entropy_decomposition_determinant
