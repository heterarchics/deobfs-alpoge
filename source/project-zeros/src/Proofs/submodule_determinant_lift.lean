module

public import Proofs.kron_prod_submodule_lattice

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace chain_submodule_lifts
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {R : Type} [CommRing R] {M N : finite_strict_complete_distance.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem ker_of_right_inverse_is_bot {P : finite_strict_complete_distance.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (M := P.tomatroid_structure_entropy_decomposition_determinant_4) t ⊥ = ⊥ := by
  ext x
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, sub_bot_coe, sub_bot_coe, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← matrix_vec_mul_one (R := R) x, ← h, tensor_action_mul, hx, map_zero], (· ▸ map_zero _)⟩

section chain_transfer_class
variable (d : chain_transfer_class M N)

theorem determinant_map_equiv [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.to_onnf_abbrev κ (A.map t) = (d.to_onnf_abbrev ι A).map t := by
  refine (rank_antisymm_matroid_filtration_valuation_3 (d.map_le t A) ?_).symm
  rw [d.length_preserved_by_graded, rank_map_of_ker_trivial (ker_of_right_inverse_is_bot (P := M) h),
    rank_map_of_ker_trivial (ker_of_right_inverse_is_bot (P := N) h), d.length_preserved_by_graded]

theorem determinant_prod_distributes {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.to_onnf_abbrev (ι × J) (Sub.iInf_mem_x A) = Sub.iInf_mem_x fun j => d.to_onnf_abbrev ι (A j) := by
  refine rank_antisymm_matroid_filtration_valuation_3 ?_ (by simp only [rank_of_pi_sub_eq_sum_rank, d.length_preserved_by_graded, le_refl])
  rw [sub_supr_eq_inf_comap, sub_supr_eq_inf_comap]
  exact Finset.le_inf fun j _ =>
    ((d.to_onnf_abbrev _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end chain_transfer_class

section section_start_2
variable {b a : M.Sub Unit} {h : b ≤ a}
def gen_set_at_j (X : (M.interval_module b a h).Sub ι) : M.Sub ι := submodule_fst_comap (strict_complete_distance.lift X)

theorem lift_sub_inf (X Y : (M.interval_module b a h).Sub ι) : gen_set_at_j (X ⊓ Y) = gen_set_at_j X ⊓ gen_set_at_j Y :=
  (congrArg submodule_fst_comap (strict_complete_distance.lift_preserves_inf_product_matroid_lift X Y)).trans (restrict_inf_x _ _)

theorem lift_sub_sup (X Y : (M.interval_module b a h).Sub ι) : gen_set_at_j (X ⊔ Y) = gen_set_at_j X ⊔ gen_set_at_j Y :=
  (congrArg submodule_fst_comap (strict_complete_distance.lift_preserves_sup_product_matroid_lift X Y)).trans (restrict_sup _ _)

theorem maps_top : gen_set_at_j (⊤ : (M.interval_module b a h).Sub ι) = a.pow ι :=
  (congrArg submodule_fst_comap strict_complete_distance.lift_top_x).trans (restrict_pow_eq_pow a)

theorem maps_bot : gen_set_at_j (⊥ : (M.interval_module b a h).Sub ι) = b.pow ι :=
  (congrArg submodule_fst_comap strict_complete_distance.lift_bot_x).trans (restrict_pow_eq_pow b)

theorem map_matrix_interval_module_maps (t : Matrix κ ι R) (X : (M.interval_module b a h).Sub ι) :
    gen_set_at_j (X.map t : (M.interval_module b a h).Sub κ) = (gen_set_at_j X).map t ⊔ b.pow κ :=
  (congrArg submodule_fst_comap (chain_submodule_lifts.lift_map_matrix_product_matroid_lift_3 t X)).trans (by rw [restrict_sup, restrict_map_matrix, restrict_pow_eq_pow]; rfl)

theorem closure_comap_matrix_inf_upper_bound (t : Matrix κ ι R) (X : (M.interval_module b a h).Sub κ) :
    gen_set_at_j (X.preimage_2 t : (M.interval_module b a h).Sub ι) = (gen_set_at_j X).preimage_2 t ⊓ a.pow ι :=
  (congrArg submodule_fst_comap (chain_submodule_lifts.comap_matrix_lift t X)).trans (by rw [restrict_inf_x, restrict_comap_matrix, restrict_pow_eq_pow]; rfl)

theorem b_pow_le (X : (M.interval_module b a h).Sub ι) : b.pow ι ≤ gen_set_at_j X :=
  (restrict_pow_eq_pow b).ge.trans (restrict_mono_2 (lift_ge_lower_bound X))

theorem val_le_pow_upper (X : (M.interval_module b a h).Sub ι) : gen_set_at_j X ≤ a.pow ι :=
  (restrict_mono_2 (lift_le_upper_bound X)).trans (restrict_pow_eq_pow a).le

theorem closure_length_subtraction (X : (M.interval_module b a h).Sub ι) : is_pow_of_succ X = is_pow_of_succ (gen_set_at_j X) - is_pow_of_succ (M := M) (b.pow ι) :=
  (rank_lift_decomposition_chain_submodule_lifts_3 X).trans (by rw [gen_set_at_j, ← restrict_pow_eq_pow b, chain_submodule_lifts.lift_comp_eq_id, chain_submodule_lifts.lift_comp_eq_id])

theorem of_interval_module_maps (S : M.Sub ι) : gen_set_at_j (interval_submodule_map h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show submodule_fst_comap (strict_complete_distance.lift (strict_complete_distance.lift_to_power h (rel_C_L_finite _ _) (S.preimage_2 (ite_choice R fun i => (i, ()))))) = _
  rw [strict_complete_distance.lift_formula, restrict_sup, restrict_inf_x, restrict_comap_incl_eq_id, restrict_pow_eq_pow, restrict_pow_eq_pow]
end section_start_2

variable (C : M.filtration_x)
theorem difference_lower_bound (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

def rep_level_set (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.to_onnf_abbrev.Sub ι) : M.Sub (ι × Unit × Fin C.n) := strict_complete_distance.lift X

variable {C} in
theorem lift_le_of_uniform_bound {X Y : C.to_onnf_abbrev.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := strict_complete_distance.lift_le_of_uniform_bound

variable {C} in
theorem lift_injective_chain_submodule_lifts {X Y : C.to_onnf_abbrev.Sub ι} (h : lift C X = lift C Y) : X = Y := strict_complete_distance.lift_injective_product_matroid_lift h

theorem lift_preserves_inf_product_matroid_lift (X Y : C.to_onnf_abbrev.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := strict_complete_distance.lift_preserves_inf_product_matroid_lift X Y

theorem lift_preserves_sup_product_matroid_lift (X Y : C.to_onnf_abbrev.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := strict_complete_distance.lift_preserves_sup_product_matroid_lift X Y

theorem lift_top_x : lift C (⊤ : C.to_onnf_abbrev.Sub ι) = block_diagonal_matrix_house_bound_infrastructure fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  strict_complete_distance.lift_top_x.trans (iSup_pow_eq_map _)

theorem lift_bot_x : lift C (⊥ : C.to_onnf_abbrev.Sub ι) = block_diagonal_matrix_house_bound_infrastructure fun j : Fin C.n => (C.c j.succ).pow ι :=
  strict_complete_distance.lift_bot_x.trans (iSup_pow_eq_map _)

theorem lift_chain_hom_eq_transfer (S : M.Sub ι) : lift C (C.chain_order_hom ι S) = block_diagonal_matrix_house_bound_infrastructure (rep_level_set C S) := by
  ext x
  simp only [lift, filtration_x.lift_chain_hom_mem, pi_submodule_lift_mem, rep_level_set]

theorem length_lift_as_sum {X : C.to_onnf_abbrev.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = block_diagonal_matrix_house_bound_infrastructure Y) :
    is_pow_of_succ X = ∑ j, (is_pow_of_succ (Y j) - is_pow_of_succ (M := M) ((C.c j.succ).pow ι)) :=
  (rank_lift_decomposition_chain_submodule_lifts_3 X).trans (by
    rw [show strict_complete_distance.lift X = block_diagonal_matrix_house_bound_infrastructure Y from h, iSup_pow_eq_map, support_iSup_eq_sum_support, support_iSup_eq_sum_support, Finset.sum_sub_distrib])

theorem length_inf_comap_as_sum (S T : M.Sub ι) : is_pow_of_succ (C.chain_order_hom ι S ⊓ C.chain_order_hom ι T) =
    ∑ j, (is_pow_of_succ (rep_level_set C S j ⊓ rep_level_set C T j) - is_pow_of_succ (M := M) ((C.c j.succ).pow ι)) :=
  length_lift_as_sum C (by rw [lift_preserves_inf_product_matroid_lift, lift_chain_hom_eq_transfer, lift_chain_hom_eq_transfer, ← prod_submodule_inf])

theorem comorphism_inter_preserved (S T : M.Sub ι) : is_pow_of_succ (C.chain_order_hom ι S ⊓ C.chain_order_hom ι T) =
    ∑ j, is_pow_of_succ (interval_submodule_map (difference_lower_bound C j) ι S ⊓ interval_submodule_map (difference_lower_bound C j) ι T) := by
  rw [length_inf_comap_as_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [closure_length_subtraction, lift_sub_inf, of_interval_module_maps, of_interval_module_maps]; rfl

theorem pi_group_action_lift {G : Type} [Group G] (a : finite_strict_complete_distance.group_action_on_matroid G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : finite_strict_complete_distance.group_action_on_matroid G C.to_onnf_abbrev, C.map_gen_x.cone_group_action_compat a b ∧
      ∀ g ι [Fintype ι] S, strict_complete_distance.lift ((b.hom g).app ι S) = (a.hom g).app _ (strict_complete_distance.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.iInf_mem_x fun j => C.c (f j)) =
      Sub.iInf_mem_x fun j => C.c (f j) := fun g f => by rw [Hom.hom_map_sSup]; simp only [h]
  obtain ⟨b, hb⟩ := matroid_structure_entropy_decomposition_determinant_4.group_action_on_matroid.exists_induced_product_hom a.togroup_action_on_matroid C.succ_le_castSucc_chain (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (rank_lift_decomposition_chain_submodule_lifts_3 _).trans ((congrArg (· - _) ((congrArg is_pow_of_succ (hb g ι S)).trans
    (a.is_pow_of_succ g _ _))).trans (rank_lift_decomposition_chain_submodule_lifts_3 S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine lift_injective_chain_submodule_lifts ((lift_chain_hom_eq_transfer C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (lift_chain_hom_eq_transfer C A).symm).trans (hb g ι _).symm)))
  simp only [hom_commutes_iSup, rep_level_set, Hom.hom_map_sup_hom_submodule_lattice_action_3, Hom.hom_map_inf_hom_submodule_lattice_action_3, Hom.hom_map_pow, h]
  rfl

theorem rank_diag_eq (S : M.Sub ι) : is_pow_of_succ (C.chain_order_hom ι S) = is_pow_of_succ S := C.map_gen_x.length_preserved_by_graded ι S

theorem compl_lift_preserved_chain_submodule_lifts_3 {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.chain_order_hom Unit X) (C.chain_order_hom Unit Y) := by
  have h_complement_codiscrete : C.chain_order_hom Unit X ⊔ C.chain_order_hom Unit Y = ⊤ := by
    refine lift_injective_chain_submodule_lifts ?_
    rw [lift_preserves_sup_product_matroid_lift, lift_chain_hom_eq_transfer, lift_chain_hom_eq_transfer, ← sup_iSup_submodule, lift_top_x]
    refine congrArg block_diagonal_matrix_house_bound_infrastructure (funext fun j => ?_)
    simp only [rep_level_set, sub_pow_unit_eq_id]
    refine le_antisymm (by simp [difference_lower_bound C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := rank_modular_law_matroid_filtration_valuation (M := C.to_onnf_abbrev) (C.chain_order_hom Unit X) (C.chain_order_hom Unit Y)
  have e2 := rank_modular_law_matroid_filtration_valuation (M := M) X Y
  rw [h_complement_codiscrete, rank_diag_eq, rank_diag_eq, ← C.map_gen_x.map_top_is_top Unit, C.map_gen_x.length_preserved_by_graded] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, rank_bot_zero] at e2
  exact ⟨disjoint_iff.2 (rank_antisymm_matroid_filtration_valuation_3 bot_le (by rw [rank_bot_zero]; linarith)).symm,
    codisjoint_iff.2 h_complement_codiscrete⟩

private theorem zero_eval_set_dense {L : Type*} [valued_complete_lattice L] (x : step_function_structure_entropy_decomposition_determinant L) : Dense {a | x.pushforward_measure {a} = 0} := by
  have : IsFiniteMeasure (step_function_structure_entropy_decomposition_determinant.joint_step_measure x x) := (step_function_structure_entropy_decomposition_determinant.exists_product_measure_from_steps x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.pushforward_measure)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem approximation_preserved_under_map_chain_submodule_lifts {n n' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n') (hc : ∀ j, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level n n' (C.c j)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (C.chain_module_map n) (C.chain_module_map n') := by
  refine step_function_structure_entropy_decomposition_determinant.neg_relation_dense_criterion (zero_eval_set_dense n) fun a ha => ?_
  simp only [filtration_x.chain_module_map]
  exact compl_lift_preserved_chain_submodule_lifts_3 C (h.is_compl ha) fun j => (h.equality_characterization _).1 (hc j) a ha
end chain_submodule_lifts

end entropy_decomposition_determinant
