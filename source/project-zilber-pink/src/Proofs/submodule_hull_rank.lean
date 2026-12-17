module
public import Proofs.lattice_embedding_exists
public import Proofs.galois_lattice_correspondence
public import Proofs.lattice_isometry_transfer

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem basis_card_nonzero (b : Module.Basis D ℚ L) : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem sub_prod_is_injective_module (b : Module.Basis D ℚ L) {A : matroid_structure_entropy_decomposition_determinant_3} {κ : Type} [Fintype κ] [DecidableEq κ]
    (U : A.M.Sub κ) : filter_structure_shift_lift_convexity b A (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U) := by
  intro a
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup] at hx ⊢
  intro c
  have key : (fun k => multiplicative_action_instance A.M.W (at_4 b (a • (1 : Matrix κ κ L))) x (k, c)) =
      ∑ c' : D, b.repr (a * b c') c • fun k => x (k, c') := by
    funext k
    simp [mulVec_apply_x, Fintype.sum_prod_type, at_4, Matrix.one_apply, Finset.sum_apply, apply_ite, ite_apply,
      ite_smul, Finset.sum_ite_eq]
  rw [key]
  exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _ (hx c')

namespace lattice_embedding_structure

variable {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (H : lattice_embedding_structure L b A)

theorem e_map_le_iff_le {κ : Type} [Fintype κ] {X Y : H.M.Sub κ} : H.e κ X ≤ H.e κ Y ↔ X ≤ Y := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (H.e κ) h⟩
  have : H.e κ (X ⊓ Y) = H.e κ X := by rw [map_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp (H.e_inj κ this)

def inverse_e_map (κ : Type) [Fintype κ] (U : A.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.filter_ext_surj _ (sub_prod_is_injective_module b U)).choose

theorem e_map_inverse_e_map_eq {κ : Type} [Fintype κ] (U : A.M.Sub κ) : H.e κ (H.inverse_e_map κ U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U :=
  letI := Classical.decEq κ
  (H.filter_ext_surj _ (sub_prod_is_injective_module b U)).choose_spec

theorem inverse_e_map_preserves_meet {κ : Type} [Fintype κ] (U V : A.M.Sub κ) :
    H.inverse_e_map κ (U ⊓ V) = H.inverse_e_map κ U ⊓ H.inverse_e_map κ V :=
  H.e_inj κ (by
    rw [map_inf, H.e_map_inverse_e_map_eq, H.e_map_inverse_e_map_eq, H.e_map_inverse_e_map_eq]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.pi_inf_distrib (fun _ => U) (fun _ => V))

theorem hull_preserves_rank {κ : Type} [Fintype κ] (U : A.M.Sub κ) : finite_strict_complete_distance.theta_log_map (H.inverse_e_map κ U) = finite_strict_complete_distance.theta_log_map U := by
  have h := H.log_cubed_map (H.inverse_e_map κ U)
  rw [H.e_map_inverse_e_map_eq, finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ (basis_card_nonzero b) h).symm

def hull_monotone_map (κ : Type) [Fintype κ] : A.M.Sub κ →o H.M.Sub κ :=
  ⟨H.inverse_e_map κ, fun U V h => H.e_map_le_iff_le.mp (by
    rw [H.e_map_inverse_e_map_eq, H.e_map_inverse_e_map_eq]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_monotone fun _ => h)⟩

theorem group_action_preserves_hull_submodule (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] [DecidableEq κ] (X : H.M.Sub κ) :
    filter_structure_shift_lift_convexity b A ((A.act.hom g).app (κ × D) (H.e κ X)) := fun a => by
  rw [← (A.act.hom g).eval_map_commutes_group_action_estimates]
  exact (A.act.hom g).mono (H.e_map_scalar_matrix_le X a)

def hull_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (κ : Type) [Fintype κ] (X : H.M.Sub κ) : H.M.Sub κ :=
  letI := Classical.decEq κ
  (H.filter_ext_surj _ (H.group_action_preserves_hull_submodule g X)).choose

theorem hull_group_action_spec (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (κ : Type) [Fintype κ] (X : H.M.Sub κ) :
    H.e κ (H.hull_group_action g κ X) = (A.act.hom g).app (κ × D) (H.e κ X) :=
  letI := Classical.decEq κ
  (H.filter_ext_surj _ (H.group_action_preserves_hull_submodule g X)).choose_spec

def hull_lattice_iso_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : H.M.tomatroid_structure_entropy_decomposition_determinant_4.Hom H.M.tomatroid_structure_entropy_decomposition_determinant_4 where
  app κ _ :=
    { toFun := H.hull_group_action g κ
      map_sup' := fun X Y => H.e_inj κ (by simp only [map_sup, hull_group_action_spec])
      map_inf' := fun X Y => H.e_inj κ (by simp only [map_inf, hull_group_action_spec])
      map_top' := H.e_inj κ (by simp only [map_top, hull_group_action_spec])
      map_bot' := H.e_inj κ (by simp only [map_bot, hull_group_action_spec]) }
  eval_map_commutes_group_action_estimates t X := H.e_inj _ (by
    show H.e _ (H.hull_group_action g _ (X.map t)) = H.e _ ((H.hull_group_action g _ X).map t)
    rw [hull_group_action_spec, H.e_map, H.e_map, hull_group_action_spec, (A.act.hom g).eval_map_commutes_group_action_estimates])
  reindex_t_app t X := H.e_inj _ (by
    show H.e _ (H.hull_group_action g _ (X.preimage_2 t)) = H.e _ ((H.hull_group_action g _ X).preimage_2 t)
    rw [hull_group_action_spec, H.filter_extension, H.filter_extension, hull_group_action_spec, (A.act.hom g).reindex_t_app])

def hull_group_action_law : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) H.M where
  hom := H.hull_lattice_iso_action
  one ι _ X := H.e_inj ι (by
    show H.e ι (H.hull_group_action 1 ι X) = H.e ι X
    rw [hull_group_action_spec, A.act.one])
  mul g h ι _ X := H.e_inj ι (by
    show H.e ι (H.hull_group_action (g * h) ι X) = H.e ι (H.hull_group_action g ι (H.hull_group_action h ι X))
    rw [hull_group_action_spec, hull_group_action_spec, hull_group_action_spec, A.act.mul])
  theta_log_map g ι _ X := by
    show finite_strict_complete_distance.theta_log_map (H.hull_group_action g ι X) = finite_strict_complete_distance.theta_log_map X
    have h := H.log_cubed_map (H.hull_group_action g ι X)
    rw [hull_group_action_spec, A.log_bound_invariant, H.log_cubed_map] at h
    exact (mul_left_cancel₀ (basis_card_nonzero b) h).symm

theorem hull_encoding_preserves_sup {κ J : Type} [Fintype κ] [Fintype J] (X : J → H.M.Sub κ) :
    H.e κ (⨆ j, X j) = ⨆ j, H.e κ (X j) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup, map_finset_sup]
  rfl

theorem hull_encoding_expand_single {ρ : Type} [Fintype ρ] (w : ρ → L) (U : A.M.Sub Unit) :
    H.e ρ (matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing w (H.inverse_e_map Unit U)) =
      ⨆ c : D, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k : ρ × D => at_4 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) U := by
  show H.e ρ ((H.inverse_e_map Unit U).map _) = _
  rw [H.e_map, H.e_map_inverse_e_map_eq]
  exact (finite_strict_complete_distance.sup_diagonal_map_eq_map_pi (fun k c => at_4 b (Matrix.of fun r (_ : Unit) => w r) k ((), c)) fun _ => U).symm

theorem hull_encoding_expand_matrix {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    H.e ρ (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) (H.inverse_e_map Unit (U i))) =
      ⨆ p : κ × D, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => at_4 b v k p) (U p.1) := by
  rw [H.hull_encoding_preserves_sup, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [H.hull_encoding_expand_single]
  rfl

theorem hull_rank_matrix_scaling {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ L) (U : κ → A.M.Sub Unit) :
    (Fintype.card D : ℝ) * finite_strict_complete_distance.theta_log_map (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun r => v r i) (H.inverse_e_map Unit (U i))) =
      finite_strict_complete_distance.theta_log_map (⨆ p : κ × D, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing (fun k => at_4 b v k p) (U p.1)) := by
  rw [← H.log_cubed_map, H.hull_encoding_expand_matrix]

theorem hull_action_comorphism : A.toadmissible_structure_entropy_decomposition_determinant.transfer_structure_data H.M (H.hull_monotone_map Unit) H.hull_group_action_law where
  theta_log_map U := H.hull_preserves_rank U
  top := H.e_inj Unit (by
    show H.e Unit (H.inverse_e_map Unit ⊤) = H.e Unit ⊤
    rw [H.e_map_inverse_e_map_eq, map_top, matroid_structure_entropy_decomposition_determinant_4.Sub.pi_top_eq_top])
  act g U := H.e_inj Unit (by
    show H.e Unit (H.hull_group_action g Unit (H.inverse_e_map Unit U)) = H.e Unit (H.inverse_e_map Unit ((A.act.hom g).app Unit U))
    rw [hull_group_action_spec, H.e_map_inverse_e_map_eq, H.e_map_inverse_e_map_eq, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_sSup])
  pair x x' _ _ a a' := by
    show val (H.inverse_e_map Unit _ ⊓ H.inverse_e_map Unit _) = val (_ ⊓ _)
    rw [← H.inverse_e_map_preserves_meet, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, H.hull_preserves_rank]
  power := by
    intro m c ρ κ _ _ v x a hx
    apply mul_left_cancel₀ (basis_card_nonzero b)
    exact (H.hull_rank_matrix_scaling v fun i => (A.F (c.pow (x i))).step (a i)).trans
      ((A.power c (at_4 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j).trans
        (H.hull_rank_matrix_scaling v fun i => (A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i)).symm)

end lattice_embedding_structure

theorem filter_extension_data.omega_S_nonempty (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : matroid_structure_entropy_decomposition_determinant_3) : Nonempty (filter_extension_data L b A) := by
  obtain ⟨H⟩ := lattice_embedding_structure.omega_S_nonempty L b A
  exact ⟨{
    W := H.hull_action_comorphism.main_application_U
    e := H.e
    e_inj := H.e_inj
    log_cubed_map := H.log_cubed_map
    e_map := H.e_map
    filter_extension := H.filter_extension
    e_map_scalar_matrix_le := H.e_map_scalar_matrix_le
    filter_ext_surj := H.filter_ext_surj
    equiv_invariant_under_linear_map := fun g κ _ X => H.hull_group_action_spec g κ X
    ext := H.hull_monotone_map
    poly_eq_of_sum_type := fun U => H.e_map_inverse_e_map_eq U
    step_agree := fun x a _ => step_function_structure_entropy_decomposition_determinant.map_step_eq_apply _ H.hull_action_comorphism.theta_log_map H.hull_action_comorphism.top _ _ }⟩

end additive_combinatorics_sieve.Field
