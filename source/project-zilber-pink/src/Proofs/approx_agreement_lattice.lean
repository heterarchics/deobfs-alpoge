module

public import Proofs.approx_pair_relation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {A B : M.Sub Unit}

structure approx_agreement_structure (A : M.Sub Unit) (c c' : matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  transitive_via : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A
  is_orthogonal_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace approx_agreement_structure
variable {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (h : approx_agreement_structure A c c')
include h
theorem symm : approx_agreement_structure A c' c := ⟨h.is_orthogonal_2, h.transitive_via, (h.z · |>.symm), (h.z' · |>.symm)⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : approx_agreement_structure A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.transitive_via.smul _, h.is_orthogonal_2.smul _, fun t => ?_, fun t => ?_⟩ <;>
    simp only [matrix_step_filtration_foundations.pair_with_step_bound.smul, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hn', h.z, h.z']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : integral_element_structure M} (h_basis_le : 𝔟 ≤ .const A)
include hg h_basis_le
private theorem lattice_meet_coincidence {R j : ℕ} (hj : j < 2 * R + 1) :
    𝔟.div_nat_map g c.z R j ⊓ A = 𝔟.div_nat_map g c'.z R j ⊓ A := by
  have h_sum_eq_4 : 𝔟.cons_vector g (2 * R + 1) ≤ singletons_iInf fun _ => A :=
    (integral_element_structure.monotone_in_lattice_order h_basis_le g _).trans (integral_element_structure.const_theta_identity A hg _).le
  have lead : ∀ Z : Fin (2 * R + 1) → M.Sub Unit,
      (𝔟.cons_vector g (2 * R + 1) ⊓ singletons_iInf Z).map (submodule_finite_support_basis K (2 * R + 1) j) ≤ A := fun Z => by
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 (inf_le_left.trans (h_sum_eq_4.trans ((iInf_le _ ⟨j, hj⟩).trans_eq ?_)))
    congr 1; funext _ i; simp only [submodule_finite_support_basis]; split_ifs <;> simp_all [Fin.ext_iff]
  unfold integral_element_structure.div_nat_map; rw [sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), h.z]
  congr 2; rw [← inf_eq_left.2 h_sum_eq_4, inf_assoc, inf_assoc, pi_map_inf, pi_map_inf]
  simp only [inf_comm A, h.z]

private theorem lattice_inequality_from_R (hR : c.R = c'.R) : 𝔟.proj_map_x g c ≤ 𝔟.proj_map_x g c' := by
  refine iSup_le fun ⟨j, hj⟩ => le_trans ?_ (le_iSup _ ⟨j, hR ▸ hj⟩)
  have part := (le_iSup _ ⟨j, hj⟩).trans ((integral_element_structure.monotone_in_basis c h_basis_le).trans_eq
    ((integral_element_structure.const_submodule hg c A).trans (c.comap_unit_eq_self h.transitive_via)))
  dsimp only at part ⊢
  rw [← inf_eq_left.2 part, inf_inf_distrib_right, hR, h.lattice_meet_coincidence hg h_basis_le (hR ▸ hj), h.z']
  exact inf_le_inf inf_le_left inf_le_left

theorem lattice_equality : 𝔟.proj_map_x g c = 𝔟.proj_map_x g c' := by
  let c₁ : matrix_step_filtration_foundations.pair_with_step_bound M := ⟨c.z, c.z', max c.R c'.R, c.weight_inverse_exists, c.int.mono (le_max_left _ _)⟩
  let c₂ : matrix_step_filtration_foundations.pair_with_step_bound M := ⟨c'.z, c'.z', max c.R c'.R, c'.weight_inverse_exists, c'.int.mono (le_max_right _ _)⟩
  have h₁ : approx_agreement_structure A c₁ c₂ := ⟨h.transitive_via, h.is_orthogonal_2, h.z, h.z'⟩
  rw [← integral_element_structure.map_invariant_under_z_shift hg 𝔟 c hg (one_smul K _).symm c₁ 0 (by simp [c₁]) (by simp [c₁]),
    ← integral_element_structure.map_invariant_under_z_shift hg 𝔟 c' hg (one_smul K _).symm c₂ 0 (by simp [c₂]) (by simp [c₂])]
  exact le_antisymm (h₁.lattice_inequality_from_R hg h_basis_le rfl) (h₁.symm.lattice_inequality_from_R hg h_basis_le rfl)

end approx_agreement_structure

private theorem det_nonzero_one_point (s : OnePoint K) : (one_point_matrix_matrix_step_filtration_foundations s).det ≠ 0 := by simp [one_point_matrix_det_one_matrix_step_filtration_foundations_3]

variable [Infinite K] {Λ : chain_threshold_structure K} (j : ℕ) (s : OnePoint K)

private theorem exists_gen_le_epsilon (x : transfer_structure_embedding_tower_proportionality Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, valued_lattice.D1_lt_d x (transfer_structure_embedding_tower_proportionality.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h_basis_le, Z_satisfies_relation⟩ := x.2 ε hε
  have up : ∀ n, ∃ 𝔞 ha, transfer_structure_embedding_tower_proportionality.gen Λ (f + n) 𝔞 ha = transfer_structure_embedding_tower_proportionality.gen Λ f 𝔟 h_basis_le := fun n =>
    n.rec ⟨𝔟, h_basis_le, rfl⟩ fun n ⟨𝔞, ha, e⟩ => ⟨_, _, (transfer_structure_embedding_tower_proportionality.gen_succ_pull_eq_gen_complete_lattice_valuation_rank_3 (f + n) ha).trans e⟩
  obtain ⟨𝔞, ha, e⟩ := up j
  exact ⟨f, 𝔞, ha, by rw [add_comm j f, e]; exact (transfer_structure_embedding_tower_proportionality.sup_dist_char_pointwise _ _ _).2 Z_satisfies_relation⟩

private theorem eq_gen_const (A : M.Sub Unit) (f : ℕ) : transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A = transfer_structure_embedding_tower_proportionality.gen Λ f (.const A)
    (integral_element_structure.const_satisfies_with_zero_limit A).1 := transfer_structure_embedding_tower_proportionality.ext fun _ => (integral_element_structure.const_eq_set A _).symm

private theorem of_relation_applies {c : matrix_step_filtration_foundations.pair_with_step_bound M} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) :
    transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c (transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) = A := by
  rw [eq_gen_const A j]
  exact (transfer_structure_embedding_tower_proportionality.gen_shift_compatibility j s c 0 _ _).trans
    ((integral_element_structure.const_submodule (det_nonzero_one_point _) _ A).trans ((c.smul _).comap_unit_eq_self (h.smul _)))

theorem approx_agreement_structure.val_preserving_map_choice {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (h : approx_agreement_structure A c c') {y : transfer_structure_embedding_tower_proportionality Λ M} (hy : y ≤ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) :
    transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c y = transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c' y := by
  refine valued_lattice.edist_eq_zero_implies_eq (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (valued_lattice.dist_nonneg_modular_lattice_metric ..))
  obtain ⟨i, 𝔟, h_basis_le, Z_satisfies_relation⟩ := exists_gen_le_epsilon j y (half_pos hε)
  obtain ⟨G, const_fn_bound⟩ : ∃ G, G = transfer_structure_embedding_tower_proportionality.gen Λ (j + i) _ (h_basis_le.good_map_inter (integral_element_structure.const_satisfies_with_zero_limit A).1) := ⟨_, rfl⟩
  have hG : valued_lattice.D1_lt_d y G ≤ ε / 2 := by
    rw [const_fn_bound, transfer_structure_embedding_tower_proportionality.gen_preserves_meet _ h_basis_le (integral_element_structure.const_satisfies_with_zero_limit A).1, ← eq_gen_const, ← inf_eq_left.2 hy]
    exact (valued_lattice.dist_inf_le _ _ _).trans Z_satisfies_relation
  have d₁ := valued_lattice.sub_map_inequality (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c).mono (transfer_structure_embedding_tower_proportionality.val_of_eq_val j s c) y G
  rw [show transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c G = transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c' G by
    rw [const_fn_bound, transfer_structure_embedding_tower_proportionality.gen_shift_compatibility, transfer_structure_embedding_tower_proportionality.gen_shift_compatibility]
    exact (h.smul (pow_ne_zero _ Λ.q_pos.ne')).lattice_equality (det_nonzero_one_point _)
      (integral_element_structure.le_iff_forall_b_le.2 fun _ => inf_le_right)] at d₁
  linarith [valued_lattice.edist_triangle_inequality (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c y) (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c' G) (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c' y),
    valued_lattice.dist_comm_modular_lattice_metric_3 y G, valued_lattice.sub_map_inequality (transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c').mono (transfer_structure_embedding_tower_proportionality.val_of_eq_val j s c') G y]

theorem meet_distributes {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hAB : A ⊓ B = ⊥) (hA : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A)
    (hB : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' B) {x : transfer_structure_embedding_tower_proportionality Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c x ⊓ A = transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  set F := transfer_structure_embedding_tower_proportionality.val_preserving_map_choice (Λ := Λ) j s c
  have R_le_A_j_R : F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) ≤ A := (F.mono inf_le_right).trans (of_relation_applies j s hA).le
  have h_mono_bound_3 : F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B) ≤ B := (F.mono inf_le_right).trans (of_relation_applies j s hB).le
  have split : ∀ {P Q : M.Sub Unit}, P ≤ A → Q ≤ B → val (P ⊔ Q) = val P + val Q :=
    fun {P Q} hP hQ => by
      have := valued_lattice.val_add_modular P Q
      rwa [le_bot_iff.1 ((inf_le_inf hP hQ).trans hAB.le), valued_complete_lattice.val_bot, add_zero] at this
  have complex_sign_to_zmod2 : val x = val (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) + val (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((transfer_structure_embedding_tower_proportionality.inf_tendsto x _).add (transfer_structure_embedding_tower_proportionality.inf_tendsto x _)).congr fun t => ?_)
    show val (x.1 t ⊓ A) + val (x.1 t ⊓ B) = val x
    rw [← split inf_le_right inf_le_right, ← hx, transfer_structure_embedding_tower_proportionality.elem_val_eq]
  have hsup : F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ A) ⊔ F (x ⊓ transfer_structure_embedding_tower_proportionality.ring_hom_agreement_on_vanishing_elements Λ B) = F x := by
    refine valued_lattice.antisymmetry_of_val (sup_le (F.mono inf_le_left) (F.mono inf_le_left)) ?_
    rw [split R_le_A_j_R h_mono_bound_3, transfer_structure_embedding_tower_proportionality.val_of_eq_val, transfer_structure_embedding_tower_proportionality.val_of_eq_val, transfer_structure_embedding_tower_proportionality.val_of_eq_val, complex_sign_to_zmod2]
  rw [← hsup, sup_inf_assoc_of_le _ R_le_A_j_R,
    le_bot_iff.1 ((inf_le_inf_right A h_mono_bound_3).trans (inf_comm B A ▸ hAB).le), sup_bot_eq]

theorem step_meet_congruence {e c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (ξ.box_sum_over_finite_set t))
    (hc : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c.z')
    (hc' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c'.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ span_power e m = c'.z.step t ⊓ span_power e m ∧
      c.z'.step t ⊓ span_power e m = c'.z'.step t ⊓ span_power e m) (t : ℝ) :
    (ξ.proj_map_x j s c).step t ⊓ span_power e m = (ξ.proj_map_x j s c').step t ⊓ span_power e m := by
  have swap_flag := c.weight_inverse_exists.equivalence_respects_pairing e.weight_inverse_exists hc.1 hc.2
  have h_log_house_bound_2 := c'.weight_inverse_exists.equivalence_respects_pairing e.weight_inverse_exists hc'.1 hc'.2
  have hx : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ span_power e m) ⊔ ((ξ.step t).1 u ⊓ def_complement_element e m) :=
    fun u => eq_join_proj_compl_proj (hξ u t) m
  have component_x : approx_agreement_structure (span_power e m) c c' := ⟨proj_in_interval c.weight_inverse_exists swap_flag.1 swap_flag.2 m,
    proj_in_interval c'.weight_inverse_exists h_log_house_bound_2.1 h_log_house_bound_2.2 m, fun u => (h u).1, fun u => (h u).2⟩
  show transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c (ξ.step t) ⊓ _ = transfer_structure_embedding_tower_proportionality.val_preserving_map_choice j s c' (ξ.step t) ⊓ _
  rw [meet_distributes j s (proj_meet_compl_eq_bot e m) component_x.transitive_via (compl_proj_in_interval c.weight_inverse_exists swap_flag.1 swap_flag.2 m) hx,
    meet_distributes j s (proj_meet_compl_eq_bot e m) component_x.is_orthogonal_2 (compl_proj_in_interval c'.weight_inverse_exists h_log_house_bound_2.1 h_log_house_bound_2.2 m) hx]
  exact component_x.val_preserving_map_choice j s inf_le_right

theorem independent_of_chain {e c c' : matrix_step_filtration_foundations.pair_with_step_bound M} {cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M} {k : ℤ → ℤ}
    (hc : compatible_triple e c cs) (hc' : compatible_triple e c' fun m => approx_pair_shift_probabilistic_independence_bounds_3 (cs m) (k m)) (ξ : martingale_type_via_monotone_linear_growth Λ M)
    (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (ξ.box_sum_over_finite_set t)) (hk : ∀ m, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z') : ξ.proj_map_x j s c' = ξ.proj_map_x j s c := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun t => eq_of_meets_eq_on_support
    (martingale_type_via_monotone_linear_growth.preserves_relation_under_construction ξ j s c' e.weight_inverse_exists hξ hc'.transitive_via.1 hc'.transitive_via.2 t)
    (martingale_type_via_monotone_linear_growth.preserves_relation_under_construction ξ j s c e.weight_inverse_exists hξ hc.transitive_via.1 hc.transitive_via.2 t) fun m _ => ?_)
  rw [step_meet_congruence j s ξ hξ hc'.transitive_via (approx_pair_shift_preserves_relation hc.transitive_via (k m)) (fun u =>
      ⟨(hc'.eq m u).1.trans (hc.eq m _).1.symm, (hc'.eq m u).2.trans (hc.eq m _).2.symm⟩) t,
    martingale_type_via_monotone_linear_growth.map_invariant_under_z_shift ξ j s c (approx_pair_shift_probabilistic_independence_bounds_3 c (k m)) (k m) rfl rfl]

end entropy_decomposition_determinant.probabilistic_independence_bounds
