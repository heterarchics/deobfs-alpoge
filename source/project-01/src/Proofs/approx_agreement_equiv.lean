module

public import Proofs.coupling_construction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {A B : M.Sub Unit}

structure approx_agreement_structure (A : M.Sub Unit) (c c' : matrix_step_filtration_foundations.pair_with_step_bound M) : Prop where
  lift_preserves : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A
  is_orthogonal_2 : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c'.z c'.z' A
  z : ∀ t, c.z.step t ⊓ A = c'.z.step t ⊓ A
  z' : ∀ t, c.z'.step t ⊓ A = c'.z'.step t ⊓ A

namespace approx_agreement_structure
variable {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (h : approx_agreement_structure A c c')
include h
theorem symm : approx_agreement_structure A c' c := ⟨h.is_orthogonal_2, h.lift_preserves, fun t => (h.z t).symm, fun t => (h.z' t).symm⟩

theorem smul {n : ℕ} (hn : n ≠ 0) : approx_agreement_structure A (c.smul n) (c'.smul n) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  refine ⟨h.lift_preserves.smul _, h.is_orthogonal_2.smul _, fun t => ?_, fun t => ?_⟩ <;> simp only [matrix_step_filtration_foundations.pair_with_step_bound.smul, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hn']
  exacts [h.z _, h.z' _]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {𝔟 : integral_element_structure M} (h_basis_le : 𝔟 ≤ integral_element_structure.const A)
include hg h_basis_le
private theorem chain_term_meet_invariant_under_equivalence (R j : ℕ) : 𝔟.stab_sup_pi g c.z R j ⊓ A = 𝔟.stab_sup_pi g c'.z R j ⊓ A := by
  have cons_derivations : 𝔟.cons_derivations g (2 * R + 1) ≤ singletons_iInf fun _ => A := (integral_element_structure.lattice_monotone_in_bound h_basis_le g _).trans_eq (integral_element_structure.const_theta_identity A hg _)
  have lattice_span : ∀ (z : M.F) (a : Fin (2 * R + 1) → ℝ), 𝔟.cons_derivations g (2 * R + 1) ⊓ singletons_iInf (fun i => z.step (a i)) =
      𝔟.cons_derivations g (2 * R + 1) ⊓ singletons_iInf fun i => z.step (a i) ⊓ A := fun z a => by
    rw [← pi_submodule_inf_eq_inf, ← inf_assoc, eq_comm, inf_eq_left]
    exact inf_le_left.trans cons_derivations
  have lead : ∀ X : M.Sub (Fin (2 * R + 1)), (𝔟.cons_derivations g (2 * R + 1) ⊓ X).map (coeff_in_W_of_sum_mem K _ j) ≤ A := fun X => by
    rintro _ ⟨x, hx, rfl⟩
    have : H_det_one M.W (coeff_in_W_of_sum_mem K _ j) x = ∑ i, coeff_in_W_of_sum_mem K _ j () i • fun _ : Unit => x i := by
      funext u
      simp [mulVec_apply_x]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((pi_sub_mem_iff _ x).1 (cons_derivations hx.1) i)
  rw [integral_element_structure.stab_sup_pi, integral_element_structure.stab_sup_pi, sup_inf_assoc_of_le _ (lead _), sup_inf_assoc_of_le _ (lead _), lattice_span c.z, lattice_span c'.z]
  simp only [h.z]

private theorem subunit_monotone_in_same_radius (hR : c.R = c'.R) : 𝔟.proj_map_x g c ≤ 𝔟.proj_map_x g c' := by
  have le : 𝔟.proj_map_x g c ≤ A :=
    (integral_element_structure.basis_transform_monotone c h_basis_le).trans_eq ((integral_element_structure.const_lattice_transform hg c A).trans (c.comap_unit_eq_self h.lift_preserves))
  refine iSup_le fun j => le_iSup_of_le (j.cast (by rw [hR])) ?_
  have le' : 𝔟.stab_sup_pi g c.z c.R j ⊓ c.z'.step (j - c.R) ≤ A :=
    (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.stab_sup_pi g c.z c.R j ⊓ c.z'.step (j - c.R)) j).trans le
  rw [← inf_eq_left.2 le', inf_inf_distrib_right, h.chain_term_meet_invariant_under_equivalence hg h_basis_le, h.z', ← inf_inf_distrib_right, Fin.val_cast,
    ← hR]
  exact inf_le_left

theorem subunit_equal_under_equivalence : 𝔟.proj_map_x g c = 𝔟.proj_map_x g c' := by
  let wide : matrix_step_filtration_foundations.pair_with_step_bound M → ℕ → matrix_step_filtration_foundations.pair_with_step_bound M := fun c n => ⟨c.z, c.z', c.R + n, c.H_dominates_image, c.int.mono (Nat.le_add_right _ _)⟩
  have e : ∀ c n, 𝔟.proj_map_x g (wide c n) = 𝔟.proj_map_x g c := fun c n =>
    integral_element_structure.proj_map_z_equiv_invariance hg 𝔟 c hg (a := 1) (one_smul _ _).symm _ 0 (by simp [wide]) (by simp [wide])
  have H : approx_agreement_structure A (wide c c'.R) (wide c' c.R) := ⟨h.lift_preserves, h.is_orthogonal_2, h.z, h.z'⟩
  rw [← e c c'.R, ← e c' c.R]
  exact le_antisymm (H.subunit_monotone_in_same_radius hg h_basis_le (add_comm _ _)) (H.symm.subunit_monotone_in_same_radius hg h_basis_le (add_comm _ _))
end approx_agreement_structure

private theorem det_ne_zero_2 (s : OnePoint K) : (one_point_to_matrix_matrix_step_filtration_foundations s).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero

variable [Infinite K] {Λ : chain_threshold_structure K} (j : ℕ) (s : OnePoint K)

private theorem permutation_invariant_family_approximation (x : iteration_data Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ i 𝔟 h, valued_lattice.discr_abs_ge_one x (iteration_data.gen Λ (j + i) 𝔟 h) ≤ ε := by
  obtain ⟨f, 𝔟, h, of_target⟩ := x.2 ε hε
  have up : ∀ k, ∃ approx_extension_2 h', iteration_data.gen Λ (k + f) approx_extension_2 h' = iteration_data.gen Λ f 𝔟 h := fun k => by
    induction k with
    | zero => exact ⟨𝔟, h, by rw [zero_add]⟩
    | succ k ih =>
      obtain ⟨approx_extension_2, h', e⟩ := ih
      exact ⟨approx_extension_2.pull Λ, _, by rw [add_right_comm, iteration_data.pull_preserves_algebra_map_witt_vector_filtration_main _ h', e]⟩
  obtain ⟨approx_extension_2, h', e⟩ := up j
  exact ⟨f, approx_extension_2, h', e ▸ (iteration_data.dist_le_iff_pointwise _ _ ε).2 of_target⟩

private theorem sup_gen_decomposition (A : M.Sub Unit) (f : ℕ) : iteration_data.const_nat_is_pred Λ A = iteration_data.gen Λ f (.const A) (integral_element_structure.const_bounded_density_zero A).1 :=
  iteration_data.ext fun _ => (integral_element_structure.const_eval_eq A _).symm

private theorem congr_applied_to_adjoin_returns_A {c : matrix_step_filtration_foundations.pair_with_step_bound M} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) : iteration_data.val_preserving_map_choice j s c (iteration_data.const_nat_is_pred Λ A) = A := by
  rw [sup_gen_decomposition A (j + 0), iteration_data.gen_shift_compatibility, integral_element_structure.const_lattice_transform (det_ne_zero_2 _)]
  exact (c.smul (Λ.q ^ 0)).comap_unit_eq_self (h.smul ((Λ.q ^ 0 : ℕ) : ℝ≥0))

theorem approx_agreement_structure.val_preserving_map_choice {c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (h : approx_agreement_structure A c c') {y : iteration_data Λ M} (hy : y ≤ iteration_data.const_nat_is_pred Λ A) :
    iteration_data.val_preserving_map_choice j s c y = iteration_data.val_preserving_map_choice j s c' y := by
  refine valued_lattice.eq_of_rel_sum_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (valued_lattice.symmetric_rel_nonneg _ _))
  obtain ⟨i, 𝔟, fin, of_target⟩ := permutation_invariant_family_approximation j y (half_pos hε)
  have valuation_inequality_via_constant_substitution : valued_lattice.discr_abs_ge_one y (iteration_data.gen Λ (j + i) _ (fin.combine_x (integral_element_structure.const_bounded_density_zero A).1)) ≤ ε / 2 := by
    rw [iteration_data.gen_inf_distributes _ fin (integral_element_structure.const_bounded_density_zero A).1, ← sup_gen_decomposition, ← inf_eq_left.2 hy]
    exact (valued_lattice.dist_inf_le_dist _ _ _).trans of_target
  have realized_L_lipschitz : ∀ c : matrix_step_filtration_foundations.pair_with_step_bound M, valued_lattice.discr_abs_ge_one (iteration_data.val_preserving_map_choice j s c y)
      (iteration_data.val_preserving_map_choice j s c (iteration_data.gen Λ (j + i) _ (fin.combine_x (integral_element_structure.const_bounded_density_zero A).1))) ≤ ε / 2 := fun c =>
    (valued_lattice.sub_map_distance_le (iteration_data.val_preserving_map_choice j s c).monotone (iteration_data.val_preserving_map_val_eq j s c) _ _).trans valuation_inequality_via_constant_substitution
  have h₁ := realized_L_lipschitz c
  have h₂ := realized_L_lipschitz c'
  rw [iteration_data.gen_shift_compatibility] at h₁ h₂
  rw [(h.smul (pow_ne_zero i Λ.q_pos.ne')).subunit_equal_under_equivalence (det_ne_zero_2 _) fun _ => inf_le_right] at h₁
  rw [valued_lattice.dist_comm_modular_lattice_metric_2] at h₂
  linarith [valued_lattice.triangle_inequality_relation (iteration_data.val_preserving_map_choice j s c y) _ (iteration_data.val_preserving_map_choice j s c' y) |>.trans (add_le_add h₁ h₂)]

theorem meet_decompose {c : matrix_step_filtration_foundations.pair_with_step_bound M} (hAB : A ⊓ B = ⊥) (hA : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A) (hB : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' B)
    {x : iteration_data Λ M} (hx : ∀ t, x.1 t = (x.1 t ⊓ A) ⊔ (x.1 t ⊓ B)) :
    iteration_data.val_preserving_map_choice j s c x ⊓ A = iteration_data.val_preserving_map_choice j s c (x ⊓ iteration_data.const_nat_is_pred Λ A) := by
  have add : ∀ {S T : M.Sub Unit}, S ≤ A → T ≤ B → val (S ⊔ T) = val S + val T := fun {S T} hS hT => by
    rw [← valued_lattice.val_add_lattice, le_bot_iff.1 ((inf_le_inf hS hT).trans hAB.le), valued_complete_lattice.val_bot, add_zero]
  have sum : val x = val (x ⊓ iteration_data.const_nat_is_pred Λ A) + val (x ⊓ iteration_data.const_nat_is_pred Λ B) := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (((iteration_data.tendsto_inf_of_pair x (iteration_data.const_nat_is_pred Λ A)).add (iteration_data.tendsto_inf_of_pair x (iteration_data.const_nat_is_pred Λ B))).congr fun t => ?_)
    rw [← iteration_data.x1_val_eq t x, hx t, add inf_le_right inf_le_right, ← hx t]
    rfl
  have le : ∀ {A : M.Sub Unit}, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level c.z c.z' A → iteration_data.val_preserving_map_choice j s c (x ⊓ iteration_data.const_nat_is_pred Λ A) ≤ A := fun hA =>
    ((iteration_data.val_preserving_map_choice j s c).monotone inf_le_right).trans_eq (congr_applied_to_adjoin_returns_A j s hA)
  have split : iteration_data.val_preserving_map_choice j s c (x ⊓ iteration_data.const_nat_is_pred Λ A) ⊔ iteration_data.val_preserving_map_choice j s c (x ⊓ iteration_data.const_nat_is_pred Λ B) = iteration_data.val_preserving_map_choice j s c x :=
    valued_lattice.val_antisymm
      (sup_le ((iteration_data.val_preserving_map_choice j s c).monotone inf_le_left) ((iteration_data.val_preserving_map_choice j s c).monotone inf_le_left))
      (by rw [add (le hA) (le hB), iteration_data.val_preserving_map_val_eq, iteration_data.val_preserving_map_val_eq, iteration_data.val_preserving_map_val_eq, sum])
  rw [← split, sup_inf_assoc_of_le _ (le hA), le_bot_iff.1 ((inf_le_inf_right A (le hB)).trans_eq
    ((inf_comm _ _).trans hAB)), sup_bot_eq]

theorem step_meet_congr {e c c' : matrix_step_filtration_foundations.pair_with_step_bound M} (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (ξ.ef t))
    (hc : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c.z') (hc' : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c'.z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' c'.z')
    {m : ℤ} (h : ∀ t, c.z.step t ⊓ span_power e m = c'.z.step t ⊓ span_power e m ∧
      c.z'.step t ⊓ span_power e m = c'.z'.step t ⊓ span_power e m) (t : ℝ) :
    (ξ.proj_map_x j s c).step t ⊓ span_power e m = (ξ.proj_map_x j s c').step t ⊓ span_power e m := by
  have k := c.H_dominates_image.relation_symmetry_transfer e.H_dominates_image hc.1 hc.2
  have k' := c'.H_dominates_image.relation_symmetry_transfer e.H_dominates_image hc'.1 hc'.2
  have H : approx_agreement_structure (span_power e m) c c' :=
    ⟨atom_preserves_relation c.H_dominates_image k.1 k.2 m, atom_preserves_relation c'.H_dominates_image k'.1 k'.2 m, fun t => (h t).1, fun t => (h t).2⟩
  have split : ∀ u, (ξ.step t).1 u = ((ξ.step t).1 u ⊓ span_power e m) ⊔ ((ξ.step t).1 u ⊓ epsilon_index e m) := fun u =>
    split_by_atom (hξ u t) m
  exact (meet_decompose j s (atom_meet_complement_is_bot e m) H.lift_preserves (complement_preserves_relation c.H_dominates_image k.1 k.2 m) split).trans
    ((H.val_preserving_map_choice j s inf_le_right).trans
      (meet_decompose j s (atom_meet_complement_is_bot e m) H.is_orthogonal_2 (complement_preserves_relation c'.H_dominates_image k'.1 k'.2 m) split).symm)

theorem eq_of_chain_x {e c c' : matrix_step_filtration_foundations.pair_with_step_bound M} {cs : ℤ → matrix_step_filtration_foundations.pair_with_step_bound M} {k : ℤ → ℤ} (hc : compatible_triple e c cs)
    (hc' : compatible_triple e c' fun m => shift_by_integer_probabilistic_independence_bounds (cs m) (k m)) (ξ : martingale_type_via_monotone_linear_growth Λ M) (hξ : ∀ t, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (ξ.ef t))
    (hk : ∀ m, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate e.z e.z' (cs m).z') : ξ.proj_map_x j s c' = ξ.proj_map_x j s c := by
  refine step_function_structure_entropy_decomposition_determinant.ext (funext fun t => supported_element_uniqueness (ξ.preserves_relation_under_construction j s c' e.H_dominates_image hξ hc'.lift_preserves.1 hc'.lift_preserves.2 t)
    (ξ.preserves_relation_under_construction j s c e.H_dominates_image hξ hc.lift_preserves.1 hc.lift_preserves.2 t) fun m _ => ?_)
  rw [step_meet_congr j s ξ hξ hc'.lift_preserves (shift_preserves_relation_probabilistic_independence_bounds (hk m) _) (hc'.eq m),
    step_meet_congr j s ξ hξ hc.lift_preserves (hk m) (hc.eq m), ξ.proj_map_z_equiv_invariance j s (cs m) _ (k m) rfl rfl]

end entropy_decomposition_determinant.probabilistic_independence_bounds
