module
public import Proofs.canonical_lift_norm_bound
import Proofs.finsum_cone_properties

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : graded_system D) {γ : ℝ → ℝ≥0}
  {ι : ℕ ↪ ℕ} (hγ : approximation_transfer_3 p γ) {N N' : cost_structure p m}

private theorem indep_from_prior_family (g : transfer_structure_congruence p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k.1) ω) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l)) :=
  (indep_pair_iff_probabilistic_independence_bounds_2.1 (independent_family_measure.measurable_comp_equiv (coordinate_eval_is_measurable (ι := ι) g d) (Equiv.funSplitAt l _))).2.2.symm

namespace graded_system
include hγ

private theorem decompose_sum_split {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) (l : Fin d) :
    S.g_function_construction γ ι g j = (box_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k))) ⊞₂
      S.G γ (m + 1) (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l)) ∧
    is_nonpositive_on_special_set (box_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k))) := by
  obtain ⟨ℒ, flat, sub, phi_satisfies_property, -⟩ := S.cone_separation_existence (E := fun k : Fin d => teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k)) (coordinate_eval_is_measurable g d)
  have mem : ∀ k : Fin d, S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k)) ∈ ℒ := fun k =>
    sub k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (phi_satisfies_property _ (flat.finsum_mem_cone fun k _ => mem k)).1⟩
  rw [add2_comm, ← finset_barycenter_insert flat (Finset.notMem_erase l _) fun k _ => mem k,
    Finset.insert_erase (Finset.mem_univ l), g_function_construction]

private theorem increment_index_preserves_sum {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d} (hl : j l ≤ m) :
    proj_onto_config_range (teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j)) (S.g_function_construction γ ι g (Function.update j l (j l + 1))) = S.g_function_construction γ ι g j := by
  have pair_AD_satisfies : ∀ k : Fin d, uniform_random_variable (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k)) := fun k => single_eval_is_measurable (unnamed_module_map_teichmuller g k)
  have hl' : j l + 1 ≤ m + 1 := Nat.succ_le_succ hl
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨hl', fun k _ => hj k⟩
  obtain ⟨split, phi_satisfies_property⟩ := S.decompose_sum_split (ι := ι) (g := g) hγ hj l
  let Z₁ : product_finite_type → ∀ k : {k : Fin d // k ≠ l}, ZMod (p ^ j k.1) := fun ω k => valuation_reduced_set p (j k.1) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k.1) ω)
  obtain ⟨fn, bounded_complexity_function_composition⟩ := eval_and_truncation_mutually_determine (ι := ι) (g := g) hj
  have toPair : measurable_wrt (teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j)) (shifted_pair Z₁ (valuation_reduced_set p (j l) ∘ teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l))) := fun ω ω' e =>
    fn ω ω' (funext fun k => (eq_or_ne k l).elim (fun h => h ▸ congrArg Prod.snd e)
      fun h => congrFun (congrArg Prod.fst e) ⟨k, h⟩)
  have truncated_witt_vector_mk : measurable_wrt (shifted_pair Z₁ (valuation_reduced_set p (j l) ∘ teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l))) (teichmuller_rep_on_submodule ι (const_map_witt_vector_valuation_filtration_2 g j)) := fun ω ω' e =>
    Prod.ext (funext fun k => congrFun (bounded_complexity_function_composition ω ω' e) k.1) (congrFun (bounded_complexity_function_composition ω ω' e) l)
  have ind : Indep Z₁ (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l)) :=
    (indep_from_prior_family g l).mono (fun _ _ e => funext fun k => congrArg (valuation_reduced_set p (j k.1)) (congrFun e k)) fun _ _ e => e
  have fix : stabilizer_of_fixed_point Z₁ (box_finset_sum (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g k))) :=
    (config_range_nonempty_closed Z₁).1.box_finset_sum fun k hk => (S.S_G_in_truncation_image hγ (hj k) (pair_AD_satisfies k)).mono
      fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  rw [(S.decompose_sum_split hγ hj' l).1, Function.update_self,
    finsum_congr_probabilistic_independence_bounds fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], barycenter_well_defined toPair truncated_witt_vector_mk,
    proj_add_independent_left (Z := valuation_reduced_set p (j l) ∘ teichmuller_rep_eval ι (probabilistic_independence_bounds.derivation_wronskian_property_transfer g l)) ind (fun _ _ e => congrArg (valuation_reduced_set p (j l)) e) phi_satisfies_property fix
      ((S.S_G_is hγ hl').eqv.holds_operator_norm_indicator_properties (pair_AD_satisfies l)),
    S.gauss_sum_composition_identity hγ hl' (pair_AD_satisfies l), split]

private theorem inner_product_form_monotone_in_submodule (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : stabilizer_of_fixed_point (teichmuller_rep_on_submodule ι N) u) :
    inner_product_form (S.canonical_lift_to_function γ ι N') u ≤ inner_product_form (S.canonical_lift_to_function γ ι N) u := by
  refine strong_induction_on_2 h le (P := fun B => inner_product_form (S.canonical_lift_to_function γ ι B) u ≤ inner_product_form (S.canonical_lift_to_function γ ι N) u) le_rfl
    fun g d j l hj hl hN ih => le_trans ?_ ih
  have hj' : ∀ k, Function.update j l (j l + 1) k ≤ m + 1 := Function.forall_update_iff j (fun _ i => i ≤ m + 1) |>.2
    ⟨Nat.succ_le_succ hl, fun k _ => hj k⟩
  rw [S.lift_agrees_with_construction hγ hj, S.lift_agrees_with_construction hγ hj', ← S.increment_index_preserves_sum hγ hj hl]
  exact (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 _).2.2.1 u (hu.mono (eval_monotone_in_N hN))

private theorem inner_product_form_product_formula (h : N'.FG) (le : N ≤ N') :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') = inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ := by
  obtain ⟨-, fix, norm⟩ := S.lift_properties_for_fg_elements (ι := ι) hγ (fg_downward_closed h le)
  refine le_antisymm ?_ (S.fg_le_mul_bot_ineq hγ h le)
  rw [dist_symm_normed_cone_structure, ← norm, ← dist_self_eq_norm_sq]
  exact S.inner_product_form_monotone_in_submodule hγ h le fix

theorem fg_map_monotone_le (h : N'.FG) (le : N ≤ N') : proj_onto_config_range (teichmuller_rep_on_submodule ι N) (S.canonical_lift_to_function γ ι N') = S.canonical_lift_to_function γ ι N := by
  obtain ⟨-, fix, norm⟩ := S.lift_properties_for_fg_elements (ι := ι) hγ (fg_downward_closed h le)
  obtain ⟨mem, self, -, -, of_target⟩ := projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed (teichmuller_rep_on_submodule ι N)).1 (config_range_nonempty_closed _).2 (S.canonical_lift_to_function γ ι N')
  have close := of_target _ fix
  have up := S.inner_product_form_monotone_in_submodule hγ h le mem
  have dist_eq := dist_sq_formula_geodesic_square_embedding (S.canonical_lift_to_function γ ι N) (proj_onto_config_range (teichmuller_rep_on_submodule ι N) (S.canonical_lift_to_function γ ι N'))
  rw [dist_symm_normed_cone_structure, S.inner_product_form_product_formula hγ h le, ← norm] at close
  rw [self] at up
  refine (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  rw [proj_onto_config_range] at dist_eq ⊢
  linarith

private theorem fg_pair_distance_bound (h : N.FG) (h' : N'.FG) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') ≤ inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ := by
  have pr : proj_onto_config_range (teichmuller_rep_on_submodule ι N) (S.canonical_lift_to_function γ ι N') = S.canonical_lift_to_function γ ι (N ⊓ N') := by
    rw [derivation_commutes_automorphism (eval_meet_property h h') (eval_monotone_in_N inf_le_left) (S.lift_properties_for_fg_elements hγ h').2.1, S.fg_map_monotone_le hγ h' inf_le_right]
  rw [← S.inner_product_form_product_formula (ι := ι) hγ h inf_le_left, ← pr, dist_symm_normed_cone_structure]
  exact (projection_properties_probabilistic_independence_bounds_2 (config_range_nonempty_closed _).1 (config_range_nonempty_closed _).2 _).2.2.1 _ (S.lift_properties_for_fg_elements hγ h).2.1

private theorem fg_distance_and_sup_inf_identity (h : N.FG) (h' : N'.FG) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') = inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ ∧
    S.canonical_lift_to_function γ ι N ⊞₂ S.canonical_lift_to_function γ ι N' = S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N') := by
  have hs : (N ⊔ N').FG := h.sup h'
  have len := congrArg (inner_product_module_map_teichmuller p γ γ * ·) (distance_modular_law h h')
  have left := norm_add_sq_x (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N')
  have right := norm_add_sq_x (S.canonical_lift_to_function γ ι (N ⊔ N')) (S.canonical_lift_to_function γ ι (N ⊓ N'))
  rw [(S.lift_properties_for_fg_elements hγ h).2.2, (S.lift_properties_for_fg_elements hγ h').2.2] at left
  rw [(S.lift_properties_for_fg_elements hγ hs).2.2, (S.lift_properties_for_fg_elements hγ (fg_downward_closed h inf_le_left)).2.2, dist_symm_normed_cone_structure,
    S.inner_product_form_product_formula hγ hs inf_le_sup] at right
  have prod := inner_add_le_right (S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N')) (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N')
  have h_inner_add_le := inner_add_le_right (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι (N ⊔ N')) (S.canonical_lift_to_function γ ι (N ⊓ N'))
  have inner_add_le_right_inst := inner_add_le_right (S.canonical_lift_to_function γ ι N') (S.canonical_lift_to_function γ ι (N ⊔ N')) (S.canonical_lift_to_function γ ι (N ⊓ N'))
  rw [S.inner_product_form_product_formula hγ hs le_sup_left, dist_symm_normed_cone_structure, S.inner_product_form_product_formula hγ h inf_le_left, dist_symm_normed_cone_structure] at h_inner_add_le
  rw [S.inner_product_form_product_formula hγ hs le_sup_right, dist_symm_normed_cone_structure, S.inner_product_form_product_formula hγ h' inf_le_right, dist_symm_normed_cone_structure] at inner_add_le_right_inst
  have le := S.fg_pair_distance_bound (ι := ι) hγ h h'
  have dist_eq := dist_sq_formula_geodesic_square_embedding (S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N')) (S.canonical_lift_to_function γ ι N ⊞₂ S.canonical_lift_to_function γ ι N')
  have nonneg := sq_nonneg (dist (S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N')) (S.canonical_lift_to_function γ ι N ⊞₂ S.canonical_lift_to_function γ ι N'))
  simp only [mul_add] at len
  exact ⟨by linarith,
    (eq_of_dist_eq_zero (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) nonneg))).symm⟩

theorem fg_distance_formula (h : N.FG) (h' : N'.FG) : inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') = inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ :=
  (S.fg_distance_and_sup_inf_identity hγ h h').1
theorem fg_sup_metric_identity (h : N.FG) (h' : N'.FG) :
    S.canonical_lift_to_function γ ι N ⊞₂ S.canonical_lift_to_function γ ι N' = S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N') :=
  (S.fg_distance_and_sup_inf_identity hγ h h').2

end graded_system
end entropy_decomposition_determinant.module_map_teichmuller
