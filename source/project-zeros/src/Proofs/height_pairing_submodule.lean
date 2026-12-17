module
public import Proofs.constructed_object_bounds
import Proofs.finset_sum_cone_lemmas

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} [W.IsDense] (S : zeta_measure_structure D)
  {γ : ℝ → ℝ≥0} {ι : ℕ ↪ ℕ} (hγ : approximation_transfer_3 p γ) {N N' : cost_structure p m}

private theorem independence_of_component (g : transfer_structure_congruence p m) {d : ℕ} (l : Fin d) :
    Indep (fun ω (k : {k : Fin d // k ≠ l}) => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k.1) ω)
      (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) :=
  uniform_random_variable.indep_2 (E := teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) ((measurable_split_coordinates (ι := ι) g d).comp
    (equiv_is_valid (Equiv.piSplitAt l fun _ => ZMod (p ^ (m + 1))))) |>.symm

private theorem update_preserves_bound {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1) {l : Fin d}
    (hl : j l ≤ m) (k : Fin d) : Function.update j l (j l + 1) k ≤ m + 1 := by
  by_cases hk : k = l <;> simp [hk, hj, hl]

namespace zeta_measure_structure
include hγ

private theorem split_product_decomposition {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    (l : Fin d) :
    S.g_function_construction γ ι g j = (span_of_finset_pairwise (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k))) ⊞₂
      S.G γ (m + 1) (j l) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) ∧
    is_nonpositive_on_special_set (span_of_finset_pairwise (Finset.univ.erase l) fun k => S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k))) := by
  obtain ⟨ℒ, flat, mem, hL, -⟩ := S.existence_orthogonal_cone_family (n := m + 1)
    (E := fun k : Fin d => teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k)) (measurable_split_coordinates (ι := ι) g d)
  have hm : ∀ k, S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k)) ∈ ℒ :=
    fun k => mem k _ (.gen (.inl ⟨γ, j k, hγ, hj k, rfl⟩))
  refine ⟨?_, (hL _ (flat.finsum_mem_cone fun k _ => hm k)).1⟩
  conv_lhs => rw [g_function_construction, ← Finset.insert_erase (Finset.mem_univ l)]
  rw [independent_sum_insert flat (Finset.notMem_erase l _) fun k _ => hm k, op_commutativity]

private theorem increment_invariance {g : transfer_structure_congruence p m} {d : ℕ} {j : Fin d → ℕ} (hj : ∀ k, j k ≤ m + 1)
    {l : Fin d} (hl : j l ≤ m) :
    preserves_truncation (teichmuller_rep_on_submodule ι (pi_conjugates_u g j)) (S.g_function_construction γ ι g (Function.update j l (j l + 1))) = S.g_function_construction γ ι g j := by
  have unit_interval_measure : ∀ k, uniform_random_variable (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k)) := fun k => coordinate_of_element_is_polynomial (ι := ι) (basis_vector_is_unit g k)
  let Z₁ := fun ω (k : {k : Fin d // k ≠ l}) => residual_map p (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k.1) ω)
  let Z := residual_map p (j l) ∘ teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)
  have ind : Indep Z₁ (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g l)) :=
    (independence_of_component (ι := ι) g l).mono (fun _ _ e => funext fun k => by
      simp only [Z₁]; rw [show teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k.1) _ = _ from congrFun e k]) fun _ _ e => e
  have fix : stabilizer_of_coloring Z₁ (span_of_finset_pairwise (Finset.univ.erase l) fun k =>
      S.G γ (m + 1) (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k))) :=
    (fixed_set_of_cocycle_nonempty_closed Z₁).1.span_of_finset_pairwise fun k hk =>
      (S.g_is_in_cone hγ (hj k) (unit_interval_measure k)).mono fun _ _ e => congrFun e ⟨k, Finset.ne_of_mem_erase hk⟩
  have key := projection_commutes_with_addition ind (Z := Z) (fun _ _ e => congrArg (residual_map p (j l)) e)
    (S.split_product_decomposition hγ hj l).2 fix ((S.g_is_in_cone (j := j l + 1) hγ (by omega) (unit_interval_measure l)).mono
      fun _ _ e => congrArg (residual_map p (j l + 1)) e)
  obtain ⟨v, v'⟩ := eval_map_equivalent_to_truncation_map (ι := ι) (g := g) hj
  have toT : measurable_wrt (fun ω k => residual_map p (j k) (teichmuller_rep_eval ι (probabilistic_independence_bounds.no_bad_pair_up_to_r g k) ω)) (shifted_pair Z₁ Z) :=
    fun _ _ e => funext fun k => by
      rcases eq_or_ne k l with rfl | hk
      exacts [congrArg Prod.snd e, congrFun (congrArg Prod.fst e) ⟨k, hk⟩]
  rw [barycenter_eq_of_equivalent (fun _ _ e => v _ _ (toT _ _ e))
      (fun _ _ e => Prod.ext (funext fun k => congrFun (v' _ _ e) k.1) (congrFun (v' _ _ e) l)),
    (S.split_product_decomposition hγ (update_preserves_bound hj hl) l).1, (S.split_product_decomposition hγ hj l).1, Function.update_self,
    finset_sum_congr_modular_pair_constructions fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)], key,
    S.gauss_lemma_precomposition hγ (by omega) (unit_interval_measure l)]

private theorem height_monotonicity_submodule (h : N'.FG) (le : N ≤ N') {u : W.M.F} (hu : stabilizer_of_coloring (teichmuller_rep_on_submodule ι N) u) :
    inner_product_form (S.canonical_lift_to_function γ ι N') u ≤ inner_product_form (S.canonical_lift_to_function γ ι N) u := by
  refine induction_on_increasing_steps h le (P := fun M => inner_product_form (S.canonical_lift_to_function γ ι M) u ≤ inner_product_form (S.canonical_lift_to_function γ ι N) u) le_rfl ?_
  intro g d j l hj hl hN ih
  have up := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (teichmuller_rep_on_submodule ι (pi_conjugates_u g j))).1 (fixed_set_of_cocycle_nonempty_closed _).2
    (S.g_function_construction γ ι g (Function.update j l (j l + 1)))).2.2.1 u (hu.mono (eval_map_monotone_in_submodule (ι := ι) hN))
  rw [S.constructed_object_factors_through_evaluation hγ (update_preserves_bound hj hl)]
  rw [S.constructed_object_factors_through_evaluation hγ hj] at ih
  exact (up.trans_eq (congrArg (inner_product_form · u) (S.increment_invariance hγ hj hl))).trans ih

private theorem height_pair_submodule_formula (h : N'.FG) (le : N ≤ N') :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') = inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ := by
  obtain ⟨-, fix, hn⟩ := S.constructed_object_properties_for_finitely_generated (ι := ι) hγ (submodule_fg_of_le_fg h le)
  refine le_antisymm ?_ (S.siegel_transform_monotone hγ h le)
  rw [inner_symm_normed_cone_structure, ← hn, ← norm_sq_eq_sq_norm]
  exact S.height_monotonicity_submodule hγ h le fix

theorem support_projection_submodule (h : N'.FG) (le : N ≤ N') : preserves_truncation (teichmuller_rep_on_submodule ι N) (S.canonical_lift_to_function γ ι N') = S.canonical_lift_to_function γ ι N := by
  obtain ⟨-, fix, hn⟩ := S.constructed_object_properties_for_finitely_generated (ι := ι) hγ (submodule_fg_of_le_fg h le)
  obtain ⟨mem, self, -, -, Z_satisfies_relation⟩ :=
    projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (teichmuller_rep_on_submodule ι N)).1 (fixed_set_of_cocycle_nonempty_closed _).2 (S.canonical_lift_to_function γ ι N')
  rw [preserves_truncation]
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
  have a := Z_satisfies_relation _ fix
  rw [dist_sq_expansion_normed_cone_structure] at a ⊢
  linarith [S.height_monotonicity_submodule hγ h le mem, self, hn, S.height_pair_submodule_formula (ι := ι) hγ h le,
    inner_symm_normed_cone_structure (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N')]

private theorem height_pair_intersection_bound (h : N.FG) (h' : N'.FG) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') ≤ inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ := by
  have up := (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (teichmuller_rep_on_submodule ι N)).1 (fixed_set_of_cocycle_nonempty_closed _).2 (S.canonical_lift_to_function γ ι N')).2.2.1 _
    (S.constructed_object_properties_for_finitely_generated (ι := ι) hγ h).2.1
  rw [← preserves_truncation, averaging_transitivity (eval_map_meet_property (ι := ι) h h') (eval_map_monotone_in_submodule (ι := ι) inf_le_left)
    (S.constructed_object_properties_for_finitely_generated (ι := ι) hγ h').2.1, S.support_projection_submodule hγ h' inf_le_right,
    S.height_pair_submodule_formula hγ h inf_le_left] at up
  rwa [inner_symm_normed_cone_structure]

private theorem height_pair_intersection_and_join_formula (h : N.FG) (h' : N'.FG) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') = inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ ∧
    S.canonical_lift_to_function γ ι N ⊞₂ S.canonical_lift_to_function γ ι N' = S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N') := by
  have hs := h.sup h'
  have hi : N ⊓ N' ≤ N := inf_le_left
  have mod : inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊔ N') ⊥ + inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ =
      inner_product_module_map_teichmuller p γ γ * log_relative_index N ⊥ + inner_product_module_map_teichmuller p γ γ * log_relative_index N' ⊥ := by
    rw [← mul_add, ← mul_add, entropy_inclusion_exclusion_fg h h']
  have n {M : cost_structure p m} (hM : M.FG) := (S.constructed_object_properties_for_finitely_generated (ι := ι) hγ hM).2.2
  have e {M M' : cost_structure p m} (hM : M'.FG) (le : M ≤ M') := S.height_pair_submodule_formula (ι := ι) hγ hM le
  set x := S.canonical_lift_to_function γ ι N
  set y := S.canonical_lift_to_function γ ι N'
  set s := S.canonical_lift_to_function γ ι (N ⊔ N')
  set i := S.canonical_lift_to_function γ ι (N ⊓ N')
  have le := S.height_pair_intersection_bound (ι := ι) hγ h h'
  refine ⟨le.antisymm ?_, dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)⟩ <;>
  linarith [n h, n h', n hs, n (submodule_fg_of_le_fg h hi), e hs le_sup_left,
    e hs le_sup_right, e h hi, e h' (inf_le_right : N ⊓ N' ≤ N'), e hs (hi.trans le_sup_left),
    norm_sq_expansion x y, norm_sq_expansion s i, additive_pairing (x ⊞₂ y) s i, additive_pairing s x y, additive_pairing i x y,
    inner_symm_normed_cone_structure (x ⊞₂ y) s, inner_symm_normed_cone_structure (x ⊞₂ y) i, inner_symm_normed_cone_structure x s, inner_symm_normed_cone_structure y s, inner_symm_normed_cone_structure i s,
    dist_sq_expansion_normed_cone_structure (x ⊞₂ y) (s ⊞₂ i), sq_nonneg (dist (x ⊞₂ y) (s ⊞₂ i))]

theorem height_pair_intersection_formula (h : N.FG) (h' : N'.FG) :
    inner_product_form (S.canonical_lift_to_function γ ι N) (S.canonical_lift_to_function γ ι N') = inner_product_module_map_teichmuller p γ γ * log_relative_index (N ⊓ N') ⊥ :=
  (S.height_pair_intersection_and_join_formula hγ h h').1

theorem fg_sup_metric_identity (h : N.FG) (h' : N'.FG) :
    S.canonical_lift_to_function γ ι N ⊞₂ S.canonical_lift_to_function γ ι N' = S.canonical_lift_to_function γ ι (N ⊔ N') ⊞₂ S.canonical_lift_to_function γ ι (N ⊓ N') :=
  (S.height_pair_intersection_and_join_formula hγ h h').2

end zeta_measure_structure
end entropy_decomposition_determinant.module_map_teichmuller
