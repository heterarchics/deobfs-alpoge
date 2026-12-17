module

public import Proofs.ultrafilter_limit_structure
public import Proofs.bounded_linear_equivalence
import Proofs.direct_limit_transitions
import Proofs.fixed_point_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → eventually_basis_fixing_subgroup p := (field_large_sieve_bound_2 ι).choose
structure ext_pair_structure (ι : ℕ ↪ ℕ) (S T : partial_rref_form K (eventually_basis_fixing_subgroup p)) where
  E : Ext S T
  E' : Ext S (T.lift_zmod_equidistribution_approximation (reindex_hom_x p ι))
  ext_compat : ∀ x y t, (∀ᶠ n in atTop, fin_sum_inclusion (S.src.a.to_module_map (approx p ι n) x) y = t) →
    fin_sum_inclusion (E'.i.to_module_map x) (E.i.to_module_map y) = t
  inner_prod_compat : ∀ x y t, (∀ᶠ n in atTop, fin_sum_inclusion (S.tgt.a.to_module_map (approx p ι n) x) y = t) →
    fin_sum_inclusion (E'.i'.to_module_map x) (E.i'.to_module_map y) = t
private theorem hyperfilter_limit_preserves_pairing {M Ω : finite_strict_complete_distance.{0} K} (U : ultrafilter_limit_structure_probabilistic_independence_bounds_3 (hyperfilter ℕ) (fun _ => M) Ω) (one : M.lift_sum_formula = 1)
    {x : ℕ → M.F} (hx : stewart_theorem_identity (hyperfilter ℕ) (N := fun _ => M) x) (y : M.F) {t : ℝ}
    (h : ∀ᶠ n in atTop, fin_sum_inclusion (x n) y = t) : fin_sum_inclusion (U.lim x) (U.lim fun _ => y) = t :=
  tendsto_nhds_unique (U.binary_op_continuous (fun _ => one) hx (stewart_theorem_identity.const y))
    (tendsto_const_nhds.congr' (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ e => e.symm))
theorem nonvanishing_shift_exists (ι : ℕ ↪ ℕ) (S : partial_rref_form K (eventually_basis_fixing_subgroup p)) : ∃ T, Nonempty (ext_pair_structure ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrafilter_extension (hyperfilter ℕ) S
  have hc (g : eventually_basis_fixing_subgroup p) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      approx p ι n * g * (approx p ι n)⁻¹ = reindex_hom_x p ι g := Nat.hyperfilter_le_atTop
        ((field_large_sieve_bound_2 ι).choose_spec.2.2.1 g)
  obtain ⟨j, hj⟩ := ultraproduct_module_limits.ultraproduct_twisted_action_limit ⟨E.U, E.act⟩ (approx p ι) (reindex_hom_x p ι) hc
  obtain ⟨j', hj'⟩ := ultraproduct_module_limits.ultraproduct_twisted_action_limit ⟨E.U', E.act'⟩ (approx p ι) (reindex_hom_x p ι) hc
  refine ⟨T, ⟨E.toExt, ⟨j, j', fun x => ?_⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · change T.d.to_module_map (j.to_module_map x) = j'.to_module_map (S.d.to_module_map x)
    rw [(hj x).2, E.distance_commutes_with_ultrafilter_limit (hj x).1, (hj' _).2]
    simp only [equivariant_matroid_morphism.morphism_equivariance]
  · show fin_sum_inclusion (j.to_module_map x) _ = t
    rw [(hj x).2, E.extension_source_morphism_eval_is_limit]; exact hyperfilter_limit_preserves_pairing E.U S.src.one (hj x).1 y h
  · show fin_sum_inclusion (j'.to_module_map x) _ = t
    rw [(hj' x).2, E.extension_target_morphism_eval_is_limit]; exact hyperfilter_limit_preserves_pairing E.U' S.tgt.one (hj' x).1 y h
section MainConclusion
variable {ι : ℕ ↪ ℕ} {O P : equivariant_module K (eventually_basis_fixing_subgroup p)} (i : equivariant_morphism_structure O.a P.a)
  (j : equivariant_morphism_structure O.a (P.a.comp (reindex_hom_x p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, fin_sum_inclusion (O.a.to_module_map (approx p ι n) x) y = t) → fin_sum_inclusion (j.to_module_map x) (i.to_module_map y) = t)
include h
private theorem approx_eq_implies_map_eq {x y} (e : ∀ᶠ n in atTop, O.a.to_module_map (approx p ι n) x = y) :
    j.to_module_map x = i.to_module_map y := by
  obtain ⟨n, hn⟩ := e.exists
  have hxy : fin_sum_inclusion (j.to_module_map x) (i.to_module_map y) = fin_sum_inclusion y y := h x y _ (e.mono fun m hm => by rw [hm])
  have hx : fin_sum_inclusion (j.to_module_map x) (j.to_module_map x) = fin_sum_inclusion y y :=
    (preserves_inner_product _ _ x x).trans (hn ▸ (preserves_inner_product _ _ x x).symm)
  have hy : fin_sum_inclusion (i.to_module_map y) (i.to_module_map y) = fin_sum_inclusion y y := preserves_inner_product _ _ y y
  simp only [fin_sum_inclusion, dist_self] at hx hy hxy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
private theorem equiv_after_shift (X : full_equivalence_data O.a) : (X.map_isometry_bounded_linear_combination_extremality_2 j).Eqv ((X.map_isometry_bounded_linear_combination_extremality_2 i).lift_zmod_equidistribution_approximation ι) := by
  refine ⟨approx_eq_implies_map_eq i j h ?_, approx_eq_implies_map_eq i j h ?_⟩ <;> unfold approx
  · filter_upwards [(field_large_sieve_bound_2 ι).choose_spec.1 (e p 0)] with n hn
    rw [X.module_map_equiv _ _ (basis_ne_zero_x 0), hn]
  · filter_upwards [(field_large_sieve_bound_2 ι).choose_spec.2.1 _ (basis_vector_is_finite_support (p := p) 0)] with n hn
    rw [X.module_map_eq _ _ (basis_vector_is_finite_support 0)]
    exact congrArg X.H hn
end MainConclusion
private theorem action_adjunction_probabilistic_independence_bounds_3 {M : finite_strict_complete_distance.{0} K} (a : group_action_on_matroid G M) (g : G) (x y : M.F) :
    fin_sum_inclusion (a.to_module_map g x) y = fin_sum_inclusion x (a.to_module_map g⁻¹ y) := by
  conv_lhs => rw [← a.group_action_identity_group_action_on_filtration y, ← mul_inv_cancel g, a.group_action_mul_group_action_on_filtration]
  exact preserves_inner_product _ _ x _
namespace ext_pair_structure
variable {ι : ℕ ↪ ℕ} {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (σ : ext_pair_structure ι S T)
theorem box_eqv (X : full_equivalence_data S.src.a) : (X.map_isometry_bounded_linear_combination_extremality_2 σ.E'.i).Eqv ((X.map_isometry_bounded_linear_combination_extremality_2 σ.E.i).lift_zmod_equidistribution_approximation ι) :=
  equiv_after_shift σ.E.i σ.E'.i σ.ext_compat X
theorem target_equiv_via_embedding (X : full_equivalence_data S.tgt.a) : (X.map_isometry_bounded_linear_combination_extremality_2 σ.E'.i').Eqv ((X.map_isometry_bounded_linear_combination_extremality_2 σ.E.i').lift_zmod_equidistribution_approximation ι) :=
  equiv_after_shift σ.E.i' σ.E'.i' σ.inner_prod_compat X
theorem preserves_distinguished (X : full_equivalence_data S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, dual_eval_map p n v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F v) (X.H ψ) A) (v ψ)
    (boolean_component_weight : dual_eval_map p (ι n) v = 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h' : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level ((X.map_isometry_bounded_linear_combination_extremality_2 σ.E.i).F v) ((X.map_isometry_bounded_linear_combination_extremality_2 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have zero : ∀ᶠ m in atTop, fin_sum_inclusion (S.src.a.to_module_map (approx p ι m) (step_function_structure_entropy_decomposition_determinant.lift_equiv A)) (X.F v) = 0 ∧
      fin_sum_inclusion (S.src.a.to_module_map (approx p ι m) (step_function_structure_entropy_decomposition_determinant.lift_equiv A)) (X.H ψ) = 0 := by
    unfold approx
    filter_upwards [(field_large_sieve_bound_2 ι).choose_spec.2.1 _ (basis_vector_is_finite_support (p := p) n)] with m hm
    generalize (field_large_sieve_bound_2 (p := p) ι).choose m = g at hm ⊢
    have cons_le_sum_pairs : v ≠ 0 := fun e => h' (by rw [e, map_zero])
    have hw : dual_eval_map p n ((g⁻¹ : eventually_basis_fixing_subgroup p).1 v) = 0 := by
      change twist_by_subgroup_element g (dual_eval_map p n) v = 0
      rw [hm, shift_embedding_commute, boolean_component_weight]
    have hw' : twist_by_subgroup_element g⁻¹ ψ ((g⁻¹ : eventually_basis_fixing_subgroup p).1 v) ≠ 0 := by
      change ψ ((g⁻¹ : eventually_basis_fixing_subgroup p).1.symm ((g⁻¹ : eventually_basis_fixing_subgroup p).1 v)) ≠ 0
      rwa [LinearEquiv.symm_apply_apply]
    rw [action_adjunction_probabilistic_independence_bounds_3, action_adjunction_probabilistic_independence_bounds_3, X.module_map_equiv _ _ cons_le_sum_pairs, X.module_map_eq _ _ hψ]
    exact X.sub_orthogonality_from_frame_data (.inr (basis_vector_is_finite_support n)) h hw (hψ.twist_by_subgroup_element _) hw'
  have hA : step_function_structure_entropy_decomposition_determinant.lift_equiv (σ.E'.i.hom.app Unit A) = σ.E'.i.to_module_map (step_function_structure_entropy_decomposition_determinant.lift_equiv A) := (isometry_commutes_with_inclusion _ _ A).symm
  change fin_sum_inclusion _ (σ.E.i.to_module_map _) + fin_sum_inclusion _ (σ.E.i.to_module_map _) = 0
  rw [hA, σ.ext_compat _ _ _ (zero.mono fun _ e => e.1),
    σ.ext_compat _ _ _ (zero.mono fun _ e => e.2), add_zero]
end ext_pair_structure
def equivariant_morphism_structure.ext_comp_swap {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
    (i : equivariant_morphism_structure (a.comp (delta_i p)) b) : equivariant_morphism_structure a (b.comp (delta_i p)) where
  hom := i.hom
  theta_log_map := i.theta_log_map
  r_equivariance_under_sl2z g ι _ S := by
    have h := i.r_equivariance_under_sl2z (delta_i p g) ι S
    simp only [group_action_on_matroid.comp, galois_action_involutive] at h
    exact h
def Ext.ext_comp_swap {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext (S.lift_zmod_equidistribution_approximation (delta_i p)) T) : Ext S (T.lift_zmod_equidistribution_approximation (delta_i p)) :=
  ⟨E.i.ext_comp_swap, E.i'.ext_comp_swap, E.comm⟩
theorem orbit_fixed_point_extension (O : equivariant_module K G) (V : O.M.F) (hV : ∀ g, O.a.to_module_map g V = V) :
    ∃ (O' : equivariant_module K G) (c : equivariant_matroid_morphism O.a O'.a) (V' : O'.M.F),
      finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class V V' ∧ ∀ g, O'.a.to_module_map g V' = V' :=
  isometry_step_approximation.orbit_fixed_point_extension O V hV
theorem morphism_preserves_relations {M N : finite_strict_complete_distance.{0} K} {c : finite_strict_complete_distance.chain_transfer_class M N} {V V'} (h : finite_strict_complete_distance.asymptotic_cone_structure c V V')
    {x x' : M.F} (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate x x' V) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map x) (c.to_module_map x') ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.to_module_map x) (c.to_module_map x') (c.to_module_map V) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (c.to_module_map x) (c.to_module_map x') V' :=
  isometry_step_approximation.morphism_preserves_relations h ho hk
theorem extension_of_fixed_pair (S : partial_rref_form K G) (b b' : S.src.M.F) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.d.to_module_map b) (S.d.to_module_map b'))
    (hb : ∀ g, S.src.a.to_module_map g b = b) (hb' : ∀ g, S.src.a.to_module_map g b' = b') :
    ∃ (T : partial_rref_form K G) (E : Ext S T) (c : equivariant_matroid_morphism S.src.a T.src.a),
      finite_strict_complete_distance.asymptotic_cone_structure c.tochain_transfer_class b (E.i.to_module_map b') ∧ (∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate b b' x → c.to_module_map x = E.i.to_module_map x) ∧
      ∀ x, fin_sum_inclusion (S.d.to_module_map x) (S.d.to_module_map b) ≤ fin_sum_inclusion x b → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (S.d.to_module_map b) (S.d.to_module_map b') (S.d.to_module_map x) →
        T.d.to_module_map (c.to_module_map x) = E.i'.to_module_map (S.d.to_module_map x) :=
  isometry_step_approximation.extension_of_fixed_pair S b b' h hb hb'
theorem direct_limit_exists (O : ℕ → equivariant_module K G) (d : ∀ n, equivariant_matroid_morphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : equivariant_module K G) (l : ∀ n, equivariant_matroid_morphism (O n).a Ω.a),
      (∀ n x, (l (n + 1)).to_module_map ((d n).to_module_map x) = (l n).to_module_map x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).to_module_map (x m) ∧ y (m + 1) = (d m).to_module_map (y m) ∧ fin_sum_inclusion (x m) (y m) = t) →
        fin_sum_inclusion ((l n).to_module_map (x n)) ((l n).to_module_map (y n)) = t :=
  ultraproduct_module_limits.direct_limit_exists O d
theorem graded_colimit_exists (S : ℕ → partial_rref_form K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : partial_rref_form K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  ultraproduct_module_limits.graded_colimit_exists S E

end entropy_decomposition_determinant.probabilistic_independence_bounds
