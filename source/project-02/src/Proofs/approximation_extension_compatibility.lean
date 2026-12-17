module

public import Proofs.ultrafilter_limit_submodules
public import Proofs.good_pair_structure
import Proofs.iterated_embedding_limit
import Proofs.isometry_fixed_point_extension

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
def approx (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : ℕ → eventually_basis_fixing_subgroup p := (exists_approximating_sequence_for_embedding ι).choose
structure ext_compatibility_structure (ι : ℕ ↪ ℕ) (S T : partial_rref_form K (eventually_basis_fixing_subgroup p)) where
  E : Ext S T
  E' : Ext S (T.residue_map_abbrev (reindex_hom_x p ι))
  ext_compat_2 : ∀ x y t, (∀ᶠ n in atTop, inner_product_form (S.src.a.to_module_map (approx p ι n) x) y = t) → inner_product_form (E'.i.to_module_map x) (E.i.to_module_map y) = t
  inner_prod_compat : ∀ x y t, (∀ᶠ n in atTop, inner_product_form (S.tgt.a.to_module_map (approx p ι n) x) y = t) → inner_product_form (E'.i'.to_module_map x) (E.i'.to_module_map y) = t
private theorem approx_component_eventually_eq (ι : ℕ ↪ ℕ) (v) : ∀ᶠ n in atTop, (approx p ι n).1 v = lmap_domain_finsupp ι v :=
  (exists_approximating_sequence_for_embedding ι).choose_spec.1 v
private theorem approx_hom_eventually_eq (ι : ℕ ↪ ℕ) {φ} (h : is_nonzero_vanishing_eventually p φ) : ∀ᶠ n in atTop, finite_support_shift (approx p ι n) φ = comap_domain_linear ι φ :=
  (exists_approximating_sequence_for_embedding ι).choose_spec.2.1 φ h
private theorem approx_conjugation_eventually_stabilizes (ι : ℕ ↪ ℕ) (g) :
    ∀ᶠ n in atTop, approx p ι n * g * (approx p ι n)⁻¹ = reindex_hom_x p ι g := (exists_approximating_sequence_for_embedding ι).choose_spec.2.2.1 g
theorem existence_shifted_curve (ι : ℕ ↪ ℕ) (S : partial_rref_form K (eventually_basis_fixing_subgroup p)) : ∃ T, Nonempty (ext_compatibility_structure ι S T) := by
  obtain ⟨T, ⟨E⟩⟩ := ultrafilter_extension_exists (hyperfilter ℕ) S
  have conj := fun g => Nat.hyperfilter_le_atTop (approx_conjugation_eventually_stabilizes (p := p) ι g)
  obtain ⟨j, hj⟩ := ultraproduct_module_limits.optimal_coprime_lift_exists ⟨E.U, E.act⟩ (approx p ι) (reindex_hom_x p ι) conj
  obtain ⟨j', hj'⟩ := ultraproduct_module_limits.optimal_coprime_lift_exists ⟨E.U', E.act'⟩ (approx p ι) (reindex_hom_x p ι) conj
  have comm : ∀ x, T.d.to_module_map (j.to_module_map x) = j'.to_module_map (S.d.to_module_map x) := fun x => by
    rw [(hj x).2, (hj' _).2, E.distance_commutes_with_ultrafilter_limit (hj x).1]
    exact congrArg _ (funext fun n => S.d.iso_map_commutes_with_equiv _ x)
  refine ⟨T, ⟨E.toExt, ⟨j, j', comm⟩, fun x y t h => ?_, fun x y t h => ?_⟩⟩
  · rw [(hj x).2, E.constant_seq_limit_eq_embedding_i]
    exact tendsto_nhds_unique (E.U.inner_product_tendsto (fun _ => S.src.one) (hj x).1 (stewart_theorem_identity.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
  · rw [(hj' x).2, E.constant_seq_limit_eq_embedding_i_prime]
    exact tendsto_nhds_unique (E.U'.inner_product_tendsto (fun _ => S.tgt.one) (hj' x).1 (stewart_theorem_identity.const y))
      (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop (h.mono fun _ e => e.symm)))
section MainConclusion
variable {ι : ℕ ↪ ℕ} {O P : equivariant_module K (eventually_basis_fixing_subgroup p)} (i : group_compatible_matroid_morphism O.a P.a) (j : group_compatible_matroid_morphism O.a (P.a.comp (reindex_hom_x p ι)))
  (h : ∀ x y t, (∀ᶠ n in atTop, inner_product_form (O.a.to_module_map (approx p ι n) x) y = t) → inner_product_form (j.to_module_map x) (i.to_module_map y) = t)
include h
private theorem eventually_eq_implies_map_eq {x y} (e : ∀ᶠ n in atTop, O.a.to_module_map (approx p ι n) x = y) : j.to_module_map x = i.to_module_map y := by
  have prod := h x y (norm_from_origin y ^ 2) (e.mono fun n hn => by rw [hn, dist_self_eq_norm_sq])
  obtain ⟨n, hn⟩ := e.exists
  have norm : norm_from_origin x = norm_from_origin y := hn ▸ (isometry_preserves_norm_probabilistic_independence_bounds_2 _ _ x).symm
  have sq := dist_sq_formula_geodesic_square_embedding (j.to_module_map x) (i.to_module_map y)
  rw [prod, group_compatible_matroid_morphism.to_module_map, group_compatible_matroid_morphism.to_module_map, isometry_preserves_norm_probabilistic_independence_bounds_2, isometry_preserves_norm_probabilistic_independence_bounds_2, norm] at sq
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (sq.trans (by ring)))
private theorem equiv_via_approximation (X : full_equivalence_data O.a) : (X.le_map_bounded_linear_combination_extremality_3 j).Eqv ((X.le_map_bounded_linear_combination_extremality_3 i).residue_map_abbrev ι) := by
  constructor
  · refine eventually_eq_implies_map_eq i j h ((approx_component_eventually_eq ι (e p 0)).mono fun n hn => ?_)
    rw [X.module_map_equiv _ _ (basis_ne_zero_x 0), hn]
  · refine eventually_eq_implies_map_eq i j h ((approx_hom_eventually_eq ι (dual_basis_finite_support (p := p) 0)).mono fun n hn => ?_)
    exact (X.module_map_eq _ _ (dual_basis_finite_support 0)).trans (congrArg X.H hn)
end MainConclusion
private theorem action_adjunction_probabilistic_independence_bounds_2 {M : finite_strict_complete_distance.{0} K} (a : group_action_on_matroid G M) (g : G) (x y : M.F) :
    inner_product_form (a.to_module_map g x) y = inner_product_form x (a.to_module_map g⁻¹ y) := by
  conv_lhs => rw [← group_action_on_matroid.action_map_one (a := a) y, ← mul_inv_cancel g, group_action_on_matroid.action_map_mul]
  exact preserves_distance_matroid_filtration_valuation _ _ _ _
namespace ext_compatibility_structure
variable {ι : ℕ ↪ ℕ} {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (σ : ext_compatibility_structure ι S T)
theorem box_eqv (X : full_equivalence_data S.src.a) : (X.le_map_bounded_linear_combination_extremality_3 σ.E'.i).Eqv ((X.le_map_bounded_linear_combination_extremality_3 σ.E.i).residue_map_abbrev ι) :=
  equiv_via_approximation σ.E.i σ.E'.i σ.ext_compat_2 X
theorem target_equiv_via_embedding (X : full_equivalence_data S.tgt.a) : (X.le_map_bounded_linear_combination_extremality_3 σ.E'.i').Eqv ((X.le_map_bounded_linear_combination_extremality_3 σ.E.i').residue_map_abbrev ι) :=
  equiv_via_approximation σ.E.i' σ.E'.i' σ.inner_prod_compat X
theorem mem_map_sub (X : full_equivalence_data S.src.a) (n : ℕ) (A : S.src.M.Sub Unit)
    (h : ∀ v ψ, dual_eval_map p n v = 0 → is_nonzero_vanishing_eventually p ψ → ψ v ≠ 0 → step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (X.F v) (X.H ψ) A) (v ψ)
    (frame_derivative_formula : dual_eval_map p (ι n) v = 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h' : ψ v ≠ 0) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level ((X.le_map_bounded_linear_combination_extremality_3 σ.E.i).F v) ((X.le_map_bounded_linear_combination_extremality_3 σ.E.i).H ψ) (σ.E'.i.hom.app Unit A) := by
  have ne : v ≠ 0 := fun e => h' (by rw [e, map_zero])
  have zero : ∀ᶠ m in atTop, inner_product_form (S.src.a.to_module_map (approx p ι m) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A)) (X.F v) = 0 ∧
      inner_product_form (S.src.a.to_module_map (approx p ι m) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule A)) (X.H ψ) = 0 := by
    filter_upwards [approx_hom_eventually_eq ι (dual_basis_finite_support (p := p) n)] with m hm
    rw [action_adjunction_probabilistic_independence_bounds_2, action_adjunction_probabilistic_independence_bounds_2, X.module_map_equiv _ _ ne, X.module_map_eq _ _ hψ]
    refine X.character_vanishing_pairing (.inr (dual_basis_finite_support n)) h ?_ (hψ.finite_support_shift _) ?_
    · rw [← restrict_shift_commutes, ← hm] at frame_derivative_formula
      exact frame_derivative_formula
    · exact fun e => h' ((congrArg ψ (LinearEquiv.symm_apply_apply _ v)).symm.trans e)
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level, ← isometry_commutes_with_inclusion _ (σ.E'.i.neg_log Unit), full_equivalence_data.map_isometry_F, full_equivalence_data.map_isometry_H]
  exact (congrArg₂ (· + ·) (σ.ext_compat_2 _ _ 0 (zero.mono fun _ e => e.1))
    (σ.ext_compat_2 _ _ 0 (zero.mono fun _ e => e.2))).trans (add_zero 0)
end ext_compatibility_structure
def group_compatible_matroid_morphism.ext_comp_swap {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {b : group_action_on_matroid (eventually_basis_fixing_subgroup p) N} (i : group_compatible_matroid_morphism (a.comp (power_ring_hom p)) b) :
    group_compatible_matroid_morphism a (b.comp (power_ring_hom p)) where
  hom := i.hom
  neg_log := i.neg_log
  r_equivariance_under_sl2z g ι _ S := by
    have h := i.r_equivariance_under_sl2z (power_ring_hom p g) ι S
    simp only [group_action_on_matroid.comp, galois_action_involutive] at h
    exact h
def Ext.ext_comp_swap {S T : partial_rref_form K (eventually_basis_fixing_subgroup p)} (E : Ext (S.residue_map_abbrev (power_ring_hom p)) T) : Ext S (T.residue_map_abbrev (power_ring_hom p)) :=
  ⟨E.i.ext_comp_swap, E.i'.ext_comp_swap, E.comm⟩
theorem invariant_vector_transfer (O : equivariant_module K G) (V : O.M.F) (hV : ∀ g, O.a.to_module_map g V = V) :
    ∃ (O' : equivariant_module K G) (c : equivariant_matroid_morphism O.a O'.a) (V' : O'.M.F),
      finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism V V' ∧ ∀ g, O'.a.to_module_map g V' = V' := isometry_step_approximation.invariant_vector_transfer O V hV
theorem map_preserves_parallel_and_between {M N : finite_strict_complete_distance.{0} K} {c : finite_strict_complete_distance.submodule_morphism M N} {V V'} (h : finite_strict_complete_distance.isometric_submodule_morphism c V V') {x x' : M.F}
    (ho : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') (hk : step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element x x' V) : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (c.to_module_map x) (c.to_module_map x') ∧
      step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (c.to_module_map x) (c.to_module_map x') (c.to_module_map V) ∧ step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (c.to_module_map x) (c.to_module_map x') V' := isometry_step_approximation.map_preserves_parallel_and_between h ho hk
theorem extension_of_invariant_pair (S : partial_rref_form K G) (b b' : S.src.M.F) (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (S.d.to_module_map b) (S.d.to_module_map b'))
    (hb : ∀ g, S.src.a.to_module_map g b = b) (hb' : ∀ g, S.src.a.to_module_map g b' = b') :
    ∃ (T : partial_rref_form K G) (E : Ext S T) (c : equivariant_matroid_morphism S.src.a T.src.a), finite_strict_complete_distance.isometric_submodule_morphism c.tosubmodule_morphism b (E.i.to_module_map b') ∧
      (∀ x, step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element b b' x → c.to_module_map x = E.i.to_module_map x) ∧
      ∀ x, inner_product_form (S.d.to_module_map x) (S.d.to_module_map b) ≤ inner_product_form x b → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element (S.d.to_module_map b) (S.d.to_module_map b') (S.d.to_module_map x) →
        T.d.to_module_map (c.to_module_map x) = E.i'.to_module_map (S.d.to_module_map x) := isometry_step_approximation.extension_of_invariant_pair S b b' h hb hb'
theorem inverse_limit_existence (O : ℕ → equivariant_module K G) (d : ∀ n, equivariant_matroid_morphism (O n).a (O (n + 1)).a) :
    ∃ (Ω : equivariant_module K G) (l : ∀ n, equivariant_matroid_morphism (O n).a Ω.a), (∀ n x, (l (n + 1)).to_module_map ((d n).to_module_map x) = (l n).to_module_map x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).to_module_map (x m) ∧ y (m + 1) = (d m).to_module_map (y m) ∧ inner_product_form (x m) (y m) = t) →
        inner_product_form ((l n).to_module_map (x n)) ((l n).to_module_map (y n)) = t := ultraproduct_module_limits.inverse_limit_existence O d
theorem ext_sequence_limit_exists (S : ℕ → partial_rref_form K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : partial_rref_form K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A :=
  ultraproduct_module_limits.ext_sequence_limit_exists S E

end entropy_decomposition_determinant.probabilistic_independence_bounds
