module

public import Proofs.ultraproduct_quotient_invariant
public import Proofs.step_norm_decomposition
import Proofs.coupling_step_functions
import Proofs.submodule_map_lattice
import Proofs.submodule_rank_invariance
import Proofs.row_update_invariants

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
open normed_smul_metric_space finite_strict_complete_distance matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
variable {K : Type} [Field K] {M N : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def is_idempotent_projection_submodule_projection_idempotent (a b : M.F) (e : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop := e * e = e ∧ ∀ U, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level a b U → U.map_algEndo e ≤ U

def step_idempotent_structure (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, is_idempotent_projection_submodule_projection_idempotent a b e → S.map_algEndo e ≤ S

theorem bottom_respects_projections : step_idempotent_structure a b (⊥ : M.Sub ι) := fun e _ => (sub_map_bot_submodule_lattice_operations_2 e).le

theorem step_idempotent_structure.sup_2 {S T : M.Sub ι} (hS : step_idempotent_structure a b S) (hT : step_idempotent_structure a b T) : step_idempotent_structure a b (S ⊔ T) := fun e he =>
  (sub_map_sup_submodule_lattice_operations_2 e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem scaled_submodule_respects_projections (v : ι → K) {U : M.Sub Unit} (hU : step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level a b U) : step_idempotent_structure a b (U.Sub_scaled v) := fun e he =>
  (sub_map_commute_with_idempotent e _ U).trans_le (sub_map_mono _ (he.2 U hU))

theorem exists_projection_matching_step (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (t : ℝ) : ∃ e, is_idempotent_projection_submodule_projection_idempotent a b e ∧ map_algEndo e ⊤ = a.step t := by
  have comm : step_function_structure_entropy_decomposition_determinant.pairwise_orthogonality (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.mirror_point_n, h.mirror_point_n_prime⟩⟩
  obtain ⟨C, cell, step_bound_transfer⟩ := comm.pairing_extension
  obtain ⟨e, -, inter, -, image, upper_range_set_is_closed⟩ := measure_extension_existence C
  have lp_element_measurable : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (upper_range_set_is_closed U).1 (step_bound_transfer U fun _ => hU) _ lp_element_measurable⟩, (image _ lp_element_measurable).trans (cell () t).1⟩
  rw [← inter _ _ lp_element_measurable lp_element_measurable, Set.inter_self]

theorem comap_preserves_meet_under_idempotent {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (he : e * e = e)
    (image : map_algEndo e ⊤ = c') {S T : M.Sub ι} (hS : S.map_algEndo e ≤ S) (hT : T.map_algEndo e ≤ T) :
    quotient_subspace_map h ι S ⊓ quotient_subspace_map h ι T = quotient_subspace_map h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [mem_sub_pow, ← image, sub_map_top_idempotent_mem_iff he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have bounded_path_monotone_in_R : quotient_subspace_map h ι T ≤ quotient_subspace_map h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (lift_le_iff_matroid_filtration_valuation h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ bounded_path_monotone_in_R).trans ?_) ((quotient_subspace_map h ι).mono.map_inf_le S T)
  rw [← lift_inf_of_le_a_pow h le_sup_right, lift_le_iff_matroid_filtration_valuation]
  rintro x ⟨⟨hxS, h_prod_ne_zero⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 h_prod_ne_zero
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have T_r_determine_point : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (sub_mem_iff.1 hS _ hxS), ?_⟩,
    sub_mem hxc (submodule_unit_pow_mono h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [T_r_determine_point]
  exact sub_mem ht (sub_mem_iff.1 hT _ ht)

theorem rank_meet_lift_alternate (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (C : M.filtration_x) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : step_idempotent_structure a b S) (hT : step_idempotent_structure a b T) : log_cubed_bound (C.filtration_order_embedding ι S ⊓ C.filtration_order_embedding ι T) = log_cubed_bound (S ⊓ T) := by
  have h_idempotent_projection : ∀ j, ∃ e, is_idempotent_projection_submodule_projection_idempotent a b e ∧ map_algEndo e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (map_algEndo_one U).le⟩, map_algEndo_one ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (map_algEndo_zero U).trans_le bot_le⟩, map_algEndo_zero ⊤⟩
    · exact exists_projection_matching_step h t
  rw [← C.map_gen_x.length_preserved_by_graded ι (S ⊓ T), ← inf_idem (C.map_gen_x.full_step_window_sub ι (S ⊓ T))]
  refine (C.rank_meet_lift_alternate S T).trans (Eq.trans ?_ (C.rank_meet_lift_alternate _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := h_idempotent_projection j.succ
  rw [inf_idem, comap_preserves_meet_under_idempotent _ he.1 image (hS e he) (hT e he)]

theorem exists_extension_preserving_sup (a : M.F) : ∃ (N : finite_strict_complete_distance.{0} K) (d : submodule_morphism M N) (a' : N.F), isometric_submodule_morphism d a a' ∧
    ∀ b, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), step_idempotent_structure a b S → step_idempotent_structure a b T →
      d.full_step_window_sub ι (S ⊔ T) = d.full_step_window_sub ι S ⊔ d.full_step_window_sub ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, full_step_window_sub, -⟩ := ultraproduct_invariant_subspace_preservation M a (group_action_on_matroid.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', full_step_window_sub, fun b h ι _ S T hS hT => ?_⟩
  set d := U.map_gen_x fun i => (C i).map_gen_x
  have meet : log_cubed_bound (d.full_step_window_sub ι S ⊓ d.full_step_window_sub ι T) = log_cubed_bound (S ⊓ T) := by
    rw [U.product_module_hom_apply, U.product_module_hom_apply, ← U.lattice_hom_map_inf, U.ultralimit_map_preserves_rank]
    exact (congrArg _ (funext fun i => rank_meet_lift_alternate h (C i) (hC i) hS hT)).trans (ultrafilter_limit_constant _)
  refine (valued_lattice.val_antisymm ((d.full_step_window_sub ι).mono.le_map_sup S T) ?_).symm
  have := modular_law (d.full_step_window_sub ι S) (d.full_step_window_sub ι T)
  rw [val_unfold, val_unfold, d.length_preserved_by_graded]
  rw [meet, d.length_preserved_by_graded, d.length_preserved_by_graded] at this
  linarith [modular_law S T]

theorem rank_of_scaled_submodule {v : ι → K} (boolean_component_weight : v ≠ 0) (U : M.Sub Unit) : log_cubed_bound (M := M) (U.Sub_scaled v) = log_cubed_bound U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 boolean_component_weight
  refine rank_map_eq_rank_of_ker_trivial (sub_comap_bot_eq_bot (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem extension_commutes_with_scaling (d : submodule_morphism M N) (v : ι → K) (U : M.Sub Unit) : d.full_step_window_sub ι (U.Sub_scaled v) = (d.full_step_window_sub Unit U).Sub_scaled v := by
  refine (valued_lattice.val_antisymm (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | boolean_component_weight
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, sub_map_zero, sub_map_zero, d.projection_of_bot_is_bot_spectral_projection_determinant]
  · exact ((d.length_preserved_by_graded ι _).trans ((rank_of_scaled_submodule boolean_component_weight U).trans ((d.length_preserved_by_graded Unit U).symm.trans (rank_of_scaled_submodule boolean_component_weight _).symm))).le

section Sum
variable {d : submodule_morphism M N} (sup : ∀ S T : M.Sub ι, step_idempotent_structure a b S → step_idempotent_structure a b T → d.full_step_window_sub ι (S ⊔ T) = d.full_step_window_sub ι S ⊔ d.full_step_window_sub ι T)
include sup

theorem extension_preserves_sup_of_scaled {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level a b (U i)) :
    step_idempotent_structure a b (⨆ i, (U i).Sub_scaled (v i) : M.Sub ι) ∧
      d.full_step_window_sub ι (⨆ i, (U i).Sub_scaled (v i)) = ⨆ i, ((d.full_step_window_sub Unit (U i)).Sub_scaled (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨bottom_respects_projections, d.projection_of_bot_is_bot_spectral_projection_determinant⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(scaled_submodule_respects_projections _ (hU i)).sup_2 ih.1, by rw [sup _ _ (scaled_submodule_respects_projections _ (hU i)) ih.1, ih.2, extension_commutes_with_scaling]⟩
end Sum

section witt_vector_filtration_condition_witt_filtration_ideal_properties
variable {d : submodule_morphism M N} {a' : N.F} (full_step_window_sub : isometric_submodule_morphism d a a') (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b)
include full_step_window_sub h

theorem extension_maps_b_to_a_prime : d.to_module_map b = a' := by
  have H_dominates_image : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map a) (d.to_module_map b) :=
    d.relation_preserved_under_isometric_projection h (step_function_structure_entropy_decomposition_determinant.norm_preserving_implies_dist_preserving _ _ _ ((dist_symm_normed_cone_structure _ _).trans ((full_step_window_sub.up_n_eq_low_iff b).trans (dist_symm_normed_cone_structure _ _))))
  exact full_step_window_sub.H_dominates_image.relation_descend (full_step_window_sub.step_bound_transfer b) full_step_window_sub.H_dominates_image.mirror_point_n_prime (Eq.trans H_dominates_image.symm (Eq.symm full_step_window_sub.H_dominates_image.symm))

theorem extension_preserves_join {y : M.F} (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b y) : d.to_module_map (y ⊞₂ b) = d.to_module_map y ⊞₂ a' := by
  rw [d.smul_preserves_sup, extension_maps_b_to_a_prime full_step_window_sub h]
  rw [extension_maps_b_to_a_prime full_step_window_sub h, full_step_window_sub.H_dominates_image.relation_implies_negation (full_step_window_sub.step_bound_transfer y), full_step_window_sub.up_n_eq_low_iff, h.relation_implies_negation hy]
end witt_vector_filtration_condition_witt_filtration_ideal_properties

theorem rank_independent_of_choice {a b b' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b) (h' : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (x i) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b' (x i))
    (hy : ∀ k, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b (y k) ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    log_cubed_bound (M := M) ((⨆ i, Sub_scaled (v i) ((x i).step (α i))) ⊔ (⨆ k, Sub_scaled (v' k) ((y k ⊞₂ b).step (β k)))) =
    log_cubed_bound (M := M) ((⨆ i, Sub_scaled (v i) ((x i).step (α i))) ⊔ (⨆ k, Sub_scaled (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', full_step_window_sub, sup⟩ := exists_extension_preserving_sup a
  have read : ∀ c, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair a c → (∀ i, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a c (x i)) → (∀ k, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate a c (y k)) →
      log_cubed_bound (M := M) ((⨆ i, Sub_scaled (v i) ((x i).step (α i))) ⊔ (⨆ k, Sub_scaled (v' k) ((y k ⊞₂ c).step (β k)))) =
      log_cubed_bound (M := N) ((⨆ i, Sub_scaled (v i) ((d.to_module_map (x i)).step (α i))) ⊔
        (⨆ k, Sub_scaled (v' k) ((d.to_module_map (y k) ⊞₂ a').step (β k)))) := fun c hc scalar_coefficient_map span_decomposition_modular => by
    obtain ⟨h_step_indicator_eq_2, e₁⟩ := extension_preserves_sup_of_scaled (sup c hc ρ) v fun i => scalar_coefficient_map i (α i)
    obtain ⟨h_bound_24, e₂⟩ := extension_preserves_sup_of_scaled (sup c hc ρ) v' fun k => hc.mirror_add (span_decomposition_modular k) hc.mirror_point_n_prime (β k)
    rw [← d.length_preserved_by_graded, sup c hc ρ _ _ h_step_indicator_eq_2 h_bound_24, e₁, e₂]
    simp only [← d.smul_step_commutes, extension_preserves_join full_step_window_sub hc (span_decomposition_modular _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds.adjoin_derivation_lift
