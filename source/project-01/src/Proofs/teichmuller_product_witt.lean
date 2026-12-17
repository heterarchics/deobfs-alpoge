module

public import Proofs.weighted_list_product
public import Proofs.approximation_stabilization
import Proofs.idempotent_projection_kernel

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (alg_closure p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
open Classical in
def teichmuller_product (D : ℕ) : localization_at_prime_derivation_existence_localization p m → List (localization_at_prime_derivation_existence_localization p m × alg_closure p) → (weighted_family Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then teichmuller_product D v 𝔴 else
      ((X.conditional_on_K_parameters v).tor p D (Units.mk0 _ h))⁻¹ * (X.conditional_on_K_parameters (v + l.1)).tor p D (Units.mk0 _ h) * teichmuller_product D (v + l.1) 𝔴
open Classical in
def _root_.entropy_decomposition_determinant.module_map_teichmuller.step_integral (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) : localization_at_prime_derivation_existence_localization p m := (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem teichmuller_product_skip_zero (D : ℕ) (v : localization_at_prime_derivation_existence_localization p m) {l : localization_at_prime_derivation_existence_localization p m × alg_closure p} (h : l.2 = 0) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    X.teichmuller_product D v (l :: 𝔴) = X.teichmuller_product D v 𝔴 := dite_eq_left h
private theorem teichmuller_product_nonzero_step (D : ℕ) (v : localization_at_prime_derivation_existence_localization p m) {l : localization_at_prime_derivation_existence_localization p m × alg_closure p} (h : l.2 ≠ 0) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    X.teichmuller_product D v (l :: 𝔴) = ((X.conditional_on_K_parameters v).tor p D (Units.mk0 _ h))⁻¹ * (X.conditional_on_K_parameters (v + l.1)).tor p D (Units.mk0 _ h) *
      X.teichmuller_product D (v + l.1) 𝔴 := dite_eq_right h
private theorem sum_skip_zero {l : localization_at_prime_derivation_existence_localization p m × alg_closure p} (h : l.2 = 0) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    step_integral (l :: 𝔴) = step_integral 𝔴 := by simp [step_integral, h]
private theorem sum_nonzero_step {l : localization_at_prime_derivation_existence_localization p m × alg_closure p} (h : l.2 ≠ 0) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    step_integral (l :: 𝔴) = l.1 + step_integral 𝔴 := by simp [step_integral, h]
private theorem cons_decompose_witt_ring_over_predicate (D : ℕ) (l : localization_at_prime_derivation_existence_localization p m × alg_closure p) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    X.power_sum_product_bound D (l :: 𝔴) = X.norm_tuple 0 l.1 D l.2 • X.power_sum_product_bound D 𝔴 := by
  rw [power_sum_product_bound, power_sum_product_bound, ← mul_smul, prod_X_over_list, prod_X_over_list, List.map_cons, List.prod_cons]

private theorem tor_ratio_commute (D : ℕ) (v w : localization_at_prime_derivation_existence_localization p m) {t : alg_closure p} (h : t ≠ 0) : X.a (elementary_row_equiv 0 v) * X.norm_tuple 0 w D t =
    units_to_order_iso (((X.conditional_on_K_parameters v).tor p D (Units.mk0 _ h))⁻¹ * (X.conditional_on_K_parameters (v + w)).tor p D (Units.mk0 _ h)) * X.a (elementary_row_equiv 0 (v + w)) := by
  rw [norm_tuple, dite_eq_right h, ← map_inv ((X.coordinate_cell 0).tor p D), ← mul_assoc, ← mul_assoc, X.tor_action_commute,
    mul_assoc _ (X.a (elementary_row_equiv 0 v)), ← map_mul X.a, ← elementary_row_additive, mul_assoc, X.tor_action_commute, ghost_component_zero, ghost_component_zero, map_inv,
    map_mul units_to_order_iso, mul_assoc]

theorem main_teichmuller_lift_formula (D : ℕ) (v : localization_at_prime_derivation_existence_localization p m) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    X.a (elementary_row_equiv 0 v) • X.power_sum_product_bound D 𝔴 = units_to_order_iso (X.teichmuller_product D v 𝔴) • (X.conditional_on_K_parameters (v + step_integral 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil =>
    change X.a (elementary_row_equiv 0 v) • (1 : val_preserving_equiv_subgroup _) • X.ζ (card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0)) = units_to_order_iso 1 • (X.conditional_on_K_parameters (v + 0)).up
    rw [one_smul, map_one, one_smul, add_zero, ghost_component_zero_smul]
  | cons l 𝔴 ih =>
    rw [cons_decompose_witt_ring_over_predicate]
    by_cases h : l.2 = 0
    · rw [teichmuller_product_skip_zero X D v h, sum_skip_zero h, h, conjugation_element_zero_t, one_smul, ih]
    · rw [teichmuller_product_nonzero_step X D v h, sum_nonzero_step h, ← mul_smul, tor_ratio_commute X D v l.1 h, mul_smul, ih, ← mul_smul,
        ← map_mul, add_assoc]

private theorem from_zero (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    X.power_sum_product_bound D 𝔴 = units_to_order_iso (X.teichmuller_product D 0 𝔴) • (X.conditional_on_K_parameters (step_integral 𝔴)).up := by
  have h := X.main_teichmuller_lift_formula D 0 𝔴
  rwa [Z_update_trivial, map_one, one_smul, zero_add] at h

private theorem sum_mem_of_all_mem {W : cost_structure p m} {𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : step_integral 𝔴 ∈ W := by
  refine list_sum_mem fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [zero_mem _, h l hl]

private theorem teichmuller_product_in_norm {𝒩 : Set (cost_structure p m)} {W : cost_structure p m} (hW : ∀ u ∈ W, card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : localization_at_prime_derivation_existence_localization p m} (ratio_le_sum_cross : v ∈ W) :
    X.unit_over_predicate 𝒩 (X.teichmuller_product D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.unit_over_predicate 𝒩 ((X.conditional_on_K_parameters u).tor p D t).1 := fun u hu t =>
    unit_over_predicate.fin_succ_is_type_fn (N := X.conditional_on_K_parameters u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => exact unit_over_predicate.one_2
  | cons l 𝔴 ih =>
    have ih := @ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hl := add_mem ratio_le_sum_cross (h l List.mem_cons_self)
    by_cases h0 : l.2 = 0
    · rw [teichmuller_product_skip_zero X D v h0]; exact ih ratio_le_sum_cross
    · rw [teichmuller_product_nonzero_step X D v h0]; exact ((tor v ratio_le_sum_cross _).inv_2.mul (tor _ hl _)).mul (ih hl)

theorem over_norm {𝒩 : Set (cost_structure p m)} {W : cost_structure p m} (hW : ∀ u ∈ W, card_product_bound_T (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.power_sum_product_bound D 𝔴) := by
  rw [from_zero]
  exact Over.mem_and_inv_mem_implies_reduction_nonzero (teichmuller_product_in_norm X hW hH D h (zero_mem _)) (Over.zeta (hW _ (sum_mem_of_all_mem h)))

section closure_under_ops_analytic_closure_operations
variable {π : localization_at_prime_derivation_existence_localization p m →ₗ[ZMod (p ^ (m + 1))] localization_at_prime_derivation_existence_localization p m}

private theorem sum_commutes_with_pi (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) : step_integral (𝔴.map fun l => (π l.1, l.2)) = π (step_integral 𝔴) := by
  rw [step_integral, step_integral, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l _ => ?_)
  by_cases h : l.2 = 0 <;> simp [h]

private theorem teichmuller_product_compatible_pi (hπ : idempotent_projection_structure π) (D : ℕ) (v : localization_at_prime_derivation_existence_localization p m) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    (X.witt_ring_def hπ).unit_pair_condition (X.teichmuller_product D v 𝔴) (X.teichmuller_product D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => exact .one_2
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases h : l.2 = 0
    · rw [teichmuller_product_skip_zero X D v h, teichmuller_product_skip_zero X D _ (l := (π l.1, l.2)) h]; exact ih v
    · rw [teichmuller_product_nonzero_step X D v h, teichmuller_product_nonzero_step X D _ (l := (π l.1, l.2)) h, ← map_add π]
      exact ((X.witt_relation_tor hπ v D _).inv_2.mul (X.witt_relation_tor hπ _ D _)).mul (ih _)

private theorem compatible_pi (hπ : idempotent_projection_structure π) (D : ℕ) (𝔴 : List (localization_at_prime_derivation_existence_localization p m × alg_closure p)) :
    (X.witt_ring_def hπ).converges_to_zero_at_step (X.power_sum_product_bound D 𝔴) (X.power_sum_product_bound D (𝔴.map fun l => (π l.1, l.2))) := by
  have h := teichmuller_product_compatible_pi X hπ D 0 𝔴
  rw [map_zero] at h
  rw [from_zero, from_zero, sum_commutes_with_pi]
  exact .mem_and_inv_mem_implies_reduction_nonzero h.1 h.2 (X.witt_relation_up hπ _)

private def identity_basis (z : List ((localization_at_prime_derivation_existence_localization p m × (ι → alg_closure p)) × ℕ)) : List (ℕ × (ι → alg_closure p)) := z.map fun q => (q.2, q.1.2)

private theorem equiv_under_witt_ring_over_predicate (hπ : idempotent_projection_structure π) {z : List ((localization_at_prime_derivation_existence_localization p m × (ι → alg_closure p)) × ℕ)}
    (hz : ∀ q ∈ z, π (single_finsupp_probabilistic_independence_bounds q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.witt_ring_def hπ).converges_to_zero_at_step (X.bounded_degree_evaluation_transfer (of_nat_pairs_to_weighted_list p m (identity_basis z)) D i) (X.bounded_degree_evaluation_transfer (z.map Prod.fst) D i) := by
  have e : ((of_nat_pairs_to_weighted_list p m (identity_basis z)).at i).map (fun l => (π l.1, l.2)) =
      (indexed_weighted_list_type.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [indexed_weighted_list_type.at, of_nat_pairs_to_weighted_list, identity_basis, List.map_map]
    exact List.map_congr_left fun q hq => Prod.ext (hz q hq) rfl
  have h := compatible_pi X hπ D ((of_nat_pairs_to_weighted_list p m (identity_basis z)).at i)
  rwa [e, trunc_erase_zero_invariant] at h
end closure_under_ops_analytic_closure_operations

omit [Fact p.Prime] in
private theorem map_swap_fst_eq_map_snd {β : Type} (z : List ((localization_at_prime_derivation_existence_localization p m × β) × ℕ)) :
    (z.map fun q => (q.2, q.1.2)).map Prod.fst = z.map Prod.snd := by
  rw [List.map_map]; rfl

private theorem swap_preserves_nonzero_snd {z : List ((localization_at_prime_derivation_existence_localization p m × (ι → alg_closure p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) : ∀ l ∈ identity_basis z, l.1 ≠ 0 := by
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem perm_implies_approx_convergence {𝔴 w_perm : indexed_weighted_list_type p m ι} (h : 𝔴.Perm w_perm) : approx_convergence p (X.bounded_degree_evaluation_transfer 𝔴) (X.bounded_degree_evaluation_transfer w_perm) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_projection_for_list 𝔴
  obtain ⟨z', e, rfl⟩ := perm_map_preimage Prod.fst h z rfl
  obtain ⟨c, hc⟩ := X.additive_char_perm_invariance_of_weighted_list (𝔞 := identity_basis z) (h_approx_extension := identity_basis z') (map_swap_fst_eq_map_snd z ▸ nd) (swap_preserves_nonzero_snd fun q hq => (hz q hq).1)
    (e.map _)
  exact ⟨c, hc.mono fun D hD i => filtration_pair.relation_preservation_under_equivalence_2 (equiv_under_witt_ring_over_predicate X hπ (fun q hq => (hz q hq).2) D i)
    (equiv_under_witt_ring_over_predicate X hπ (fun q hq => (hz q (e.mem_iff.2 hq)).2) D i) (hD i)⟩

theorem cofinite_transfer_yields_uniform_bound (𝔴 : indexed_weighted_list_type p m ι) : uniformly_bounded_sequence (X.coordinate_cell 0) p (X.bounded_degree_evaluation_transfer 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_projection_for_list 𝔴
  obtain ⟨c, hc⟩ := X.additive_char_trivial_at_zero_on_weighted_list (𝔞 := identity_basis z) (map_swap_fst_eq_map_snd z ▸ nd) (swap_preserves_nonzero_snd fun q hq => (hz q hq).1)
  refine ⟨c, hc.mono fun D hD i f hf hp => ?_⟩
  have hφ := X.witt_relation_witt_ring_over_predicate_3 hπ 0 f
  rw [map_zero, X.zero_eq_single_index_zero] at hφ
  have hx := equiv_under_witt_ring_over_predicate X hπ (fun q hq => (hz q hq).2) D i
  exact filtration_pair.relation_preservation_under_equivalence hφ hx hx (hD i f hf hp)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
