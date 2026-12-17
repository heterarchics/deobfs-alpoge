module

public import Proofs.gaussian_weighted_products
public import Proofs.approximation_stabilization
import Proofs.teichmuller_projection_ker

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} (X : equivariant_zeta_structure m Ω κ) {ι : Type}

namespace equivariant_zeta_structure
open Classical in
def min_gap_nnreal (D : ℕ) : finsupp_zmod_p_pow p m → List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) → (weighted_family Ω)ˣ
  | _, [] => 1
  | v, l :: 𝔴 => if h : l.2 = 0 then min_gap_nnreal D v 𝔴 else
      ((X.step_function_neg_half v).tor p D (Units.mk0 _ h))⁻¹ * (X.step_function_neg_half (v + l.1)).tor p D (Units.mk0 _ h) *
        min_gap_nnreal D (v + l.1) 𝔴
open Classical in
def _root_.entropy_decomposition_determinant.module_map_teichmuller.step_integral (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) : finsupp_zmod_p_pow p m :=
  (𝔴.map fun l => if l.2 = 0 then 0 else l.1).sum

private theorem telescoped_product_skip_zero_exponent (D : ℕ) (v : finsupp_zmod_p_pow p m) {l : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p} (h : l.2 = 0)
    (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.min_gap_nnreal D v (l :: 𝔴) = X.min_gap_nnreal D v 𝔴 := by
  rw [min_gap_nnreal]; exact dite_eq_left h
private theorem telescoped_product_unfold_nonzero (D : ℕ) (v : finsupp_zmod_p_pow p m) {l : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p} (h : l.2 ≠ 0)
    (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.min_gap_nnreal D v (l :: 𝔴) =
      ((X.step_function_neg_half v).tor p D (Units.mk0 _ h))⁻¹ * (X.step_function_neg_half (v + l.1)).tor p D (Units.mk0 _ h) *
      X.min_gap_nnreal D (v + l.1) 𝔴 := by
  rw [min_gap_nnreal]; exact dite_eq_right h
private theorem sum_skip_zero_exponent {l : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p} (h : l.2 = 0) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    step_integral (l :: 𝔴) = step_integral 𝔴 := by
  simp [step_integral, h]
private theorem sum_unfold_nonzero_exponent {l : finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p} (h : l.2 ≠ 0) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    step_integral (l :: 𝔴) = l.1 + step_integral 𝔴 := by
  simp [step_integral, h]

private theorem a_mul_tor_eq_tor_mul_a (D : ℕ) (v w : finsupp_zmod_p_pow p m) {t : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p} (h : t ≠ 0) :
    X.a (unit_from_truncation 0 v) * X.combined_subspace 0 w D t =
      units_to_order_iso_sub (((X.step_function_neg_half v).tor p D (Units.mk0 _ h))⁻¹ * (X.step_function_neg_half (v + w)).tor p D (Units.mk0 _ h)) *
        X.a (unit_from_truncation 0 (v + w)) := by
  have e := eq_mul_inv_of_mul_eq (X.tor_commute_a (unit_from_truncation 0 v) (X.coordinate_cell 0) D (Units.mk0 _ h)).symm
  have e' := eq_mul_inv_of_mul_eq (X.tor_commute_a (unit_from_truncation 0 (v + w)) (X.coordinate_cell 0) D (Units.mk0 _ h)).symm
  rw [eval_zero_of_truncation_equals_zeta_map] at e e'
  rw [combined_subspace, dite_eq_right h, map_mul, map_inv, map_inv, e, e', unit_from_truncation_additive, map_mul]
  group

theorem a_smul_eq_smul_up (D : ℕ) (v : finsupp_zmod_p_pow p m) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.a (unit_from_truncation 0 v) • X.power_2 D 𝔴 = units_to_order_iso_sub (X.min_gap_nnreal D v 𝔴) • (X.step_function_neg_half (v + step_integral 𝔴)).up := by
  induction 𝔴 generalizing v with
  | nil => simp [power_2, gaussian_weight, step_integral, min_gap_nnreal, scalar_mul_zeta_eq_up]
  | cons l 𝔴 ih =>
    have e : X.power_2 D (l :: 𝔴) = X.combined_subspace 0 l.1 D l.2 • X.power_2 D 𝔴 := by
      simp only [power_2, gaussian_weight, List.map_cons, List.prod_cons, mul_smul]
    rw [e]
    by_cases h : l.2 = 0
    · rw [X.telescoped_product_skip_zero_exponent D v h, sum_skip_zero_exponent h, h, zero_exponent, one_smul, ih]
    · rw [X.telescoped_product_unfold_nonzero D v h, sum_unfold_nonzero_exponent h, ← mul_smul, X.a_mul_tor_eq_tor_mul_a D v l.1 h, mul_smul, ih,
        ← mul_smul, ← map_mul, add_assoc]

private theorem eq_smul_up_at_zero (D : ℕ) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    X.power_2 D 𝔴 = units_to_order_iso_sub (X.min_gap_nnreal D 0 𝔴) • (X.step_function_neg_half (step_integral 𝔴)).up := by
  simpa [unit_from_truncation_zero] using X.a_smul_eq_smul_up D 0 𝔴

private theorem of_fst_x {𝒩 : Set (cost_structure p m)} {W : cost_structure p m} (hW : ∀ u ∈ W, q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ) {𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) {v : finsupp_zmod_p_pow p m}
    (boolean_component_weight : v ∈ W) :
    X.unit_over_predicate 𝒩 (X.min_gap_nnreal D v 𝔴).1 := by
  have tor : ∀ u ∈ W, ∀ t, X.unit_over_predicate 𝒩 ((X.step_function_neg_half u).tor p D t).1 := fun u hu t => by
    rw [filtration_pair.tor_coe]; exact unit_over_predicate.of_Over_pair (N := X.step_function_neg_half u) (Over.zeta (hW u hu)) (Over.zeta hH) _
  induction 𝔴 generalizing v with
  | nil => rw [min_gap_nnreal]; exact unit_over_predicate.stab_one
  | cons l 𝔴 ih =>
    have h' : ∀ l' ∈ 𝔴, l'.1 ∈ W := fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 = 0
    · rw [X.telescoped_product_skip_zero_exponent D v hl]; exact ih h' boolean_component_weight
    · have hw : v + l.1 ∈ W := W.add_mem boolean_component_weight (h l List.mem_cons_self)
      rw [X.telescoped_product_unfold_nonzero D v hl]
      exact ((tor v boolean_component_weight _).renaming_inv.mul (tor _ hw _)).mul (ih h' hw)

theorem over_of {𝒩 : Set (cost_structure p m)} {W : cost_structure p m} (hW : ∀ u ∈ W, q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩) (D : ℕ)
    {𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} (h : ∀ l ∈ 𝔴, l.1 ∈ W) : X.Over 𝒩 (X.power_2 D 𝔴) := by
  rw [eq_smul_up_at_zero]
  refine Over.stdBasis_x (X.of_fst_x hW hH D h W.zero_mem)
    (Over.zeta (hW _ (list_sum_mem fun x hx => ?_)))
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  split_ifs
  exacts [W.zero_mem, h l hl]

section tendsto_to_zero_transverse_tendsto
variable {π : finsupp_zmod_p_pow p m →ₗ[ZMod (p ^ (m + 1))] finsupp_zmod_p_pow p m}

private theorem commutes_with_pi_map (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    step_integral (𝔴.map fun l => (π l.1, l.2)) = π (step_integral 𝔴) := by
  simp only [step_integral, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => by
    simp only [Function.comp_apply]; split_ifs <;> simp

private theorem respects_witt_ring_over_predicate_2 (hπ : idempotent_projection_structure π) (D : ℕ) (v : finsupp_zmod_p_pow p m) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (X.witt_ring_def hπ).unit_pair_condition (X.min_gap_nnreal D v 𝔴) (X.min_gap_nnreal D (π v) (𝔴.map fun l => (π l.1, l.2))) := by
  induction 𝔴 generalizing v with
  | nil => rw [List.map_nil, min_gap_nnreal, min_gap_nnreal]; exact .stab_one
  | cons l 𝔴 ih =>
    rw [List.map_cons]
    by_cases hl : l.2 = 0
    · rw [X.telescoped_product_skip_zero_exponent D v hl, X.telescoped_product_skip_zero_exponent D (π v) (l := (π l.1, l.2)) hl]; exact ih v
    · rw [X.telescoped_product_unfold_nonzero D v hl, X.telescoped_product_unfold_nonzero D (π v) (l := (π l.1, l.2)) hl, ← map_add π v l.1]
      exact ((X.relation_tor_components hπ v D _).renaming_inv.mul (X.relation_tor_components hπ (v + l.1) D _)).mul (ih (v + l.1))

private theorem respects_witt_ring_over_predicate_3 (hπ : idempotent_projection_structure π) (D : ℕ) (𝔴 : List (finsupp_zmod_p_pow p m × algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :
    (X.witt_ring_def hπ).converges_to_zero_at_step (X.power_2 D 𝔴) (X.power_2 D (𝔴.map fun l => (π l.1, l.2))) := by
  have c := X.respects_witt_ring_over_predicate_2 hπ D 0 𝔴
  rw [map_zero] at c
  rw [eq_smul_up_at_zero, eq_smul_up_at_zero, commutes_with_pi_map]
  exact .stdBasis_x c.1 c.2 (X.relation_up_components hπ _)

private def identity_basis (z : List ((finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) × ℕ)) : List (ℕ × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) :=
  z.map fun q => (q.2, q.1.2)

private theorem respects_witt_ring_over_predicate_4 (hπ : idempotent_projection_structure π) {z : List ((finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) × ℕ)}
    (hz : ∀ q ∈ z, π (single_finsupp_probabilistic_independence_bounds q.2) = q.1.1.erase 0) (D : ℕ) (i : ι) :
    (X.witt_ring_def hπ).converges_to_zero_at_step (X.field_element_at_index_definition (lift_nat_to_indexed_list p m (identity_basis z)) D i) (X.field_element_at_index_definition (z.map Prod.fst) D i) := by
  have e : ((lift_nat_to_indexed_list p m (identity_basis z)).at i).map (fun l => (π l.1, l.2)) =
      (indexed_list_type.at (z.map Prod.fst) i).map fun l => (l.1.erase 0, l.2) := by
    simp only [lift_nat_to_indexed_list, identity_basis, indexed_list_type.at, List.map_map]
    exact List.map_congr_left fun q hq => by simp [hz q hq]
  have c := X.respects_witt_ring_over_predicate_3 hπ D ((lift_nat_to_indexed_list p m (identity_basis z)).at i)
  rw [e, X.erase_zero_invariant] at c
  exact c
end tendsto_to_zero_transverse_tendsto

private theorem preserves_nonzero_witt_ring_over_predicate {z : List ((finsupp_zmod_p_pow p m × (ι → algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)) × ℕ)} (h : ∀ q ∈ z, q.2 ≠ 0) :
    ∀ l ∈ identity_basis z, l.1 ≠ 0 := fun l hl => by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
  exact h q hq

theorem perm_implies {𝔴 w_perm : indexed_list_type p m ι} (h : 𝔴.Perm w_perm) : approx_convergence p (X.field_element_at_index_definition 𝔴) (X.field_element_at_index_definition w_perm) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_pi_with_list_factorization 𝔴
  obtain ⟨z', z_decomposition, rfl⟩ := perm_map_lift Prod.fst h z rfl
  have bilinear_form_nondegenerate_on_S : ((identity_basis z).map Prod.fst).Nodup := by simpa [identity_basis, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.eval_perm_invariant bilinear_form_nondegenerate_on_S (preserves_nonzero_witt_ring_over_predicate fun q hq => (hz q hq).1) (z_decomposition.map _)
  have hz' : ∀ q ∈ z', π (single_finsupp_probabilistic_independence_bounds q.2) = q.1.1.erase 0 := fun q hq => (hz q (z_decomposition.mem_iff.2 hq)).2
  exact ⟨c, hc.mono fun D hD i => filtration_pair.relation_preservation_under_equivalence_2 (X.respects_witt_ring_over_predicate_4 hπ (fun q hq => (hz q hq).2) D i)
    (X.respects_witt_ring_over_predicate_4 hπ hz' D i) (hD i)⟩

theorem of_witt_ring_over_predicate (𝔴 : indexed_list_type p m ι) : eventually_bounded_family (X.coordinate_cell 0) p (X.field_element_at_index_definition 𝔴) := by
  obtain ⟨π, hπ, z, rfl, nd, hz⟩ := exists_pi_with_list_factorization 𝔴
  have bilinear_form_nondegenerate_on_S : ((identity_basis z).map Prod.fst).Nodup := by simpa [identity_basis, Function.comp_def] using nd
  obtain ⟨c, hc⟩ := X.eval_zero_vanishing bilinear_form_nondegenerate_on_S (preserves_nonzero_witt_ring_over_predicate fun q hq => (hz q hq).1)
  have cp := X.respects_witt_ring_over_predicate_4 hπ fun q hq => (hz q hq).2
  refine ⟨c, hc.mono fun D hD i f hf hper => ?_⟩
  have cf := X.relation_components_witt_ring_over_predicate_3 hπ 0 f
  rw [map_zero, X.element_from_vector_zero_eq_coordinate_cell_zero] at cf
  exact filtration_pair.cauchy_bilinear_preserved cf (cp D i) (cp D i) (hD i f hf hper)
end equivariant_zeta_structure

end entropy_decomposition_determinant.module_map_teichmuller
