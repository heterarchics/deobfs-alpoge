module

public import Proofs.norm_section_inequality
public import Proofs.epsilon_closure_properties
import Proofs.local_height_defect_monotonicity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

theorem prime_sum_log_bound_indexed_norm_entropy_fiber_3 (C : minimal_flat_with_liouville_property) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → grid_pair) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_complexity_nn j h G : ℝ} (h_nonneg_22 : 0 < h_complexity_nn) (hj : 0 ≤ j)
    (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G)
    (h_log_height_bound_2 : section_data T y (C.F.val (approx_of_leq_R T y) - h_complexity_nn) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → finite_cover_data V) :
    ∑ ℓ ∈ S, Real.log ℓ *
      (C.F.val (approx_of_leq_R (proj_second_component T (z ℓ).to_function) y) - definable_x C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G (proj_second_component T (z ℓ).to_function) y) ≤ h + j := by
  haveI : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := finite_cover_data.exists_witness_with_property fun i : S => z i
  obtain ⟨ord, add_order_eq_n_2, ht⟩ := equivalence_relation_transfer_bounds.exists_injective_ordering_with_minimum t
  have neg_low_s : equivalence_relation_transfer_bounds.exists_good_decomposition_equivalence_relation_transfer_bounds (proj_second_component T w.to_function) y ord (h + 0) (j + 0)
      {F | C.F.val (approx_of_leq_R (proj_second_component T w.to_function) y) - h_complexity_nn ≤ F.val (approx_of_leq_R (proj_second_component T w.to_function) y)} := by
    refine (equivalence_relation_transfer_bounds.inductive_valuation_bound_step add_order_eq_n_2 ht A hA (fun F hF => h_log_height_bound_2 F ?_) hh).proj_second_component
      (equivalence_relation_transfer_bounds.finite_cover_valuation_bound add_order_eq_n_2 w) h0 w.nonzero_coeff_implies_total_nonzero
    rw [Set.mem_setOf_eq, C.F.mul _ _ y h0 w.nonzero_coeff_implies_total_nonzero, F.mul _ _ y h0 w.nonzero_coeff_implies_total_nonzero] at hF
    linarith [equivalence_relation_transfer_bounds.flat_evaluation_coincidence C.F F w y]
  have hsum := equivalence_relation_transfer_bounds.exists_good_decomposition_equivalence_relation_transfer_bounds.main_height_bound_theorem_equivalence_relation_transfer_bounds C (hT.proj_second_component w.filtration_element_integral)
    (mul_ne_zero_2 h0 w.nonzero_coeff_implies_total_nonzero) h_nonneg_22 (by linarith) hG h_min_spec neg_low_s hS
  simp only [add_zero] at hsum
  refine le_trans (sum_le_sum fun ℓ hℓ => ?_) hsum
  exact mul_le_mul_of_nonneg_left (equivalence_relation_transfer_bounds.local_height_defect_min_over_family (hS ℓ hℓ)
    ((C.F.flat_mean_sup_projection_equals_g y).trans_le hG) h_min_spec hw h0 ⟨ℓ, hℓ⟩) (Real.log_natCast_nonneg ℓ)

theorem to_witness (C : minimal_flat_with_liouville_property) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → grid_pair) {G : ℝ}
    (hG : Flat.eval_subst_valuation y ≤ G)
    (h_min_spec : 0 < G) : chain_and_tails_property C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G y := by
  intro z
  have h1 := prime_sum_log_bound_indexed_norm_entropy_fiber_3 (h_complexity_nn := 1) (j := 0) (h := 0) C (basis_element_integral (A := Unit) univ)
    (basis_element_nonzero_entropy_decomposition_determinant univ) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _) one_pos le_rfl
    hG h_min_spec (fun F _ => by simpa using flat_card_bound (M := Unit) F univ_nonempty y)
    (fun a => by simp [of_finset_x]) {ℓ} (by simpa using hℓ) fun _ => z
  have he : equiv_relation_entropy_decomposition_determinant (proj_second_component (of_finset_x (A := Unit) (univ : Finset V)) z.to_function) z.to_function :=
    equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.uniqueProd _ _) fun x => by simp [proj_second_component, of_finset_x]
  have hd := equivalence_relation_transfer_bounds.local_height_defect_independent_of_integral_basis hℓ ((C.F.flat_mean_sup_projection_equals_g y).trans_le hG) h_min_spec he z.nonzero_coeff_implies_total_nonzero
  simp only [equivalence_relation_transfer_bounds.local_height_defect] at hd
  simp only [sum_singleton, add_zero, hd] at h1
  by_contra hc
  linarith [mul_pos (Real.log_pos (Nat.one_lt_cast.2 hℓ.one_lt)) (sub_pos.2 (not_le.1 hc))]

theorem prime_sum_log_bound_v2 (C : minimal_flat_with_liouville_property) {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) (y : V → grid_pair) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_complexity_nn j h G : ℝ} (h_nonneg_22 : 0 < h_complexity_nn) (hj : 0 ≤ j)
    (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G)
    (h_log_height_bound_2 : section_data T y (C.F.val (approx_of_leq_R T y) - h_complexity_nn) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (approx_of_leq_R T y) - cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, h_nonneg_product_9⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz : ∀ ℓ : ℕ, ∃ z : finite_cover_data V, definable_x C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G (proj_second_component T z.to_function) y - C.F.val (approx_of_leq_R z.to_function y) <
      cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G T y + ε := fun ℓ => by
    obtain ⟨r, ⟨z, rfl⟩, hr⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : finite_cover_data V, r = definable_x C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G (proj_second_component T z.to_function) y - C.F.val (approx_of_leq_R z.to_function y)})
      ⟨_, ⟨0, finZeroElim, finZeroElim⟩, rfl⟩ hε
    exact ⟨z, hr⟩
  choose z hz using hz
  have key := prime_sum_log_bound_indexed_norm_entropy_fiber_3 C hT h0 y t A hA h_nonneg_22 hj hG h_min_spec h_log_height_bound_2 hh S hS z
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (approx_of_leq_R T y) - cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G T y) ≤
      ∑ ℓ ∈ S, (Real.log ℓ *
        (C.F.val (approx_of_leq_R (proj_second_component T (z ℓ).to_function) y) - definable_x C.F.tovaluation_class_entropy_decomposition_determinant_3 ℓ G (proj_second_component T (z ℓ).to_function) y) +
        Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [C.F.mul _ _ y h0 (z ℓ).nonzero_coeff_implies_total_nonzero, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith

def _root_.entropy_decomposition_determinant.minimal_flat_with_liouville_property.bounded_lattice_hom_instance (C : minimal_flat_with_liouville_property) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (y : V → grid_pair) (hy : 0 < Flat.eval_subst_valuation y) : height_function_structure_indexed_norm_entropy_fiber V :=
  indexed_norm_entropy_fiber.bounded_lattice_hom_instance hℓ (C.F.flat_mean_sup_projection_equals_g y).le hy (to_witness C hℓ y le_rfl hy)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
