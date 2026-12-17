module

public import Proofs.integral_height_compactness
public import Proofs.valuation_cover_embedding
import Proofs.cost_difference_convex_bound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

theorem prime_log_sum_inequality (C : minimal_flat_with_liouville_property) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → euclidean_plane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_complexity_nn j h G : ℝ} (h_nonneg_14 : 0 < h_complexity_nn) (hj : 0 ≤ j)
    (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G) (h_log_height_bound_3 : section_data T y (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - h_complexity_nn) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (z : ℕ → finite_cover_data V) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mk_valuation_data_entropy_decomposition_determinant (add_params T (z ℓ).to_function) y) - epsilon_closure C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G (add_params T (z ℓ).to_function) y) ≤
      h + j := by
  have _ : Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := finite_cover_data.exists_linear_factor_decomposition fun ℓ : S => z ℓ
  obtain ⟨ord, add_order_eq_n, ht⟩ := equivalence_relation_transfer_bounds.exists_injective_ordering_at t
  have neg_low_s : equivalence_relation_transfer_bounds.decomposition_existence_equivalence_relation_transfer_bounds (add_params T w.to_function) y ord (h + 0) (j + 0)
      {F | C.F.val (mk_valuation_data_entropy_decomposition_determinant (add_params T w.to_function) y) - h_complexity_nn ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (add_params T w.to_function) y)} := by
    refine (equivalence_relation_transfer_bounds.predicate_main_bound add_order_eq_n ht A hA (fun F hF => h_log_height_bound_3 F ?_) hh).add_params (equivalence_relation_transfer_bounds.predicate_of add_order_eq_n w) h0 w.to_function_ne_zero
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.to_function_ne_zero, F.mul _ _ y h0 w.to_function_ne_zero, equivalence_relation_transfer_bounds.flat_functionals_agree_on_construction F C.F] at hF
    linarith
  rw [add_zero, add_zero] at neg_low_s
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (neg_low_s.log_weighted_sum_bound C (hT.add_params w.to_function_integral) (mul_ne_zero_2 h0 w.to_function_ne_zero) h_nonneg_14 hj hG h_min_spec hS)
  exact equivalence_relation_transfer_bounds.pointwise_bound_over_finite_family (hS ℓ hℓ) ((C.F.f_g_eq y).trans_le hG) h_min_spec hw h0 ⟨ℓ, hℓ⟩

theorem chain_from_atTop_convergence (C : minimal_flat_with_liouville_property) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → euclidean_plane) {G : ℝ} (hG : Flat.eval_subst_valuation y ≤ G)
    (h_min_spec : 0 < G) : chain_and_tails_property C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G y := by
  intro z
  let one : (V → Unit) → ℚ := constant_on_finset_indicator univ
  have house_one_le_one_house_function_and_theta_polynomials : ∀ x, one x = 1 := fun x => by simp [one, constant_on_finset_indicator]
  have h_log_height_bound_3 : section_data one y (C.F.val (mk_valuation_data_entropy_decomposition_determinant one y) - 1) (Real.log (univ : Finset Unit).card - 0) := fun F _ => by
    simpa using flat_weight_complement_bound (M := Unit) F univ_nonempty y
  have hA := prime_log_sum_inequality C (basis_element_integral _) (basis_element_nonzero_entropy_decomposition_determinant _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG h_min_spec h_log_height_bound_3 (fun a => by simp [constant_on_finset_indicator]) {ℓ} (by simpa) fun _ => z
  have he : equiv_relation_entropy_decomposition_determinant (add_params one z.to_function) z.to_function :=
    equiv_relation_entropy_decomposition_determinant.equiv_of_pointwise_equiv (fun _ => Equiv.punitProd _) fun x => by simp [add_params, house_one_le_one_house_function_and_theta_polynomials]
  have hd := equivalence_relation_transfer_bounds.cost_difference_invariance_under_equal_params hℓ ((C.F.f_g_eq y).trans_le hG) h_min_spec he z.to_function_ne_zero
  rw [sum_singleton, add_zero, ← equivalence_relation_transfer_bounds.cost_difference_function, hd, equivalence_relation_transfer_bounds.cost_difference_function] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))

theorem prime_log_sum_inequality_variant (C : minimal_flat_with_liouville_property) {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (y : V → euclidean_plane) (t : V)
    (A : Finset (X t)) (hA : ∀ x, T x ≠ 0 → x t ∈ A) {h_complexity_nn j h G : ℝ} (h_nonneg_14 : 0 < h_complexity_nn) (hj : 0 ≤ j)
    (hG : Flat.eval_subst_valuation y ≤ G) (h_min_spec : 0 < G) (h_log_height_bound_3 : section_data T y (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - h_complexity_nn) (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G T y) ≤ h + j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ : ℕ) : ∃ z : finite_cover_data V, epsilon_closure C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G (add_params T z.to_function) y - C.F.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y) <
      cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G T y + ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z : finite_cover_data V, r = epsilon_closure C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G (add_params T z.to_function) y - C.F.val (mk_valuation_data_entropy_decomposition_determinant z.to_function y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (mk_valuation_data_entropy_decomposition_determinant T y) - cover_adjusted_inf_cost C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (mk_valuation_data_entropy_decomposition_determinant (add_params T (z ℓ).to_function) y) - epsilon_closure C.F.tovaluation_class_entropy_decomposition_determinant_2 ℓ G (add_params T (z ℓ).to_function) y) + Real.log ℓ * ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).to_function_ne_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [prime_log_sum_inequality C hT h0 y t A hA h_nonneg_14 hj hG h_min_spec h_log_height_bound_3 hh S hS z]

def _root_.entropy_decomposition_determinant.minimal_flat_with_liouville_property.bounded_lattice_hom_instance (C : minimal_flat_with_liouville_property) [Nonempty V] {ℓ : ℕ} (hℓ : ℓ.Prime) (y : V → euclidean_plane)
    (hy : 0 < Flat.eval_subst_valuation y) : valuation_structure_indexed_norm_entropy_fiber V :=
  indexed_norm_entropy_fiber.bounded_lattice_hom_instance hℓ (C.F.f_g_eq y).le hy (chain_from_atTop_convergence C hℓ y le_rfl hy)

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
