import Proofs.sieve_height_bounds
import Proofs.diagram_dual_map_bounds
import Proofs.normed_cone_structure
import Proofs.projection_orth_decomp

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space

namespace lattice_weighted_bounds
section Weights
variable {n : ℕ} (j : Fin n)
theorem false_indicator_evaluation_leq (l : ℕ) : tag_of (fun i => indicator_pair_function j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [tag_of, Finset.sum_eq_single j (fun i _ h => by simp [indicator_pair_function, h]) (by simp)]
  simp [indicator_pair_function]
theorem fin_sum_single_term {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem true_indicator_evaluation_leq (l : ℕ) : tag_of (fun i => indicator_pair_function j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [tag_of, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [indicator_pair_function, if_true]; split_ifs <;> rfl, fin_sum_single_term j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem interlacing_bounds : interleave_condition (fun i => indicator_pair_function j (false, i)) fun i => indicator_pair_function j (true, i) := fun l => by
  simp only [false_indicator_evaluation_leq, true_indicator_evaluation_leq]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem entropy_sub_fintype_card (κ : ℝ) :
    measure_minkowski_constructions.lift_sum_formula n κ (fun i => indicator_pair_function j (false, i)) - measure_minkowski_constructions.lift_sum_formula n κ (fun i => indicator_pair_function j (true, i)) = κ := by
  rw [measure_minkowski_constructions.lift_sum_formula, measure_minkowski_constructions.lift_sum_formula, Finset.sum_eq_single j (fun i _ h => by simp [indicator_pair_function, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [indicator_pair_function, if_true]; split_ifs <;> simp, fin_sum_single_term j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [indicator_pair_function]
    ring
  · simp [indicator_pair_function, Nat.eq_zero_of_not_pos h]
theorem kappa_bound_via_indicator {A : masking_structure} (S : algebraic_cocycle_data A n) :
    S.κ ≤ h_mu_property S (indicator_pair_function j) 0 ^ 2 ∧ h_mu_property S (indicator_pair_function j) 0 ^ 2 ≤ n * S.κ * (∑ q, (indicator_pair_function j q : ℝ)) ^ 2 := by
  have kappa_injective := S.kappa_nonneg
  have g_at_base : ∀ x y, 0 ≤ inner_product_of_Z_up Bool n S.κ x y := fun x y => by unfold inner_product_of_Z_up; split_ifs <;> positivity
  have g1 : ∀ x y, inner_product_of_Z_up Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold inner_product_of_Z_up
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ kappa_injective
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (indicator_pair_function j x : ℝ) * inner_product_of_Z_up Bool n S.κ x y * indicator_pair_function j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (g_at_base x y)) (NNReal.coe_nonneg _)
  simp only [h_mu_property, atom_collection, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (indicator_pair_function j x : ℝ) * inner_product_of_Z_up Bool n S.κ x y * indicator_pair_function j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [indicator_pair_function, inner_product_of_Z_up, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left kappa_injective (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (indicator_pair_function j x).coe_nonneg (indicator_pair_function j y).coe_nonneg)
    linarith
end Weights

def lift_additivity_formula {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def weight_nnratio {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shift_orthogonality_condition {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    compatible_weight_transfer (fun v => v + shift N v) (lift_additivity_formula w 0) (lift_additivity_formula w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [four_point_cayley_matrix, lift_additivity_formula, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem matrix_tagged_weight_decomposition_identity {A : masking_structure} {𝒜 : Type} (P : A.e7_structure) (w : 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (s : A.main_hypotheses_bundle_automorphic_transfer_framework_2) :
    (Matrix.of fun α l => P.2 (lift_additivity_formula w s α l)) =
      matrix_sum_elim_construction (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (lift_additivity_formula w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [lift_additivity_formula, matrix_sum_elim_construction]
theorem fin_sum_two_case {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem weight_nnratio_sum (K : ℕ) : ∑ v : Fin (K + 2), (weight_nnratio v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold weight_nnratio; split_ifs <;> simp, fin_sum_two_case]
  ring
theorem metric_sum_lower_bound_lattice_weighted_bounds_2 (unit_factor_two : midpoint_distance_bound_sieve_bilinear_intersection_axioms) {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (height_zero_real : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, p_adic_norm_formula (z v) = r) (hy : ∀ v, p_adic_norm_formula (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (weight_nnratio v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [fin_sum_two_case]
    field_simp
    ring
  · have three_way_shifted_sum := dist_triangle (u v) (weight_nnratio v • y v) (z v)
    have hu := hu v
    unfold weight_nnratio at three_way_shifted_sum hu
    split_ifs at three_way_shifted_sum hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at three_way_shifted_sum hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) height_zero_real.le
    · have := unit_factor_two (y v) (z v) r e (hz v) (hd v) height_zero_real he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) height_zero_real.le
theorem product_bound_via_chain {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (kappa_injective : 0 ≤ k) (e0 : 0 ≤ e) (existence_algebraic_additive_map : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (germ_at_zero : 0 ≤ G) (h_main_conjunction : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg kappa_injective (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos existence_algebraic_additive_map)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) kappa_injective
end lattice_weighted_bounds

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
