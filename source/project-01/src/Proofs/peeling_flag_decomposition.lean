module

public import Proofs.graded_ring_sl2_structure
public import Proofs.basis_transform_filtration
public import Proofs.pi_sandwich_valuation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure peeling_structure (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (u w : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop where
  anti : Antitone P
  local_contribution : ∀ (n : ℕ) j, (P j).map_algEndo (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.upper_tail_sup i).map_algEndo u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  peeling_orthogonality : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def peeling_degree_n_element (G : orthogonal_decomposition_probabilistic_independence_bounds M) (u : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (n : ℕ) : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) 0 p.1) * u * G.fin_succ_is_type_fn (binomial_coefficient_sequence K 1 0 p.2)

variable {G : orthogonal_decomposition_probabilistic_independence_bounds M} {P : ℤ → M.Sub Unit} {u w : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}

theorem peeling_projection_binomial (n : ℕ) (a b : ℤ) :
    G.π a * peeling_degree_n_element G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [peeling_degree_n_element, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [pi_sandwich_scalar_action, binomial_coefficient_sequence, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace peeling_structure
variable (h : peeling_structure G P u w)
include h

theorem pi_mul_div_pi_eq_zero_when_gap (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * peeling_degree_n_element G u n * G.π b = 0 := by
  rw [peeling_projection_binomial]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem valuation_of_div_pi_bound (n : ℕ) (j : ℤ) : (G.upper_tail_sup j).map_algEndo (w * peeling_degree_n_element G u n) ≤ G.upper_tail_sup (j - n) := by
  have le : (G.upper_tail_sup j).map_algEndo (peeling_degree_n_element G u n) ≤ P (j - n) := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_finset_sum_le fun p hp => by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]
    refine (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ ((matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (stab_of_scalar_action G _ j)).trans (h.flag j).le)).trans ?_
    exact (h.local_contribution p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul]
  refine (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le w le).trans ?_
  rw [← h.flag, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_mul, h.inv_mul, matroid_structure_entropy_decomposition_determinant_2.Sub.map_algEndo_one]

theorem pi_mul_div_pi_neq_zero_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * peeling_degree_n_element G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine pi_mul_eq_zero_of_lt_bound G ?_ hab
    rw [support_mul_anti_mul]
    exact (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_of_le _ (G.pi_le_upper_tail le_rfl)).trans (h.valuation_of_div_pi_bound n b)
  · rw [mul_assoc, ← mul_assoc]
    refine vanishing_product_all_components G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.peeling_orthogonality a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.pi_mul_div_pi_eq_zero_when_gap n (hab.trans_le hd), mul_zero]

theorem div_pi_binomial_identity (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have chart_transition_eventually_equal : ∀ c, G.π c * peeling_degree_n_element G u n * G.π b = G.π c * u * G.π (b - n) * (w * peeling_degree_n_element G u n * G.π b) := fun c => by
    rw [← single_support_product G (b - n) fun d hd => by rw [mul_assoc, h.pi_mul_div_pi_neq_zero_eq_zero n hd, mul_zero]]
    calc G.π c * peeling_degree_n_element G u n * G.π b = G.π c * (u * w) * peeling_degree_n_element G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := chart_transition_eventually_equal (b - n)
  rw [h.diag, peeling_projection_binomial, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← peeling_projection_binomial, chart_transition_eventually_equal, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem unique_threshold_index (α : K) : ∃ f : M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.greedy_orthogonal_outside a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.greedy_orthogonal_outside a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.fin_succ_is_type_fn (fun i => α ^ (-i)) * u * G.fin_succ_is_type_fn fun i => α ^ i, fun a b => ?_⟩
    rw [pi_sandwich_scalar_action]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem scale_add_distributive {f : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine cancel_pi_left_right G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, vanishing_product_all_components G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [product_expansion_via_structure_constants G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.div_pi_binomial_identity n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end peeling_structure

structure single_map_equivalence_data (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (u : K → M.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.upper_tail_sup i).map_algEndo (u 1) = P i
  stab_u : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, bounded_orbit_point (P i) (G.B_lt_C i) T) → ∀ l, Stab (U l) T

theorem exists_modular_inverse_of_two (G : orthogonal_decomposition_probabilistic_independence_bounds M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.B_lt_C i))
    (k : ∀ (n : ℕ) j, (P j).map_algEndo (G.fin_succ_is_type_fn (binomial_coefficient_sequence K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, single_map_equivalence_data G P U u := by
  obtain ⟨G', ge, lt⟩ := exists_g_scaling_functional G anti c
  obtain ⟨u, hu⟩ := G.exists_sum_over_fintype G'.π
  obtain ⟨w, hw⟩ := G'.exists_sum_over_fintype G.π
  have h : peeling_structure G P u w := ⟨anti, k, fun i => (annihilator_of_u_eq_prime_ideal lt hu i).trans (ge i),
    w_eq_one_of_pi_relation (fun i => (lt i).symm) hw hu, w_eq_one_of_pi_relation lt hu hw, fun _ _ => pi_mul_u_pi_eq_zero lt hu,
    fun _ _ => pi_product_vanishes_when_order_reversed lt hw, pi_mul_u_pi_idempotent lt hu⟩
  choose f hf using h.unique_threshold_index
  choose U hU using fun l : ℕ => G.exists_sum_over_fintype fun j => G.π (j - l) * u
  refine ⟨U, f, G.right_cancellation_2 fun j => ?_, fun i l => G.right_cancellation_2 fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.scale_add_distributive hf, fun i => ?_, fun T hT hP l => G.stab_of_conjugates fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.greedy_orthogonal_outside _ _ hj, G.greedy_orthogonal_outside i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, cancel_pi_left_right G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stab_iff_decomposition T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
