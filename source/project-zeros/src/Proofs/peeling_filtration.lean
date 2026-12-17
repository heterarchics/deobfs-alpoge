module
public import Proofs.sl2_filtered_module
public import Proofs.submodule_filtration_basis
public import Proofs.projection_valuation_annihilation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
open matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

structure peeling_structure (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (u w : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop where
  anti : Antitone P
  local_contribution : ∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.upper_tail_sup i).sub_map_by_endomorphism u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  peeling_orthogonality : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def peeling_degree_n_element (G : orthogonal_decomposition_probabilistic_independence_bounds M) (u : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (n : ℕ) : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.of_Over_pair (binomial_coefficient_seq K (-1) 0 p.1) * u * G.of_Over_pair (binomial_coefficient_seq K 1 0 p.2)

variable {G : orthogonal_decomposition_probabilistic_independence_bounds M} {P : ℤ → M.Sub Unit} {u w : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}

theorem pi_product_divided_power_formula (n : ℕ) (a b : ℤ) :
    G.π a * peeling_degree_n_element G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have boolean_component_weight : Ring.choose (b - a) n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      Ring.choose (-a) p.1 * Ring.choose b p.2 := by
    rw [sub_eq_neg_add]; exact Ring.add_choose_eq n (Commute.all _ _)
  simp only [peeling_degree_n_element, Finset.mul_sum, Finset.sum_mul, scalar_action_commutation, boolean_component_weight, Int.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [binomial_coefficient_seq]

namespace peeling_structure
variable (h : peeling_structure G P u w)
include h

theorem pi_product_vanishes_when_gap_too_small (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * peeling_degree_n_element G u n * G.π b = 0 := by
  rw [pi_product_divided_power_formula]
  rcases lt_or_ge b a with hba | hba
  · rw [h.up a b hba, smul_zero]
  · lift b - a to ℕ using sub_nonneg.2 hba with m hm
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem valuation_shift_bound_divided_power_binomial_identities (n : ℕ) (j : ℤ) : (G.upper_tail_sup j).sub_map_by_endomorphism (w * peeling_degree_n_element G u n) ≤ G.upper_tail_sup (j - n) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_one (G.upper_tail_sup (j - n)), ← h.inv_mul, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul, h.flag]
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support w (matroid_structure_entropy_decomposition_determinant_4.Sub.seminorm_finset_sum_le fun p hp => ?_)
  calc _ = (((G.upper_tail_sup j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K 1 0 p.2))).sub_map_by_endomorphism u).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 p.1)) := by
          simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_by_endomorphism_mul]
    _ ≤ (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 p.1)) :=
          h.flag j ▸ matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (stabilizer_of_shift G _ j))
    _ ≤ P (j - p.1) := h.local_contribution _ _
    _ ≤ P (j - n) := h.anti (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)

theorem pi_wedged_product_vanishes (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w * peeling_degree_n_element G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine pi_mul_eq_zero_of_lt_bound G ?_ hlt
    rw [support_mul_anti_mul]
    exact (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (G.pi_le_upper_tail le_rfl)).trans (h.valuation_shift_bound_divided_power_binomial_identities n b)
  · rw [mul_assoc w, ← mul_assoc]
    refine product_zero_from_all_projections G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.peeling_orthogonality a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.pi_product_vanishes_when_gap_too_small n (by omega), mul_zero]

private theorem pi_c_wedged_idempotent_on_annihilated {c : ℤ} {X : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra} (hX : ∀ d, c < d → G.π d * X = 0) :
    G.π c * w * X = G.π c * w * G.π c * X :=
  single_projection_isolation G c fun d hd => by
    rcases lt_or_gt_of_ne hd with hd | hd
    · rw [h.peeling_orthogonality c d hd, zero_mul]
    · rw [mul_assoc, hX d hd, mul_zero]

private theorem pi_c_wedged_pi_c_equals_pi_c (c : ℤ) : G.π c * w * G.π c = G.π c := by
  have e := h.pi_c_wedged_idempotent_on_annihilated (X := u * G.π c) fun d hd => by rw [← mul_assoc, h.up d c hd]
  simp only [mul_assoc] at e
  rw [← mul_assoc (G.π c) u, h.diag, ← mul_assoc w, h.inv_mul, one_mul, G.idem] at e
  rw [mul_assoc, ← e]

theorem double_pi_u_product_binomial_formula (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have top : G.π (b - n) * (w * peeling_degree_n_element G u n * G.π b) = G.π (b - n) * u * G.π b := by
    simp only [← mul_assoc]
    rw [mul_assoc (G.π (b - n) * w), h.pi_c_wedged_idempotent_on_annihilated (X := peeling_degree_n_element G u n * G.π b) fun d hd => by
        rw [← mul_assoc, h.pi_product_vanishes_when_gap_too_small n (by omega)],
      h.pi_c_wedged_pi_c_equals_pi_c, ← mul_assoc, pi_product_divided_power_formula, sub_sub_cancel]
    simp [Ring.choose_natCast]
  calc _ = G.π a * u * G.π (b - n) * (w * peeling_degree_n_element G u n * G.π b) := by
        simp only [mul_assoc] at top ⊢
        rw [top]
    _ = G.π a * (u * w) * peeling_degree_n_element G u n * G.π b := by
        rw [← single_projection_isolation G (b - n) fun d hd => by rw [mul_assoc, h.pi_wedged_product_vanishes n hd, mul_zero]]
        simp only [mul_assoc]
    _ = _ := by rw [h.mul_inv, mul_one, pi_product_divided_power_formula]

theorem unique_index (α : K) : ∃ f : M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  by_cases hα : α = 0
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp [G.main_inequality_decay a b hab.ne, hα, show (b - a).toNat ≠ 0 by omega]
    · simp [G.idem, h.diag]
    · simp [G.main_inequality_decay a b hab.ne', h.up a b hab]
  · refine ⟨G.of_Over_pair (fun i => α ^ (-i)) * u * G.of_Over_pair (fun i => α ^ i), fun a b => ?_⟩
    rw [scalar_action_commutation]
    rcases lt_or_ge b a with hab | hab
    · rw [h.up a b hab, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hab), neg_add_eq_sub]

theorem scale_add_distrib {f : K → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  have block_diagonal_matrix_house_bound_infrastructure : ∀ a c b, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun a c b => by
    have := congrArg₂ (· * ·) (hf α a c) (hf β c b)
    simpa only [smul_mul_smul_comm, mul_assoc, ← mul_assoc (G.π c) (G.π c), G.idem] using this
  have out : ∀ a c b, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun a c b hc => by
    rw [block_diagonal_matrix_house_bound_infrastructure]
    rcases hc with hc | hc
    · simp [h.up a c hc]
    · simp only [mul_assoc]
      simp [← mul_assoc (G.π c), h.up c b hc]
  refine pi_separation_implies_eq G fun a b => ?_
  rw [hf, show G.π a * (f α * f β) * G.π b = G.π a * f α * (f β * G.π b) by simp only [mul_assoc]]
  rcases lt_or_ge b a with hab | hab
  · rw [h.up a b hab, smul_zero, eq_comm]
    exact product_zero_from_all_projections G fun c => out a c b (by omega)
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hs := finite_sum_decomposition_peeling_divided_power_structure G (f := G.π a * f α) (g := f β * G.π (a + N))
    ((Finset.range (N + 1)).image fun m : ℕ => a + m) fun c hc => out a c _ <| by
      by_contra hn
      exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
  rw [hs, Finset.sum_image (by simp),
    show (a + N - a).toNat = N by omega, add_pow, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm : m ≤ N := Finset.mem_range_succ_iff.1 hm
  have hb := h.double_pi_u_product_binomial_formula (N - m) a (a + N)
  rw [show a + (N : ℤ) - ((N - m : ℕ) : ℤ) = a + m by omega] at hb
  rw [block_diagonal_matrix_house_bound_infrastructure, hb, smul_smul, show (a + m - a).toNat = m by omega, show (a + N - (a + m)).toNat = N - m by omega,
    add_sub_cancel_left]
  simp [Ring.choose_natCast, Nat.choose_symm hm]
end peeling_structure

structure single_map_equivalence_data (G : orthogonal_decomposition_probabilistic_independence_bounds M) (P : ℤ → M.Sub Unit) (U : ℕ → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) (u : K → M.tomatroid_structure_entropy_decomposition_determinant_4.algEndoSubalgebra) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.upper_tail_sup i).sub_map_by_endomorphism (u 1) = P i
  stab_u_alpha : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, tensor_rank_existence (P i) (G.lower_tail_sup i) T) → ∀ l, Stab (U l) T

theorem exists_inverse_of_two_mod_p_pow (G : orthogonal_decomposition_probabilistic_independence_bounds M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lower_tail_sup i))
    (k : ∀ (n : ℕ) j, (P j).sub_map_by_endomorphism (G.of_Over_pair (binomial_coefficient_seq K (-1) 0 n)) ≤ P (j - n)) : ∃ U u, single_map_equivalence_data G P U u := by
  obtain ⟨G', independent_on_Z, hlt⟩ := complement_pair_existence G anti c
  obtain ⟨u₀, hu⟩ := G.exists_unit_matching_right_action G'.π
  obtain ⟨w₀, hw⟩ := G'.exists_unit_matching_right_action G.π
  have h : peeling_structure G P u₀ w₀ :=
    { anti, local_contribution := k
      flag := fun i => (u_preserves hlt hu i).trans (independent_on_Z i)
      mul_inv := central_element_is_unit (fun i => (hlt i).symm) hw hu
      inv_mul := central_element_is_unit hlt hu hw
      up := fun _ _ hab => pi_product_vanishes_below hlt hu hab
      peeling_orthogonality := fun _ _ hab => w_product_vanishes_below hlt hw hab
      diag := pi_idempotent_with_u hlt hu }
  choose U hU using fun l : ℕ => G.exists_unit_matching_right_action fun j => G.π (j - l) * u₀
  choose f hf using h.unique_index
  refine ⟨U, f, G.right_cancellation_generators fun i => by simp [hU, h.diag],
    fun i l => G.right_cancellation_generators fun j => ?_, fun α i l => ?_, fun α i j hij => by rw [hf, h.up i j hij, smul_zero],
    h.scale_add_distrib hf, fun i => ?_, fun T hT hS l => ?_⟩
  · rw [mul_assoc (G.π i), hU, mul_assoc (U l), G.pi_mul_orthogonality_filtration_shift_and_stabilization_3]
    split_ifs with hj
    · rw [← hj, hU, add_sub_cancel_right, ← mul_assoc, ← mul_assoc, G.idem]
    · rw [mul_zero, ← mul_assoc, ← mul_assoc, G.main_inequality_decay _ _ (by omega), zero_mul, zero_mul]
  · rw [hf, hU, add_sub_cancel_right, add_sub_cancel_left]; simp
  · rw [show f 1 = u₀ from pi_separation_implies_eq G fun a b => by simp [hf]]
    exact h.flag i
  · have hT' : ∀ i, Stab (G'.π i) T := (G'.stab_iff_decompose_compl T).2 fun i => by rw [independent_on_Z, hlt]; exact hS i
    refine G.stab_conjugation_implies_stab fun a b => ?_
    rw [mul_assoc, hU, mul_assoc _ u₀, hu]
    exact (hT a).mul ((hT _).mul ((hT' b).mul (hT b)))

end entropy_decomposition_determinant.probabilistic_independence_bounds.peeling_divided_power_structure
