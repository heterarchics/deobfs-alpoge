module

public import Proofs.step_filtration_morphism
public import Proofs.residue_extraction_map
import Proofs.step_function_infimum

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace pair_valuation_existence
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k q : ℕ}

theorem filtration_infimum_characterization (D : matrix_step_function_data_structure M k) (e : ℕ) :
    D.step_infimum_submodule e = ⨅ v, bool_injection (D.g v) (fun j => (D.z v).step (D.R v - j)) e := rfl

theorem q_satisfies_condition (Λ : chain_threshold_structure K) : arithmetic_frobenius K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | h
  · simp [Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, mul_sub, ← C_mul, ← Λ.phi_factorization, ← Λ.phi_factorization, ← map_mul, mul_div_cancel₀ _ h, map_neg,
      C_neg, sub_neg_eq_add]

theorem prime_power_satisfies_condition (P i : ℕ) [Fact P.Prime] [CharP K P] : arithmetic_frobenius K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  simp only [map_add, map_mul, expand_C, expand_X, add_pow_char_pow, mul_pow, ← C_pow]

theorem step_scaling_by_q (hq : 0 < q) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hj : (j : ℝ) = q * (j / q : ℕ) + (j % q : ℕ) := by exact_mod_cast (Nat.div_add_mod j q).symm
  have hr : ((j % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt j hq
  have hr' : (0 : ℝ) ≤ (j % q : ℕ) := Nat.cast_nonneg _
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by exact_mod_cast hq.ne'), hz.1]
  have : ⌈(((q * R : ℕ) : ℝ) - j) / ((q : ℝ≥0) : ℝ)⌉ = (R : ℤ) - (j / q : ℕ) := by
    rw [Int.ceil_eq_iff, NNReal.coe_natCast, lt_div_iff₀ hq', div_le_iff₀ hq', Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, Nat.cast_mul]
    constructor <;> linarith
  rw [this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]

theorem filtration_pullback_under_qth_power (hq : arithmetic_frobenius K q) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.step_infimum_submodule e = good_tuple_structure_truncated_gauge_approximation.pull q D.step_infimum_submodule e := by
  have node : ∀ v, bool_injection (D'.g v) (fun j => (D'.z v).step (D'.R v - j)) e =
      good_tuple_structure_truncated_gauge_approximation.pull q (bool_injection (D.g v) fun j => (D.z v).step (D.R v - j)) e := fun v => by
    rw [← pull_commutes_with_matrix_action hq.1 (D.det v) (D'.det v) (by rw [matrix_row_to_poly, matrix_row_to_poly, hg, hg, hq.2])
      fun i j h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)]
    simp only [hz, hR, step_scaling_by_q hq.1 (D.int v)]
  have comap : ∀ (n : ℕ) (t : Matrix (Fin n) (Fin e) K) (B : Fin k → M.Sub (Fin n)),
      (⨅ v, B v).reindex_T t = ⨅ v, (B v).reindex_T t := fun n t B =>
    GaloisConnection.u_iInf (l := matroid_structure_entropy_decomposition_determinant_2.Sub.map t) (u := matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T t) fun _ _ => matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap
  simp only [filtration_infimum_characterization, node, good_tuple_structure_truncated_gauge_approximation.pull, comap]
  exact iInf_comm

theorem norm_bound_under_scaling_polynomial_basis_filtration_scaling (hq : 0 < q) (D D' : matrix_step_function_data_structure M k) (hR : D'.total_rank_sum = q * D.total_rank_sum) (a : ℝ) : D'.top_index a ≤ q * D.top_index (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h₁ : (q : ℤ) * (⌈a / q⌉ - 1) < ⌈a⌉ := by
    have := Int.ceil_lt_add_one (a / q)
    rw [Int.lt_ceil]
    push_cast
    rw [← lt_div_iff₀' hq']
    linarith
  have h₂ : (q : ℤ) * ((D.total_rank_sum : ℤ) - ⌈a / q⌉ + 1) ≤ q * D.top_index (a / q) :=
    mul_le_mul_of_nonneg_left (Int.self_le_toNat _) (Nat.cast_nonneg q)
  rw [matrix_step_function_data_structure.top_index, Int.toNat_le, hR]
  push_cast
  linarith

variable [Infinite K]
theorem step_map_qth_power_scaling (hq : arithmetic_frobenius K q) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.mk_step_function_data.support_pair p = (q : ℝ≥0) • D.mk_step_function_data.support_pair (p.1 ^ q, p.2 ^ q) := by
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := fun h0 => hp (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  refine step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_2 (fun a => ?_) ?_
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by exact_mod_cast hq.1.ne'), matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, matrix_step_function_data_structure.step_commutes_with_scaling_step_submodule_rank_defects, NNReal.coe_natCast]
    have idx := norm_bound_under_scaling_polynomial_basis_filtration_scaling hq.1 D D' (by simp only [matrix_step_function_data_structure.total_rank_sum, hR, Finset.mul_sum]) a
    let 𝔟 : integral_element_structure M := ⟨good_tuple_structure_truncated_gauge_approximation.pull q (D.bounded_submodule_family (D.top_index (a / q))), pull_preserves_property_under_frobenius hq (D.chain_is_chain _) (D.chain_is_chain _).mul⟩
    have le : D'.make_bound_element (D'.top_index a) ≤ 𝔟 := by
      refine D'.lower_bound_implies_bound_le ((filtration_pullback_under_qth_power hq D D' hg hz hR _).trans_le (pull_monotone_polynomial_basis_filtration_scaling_2 fun r hr => D.single_lower_le_upper_bound ?_))
      exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun h => by have := (index_bound_equiv hr _ _).1 h; omega)
    exact (integral_element_structure.valuation_monotone_in_basis le p).trans (iSup_le fun e => pull_map_pair_bound hq.1 p e fun n =>
      le_iSup (fun n => ((D.make_bound_element (D.top_index (a / q))).b n).map (pair_to_monomial_matrix (p.1 ^ q, p.2 ^ q) n)) n)
  · simp only [step_function_structure_entropy_decomposition_determinant.mass_smul, D.euclidean_sequence_length_sum hp', D'.euclidean_sequence_length_sum hp, hz, Finset.mul_sum, le_refl]

theorem step_map_qth_power_scaling_variant (hq : arithmetic_frobenius K q) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.mk_step_function_data.support_pair p = (q : ℝ≥0) • D.mk_step_function_data.support_pair (p.1 ^ q, p.2 ^ q) := by
  let E : matrix_step_function_data_structure M k := ⟨D'.g, D'.det, D'.reduced_matrix_construction, D'.z, fun v => q * D.R v, fun v => hz v ▸ (D.int v).smul q⟩
  have := scaling_under_embedding_shift E D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp [E])
    (fun w hw => absurd ⟨w, rfl⟩ hw) p 1 one_ne_zero
  rw [← step_map_qth_power_scaling hq D E hg hz (fun _ => rfl) hp]
  simpa using this

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
