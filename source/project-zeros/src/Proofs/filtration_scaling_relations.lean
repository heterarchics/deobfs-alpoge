module
public import Proofs.step_function_transforms
public import Proofs.frobenius_twist_residue_extraction
import Proofs.step_function_convolution_2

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

theorem q_property_holds (Λ : chain_threshold_structure K) : arithmetic_frobenius K Λ.q := by
  refine ⟨Λ.q_pos, fun α β => ?_⟩
  have hn : (-β) ^ Λ.q = -β ^ Λ.q := by
    simpa [Λ.phi_factorization, zero_pow Λ.q_pos.ne'] using congrArg (eval 0) (Λ.poly β)
  have h := congrArg (aeval (C α * X)) (Λ.poly (-β))
  rw [map_pow, map_sub, map_sub, map_pow, aeval_X, aeval_C, aeval_C, Λ.phi_factorization, hn] at h
  simp only [algebraMap_eq, map_neg, sub_neg_eq_add, mul_pow] at h
  simp only [h, map_add, map_mul, map_pow, expand_C, expand_X]

theorem prime_power_char_p (P i : ℕ) [Fact P.Prime] [CharP K P] : arithmetic_frobenius K (P ^ i) := by
  refine ⟨pow_pos (Fact.out : P.Prime).pos i, fun α β => ?_⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, ← C_pow]
  simp

theorem step_scaled_by_q (hq : 0 < q) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) (j : ℕ) :
    ((q : ℝ≥0) • z).step ((q * R : ℕ) - j) = z.step (R - (j / q : ℕ)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast hq.ne'), hz.1, NNReal.coe_natCast]
  congr 1
  have e1 : ((q * R : ℕ) - j : ℝ) / q = (R : ℤ) + -((j : ℝ) / q) := by
    rw [Nat.cast_mul, sub_div, mul_div_cancel_left₀ _ hq'.ne', Int.cast_natCast, sub_eq_add_neg]
  rw [e1, Int.ceil_intCast_add, Int.ceil_neg, Int.floor_div_natCast, Int.floor_natCast,
      ← Int.natCast_div]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg]

theorem pull_under_scaling (hq : arithmetic_frobenius K q) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) (e : ℕ) :
    D'.step_infimum_submodule e = approximation_data_field_sieve_construction.pull q D.step_infimum_submodule e := by
  calc D'.step_infimum_submodule e = ⨅ v, bool_injection (D'.g v) (fun j => (D.z v).step (D.R v - (j / q : ℕ))) e := by
        have hs := fun v j => step_scaled_by_q (M := M) hq.1 (D.int v) j
        simp only [filtration_infimum_characterization, hz, hR, hs]
    _ = ⨅ v, approximation_data_field_sieve_construction.pull q (bool_injection (D.g v) fun j => (D.z v).step (D.R v - j)) e := iInf_congr fun v =>
        matrix_pull_commute (g := D.g v) (g' := D'.g v) (A := fun j => (D.z v).step (D.R v - j)) hq.1
            (D.det v) (D'.det v)
          (by rw [matrix_row_to_poly, matrix_row_to_poly, hq.2, hg, hg])
          (fun i j h => (D.z v).anti (by simp only [sub_le_sub_iff_left, Nat.cast_le]; exact h)) e
    _ = approximation_data_field_sieve_construction.pull q D.step_infimum_submodule e :=
        by simp only [approximation_data_field_sieve_construction.pull, matrix_step_function_data_structure.step_infimum_submodule, bool_injection, finite_strict_complete_distance.comap_inf_commutes]; exact iInf_comm

theorem bound_under_scaling (hq : 0 < q) (D D' : matrix_step_function_data_structure M k) (hR : D'.total_rank_sum = q * D.total_rank_sum) (a : ℝ) : D'.top_index a ≤
    q * D.top_index (a / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : (((q : ℤ) * (⌈a / q⌉ - 1) : ℤ) : ℝ) < (⌈a⌉ : ℤ) := by
    push_cast; exact
        ((lt_div_iff₀' hq').1 (by linarith [Int.ceil_lt_add_one (a / q)])).trans_le (Int.le_ceil a)
  have h3 := mul_le_mul_of_nonneg_left (Int.self_le_toNat ((D.total_rank_sum : ℤ) - ⌈a / q⌉ + 1))
      (Int.natCast_nonneg q)
  simp only [matrix_step_function_data_structure.top_index, hR, Int.toNat_le, Nat.cast_mul]
  linarith [Int.cast_lt.1 h2]

variable [Infinite K]
theorem scaling_relation_polynomial_basis_filtration_scaling (hq : arithmetic_frobenius K q) (D D' : matrix_step_function_data_structure M k)
    (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) (hR : ∀ v, D'.R v = q * D.R v) {p : K × K} (hp : p ≠ 0) :
    D'.mk_step_function_data.support_pair p = (q : ℝ≥0) • D.mk_step_function_data.support_pair (p.1 ^ q, p.2 ^ q) := by
  have h_matrix_eq : D'.total_rank_sum = q * D.total_rank_sum := by simp only [matrix_step_function_data_structure.total_rank_sum, hR, ← Finset.mul_sum]
  have hp' : (p.1 ^ q, p.2 ^ q) ≠ 0 := by simpa [Prod.ext_iff, pow_eq_zero_iff hq.1.ne'] using hp
  refine step_function_structure_entropy_decomposition_determinant.step_determines_element_orthogonal_pair_lattice_steps_3 (fun a => ?_) (le_of_eq ?_)
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply
      (by exact_mod_cast hq.1.ne'), D.step_of_eval_map_decomposition, D'.step_of_eval_map_decomposition, NNReal.coe_natCast]
    have hi := bound_under_scaling hq.1 D D' h_matrix_eq a
    generalize D.top_index (a / q) = e0, D'.top_index a = e at hi ⊢
    let 𝔟 : integral_element_structure M := ⟨approximation_data_field_sieve_construction.pull q (D.full_convolution_bound e0), pull_preserves_something hq (D.diag_step_submodule_rank_defects e0) (D.diag_step_submodule_rank_defects e0).mul⟩
    have hle : D'.make_bound_element e ≤ 𝔟 := D'.divided_power_le_basis <| by
      rw [pull_under_scaling hq D D' hg hz hR]
      refine pull_monotone_polynomial_basis_filtration_scaling_3 fun r hr => D.single_lower_le_upper_bound ?_
      exact Nat.lt_succ_iff.1
          ((Nat.div_lt_iff_lt_mul hq.1).2 (by rw [Nat.succ_mul, mul_comm]; omega))
    unfold integral_element_structure.support_pair
    refine iSup_le fun n => (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (integral_element_structure.le_iff_forall_b_le.1 hle n)).trans ?_
    exact frobenius_pull_bound hq.1 p n fun m => le_iSup (fun m => (D.full_convolution_bound e0 m).map (row_vector_from_pair _ m)) m
  · rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, D.equals_sum hp', D'.equals_sum hp, Finset.mul_sum]
    simp only [hz, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous]

omit [Infinite K] in
private theorem step_bound_preserved_under_scaling (hq : 0 < q) {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) :
    is_step_function_matrix_step_filtration_foundations ((q : ℝ≥0) • z) (q * R) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : ∀ a, ((q : ℝ≥0) • z).step a = z.step ⌈a / q⌉ := fun a => by
    rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by exact_mod_cast hq.ne'), NNReal.coe_natCast, hz.1]
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have key : ∀ x : ℝ, ⌈x / q⌉ = -(⌊-x⌋ / q) := fun x => by
      rw [← Int.floor_div_natCast, neg_div, Int.floor_neg, neg_neg]
    rw [hs, hs, key, key, Int.floor_neg, Int.floor_neg, Int.ceil_intCast]
  · have : -((q * R : ℕ) : ℝ) / q = ((-R : ℤ) : ℝ) := by
      rw [Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ hq'.ne']; simp
    rw [hs, this, Int.ceil_intCast]
    exact_mod_cast hz.2.1
  · have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : ⌈((q * R : ℕ) + 1 : ℝ)     / q⌉ = ((R + 1 : ℕ) : ℤ) := Int.ceil_eq_iff.2
      ⟨by push_cast; rw [lt_div_iff₀  hq']; nlinarith, by push_cast; rw [div_le_iff₀ hq']; nlinarith⟩
    rw [hs, this]
    exact_mod_cast hz.2.2

theorem scaling_relation_no_R (hq : arithmetic_frobenius K q) (D D' : matrix_step_function_data_structure M k) (hg : ∀ v a, D.g v 0 a = D'.g v 0 a ^ q)
    (hz : ∀ v, D'.z v = (q : ℝ≥0) • D.z v) {p : K × K} (hp : p ≠ 0) :
    D'.mk_step_function_data.support_pair p = (q : ℝ≥0) • D.mk_step_function_data.support_pair (p.1 ^ q, p.2 ^ q) := by
  let D'' : matrix_step_function_data_structure M k :=
    { D' with R := fun v => q * D.R v, int :=
        fun v => by rw [hz]; exact step_bound_preserved_under_scaling hq.1 (D.int v) }
  have h := shift_under_embedding D'' D' (Function.Embedding.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩)
    (fun v => by simp [D'']) (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self] at h
  rw [h]
  exact scaling_relation_polynomial_basis_filtration_scaling hq D D'' hg hz (fun v => rfl) hp

end pair_valuation_existence
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
