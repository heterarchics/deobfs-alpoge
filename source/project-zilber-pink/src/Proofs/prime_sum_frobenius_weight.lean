module
public import Proofs.frobenius_twist_primes
public import Proofs.galois_field_data_construction
public import Proofs.splitting_density_formula
public import Proofs.embeddings_frobenius_kernel
public import Proofs.prime_sum_log_bound_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_parameter_bounds
open additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem prime_sum_inequality_sieve_parameter_bounds {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (coord_i_le_k_sq : 0 < vr)
    (h_approx_cond_3 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (integrated_cutoff_function (m ^ 2 / p) / m ^ 2 - integrated_cutoff_function (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (integrated_cutoff_function (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          integrated_cutoff_function (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := integrated_cutoff_function with kappa_def
  set N := ⌈8 * c * m⌉₊ with hN
  have exponential_inverse_for_level_two : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have h_j_bound_2 := additive_combinatorics_sieve.weighted_prime_sum_bound_additive_combinatorics_sieve (κ := κ)
    (fun y hy => ⟨antiderivative_nonneg hy.le, integrated_cutoff_bounded_by_log_plus_four hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      sh p * Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have from_membership : 0 ≤ κ (m ^ 2 / (p : ℝ)) / m ^ 2 :=
        div_nonneg (antiderivative_nonneg (by positivity)) exponential_inverse_for_level_two.le
      have transfer_prop_a : 0 ≤ κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2) :=
        div_nonneg (antiderivative_nonneg (by positivity)) (by positivity)
      have hl := Real.log_natCast_nonneg p
      have hs := h_approx_cond_3 p
      nlinarith [mul_nonneg (mul_nonneg hs.1 hl) transfer_prop_a, mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hl from_membership)]
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (antiderivative_nonneg (by positivity)) exponential_inverse_for_level_two.le)
  linarith

theorem weight_bounded_zero_one (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ arith_frob_density L σ p ∧ arith_frob_density L σ p ≤ 1 := by
  obtain ⟨h_claim_3, h_shift_bound_6, -⟩ := galois_sum_multiplicative L
  exact ⟨h_claim_3 σ p, (Finset.single_le_sum (fun c _ => h_claim_3 c p) (Finset.mem_univ σ)).trans (h_shift_bound_6 p)⟩

theorem prime_decomposition_exists {q : Nat.Primes} (hq : (q : ℕ) ∈ totally_split_primes_set L) : ∃ p : transcendental_witness L, p.1.P = q := by
  have cone_satisfaction : good_function_structure_probabilistic_independence_bounds L q := by
    obtain ⟨-, h1⟩ := hq
    unfold arith_frob_density at h1
    split_ifs at h1 with h
    · exact h.2
    · exact absurd h1 (by norm_num)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := card_all_embeddings_equals_degree (L := L) (q : ℕ) cone_satisfaction
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, cone_satisfaction⟩, rfl⟩

theorem weight_sum_reindex (w : main_construction_data_additive_combinatorics_sieve L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobenius_twist_primes_finset σ S, w.normalized_log_norm_field_ext_galois_submodule p * f p.1.P = ∑ P ∈ S, arith_frob_density L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← sum_log_primes_frobenius_twist σ S f]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
  simp only [Ext.normalized_log_norm_field_ext_galois_submodule, hd]

theorem linear_bound_16top {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 : (0 : ℝ) < c := by linarith
  have omega1_relation : 0 ≤ M := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : 32 * c * m * (M / c) = 32 * a := by rw [← hmM]; field_simp
  have e2 : 32 * c * m * (M / c) ≤ Q * hi :=
    mul_le_mul hQ hhi (div_nonneg omega1_relation hc0.le) (le_trans (mul_nonneg (by linarith) hm0.le) hQ)
  have g_inverse_lipschitz : r * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha0.le
  rw [← htop]; linarith

theorem fraction_at_most_one {infinite_place_coefficient_data j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : infinite_place_coefficient_data ≤ m) :
    infinite_place_coefficient_data * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have e1 : m ≤ m ^ c := le_self_pow₀ (by linarith) (by omega)
  have g_inverse_lipschitz := mul_le_mul_of_nonneg_right (hκ.trans e1) hj.le
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_parameter_bounds
