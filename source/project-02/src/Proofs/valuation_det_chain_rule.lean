import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace implication_chain_11_instance

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem chain_property {p : ℕ} (D : Derivation L K K) (Y : Fin p → K) (P : MvPolynomial (Fin p) L) :
    D (MvPolynomial.aeval Y P) =
      ∑ j, MvPolynomial.aeval Y (MvPolynomial.pderiv j P) * D (Y j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ, Finset.sum_add_distrib, add_mul]
  | mul_X P i h =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, h, smul_eq_mul,
      MvPolynomial.pderiv_X, Finset.mul_sum]
    simp only [map_add, map_mul, MvPolynomial.aeval_X, Pi.single_apply, apply_ite, map_zero,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_one]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun a _ => hM _ _) _

theorem bound {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a j, M a j ∈ O) (i : Fin n) (h x : K) (r : Fin n → K) (hr : ∀ a, r a ∈ O)
    (hh : 1 ≤ O.valuation h) (det_bound_divisibility : (M.updateCol i (x • r)).det = h * M.det) :
    O.valuation M.det ≤ O.valuation x := by
  have hd : (M.updateCol i r).det ∈ O := by
    refine det_mem_valuation_subring_intermediate_field_integral_subalgebra O _ fun a j => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [hr a, hM a j]
  rw [Matrix.det_updateCol_smul] at det_bound_divisibility
  calc O.valuation M.det ≤ O.valuation h * O.valuation M.det := le_mul_of_one_le_left' hh
    _ = O.valuation x * O.valuation (M.updateCol i r).det := by rw [← map_mul, ← det_bound_divisibility, map_mul]
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hd) _
    _ = O.valuation x := mul_one _

end implication_chain_11_instance

theorem implication_chain_11_instance : implication_non_indep_bounded_to_order := by
  intro h_intro_ctx L K _ _ _ _ E p e O π u D y hE hL hπ hu he hD hy
  set W := O.comap (algebraMap E K) with h_span
  set Y : Fin p → K := fun i => (y i : K) with h_y_def_4
  have hu0 : (u : K) ≠ 0 := by exact_mod_cast hu.1
  have h_u_good : O.valuation (u : K) < 1 := (comap_valuation_lt_one_iff_height_valuation_transfer (algebraMap E K) O u).1 hu.uniformizer_valuation_lt_one
  have hW : W ≠ ⊤ := by
    intro hW
    have h1 : u⁻¹ ∈ W := hW ▸ ValuationSubring.mem_top _
    have h2 := (O.valuation_le_one_iff _).2 (ValuationSubring.mem_comap.1 h1)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    exact absurd h_u_good (not_lt.2 ((inv_le_one₀ h3).1 h2))
  have three_div_sqrt_t : ∀ a : L, algebraMap L E a ∈ W := fun a => by
    rw [h_span, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hL a
  have hy_witness : ∀ i, y i ∈ W := fun i => ValuationSubring.mem_comap.2 (hy i)
  obtain ⟨P, i, hP, hPi⟩ := h_intro_ctx L E p W y hE hW three_div_sqrt_t hy_witness
  have hcoe : ∀ Q : MvPolynomial (Fin p) L, algebraMap E K (MvPolynomial.aeval y Q) =
      MvPolynomial.aeval Y Q := fun Q => by
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_valuation_ge_one : 1 ≤ O.valuation (MvPolynomial.aeval Y (MvPolynomial.pderiv i P)) := by
    by_contra h
    rw [not_le, ← hcoe, ← comap_valuation_lt_one_iff_height_valuation_transfer] at h
    exact absurd hPi (ne_of_lt h)
  set g := MvPolynomial.aeval Y P / (u : K) with g_def_2
  have hg : g ∈ O := by
    have h1 := (comap_valuation_order_comparison_height_valuation_transfer (algebraMap E K) O _ _).1 ((hu.2 _).1 hP)
    rw [hcoe] at h1
    have h3 : 0 < O.valuation (u : K) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
    rw [← O.valuation_le_one_iff, g_def_2, map_div₀]
    exact (div_le_one₀ h3).2 h1
  have h_valuation_bounds : MvPolynomial.aeval Y P = (u : K) * g := by
    rw [g_def_2, mul_div_cancel₀ _ hu0]
  set M : Matrix (Fin p) (Fin p) K := Matrix.of fun a j => D a (Y j) with matrix_def_proof
  have hM : ∀ a j, M a j ∈ O := fun a j => hD a _ (hy j)
  have key : (M.updateCol i fun a => D a ((u : K) * g)).det =
      MvPolynomial.aeval Y (MvPolynomial.pderiv i P) * M.det := by
    have := Matrix.det_updateCol_sum M i (fun j => MvPolynomial.aeval Y (MvPolynomial.pderiv j P))
    rw [smul_eq_mul] at this
    rw [← this, ← h_valuation_bounds]
    congr 2
    funext a
    rw [implication_chain_11_instance.chain_property]
    simp [matrix_def_proof, mul_comm]
  have h_det_formula : reindexed_matrix_det D Y = M.det := rfl
  have pi_ne_zero_2 : π ≠ 0 := hπ.1
  have pi_in_ring : π ∈ O := (O.valuation_le_one_iff _).1 hπ.uniformizer_valuation_lt_one.le
  have det_in_intermediate_field : M.det ∈ O := implication_chain_11_instance.det_mem_valuation_subring_intermediate_field_integral_subalgebra O M hM
  rcases Nat.eq_zero_or_pos e with rfl | h_exp_pos
  · rw [pow_zero] at he
    rw [h_det_formula, he]
    exact ⟨mul_le_one' ((O.valuation_le_one_iff _).2 det_in_intermediate_field) hπ.uniformizer_valuation_lt_one.le,
      fun _ => (O.valuation_le_one_iff _).2 det_in_intermediate_field⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  set ε := (u : K) / π ^ (k + 1) with set_eps
  have h_graded_reduction : π ^ (k + 1) ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  have h_coeff_zero_4 : (u : K) = π ^ (k + 1) * ε := by rw [set_eps, mul_div_cancel₀ _ h_graded_reduction]
  have h_eps_in_o : ε ∈ O := by
    rw [← O.valuation_le_one_iff, set_eps, map_div₀, he, map_pow, div_self]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 pi_ne_zero_2)
  have h_dual_deriv_3 : ∀ a, D a ((u : K) * g) = π ^ k * (π * ε * D a g +
      g * (π * D a ε + ε * ((k : K) + 1) * D a π)) := fun a => by
    rw [Derivation.leibniz, h_coeff_zero_4, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  refine ⟨?_, fun h0 => ?_⟩
  · have hb := implication_chain_11_instance.bound O M hM i _ (π ^ k)
      (fun a => π * ε * D a g + g * (π * D a ε + ε * ((k : K) + 1) * D a π))
      (fun a => add_mem (mul_mem (mul_mem pi_in_ring h_eps_in_o) (hD a g hg)) (mul_mem hg (add_mem
        (mul_mem pi_in_ring (hD a ε h_eps_in_o))
          (mul_mem (mul_mem h_eps_in_o (add_mem (natCast_mem O k) (one_mem O))) (hD a π pi_in_ring)))))
      h_valuation_ge_one (by rw [← key]; congr 2; funext a; rw [h_dual_deriv_3]; rfl)
    rw [h_det_formula, he, pow_succ]
    rw [map_pow] at hb
    exact mul_le_mul_left hb _
  · have h_is_unit_13 : ∀ a, D a ((u : K) * g) = π ^ (k + 1) * (ε * D a g + g * D a ε) := fun a => by
      rw [Derivation.leibniz, h_coeff_zero_4, Derivation.leibniz, Derivation.leibniz_pow, h0]
      simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
      ring
    have hb := implication_chain_11_instance.bound O M hM i _ (π ^ (k + 1)) (fun a => ε * D a g + g * D a ε)
      (fun a => add_mem (mul_mem h_eps_in_o (hD a g hg)) (mul_mem hg (hD a ε h_eps_in_o))) h_valuation_ge_one
      (by rw [← key]; congr 2; funext a; rw [h_is_unit_13]; rfl)
    rw [h_det_formula, he, ← map_pow]
    exact hb

end bounded_height_framework.height_valuation_transfer
