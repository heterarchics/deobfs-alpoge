module
public import Proofs.torsion_bound_weierstrass
import Proofs.isogeny_detection
import Proofs.valuation_log_bound
import Proofs.valuation_height_one_primes
import Proofs.height_prime_norm

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem main_theorem_conditional_result_j_invariant_torsion : main_theorem_conditional_j_invariant_torsion := by
  intro hFE hIM hLP adjoin_le_sup h_remaining_13 B hB F _ _ W p d hW hp hd h_bound_63 h_numeric_error_bound d_pow_d_pos
  have : Fact p.Prime := ⟨hp⟩
  have h_p_lt_1000 : 1000 ≤ p := le_trans (by norm_num) h_bound_63
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p h_p_lt_1000 hW
  have : Finite (F →+* L) := finite_ring_hom_number_field F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    isogeny_detection_via_adjugate_trace hLP adjoin_le_sup hB f hW hd h_p_lt_1000 h_numeric_error_bound d_pow_d_pos hab
  choose h_val_order M₀ h_continuous_bound h_choose_result_2 h_decomp_6 using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then h_val_order a b h else ∅ with h_psi_def_2
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with matrix_def_proof
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ modular_matrix_vanishing ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valuation_log_at w (6 * p * M a b : L) = 0 →
        0 ≤ valuation_log_at w (a (j_invariant_variant W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [h_psi_def_2, matrix_def_proof]
    split_ifs
    exact h_decomp_6 a b hab
  have m_pos_x : ∀ a b, 0 < M a b := by
    intro a b
    simp only [matrix_def_proof]
    split_ifs with h
    · exact h_continuous_bound a b h
    · exact one_pos
  have place_log_norm_bound : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [matrix_def_proof]
    split_ifs
    exact h_choose_result_2 a b hab
  set rule_pair_list : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set prod_index_finset : ℕ := ∏ x ∈ rule_pair_list, M x.1 x.2 with matrix_product_formula
  have prod_ne_zero_2 : prod_index_finset ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (m_pos_x x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with h_p_def_3
  have p_mem_prime : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [h_p_def_3, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (j_invariant_variant W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ prod_index_finset), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ prod_index_finset), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := sum_prime_logs_le_log_m (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(p_mem_prime l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * j_point_height (j_invariant_variant W) := by
    have := height_bound_by_prime_sum (j_invariant_variant W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(p_mem_prime l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (height_function_nonneg_j_invariant_torsion _))
    exact_mod_cast hd
  have h_log_le_pj : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (rule_pair_list.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : rule_pair_list.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc rule_pair_list.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (card_ring_hom_le_finrank F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ prod_index_finset), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := sum_prime_logs_le_log_m prod_ne_zero_2 (R.filter (fun l => l ∣ prod_index_finset)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(p_mem_prime l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [matrix_product_formula, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (m_pos_x x.1 x.2).ne')]
    calc ∑ x ∈ rule_pair_list, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ rule_pair_list, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast m_pos_x x.1 x.2) ?_
          exact_mod_cast place_log_norm_bound x.1 x.2 hx'
      _ = rule_pair_list.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := sum_of_primes_log_bound hIM h_remaining_13 f hW hd h_bound_63 Ψ M hΨ (R.filter (fun l => ¬ l ∣ prod_index_finset))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(p_mem_prime l hl.1.1.1).1, (p_mem_prime l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v fatou_component
        by_contra hlt
        exact hl.1.2 ⟨v, fatou_component, lt_of_not_ge hlt⟩)
  have spectrum_map_composition_2 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast spectrum_map_composition_2.trans hd
  have h_exists_f : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (j_invariant_variant W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (j_invariant_variant W) + log p ^ 3 := by positivity
  have witness_5 : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (j_invariant_variant W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (j_invariant_variant W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have zmod_two_2 : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h_exists_f 2
    have h_lambda_shrink : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have h_ramsey_bound : 2 * ht (j_invariant_variant W) + log p ^ 3 ≤ 2 * (ht (j_invariant_variant W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (j_invariant_variant W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (j_invariant_variant W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (j_invariant_variant W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (j_invariant_variant W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (j_invariant_variant W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [log_radix_eq_sum_prime_factors_log, ← h_p_def_3, hsplit]
  linarith

end valuation_height_bounds_4.entropy_structure
