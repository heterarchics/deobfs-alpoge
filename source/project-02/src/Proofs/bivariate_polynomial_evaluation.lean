import Proofs.divisor_valuation_additivity

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.polynomial_evaluation_bounds_3
open reduced_basis_valuation valuation_bounds_and_frames transcendence_and_valuation
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem mv_polynomial_aeval_expansion_polynomial_evaluation_bounds_3 (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (q_cross_term D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold q_cross_term
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem existence_of_interpolating_coefficients (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (card_le_k : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (frame_derivative_formula : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (q_cross_term D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [mv_polynomial_aeval_expansion_polynomial_evaluation_bounds_3]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, frame_derivative_formula]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact card_le_k p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [alg_closed_char_zero_with_transcendental_ext ℂ K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem aeval_poly_degree_bound (hP : height_axioms_hold_transcendence_main_implications) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, element_degree_as_nat ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : element_degree_as_nat ℂ (MvPolynomial.aeval z (q_cross_term D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨schwarz_lemma_monotonicity, h_degree_le_4, h_le_2, h0⟩ := (hPl.le (z 0) (element_degree_as_nat ℂ (z 0))).mp le_rfl
  obtain ⟨weighted_finsupp_sum_def, h_c_le_k_cubed, le_degree_2, h1⟩ := (hPl.le (z 1) (element_degree_as_nat ℂ (z 1))).mp le_rfl
  let E : divisor_data ℂ K := (D : ℤ) • schwarz_lemma_monotonicity + (D : ℤ) • weighted_finsupp_sum_def
  have h_conjugation : ∀ P, E P = (D : ℤ) * schwarz_lemma_monotonicity P + (D : ℤ) * weighted_finsupp_sum_def P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ schwarz_lemma_monotonicity P := by simpa using Finsupp.le_def.mp h_degree_le_4 P
    have a1 : 0 ≤ weighted_finsupp_sum_def P := by simpa using Finsupp.le_def.mp h_c_le_k_cubed P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [h_conjugation]; positivity
  · rw [valuation_additivity_transcendence_and_valuation]
    have index_three : schwarz_lemma_monotonicity.degree_2 ≤ n := by have := hz 0; omega
    have exponential_size_bound : weighted_finsupp_sum_def.degree_2 ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [mv_polynomial_aeval_expansion_polynomial_evaluation_bounds_3]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, exponential_inverse_for_level_two⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 exponential_inverse_for_level_two
    rw [L.valuation_ring_membership ℂ K]; intro P
    have g_at_base := valuation_pow_multiple L ((L.valuation_ring_membership ℂ K schwarz_lemma_monotonicity _).mp h0 P) m.1
    have g1 := valuation_pow_multiple L ((L.valuation_ring_membership ℂ K weighted_finsupp_sum_def _).mp h1 P) m.2
    apply val_mono_valuation_algebraic_properties_3 L (field_valuation_mul L g_at_base g1)
    have a0 : 0 ≤ schwarz_lemma_monotonicity P := by simpa using Finsupp.le_def.mp h_degree_le_4 P
    have a1 : 0 ≤ weighted_finsupp_sum_def P := by simpa using Finsupp.le_def.mp h_c_le_k_cubed P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [h_conjugation]; nlinarith

end bounded_height_framework.algebraic_independence_bounding.polynomial_evaluation_bounds_3
