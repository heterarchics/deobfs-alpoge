module
public import Proofs.gaussian_theta_subfield

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

private theorem degree_function_additive (m m' : upper_triangle_indices g → ℤ) :
    diagonal_sum_gaussian_theta_transformations_3 (m + m') = diagonal_sum_gaussian_theta_transformations_3 m + diagonal_sum_gaussian_theta_transformations_3 m' := by
  simp [diagonal_sum_gaussian_theta_transformations_3, Finset.sum_add_distrib]

private theorem multiplicativity_in_degree (M d d' : ℕ) (m m' : upper_triangle_indices g → ℤ) (x : extended_domain_as_option g → ℂ) :
    theta_exponential_factor M (d + d') (m + m') x = theta_exponential_factor M d m x * theta_exponential_factor M d' m' x := by
  simp only [theta_exponential_factor, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem admissible_series_representability.mul {L : Subfield ℂ} {M : ℕ} {F G : localized_ring_gaussian_theta_transformations g} (hF : admissible_series_representability L M F)
    (hG : admissible_series_representability L M G) : admissible_series_representability L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', h_frobenius_2, hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (h_frobenius_2 D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [degree_function_additive] at ht
    have h1 := valid_index_nonneg_degree (hm i)
    have h2 := valid_index_nonneg_degree (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨spectrum_map_composition, zmod_two_2⟩ := hF x
    obtain ⟨wronskian_valuation_bounds, term_wlvqbu⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * theta_exponential_factor M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * theta_exponential_factor M (d p.1) (m p.1) x.1 * (b p.2 * theta_exponential_factor M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [multiplicativity_in_degree]
      ring
    simp only [key]
    refine ⟨?_, zmod_two_2.mul_norm term_wlvqbu⟩
    have ratio_le_sum_cross : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [ratio_le_sum_cross, ← spectrum_map_composition.tsum_eq, ← wronskian_valuation_bounds.tsum_eq, tsum_mul_tsum_of_summable_norm zmod_two_2 term_wlvqbu]
    exact (summable_mul_of_summable_norm zmod_two_2 term_wlvqbu).hasSum

end bounded_height_framework_2.gaussian_theta_transformations
