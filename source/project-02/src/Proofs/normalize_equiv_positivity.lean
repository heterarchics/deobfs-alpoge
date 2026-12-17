import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace complexity_bound_normalization

theorem stab_mul_eq_self {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : finite_intermediate_fields L t}
    {b b' : ring_hom_data L t} (h : ring_hom_data.equivalent_characters N b b') : b.stdBasis_x N = b'.stdBasis_x N := by
  unfold ring_hom_data.stdBasis_x
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end complexity_bound_normalization

theorem complexity_bound_normalization : base_implies_positivity_and_nonvanishing := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, last_witness⟩ := hφ
  obtain ⟨h_separation_3, π, hπ, h_pi_product_ne_zero, add_order_eq_n, h_sieve_weight, -⟩ := hM.nonempty_extension_existence_valuation_ideal_multiplicative_properties N
  have := h_separation_3
  obtain ⟨s, hs⟩ := hM.finite N _ last_witness
  let h_const_choice : valuation_subring_data_reduced_basis_valuation L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.stdBasis_x N
  have h_const : ∀ b, h_const_choice (π b) * b.stdBasis_x N = φ b := by
    intro b
    have h_c_prime_3 : ring_hom_data.equivalent_characters N (hπ (π b)).choose b := (h_pi_product_ne_zero _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.pair_AD_satisfies N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.stdBasis_x N * b.stdBasis_x N = φ b
    rw [hN _ _ h_c_prime_3, complexity_bound_normalization.stab_mul_eq_self h_c_prime_3]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, h_const_choice P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := h_const b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.pair_AD_satisfies N b).1.ne'
    rcases hs b with h | ⟨b', hb', h_c_prime_3⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((h_pi_product_ne_zero b b').2 h_c_prime_3).symm⟩
  let ψ : valuation_subring_data_reduced_basis_valuation L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) h_const_choice hsupp
  have hψ : ∀ P, ψ P = h_const_choice P := fun P => Finsupp.onFinset_apply
  have approx_implies_eq : φ = fun b => ψ (π b) * b.stdBasis_x N := by
    funext b
    rw [hψ, h_const]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [approx_implies_eq, (h_sieve_weight ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * genus_2 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have quadratic_form_real_part_nonnegativity : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * genus_2 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * genus_2 L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let valuation_subring_integrality_condition_def : valuation_subring_data_reduced_basis_valuation L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have h_eq_to_matrix : ∀ P, valuation_subring_integrality_condition_def P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : divisor_data L N.1 := Finsupp.onFinset ψ.support valuation_subring_integrality_condition_def h_eq_to_matrix
  have hE : ∀ P, E P = valuation_subring_integrality_condition_def P := fun P => Finsupp.onFinset_apply
  have total_coeff_degree : 2 * (genus_2 L N.1 : ℤ) < E.degree_2 := by
    have h1 : E.degree_2 = ∑ P ∈ ψ.support, valuation_subring_integrality_condition_def P := by
      unfold divisor_data.degree_2
      exact Finsupp.onFinset_sum h_eq_to_matrix (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (valuation_subring_integrality_condition_def P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [valuation_subring_integrality_condition_def]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (genus_2 L N.1 : ℝ)) < ((∑ P ∈ ψ.support, valuation_subring_integrality_condition_def P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.finrank_degree L N.1 E (by omega)
  have h_diag_im_lower_bound : 0 < Module.finrank L (bounded_element_submodule L E) := by omega
  have := Module.nontrivial_of_finrank_pos h_diag_im_lower_bound
  obtain ⟨⟨f, h_ne_zero_x⟩, rational_in_zmultiples_implies_zero⟩ := exists_ne (0 : bounded_element_submodule L E)
  have h_equiv_eq : f ≠ 0 := fun h => rational_in_zmultiples_implies_zero (Subtype.ext h)
  have independent_on_Z := (hC.valuation_ring_membership L N.1 E f).1 h_ne_zero_x
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) quadratic_form_real_part_nonnegativity
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply h_equiv_eq
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow quadratic_form_real_part_nonnegativity.ne']
    exact_mod_cast h0
  · have hl : neg_log (b.1 ((f : N.1) : Ω)) = (π b).to_fin_conversion f * b.stdBasis_x N := add_order_eq_n b f
    have hp : neg_log (b.1 (a ^ n)) = n * neg_log (b.1 a) := by rw [map_pow, log_pow_nonneg]
    rw [ha, hl] at hp
    rcases independent_on_Z (π b) with h | h
    · exact absurd h h_equiv_eq
    rw [hE] at h
    have hfl : (valuation_subring_integrality_condition_def (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.pair_AD_satisfies N b).1
    have h_orthogonality : φ b = ψ (π b) * b.stdBasis_x N := by rw [hψ, h_const]
    have h' : ((-(valuation_subring_integrality_condition_def (π b)) : ℤ) : ℝ) ≤ ((π b).to_fin_conversion f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
    have hk : -(n : ℝ) * φ b ≤ n * neg_log (b.1 a) := by
      rw [← hp, h_orthogonality]
      nlinarith
    nlinarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
