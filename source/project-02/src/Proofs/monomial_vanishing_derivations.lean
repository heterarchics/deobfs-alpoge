import Proofs.flat_derivation_extension
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds

open bounded_height_framework.reduced_basis_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem coprime_monomial_independence (hL : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m n : ℕ} (hmn : m.Coprime n) (hxm : P.to_fin_conversion x = -m) (h_y_pow_ne_zero : P.to_fin_conversion y = -n) (e : ℕ × ℕ → k)
    (he : ∑ p ∈ restrict_2 m n, algebraMap k F (e p) * x ^ p.1 * y ^ p.2 = 0) :
    ∀ p ∈ restrict_2 m n, e p = 0 := by
  classical
  have hM := hL.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := hL.multiplicative_to_additive_valuation
  have hC := hL.trivial_on_base
  have hinj : ∀ p ∈ restrict_2 m n, ∀ q ∈ restrict_2 m n,
      m * p.1 + n * p.2 = m * q.1 + n * q.2 → p = q := by
    intro p hp q hq h
    simp only [restrict_2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hq
    have co_intertwining : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hmn
    have h' : (m : ℤ) * p.1 + n * p.2 = m * q.1 + n * q.2 := by exact_mod_cast h
    have hd : (m : ℤ) ∣ (n : ℤ) * ((q.2 : ℤ) - p.2) := ⟨(p.1 : ℤ) - q.1, by linear_combination -h'⟩
    have hd' : (m : ℤ) ∣ (q.2 : ℤ) - p.2 := co_intertwining.dvd_of_dvd_mul_left hd
    obtain ⟨t, ht⟩ := hd'
    have hp2 : p.2 < m := hp.1.2
    have norm_inv_two_rat_le_one : q.2 < m := hq.1.2
    have height_of_finite_family_nonneg : t = 0 := by
      by_contra height_of_finite_family_nonneg
      rcases lt_or_gt_of_ne height_of_finite_family_nonneg with hlt | hgt
      · have : (m : ℤ) * t ≤ -(m : ℤ) := by nlinarith
        omega
      · have : (m : ℤ) ≤ (m : ℤ) * t := by nlinarith
        omega
    subst height_of_finite_family_nonneg
    have h2 : q.2 = p.2 := by omega
    have hm : 0 < m := by omega
    have h1 : p.1 = q.1 := by
      rw [h2] at h
      exact Nat.eq_of_mul_eq_mul_left hm (by omega)
    exact Prod.ext h1 h2.symm
  have add_order_eq_n : ∀ p ∈ restrict_2 m n, e p ≠ 0 →
      P.to_fin_conversion (algebraMap k F (e p) * x ^ p.1 * y ^ p.2) = -((m * p.1 + n * p.2 : ℕ) : ℤ) := by
    intro p _ hp
    rw [mul_assoc, P.valuation_algebra_map_smul hM hC hp, hM k F P _ _ (pow_ne_zero _ hx) (pow_ne_zero _ hy),
      P.valuation_nat_pow_scales hM hx, P.valuation_nat_pow_scales hM hy, hxm, h_y_pow_ne_zero]
    push_cast
    ring
  intro p hp
  by_contra kernel_nonzero
  have nonempty_set : ((restrict_2 m n).filter (fun q => e q ≠ 0)).Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨hp, kernel_nonzero⟩⟩
  obtain ⟨p0, h_applied_6, hmax⟩ :=
    ((restrict_2 m n).filter (fun q => e q ≠ 0)).exists_max_image (fun q => m * q.1 + n * q.2) nonempty_set
  obtain ⟨hp0, h_measure_bound⟩ := Finset.mem_filter.mp h_applied_6
  have h_prod_bound : P.upper_tail_sup (-((m * p0.1 + n * p0.2 : ℕ) : ℤ) + 1)
      (∑ q ∈ (restrict_2 m n).erase p0, algebraMap k F (e q) * x ^ q.1 * y ^ q.2) := by
    apply P.valuation_sum_of_each_ge hA
    intro q hq
    obtain ⟨h_mem_erase_2, hq⟩ := Finset.mem_erase.mp hq
    by_cases zero_character_bounded_denominator : e q = 0
    · left
      simp [zero_character_bounded_denominator]
    · right
      rw [add_order_eq_n q hq zero_character_bounded_denominator]
      have hle := hmax q (Finset.mem_filter.mpr ⟨hq, zero_character_bounded_denominator⟩)
      have hne' : m * q.1 + n * q.2 ≠ m * p0.1 + n * p0.2 := fun h => h_mem_erase_2 (hinj q hq p0 hp0 h)
      have hlt : m * q.1 + n * q.2 < m * p0.1 + n * p0.2 := lt_of_le_of_ne hle hne'
      push_cast at hlt ⊢
      omega
  rw [← Finset.add_sum_erase (restrict_2 m n) _ hp0] at he
  have log_bound_2 := eq_neg_of_add_eq_zero_left he
  have independent_on_Z := P.val_neg_valuation_algebraic_properties_3 hM h_prod_bound
  rw [← log_bound_2] at independent_on_Z
  have rational_in_zmultiples_implies_zero : algebraMap k F (e p0) * x ^ p0.1 * y ^ p0.2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr h_measure_bound) (pow_ne_zero _ hx)) (pow_ne_zero _ hy)
  rcases independent_on_Z with h | h
  · exact rational_in_zmultiples_implies_zero h
  · rw [add_order_eq_n p0 hp0 h_measure_bound] at h
    omega

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem derivation_preserves_monomial_vanishing {d : Derivation ℤ k k} {a : Derivation ℤ F F} (hl : good_element_condition_growth_sequence_moments d a) {m n : ℕ}
    {c : ℕ × ℕ → k} {x y : F} (heq : MvPolynomial.aeval ![x, y] (half_module m n c) = 0)
    (hax : a x = 0) (hay : a y = 0) :
    ∑ p ∈ restrict_2 m n, algebraMap k F (d (c p)) * x ^ p.1 * y ^ p.2 = 0 := by
  have house_pow_le_pow_house : ∀ z : F, a z = 0 → ∀ r : ℕ, a (z ^ r) = 0 := by
    intro z hz r
    rw [Derivation.leibniz_pow, hz, smul_zero, smul_zero]
  have h0 : a (MvPolynomial.aeval ![x, y] (half_module m n c)) = 0 := by rw [heq, map_zero]
  simp only [half_module, map_add, map_sum, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C] at h0
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h0
  rw [house_pow_le_pow_house y hay, zero_add] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz, house_pow_le_pow_house x hax, house_pow_le_pow_house y hay, hl]
  simp only [smul_eq_mul]
  ring

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_lifts_and_valuation_bounds
