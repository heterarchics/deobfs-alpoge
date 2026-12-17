import Proofs.divisor_valuation_degree_2

noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
open reduced_basis_valuation divisor_valuation_degree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (L : conjecture_bundle_reduced_basis_valuation)
include L

theorem val_mono_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k K} {a b : ℤ} {f : K} (h : P.upper_tail_sup a f) (hb : b ≤ a) : P.upper_tail_sup b f :=
  h.imp id (le_trans hb)

theorem val_add_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k K} {a : ℤ} {f g : K} (h1 : P.upper_tail_sup a f) (h2 : P.upper_tail_sup a g) :
    P.upper_tail_sup a (f + g) := L.multiplicative_to_additive_valuation k K P a f g h1 h2

theorem field_valuation_mul {P : valuation_subring_data_reduced_basis_valuation k K} {a b : ℤ} {f g : K} (h1 : P.upper_tail_sup a f) (h2 : P.upper_tail_sup b g) :
    P.upper_tail_sup (a + b) (f * g) := by
  by_cases hf : f = 0
  · left; simp [hf]
  by_cases hg : g = 0
  · left; simp [hg]
  rcases h1 with h1 | h1
  · exact absurd h1 hf
  rcases h2 with h2 | h2
  · exact absurd h2 hg
  right; rw [L.valuation_log_index_multiplicative_height_valuation_decompositio k K P f g hf hg]; omega

theorem zero_algebraMap (P : valuation_subring_data_reduced_basis_valuation k K) (c : k) : P.upper_tail_sup 0 (algebraMap k K c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.trivial_on_base k K P c hc]

theorem valuation_bound_natural_zero (P : valuation_subring_data_reduced_basis_valuation k K) (m : ℕ) : P.upper_tail_sup 0 (m : K) := by
  rw [← map_natCast (algebraMap k K) m]; exact zero_algebraMap L P _

theorem val_neg_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k K} {a : ℤ} {f : K} (h : P.upper_tail_sup a f) : P.upper_tail_sup a (-f) := by
  have h1 : P.upper_tail_sup 0 (algebraMap k K (-1)) := zero_algebraMap L P (-1)
  have := field_valuation_mul L h1 h
  rw [map_neg, map_one, neg_one_mul, zero_add] at this
  exact this

theorem val_sub_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k K} {a : ℤ} {f g : K} (h1 : P.upper_tail_sup a f) (h2 : P.upper_tail_sup a g) :
    P.upper_tail_sup a (f - g) := by
  rw [sub_eq_add_neg]; exact val_add_valuation_algebraic_properties_3 L h1 (val_neg_valuation_algebraic_properties_3 L h2)

theorem valuation_div_subtracts {P : valuation_subring_data_reduced_basis_valuation k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.to_fin_conversion (f / g) = P.to_fin_conversion f - P.to_fin_conversion g := by
  rw [div_eq_mul_inv, L.valuation_log_index_multiplicative_height_valuation_decompositio k K P f g⁻¹ hf (inv_ne_zero hg), valuation_inv_negates L hg]; ring

theorem valuation_nat_pow_scales {P : valuation_subring_data_reduced_basis_valuation k K} {f : K} (hf : f ≠ 0) (m : ℕ) : P.to_fin_conversion (f ^ m) = m * P.to_fin_conversion f := by
  induction m with
  | zero =>
    have := L.trivial_on_base k K P 1 one_ne_zero
    rw [map_one] at this; simp [this]
  | succ m ih =>
    rw [pow_succ, L.valuation_log_index_multiplicative_height_valuation_decompositio k K P _ _ (pow_ne_zero _ hf) hf, ih]; push_cast; ring

theorem valuation_le_iff_valuation_bounds_and_frames {P : valuation_subring_data_reduced_basis_valuation k K} {a : ℤ} {f : K} (hf : f ≠ 0) : P.upper_tail_sup a f ↔ a ≤ P.to_fin_conversion f := by
  constructor
  · rintro (h | h)
    · exact absurd h hf
    · exact h
  · exact Or.inr

theorem nonzero_valued_implies_nonzero_argument {P : valuation_subring_data_reduced_basis_valuation k K} {z : K} (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  rintro rfl; rw [valuation_alt_zero_maps_to_zero] at hz; exact absurd hz (by norm_num)

theorem unit_not_scalar {P : valuation_subring_data_reduced_basis_valuation k K} {z : K} (hz : P.to_fin_conversion z = 1) :
    ∀ c : k, z ≠ algebraMap k K c := by
  rintro c rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, valuation_alt_zero_maps_to_zero] at hz; exact absurd hz (by norm_num)
  · rw [L.trivial_on_base k K P c hc] at hz; exact absurd hz (by norm_num)

theorem div_by_t_stays_in_ring {P : valuation_subring_data_reduced_basis_valuation k K} {z : K} (hz : P.to_fin_conversion z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : P.upper_tail_sup 0 f) : P.upper_tail_sup 0 (D f) := by
  let a : Derivation ℤ K K := D.restrictScalars ℤ
  have hc : ∀ c : k, a (algebraMap k K c) = algebraMap k K ((0 : Derivation ℤ k k) c) := by
    intro c; simp [a]
  have h := (L.h_derivation_coeff_formula k K P z a 0 hz hc).1
  have coordinate_satisfies_H : a z ∈ P.R := by
    show D z ∈ P.R
    rw [hD]; exact P.R.one_mem
  have := h.mpr coordinate_satisfies_H f ((L.valuation_ring_char k K P f).mpr hf)
  exact (L.valuation_ring_char k K P _).mp this

theorem derivation_valuation_bound_valuation_bounds_and_frames {P : valuation_subring_data_reduced_basis_valuation k K} {z : K} (hz : P.to_fin_conversion z = 1) (D : Derivation k K K) (hD : D z = 1)
    {f : K} (hf : f ≠ 0) : P.upper_tail_sup (P.to_fin_conversion f - 1) (D f) := by
  have norm_nonneg_z := nonzero_valued_implies_nonzero_argument L hz
  rcases le_or_gt 0 (P.to_fin_conversion f) with hn | hn
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.to_fin_conversion f = m := ⟨(P.to_fin_conversion f).toNat, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      exact val_mono_valuation_algebraic_properties_3 L (div_by_t_stays_in_ring L hz D hD (Or.inr (by omega))) (by omega)
    have hu : P.upper_tail_sup 0 (f / z ^ m) := by
      right; rw [valuation_div_subtracts L hf (pow_ne_zero _ norm_nonneg_z), valuation_nat_pow_scales L norm_nonneg_z, hz, hm]; simp
    have hfu : f = f / z ^ m * z ^ m := by field_simp
    have hDf : D f = f / z ^ m * (m * z ^ (m - 1)) + z ^ m * D (f / z ^ m) := by
      conv_lhs => rw [hfu]
      rw [Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one]
    rw [hDf]
    apply val_add_valuation_algebraic_properties_3 L
    · have h1 := field_valuation_mul L hu (field_valuation_mul L (valuation_bound_natural_zero L P m) (Or.inr (by
        rw [valuation_nat_pow_scales L norm_nonneg_z, hz, mul_one]) : P.upper_tail_sup ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact val_mono_valuation_algebraic_properties_3 L h1 (by omega)
    · have h2 := field_valuation_mul L (Or.inr (by rw [valuation_nat_pow_scales L norm_nonneg_z, hz, mul_one]) : P.upper_tail_sup (m : ℤ) (z ^ m))
        (div_by_t_stays_in_ring L hz D hD hu)
      exact val_mono_valuation_algebraic_properties_3 L h2 (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, P.to_fin_conversion f = -m := ⟨(-P.to_fin_conversion f).toNat, by omega⟩
    have hm1 : 1 ≤ m := by omega
    have hu : P.upper_tail_sup 0 (f * z ^ m) := by
      right; rw [L.valuation_log_index_multiplicative_height_valuation_decompositio k K P _ _ hf (pow_ne_zero _ norm_nonneg_z), valuation_nat_pow_scales L norm_nonneg_z, hz, hm]; simp
    have hlb := D.leibniz f (z ^ m)
    rw [Derivation.leibniz_pow] at hlb
    simp only [smul_eq_mul, nsmul_eq_mul, hD, mul_one] at hlb
    have h_fixed_point : z ^ m * D f = D (f * z ^ m) - f * (m * z ^ (m - 1)) := by rw [hlb]; ring
    have h1 : P.upper_tail_sup (-1) (z ^ m * D f) := by
      rw [h_fixed_point]
      apply val_sub_valuation_algebraic_properties_3 L (val_mono_valuation_algebraic_properties_3 L (div_by_t_stays_in_ring L hz D hD hu) (by norm_num))
      have := field_valuation_mul L (Or.inr (le_of_eq hm.symm) : P.upper_tail_sup (-(m : ℤ)) f)
        (field_valuation_mul L (valuation_bound_natural_zero L P m) (Or.inr (by
        rw [valuation_nat_pow_scales L norm_nonneg_z, hz, mul_one]) : P.upper_tail_sup ((m - 1 : ℕ) : ℤ) (z ^ (m - 1))))
      exact val_mono_valuation_algebraic_properties_3 L this (by omega)
    have h2 : P.upper_tail_sup (-(m : ℤ)) (z ^ m)⁻¹ := by
      right; rw [valuation_inv_negates L (pow_ne_zero _ norm_nonneg_z), valuation_nat_pow_scales L norm_nonneg_z, hz]; simp
    have := field_valuation_mul L h1 h2
    rw [mul_comm (z ^ m) (D f), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ norm_nonneg_z), mul_one] at this
    exact val_mono_valuation_algebraic_properties_3 L this (by omega)

end bounded_height_framework.algebraic_independence_bounding.valuation_bounds_and_frames
