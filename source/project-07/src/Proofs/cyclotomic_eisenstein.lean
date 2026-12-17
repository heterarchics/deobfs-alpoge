module
public import Proofs.eisenstein_power_series_2

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime]

private theorem zeta_is_primitive_root_mod_p : IsPrimitiveRoot (std_add_char_zmod p) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h := ZMod.stdAddChar_coe (N := p) 1
  simp only [Int.cast_one] at h
  rw [std_add_char_zmod, h]
  convert Complex.isPrimitiveRoot_exp p hp using 2
  ring

private theorem e_in_ring_of_integers_mod_p : std_add_char_zmod p ∈ cyclotomic_subring p := by
  unfold cyclotomic_subring std_add_char_zmod
  exact Subring.subset_closure rfl

private theorem any_primitive_root_in_ring {μ : ℂ} (hμ : IsPrimitiveRoot μ p) :
    μ ∈ cyclotomic_subring p := by
  obtain ⟨i, -, rfl⟩ := zeta_is_primitive_root_mod_p.eq_pow_of_pow_eq_one hμ.pow_eq_one
  exact Subring.pow_mem _ e_in_ring_of_integers_mod_p i

private theorem inverse_power_of_e_in_ring (m : ℕ) : (std_add_char_zmod p ^ m)⁻¹ ∈ cyclotomic_subring p := by
  have hle : m ≤ p * m := Nat.le_mul_of_pos_left m (Fact.out : p.Prime).pos
  rw [inv_eq_of_mul_eq_one_right (b := std_add_char_zmod p ^ (p * m - m))]
  · exact Subring.pow_mem _ e_in_ring_of_integers_mod_p _
  · rw [pow_mul_pow_sub _ hle, pow_mul, zeta_is_primitive_root_mod_p.pow_eq_one, one_pow]

private theorem inverse_power_of_e_primitive_root {v : Fin 2 → ZMod p} (boolean_component_weight : v ≠ 0) (h1 : (v 1).val = 0) :
    IsPrimitiveRoot (std_add_char_zmod p ^ (v 0).val)⁻¹ p := by
  have hp := (Fact.out : p.Prime)
  have h0 : v 0 ≠ 0 := by
    intro h0
    apply boolean_component_weight
    funext i
    fin_cases i
    · simpa using h0
    · simpa using (ZMod.val_eq_zero _).1 h1
  have hm : (v 0).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have hcop : (v 0).val.Coprime p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    fun hd => hm (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)))
  exact (zeta_is_primitive_root_mod_p.pow_of_coprime _ hcop).inv

private theorem p_times_eisenstein_series_term_in_ring {w : ℂ} (hw : IsPrimitiveRoot w p) (hp2 : p ≠ 2) :
    (p : ℂ) * (w / (1 - w) ^ 2) ∈ cyclotomic_subring p := by
  have hp := (Fact.out : p.Prime)
  have hpos := hp.pos
  have hw1 : 1 - w ≠ 0 := sub_ne_zero.2 (hw.ne_one hp.one_lt).symm
  have exists_lift_with_decomposition : IsPrimitiveRoot (w ^ 2) p :=
    hw.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have kernel_nonzero : w ^ 2 ≠ w := by
    intro h
    exact hw.ne_one hp.one_lt (mul_left_cancel₀ (hw.ne_zero hp.ne_zero) (by rw [← sq, h, mul_one]))
  have H_product_rule : ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) = p := by
    have h := Polynomial.eval_one_cyclotomic_prime (R := ℂ) (p := p)
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hw] at h
    simpa [Polynomial.eval_prod] using h
  have w_in_s : w ∈ primitiveRoots p ℂ := (mem_primitiveRoots hpos).2 hw
  have w_sq_in_erased_set : w ^ 2 ∈ (primitiveRoots p ℂ).erase w :=
    Finset.mem_erase.2 ⟨kernel_nonzero, (mem_primitiveRoots hpos).2 exists_lift_with_decomposition⟩
  have hsplit : (p : ℂ) = (1 - w) * ((1 - w ^ 2) *
      ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ)) := by
    rw [← H_product_rule, ← Finset.mul_prod_erase (primitiveRoots p ℂ) (fun μ => 1 - μ) w_in_s,
      ← Finset.mul_prod_erase ((primitiveRoots p ℂ).erase w) (fun μ => 1 - μ) w_sq_in_erased_set]
  have heq : (p : ℂ) * (w / (1 - w) ^ 2) =
      w * (1 + w) * ∏ μ ∈ ((primitiveRoots p ℂ).erase w).erase (w ^ 2), (1 - μ) := by
    rw [hsplit]
    field_simp
    ring
  rw [heq]
  refine Subring.mul_mem _ (Subring.mul_mem _ (any_primitive_root_in_ring hw)
    (Subring.add_mem _ (Subring.one_mem _) (any_primitive_root_in_ring hw))) ?_
  refine Subring.prod_mem _ fun μ hμ => Subring.sub_mem _ (Subring.one_mem _) ?_
  exact any_primitive_root_in_ring
    ((mem_primitiveRoots hpos).1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hμ)))

private theorem two_p_times_eisenstein_term_in_ring {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (2 * p : ℂ) * (w / (1 - w) ^ 2) ∈ cyclotomic_subring p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : (2 * ((2 : ℕ) : ℂ)) * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [mul_assoc]
    exact Subring.mul_mem _ (by exact_mod_cast natCast_mem (cyclotomic_subring p) 2)
      (p_times_eisenstein_series_term_in_ring hw hp2)

private theorem p_squared_times_eisenstein_term_in_ring {w : ℂ} (hw : IsPrimitiveRoot w p) :
    (p : ℂ) ^ 2 * (w / (1 - w) ^ 2) ∈ cyclotomic_subring p := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [hw.eq_neg_one_of_two_right]
    have e : ((2 : ℕ) : ℂ) ^ 2 * (-1 / (1 - -1) ^ 2) = -1 := by norm_num
    rw [e]
    exact Subring.neg_mem _ (Subring.one_mem _)
  · rw [sq, mul_assoc]
    exact Subring.mul_mem _ (natCast_mem (cyclotomic_subring p) p) (p_times_eisenstein_series_term_in_ring hw hp2)

omit [Fact p.Prime] in
private theorem coeff_of_eisenstein_series_minus_correction_in_subring {R : Subring ℂ} (a N : ℕ) {w : ℂ} (hw : w ∈ R)
    (hw' : w⁻¹ ∈ R) :
    PowerSeries.coeff N (Eisenstein_like_power_series p a w) -
      (if N = 0 then 1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) else 0) ∈ R := by
  simp only [Eisenstein_like_power_series, PowerSeries.coeff_mk]
  rw [add_assoc, add_sub_cancel_left]
  refine R.add_mem ?_ (R.sum_mem fun n _ => R.sum_mem fun k _ => R.mul_mem (natCast_mem R k) ?_)
  · split_ifs
    · exact R.mul_mem (natCast_mem R _) (R.pow_mem hw _)
    · exact R.zero_mem
  · have h2 : (2 : ℂ) ∈ R := by exact_mod_cast natCast_mem R 2
    refine R.sub_mem (R.add_mem ?_ ?_) ?_ <;> split_ifs <;>
      first | exact R.pow_mem hw _ | exact R.pow_mem hw' _ | exact h2 | exact R.zero_mem

private theorem double_inverse_power_of_e_in_ring (m : ℕ) : (std_add_char_zmod p ^ m)⁻¹⁻¹ ∈ cyclotomic_subring p := by
  rw [inv_inv]
  exact Subring.pow_mem _ e_in_ring_of_integers_mod_p _

private theorem mul_decomp_in_subring {R : Subring ℂ} {k x c : ℂ} (hk : k ∈ R) (hx : x - c ∈ R)
    (hc : k * c ∈ R) : k * x ∈ R := by
  have e : k * x = k * (x - c) + k * c := by ring
  rw [e]
  exact R.add_mem (R.mul_mem hk hx) hc

theorem twelve_p_times_coeff_in_ring (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (boolean_component_weight : v ≠ 0)
    (N : ℕ) : (12 * p : ℂ) * PowerSeries.coeff N (power_series_from_ZMod_vec p v) ∈ cyclotomic_subring p := by
  unfold power_series_from_ZMod_vec
  have hk : (12 * p : ℂ) ∈ cyclotomic_subring p := by
    exact_mod_cast natCast_mem (cyclotomic_subring p) (12 * p)
  refine mul_decomp_in_subring hk
    (coeff_of_eisenstein_series_minus_correction_in_subring (v 1).val N (inverse_power_of_e_in_ring (v 0).val) (double_inverse_power_of_e_in_ring (v 0).val)) ?_
  split_ifs with hN ha
  · have e : (12 * p : ℂ) * (1 / 12 + (std_add_char_zmod p ^ (v 0).val)⁻¹ /
        (1 - (std_add_char_zmod p ^ (v 0).val)⁻¹) ^ 2) = p + 6 * ((2 * p : ℂ) *
        ((std_add_char_zmod p ^ (v 0).val)⁻¹ / (1 - (std_add_char_zmod p ^ (v 0).val)⁻¹) ^ 2)) := by ring
    rw [e]
    exact Subring.add_mem _ (natCast_mem (cyclotomic_subring p) p) (Subring.mul_mem _
      (by exact_mod_cast natCast_mem (cyclotomic_subring p) 6)
      (two_p_times_eisenstein_term_in_ring (inverse_power_of_e_primitive_root boolean_component_weight ha)))
  · have e : (12 * p : ℂ) * (1 / 12 + 0) = p := by ring
    rw [e]
    exact natCast_mem (cyclotomic_subring p) p
  · rw [mul_zero]
    exact Subring.zero_mem _

private theorem k_times_coeff_difference_in_ring {k : ℂ} (hk : k ∈ cyclotomic_subring p)
    (degree_bound_eq_2 : ∀ w : ℂ, IsPrimitiveRoot w p → k * (w / (1 - w) ^ 2) ∈ cyclotomic_subring p)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (N : ℕ) :
    k * PowerSeries.coeff N (power_series_from_ZMod_vec p a - power_series_from_ZMod_vec p b) ∈ cyclotomic_subring p := by
  have key : ∀ v : Fin 2 → ZMod p, v ≠ 0 → k * (PowerSeries.coeff N (power_series_from_ZMod_vec p v) -
      (if N = 0 then 1 / 12 else 0)) ∈ cyclotomic_subring p := by
    intro v boolean_component_weight
    unfold power_series_from_ZMod_vec
    have e : k * (PowerSeries.coeff N (Eisenstein_like_power_series p (v 1).val (std_add_char_zmod p ^ (v 0).val)⁻¹) -
        (if N = 0 then 1 / 12 else 0)) =
        k * (PowerSeries.coeff N (Eisenstein_like_power_series p (v 1).val (std_add_char_zmod p ^ (v 0).val)⁻¹) -
          (if N = 0 then 1 / 12 + (if (v 1).val = 0 then (std_add_char_zmod p ^ (v 0).val)⁻¹ /
            (1 - (std_add_char_zmod p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0)) +
        k * ((if N = 0 then 1 / 12 + (if (v 1).val = 0 then (std_add_char_zmod p ^ (v 0).val)⁻¹ /
            (1 - (std_add_char_zmod p ^ (v 0).val)⁻¹) ^ 2 else 0) else 0) -
          (if N = 0 then 1 / 12 else 0)) := by ring
    rw [e]
    refine Subring.add_mem _ (Subring.mul_mem _ hk
      (coeff_of_eisenstein_series_minus_correction_in_subring (v 1).val N (inverse_power_of_e_in_ring (v 0).val) (double_inverse_power_of_e_in_ring (v 0).val))) ?_
    split_ifs with hN h1
    · rw [add_sub_cancel_left]
      exact degree_bound_eq_2 _ (inverse_power_of_e_primitive_root boolean_component_weight h1)
    · rw [add_zero, sub_self, mul_zero]
      exact Subring.zero_mem _
    · rw [sub_self, mul_zero]
      exact Subring.zero_mem _
  have e : k * PowerSeries.coeff N (power_series_from_ZMod_vec p a - power_series_from_ZMod_vec p b) =
      k * (PowerSeries.coeff N (power_series_from_ZMod_vec p a) - (if N = 0 then 1 / 12 else 0)) -
        k * (PowerSeries.coeff N (power_series_from_ZMod_vec p b) - (if N = 0 then 1 / 12 else 0)) := by
    rw [map_sub]
    ring
  rw [e]
  exact Subring.sub_mem _ (key a ha) (key b hb)

theorem p_squared_times_coeff_difference_in_ring (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (N : ℕ) :
    (p : ℂ) ^ 2 * PowerSeries.coeff N (power_series_from_ZMod_vec p a - power_series_from_ZMod_vec p b) ∈
      cyclotomic_subring p :=
  k_times_coeff_difference_in_ring (Subring.pow_mem _ (natCast_mem (cyclotomic_subring p) p) 2)
    (fun _ hw => p_squared_times_eisenstein_term_in_ring hw) a b ha hb N

end valuation_height_bounds_4
