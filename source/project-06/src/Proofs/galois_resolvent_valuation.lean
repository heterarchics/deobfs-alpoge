module

public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

namespace galois_resolvent_and_valuation_bounds

variable {L : Type} [Field L] [NumberField L]

theorem galois_commutes_with_mobius_transforms (γ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : γ (mobius_transforms u y) = mobius_transforms u (γ y) := by
  fin_cases u <;> simp [mobius_transforms]

omit [NumberField L] in
theorem lagrange_resolvent_expansion_galois_resolvent_and_valuation_bounds {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) :
    (branch_data_tuple_constructor π u i k).lift_to_extended_index ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i)) := by
  simp [branch_data.lift_to_extended_index, branch_data_tuple_constructor]

theorem perm_pow_factorial_is_identity_galois_resolvent_and_valuation_bounds {d : ℕ} (π : Equiv.Perm (Fin d)) : π ^ d.factorial = 1 := by
  have h : orderOf π ∣ d.factorial := by
    simpa [Fintype.card_perm, Fintype.card_fin] using orderOf_dvd_card (G := Equiv.Perm (Fin d)) (x := π)
  exact orderOf_dvd_iff_pow_eq_one.1 h

theorem galois_action_on_resolvent_eigenvalue {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3)
    (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : galois_action_condition_algebraic_height_bounds_5 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((branch_data_tuple_constructor π u i k).lift_to_extended_index ζ x) = (branch_data_tuple_constructor π u i k).lift_to_extended_index ζ x := by
  have key : ∀ j ∈ Finset.range d.factorial,
      ζ ^ (k : ℕ) * γ (ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i))) =
        ζ ^ ((j + 1) * (k : ℕ)) * mobius_transforms u (x ((π ^ (j + 1)) i)) := by
    intro j _
    rw [map_mul, map_pow, hγ.1, galois_commutes_with_mobius_transforms, hγ.2, pow_succ', Equiv.Perm.mul_apply]
    ring
  have h1 := Finset.sum_range_succ' (fun j => ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i))) d.factorial
  have h2 := Finset.sum_range_succ (fun j => ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i))) d.factorial
  have hN : ζ ^ (d.factorial * (k : ℕ)) * mobius_transforms u (x ((π ^ d.factorial) i)) =
      ζ ^ (0 * (k : ℕ)) * mobius_transforms u (x ((π ^ 0) i)) := by
    rw [perm_pow_factorial_is_identity_galois_resolvent_and_valuation_bounds, pow_mul, hζ.pow_eq_one]
    simp
  beta_reduce at h1 h2
  rw [hN] at h2
  rw [lagrange_resolvent_expansion_galois_resolvent_and_valuation_bounds, map_sum, Finset.mul_sum, Finset.sum_congr rfl key]
  exact add_right_cancel (h1.symm.trans h2)

theorem valuation_of_root_of_unity_le_one_galois_resolvent_and_valuation_bounds (w : pair_type_of_A_F L) {ξ : L} {n : ℕ} (hn : 0 < n) (h : ξ ^ n = 1) :
    w.valuation L ξ ≤ 1 := by
  by_contra hc
  have hlt : 1 < w.valuation L ξ ^ n := one_lt_pow₀ (not_le.1 hc) hn.ne'
  rw [← map_pow, h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem valuation_of_p_and_1728_at_special_place {w : pair_type_of_A_F L} {q n : ℕ} (hw : Over w q) (hn : ¬ q ∣ n) :
    w.valuation L (n : L) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro hmem
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hw.1).2 hn)
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← map_one (Int.castRingHom (𝓞 L)), ← hab]
  simpa using add_mem (Ideal.mul_mem_left _ (a : 𝓞 L) hw.2) (Ideal.mul_mem_left _ (b : 𝓞 L) hmem)

theorem valuation_of_one_minus_root_of_unity_galois_resolvent_and_valuation_bounds {w : pair_type_of_A_F L} {q n : ℕ} (hw : Over w q) (hn : ¬ q ∣ n) {ξ : L}
    (h_xi_pow_eq_one : ξ ^ n = 1) (hξ : ξ ≠ 1) : w.valuation L (1 - ξ) = 1 := by
  have quadratic_form_real_part_nonnegativity : 0 < n := Nat.pos_of_ne_zero fun h => hn (h ▸ dvd_zero q)
  have h_val_bound_4 := valuation_of_root_of_unity_le_one_galois_resolvent_and_valuation_bounds w quadratic_form_real_part_nonnegativity h_xi_pow_eq_one
  have hle : w.valuation L (1 - ξ) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (by simp) h_val_bound_4)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have house_pow_le_pow_house : ∀ j : ℕ, w.valuation L (1 - ξ ^ j) < 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have he : 1 - ξ ^ (j + 1) = (1 - ξ ^ j) + ξ ^ j * (1 - ξ) := by ring
      rw [he]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ih ?_)
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' h_val_bound_4 j)) hlt
  have h_geom_sum : ∑ j ∈ Finset.range n, ξ ^ j = 0 := by
    rw [geom_sum_eq hξ, h_xi_pow_eq_one, sub_self, zero_div]
  have hsum : (n : L) = ∑ j ∈ Finset.range n, (1 - ξ ^ j) := by
    rw [Finset.sum_sub_distrib, h_geom_sum]
    simp
  have hlt' : w.valuation L (n : L) < 1 := by
    rw [hsum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => house_pow_le_pow_house j
  rw [valuation_of_p_and_1728_at_special_place hw hn] at hlt'
  exact lt_irrefl _ hlt'

theorem fixed_point_under_zpowers {γ h : L ≃ₐ[ℚ] L} {y : L} (hy : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hmem : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := by
    rw [MulAction.mem_stabilizer_iff]
    exact hy
  exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpowers_le.2 hmem hh)

theorem valuation_lt_one_implies_positive_val (w : pair_type_of_A_F L) {y : L} (hy : y ≠ 0) (h : w.valuation L y < 1) : 0 < analytic_order w y := by
  have he := WithZero.exp_log ((Valuation.ne_zero_iff (w.valuation L)).2 hy)
  unfold analytic_order
  rw [← he, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  omega

theorem lower_bound_on_resolvent_measure_galois_resolvent_and_valuation_bounds (h_intro_var_27 : subalgebra_extension_existence.galois_invariant_element_is_integer) [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L) (w : pair_type_of_A_F L)
    (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ)
    (hζ : IsPrimitiveRoot ζ d.factorial) (hγ : galois_action_condition_algebraic_height_bounds_5 ζ x γ π) (hw : Over w q) (h_q_in_omega_set : d < q)
    (hgen : maximal_galois_element w γ) (hk : (k : ℕ) ≠ 0) (he : 0 < e)
    (hfix : ∀ j : ℕ, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i))
    (hypothesis_name : ∀ j : ℕ, w.valuation L (mobius_transforms u (x ((π ^ j) i))) ≤ 1)
    (hB0 : (branch_data_tuple_constructor π u i k).lift_to_extended_index ζ x ≠ 0) :
    1 / (e : ℝ) ≤ normalized_valuation_ratio_core_diophantine_approximation w q ((branch_data_tuple_constructor π u i k).lift_to_extended_index ζ x) := by
  set B := (branch_data_tuple_constructor π u i k).lift_to_extended_index ζ x with hB
  have hE : ζ ^ (k : ℕ) * γ B = B := galois_action_on_resolvent_eigenvalue ζ x γ π u i k hζ hγ
  have h_log_le_transfer : ¬ q ∣ d.factorial := fun h => absurd ((Nat.Prime.dvd_factorial hw.1).1 h) (not_le.2 h_q_in_omega_set)
  have hζ1 : w.valuation L ζ ≤ 1 := valuation_of_root_of_unity_le_one_galois_resolvent_and_valuation_bounds w d.factorial_pos hζ.pow_eq_one
  have hB1 : w.valuation L B ≤ 1 := by
    rw [hB, lagrange_resolvent_expansion_galois_resolvent_and_valuation_bounds]
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (pow_le_one' hζ1 _) (hypothesis_name j)
  have hξ : ζ ^ (k : ℕ) ≠ 1 := fun h =>
    hk (Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd _).1 h) k.isLt)
  have h_xi_pow_eq_one : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuation_of_one_minus_root_of_unity_galois_resolvent_and_valuation_bounds hw h_log_le_transfer h_xi_pow_eq_one hξ
  have hlt : w.valuation L B < 1 := by
    have fiber_product_construction : (1 - ζ ^ (k : ℕ)) * B = ζ ^ (k : ℕ) * (γ B - B) := by linear_combination -hE
    have h := congrArg (w.valuation L) fiber_product_construction
    rw [map_mul, map_mul, hunit, one_mul] at h
    rw [h]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' hζ1 _))
      (hgen.1 B hB1)
  have h_exp_arg_eq_zeta : (γ ^ e) ζ = ζ := fixed_point_under_zpowers hγ.1 (Subgroup.npow_mem_zpowers γ e)
  have hBe : (γ ^ e) B = B := by
    rw [hB, lagrange_resolvent_expansion_galois_resolvent_and_valuation_bounds, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, h_exp_arg_eq_zeta, galois_commutes_with_mobius_transforms, hfix j]
  have house_pow_le_pow_house : ∀ n : ℕ, (ζ ^ (k : ℕ)) ^ n * (γ ^ n) B = B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := congrArg γ ih
      rw [map_mul, map_pow, map_pow, hγ.1] at h
      rw [show γ ^ (n + 1) = γ * γ ^ n from pow_succ' γ n, AlgEquiv.mul_apply]
      calc (ζ ^ (k : ℕ)) ^ (n + 1) * γ ((γ ^ n) B) = ζ ^ (k : ℕ) * ((ζ ^ (k : ℕ)) ^ n * γ ((γ ^ n) B)) := by
            ring
        _ = B := by rw [h, hE]
  have hce : (ζ ^ (k : ℕ)) ^ e = 1 := by
    have h0 : ((ζ ^ (k : ℕ)) ^ e - 1) * B = 0 := by
      have := house_pow_le_pow_house e
      rw [hBe] at this
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hB0)
  have h_fixed_power : γ (B ^ e) = B ^ e := by
    calc γ (B ^ e) = (ζ ^ (k : ℕ)) ^ e * (γ B) ^ e := by rw [hce, one_mul, map_pow]
      _ = B ^ e := by rw [← mul_pow, hE]
  obtain ⟨n, hn⟩ := h_intro_var_27 L w q (B ^ e) hw fun h hh => fixed_point_under_zpowers h_fixed_power (hgen.2 h hh)
  have prime_spec_base_iff : normalized_valuation_ratio_core_diophantine_approximation w q (B ^ e) = e * normalized_valuation_ratio_core_diophantine_approximation w q B := by
    unfold normalized_valuation_ratio_core_diophantine_approximation analytic_order
    simp only [map_pow, WithZero.log_pow, nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    ring
  have ratio_pos_2 : 0 < normalized_valuation_ratio_core_diophantine_approximation w q B := by
    have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hw.1.ne_zero
    have integral_valued_implies_bounded_denominator : w.valuation L (q : L) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 L) L) q]
      exact (w.valuation_lt_one_iff_mem _).2 hw.2
    exact div_pos (Int.cast_pos.2 (valuation_lt_one_implies_positive_val w hB0 hlt))
      (Int.cast_pos.2 (valuation_lt_one_implies_positive_val w zero_character_bounded_denominator integral_valued_implies_bounded_denominator))
  have coroot_commutes_with_other_e : (0 : ℝ) < e := Nat.cast_pos.2 he
  have hnpos : (0 : ℝ) < n := by rw [← hn, prime_spec_base_iff]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Int.cast_pos.1 hnpos : 0 < n)
  rw [div_le_iff₀ coroot_commutes_with_other_e]
  linarith [hn, prime_spec_base_iff]

end galois_resolvent_and_valuation_bounds

open galois_resolvent_and_valuation_bounds

theorem main_result_eigenvalue_valuation_bound : eigenvalue_valuation_bound := by
  intro h_intro_var_27 L _ _ _ d ζ x w q γ π u i k e hζ hγ
  exact ⟨galois_action_on_resolvent_eigenvalue ζ x γ π u i k hζ hγ, fun hw h_q_in_omega_set hgen hk he hfix hypothesis_name hB0 =>
    lower_bound_on_resolvent_measure_galois_resolvent_and_valuation_bounds h_intro_var_27 ζ x w q γ π u i k e hζ hγ hw h_q_in_omega_set hgen hk he hfix hypothesis_name hB0⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
