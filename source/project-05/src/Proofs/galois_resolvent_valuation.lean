module
public import Proofs.galois_height_averaging

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open bounded_height_framework.height_bound_implications.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem commute_galois_with_map (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (mobius_transforms u y) = mobius_transforms u (σ y) := by
  fin_cases u <;> simp [mobius_transforms]

theorem fixed_point_under_powers {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem sum_shift_by_periodic {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem resolvent_expansion {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (branch_data_tuple_constructor π u i k).pair_def ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i)) := by
  simp [branch_data_tuple_constructor, branch_data.pair_def]

theorem resolvent_galois_eigenvalue {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : galois_action_condition_algebraic_height_bounds_5 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((branch_data_tuple_constructor π u i k).pair_def ζ x) = (branch_data_tuple_constructor π u i k).pair_def ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * mobius_transforms u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [resolvent_expansion, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (sum_shift_by_periodic _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, commute_galois_with_map, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem valuation_of_root_of_unity_is_one_algebraic_height_bounds_5 (w : well_typed_assignment L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem valuation_lt_one_iff_ideal_membership (w : well_typed_assignment L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem coprime_element_not_small_valuation (w : well_typed_assignment L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (valuation_lt_one_iff_ideal_membership w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem valuation_of_one_minus_root_of_unity_algebraic_height_bounds_5 (w : well_typed_assignment L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (valuation_bound_submodule_2 : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (omega_bound : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have boolean_component_weight : w.valuation L ω = 1 := valuation_of_root_of_unity_is_one_algebraic_height_bounds_5 w valuation_bound_submodule_2 hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) boolean_component_weight.le)
  by_contra kernel_nonzero
  have hlt := lt_of_le_of_ne hle kernel_nonzero
  apply coprime_element_not_small_valuation w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq omega_bound, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, boolean_component_weight, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem positive_valuation_function_positive {w : well_typed_assignment L} {y : L} (hy : y ≠ 0) (boolean_component_weight : w.valuation L y < 1) : 0 < to_fin_conversion w y := by
  unfold to_fin_conversion
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at boolean_component_weight
  omega

theorem q_valuation_function_positive {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (boolean_component_weight : w.valuation L y < 1) :
    0 < normalized_valuation_ratio_core_diophantine_approximation w q y := by
  unfold normalized_valuation_ratio_core_diophantine_approximation
  have zero_character_bounded_denominator : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (valuation_lt_one_iff_ideal_membership w q).mpr hq.2
  exact div_pos (by exact_mod_cast positive_valuation_function_positive hy boolean_component_weight) (by exact_mod_cast positive_valuation_function_positive zero_character_bounded_denominator hqv)

theorem valuation_function_multiplicative_power (w : well_typed_assignment L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : normalized_valuation_ratio_core_diophantine_approximation w q (y ^ n) = n * normalized_valuation_ratio_core_diophantine_approximation w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold normalized_valuation_ratio_core_diophantine_approximation to_fin_conversion
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem eigenvalue_valuation_bound_result : eigenvalue_valuation_bound := by
  intro h_intro_var_31 L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨resolvent_galois_eigenvalue u i k hζ hact, fun hq h_q_in_omega_set hγ hk he hfix hint kernel_nonzero => ?_⟩
  set ξ := (branch_data_tuple_constructor π u i k).pair_def ζ x with hξ
  have eigenvalue_lower_bound : ζ ^ (k : ℕ) * γ ξ = ξ := resolvent_galois_eigenvalue u i k hζ hact
  have valuation_bound_submodule_2 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have valuation_is_one : w.valuation L ζ = 1 := valuation_of_root_of_unity_is_one_algebraic_height_bounds_5 w valuation_bound_submodule_2 hζ.pow_eq_one
  have h_val_bound_3 : w.valuation L ξ ≤ 1 := by
    rw [hξ, resolvent_expansion]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, valuation_is_one, one_pow, one_mul]
    exact hint j
  have h_weight_bound_12 : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have h_root_power : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := valuation_of_one_minus_root_of_unity_algebraic_height_bounds_5 w hq hcop valuation_bound_submodule_2 h_root_power h_weight_bound_12
  have h_val_lt_one_14 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ h_val_bound_3
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -eigenvalue_lower_bound
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, valuation_is_one, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have h_pow_in_k : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have gamma_pow_fixes : (γ ^ e) ξ = ξ := by
    rw [hξ, resolvent_expansion, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, fixed_point_under_powers hact.1 (h_pow_in_k e), commute_galois_with_map, hfix j]
  have tower_growth_result : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have zeta_norm_one : (γ ^ n) ζ = ζ := fixed_point_under_powers hact.1 (h_pow_in_k n)
      have h := congrArg (γ ^ n) eigenvalue_lower_bound
      rw [map_mul, map_pow, zeta_norm_one] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have zeta_pow_eq_one : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := tower_growth_result e
    rw [gamma_pow_fixes] at h
    exact mul_right_cancel₀ kernel_nonzero (h.trans (one_mul ξ).symm)
  have h_gamma_fixes : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) eigenvalue_lower_bound
    rw [mul_pow, ← pow_mul, zeta_pow_eq_one, one_mul] at h
    rw [map_pow]
    exact h
  have h_lies_over_height_one : ∀ h, valuation_approximately_fixed w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    fixed_point_under_powers h_gamma_fixes (hγ.2 h hh)
  obtain ⟨n, hn⟩ := h_intro_var_31 L w q (ξ ^ e) hq h_lies_over_height_one
  rw [valuation_function_multiplicative_power w q kernel_nonzero e] at hn
  have hpos := q_valuation_function_positive hq kernel_nonzero h_val_lt_one_14
  have coroot_commutes_with_other_e : (0 : ℝ) < e := by exact_mod_cast he
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast quadratic_form_real_part_nonnegativity
    omega
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ coroot_commutes_with_other_e]
  linarith

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
