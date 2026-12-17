import Proofs.quadratic_form_vanishing
import Proofs.lattice_congruence_quadratic

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {g M : ℕ}

theorem mv_power_series_map_commutes {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (ζ : K) (b : derivation_rank_kernel_structure g M) :
    MvPowerSeries.map f (multivariate_power_series_matrix_quadratic_forms M ζ b) = multivariate_power_series_matrix_quadratic_forms M (f ζ) b := by
  ext d
  rw [MvPowerSeries.coeff_map]
  simp only [MvPowerSeries.coeff_apply, multivariate_power_series_matrix_quadratic_forms, map_sum, map_pow]

theorem exp_two_over_M_sq_is_primitive_root (hM : M ≠ 0) : IsPrimitiveRoot (ex (2 / M ^ 2)) (M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM) using 1
  rw [ex]
  push_cast
  ring_nf

private theorem primitive_root_mod_reduction {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN), zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

private def scale_lattice_mod_M (hM : M ≠ 0) (k : ℕ) (c : derivation_rank_kernel_structure g M) : derivation_rank_kernel_structure g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem scale_lattice_injective (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (scale_lattice_mod_M (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem mod_component_formula (hM : M ≠ 0) (k : ℕ) (c : derivation_rank_kernel_structure g M) (i : Fin g) :
    (((scale_lattice_mod_M hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem covering_condition_matrix_quadratic_forms_2.scale_lattice_mod_M (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M}
    (h : covering_condition_matrix_quadratic_forms_2 χ) : covering_condition_matrix_quadratic_forms_2 (scale_lattice_mod_M hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := congruence_zero_iff_lattice.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (mod_component_formula hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [scaled_base_point, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem gauss_sum_ratio_decomposition (hM : M ≠ 0) (h₄ : 4 ∣ M) {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (M ^ 2))
    (hη : IsPrimitiveRoot η (M ^ 2)) : ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ),
      (∀ c, ε c ^ M = 1) ∧ (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → covering_condition_matrix_quadratic_forms_2 (σ ∘ χ)) ∧
        ∀ c, multivariate_power_series_matrix_quadratic_forms M η c = MvPowerSeries.C (ε c) * multivariate_power_series_matrix_quadratic_forms M ζ (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have := NeZero.mk hN
  obtain ⟨k, -, hk, rfl⟩ := hζ.isPrimitiveRoot_iff.1 hη
  have h_degree_bound_29 : k.Coprime M := (Nat.coprime_pow_right_iff two_pos _ _).1 hk
  have hodd : Odd k := Nat.coprime_two_right.1 (h_degree_bound_29.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (scale_lattice_injective hM h_degree_bound_29)),
    fun c => ζ ^ (M * ∑ i, c.1 i * (k * c.2 i / M)), fun c => ?_, fun χ h => h.scale_lattice_mod_M hM hodd, fun c => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, multivariate_power_series_matrix_quadratic_forms, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 boolean_component_weight).2.1)
    rw [← Nat.cast_pow, primitive_root_mod_reduction hN hη, primitive_root_mod_reduction hN hζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ h0]
    have e : (k : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (k * c.2 i / M) : ℕ) +
        ∑ i, v i * ((scale_lattice_mod_M hM k c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (k * c.2 i / M : ℕ) := by
      simp only [mod_component_formula, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (k * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

end matrix_quadratic_forms
