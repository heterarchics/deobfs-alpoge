import Proofs.matrix_quadratic_forms_2
import Proofs.theta_matrix_transformation
import Proofs.gauss_sum_lattice_scaling

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def power_series_ratio (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (prepend_relation a l ⬝ᵥ Ω *ᵥ prepend_relation a l + 2 * (prepend_relation a l ⬝ᵥ (z + embed_real_to_complex_complex_exponential_fundamentals a.2)))

private theorem theta_series_lattice_equiv (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    twisted_matrix_coefficient M Ω z l = power_series_ratio Ω z (scaled_lattice_vector_matrix_quadratic_forms_2 M l) := by
  rw [twisted_matrix_coefficient, theta_series_term_matrix_quadratic_forms, power_series_ratio, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize scaled_lattice_vector_matrix_quadratic_forms_2 M l = a
  have e : 2 * (prepend_relation a v ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2) = embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 := by
    simp only [dotProduct, prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [basis_expansion_function, ite_true, one_mul, term, ← complex_exp_add_complex_exponential_fundamentals, dotProduct_add]
  congr 1
  linear_combination -e

private theorem theta_series_shift_factor (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    power_series_ratio Ω z (a + energy_vector m) = ex (2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector m).2)) * power_series_ratio Ω z a := by
  rw [power_series_ratio, power_series_ratio, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : prepend_relation (a + energy_vector m) v = prepend_relation a (v + m.1) := funext fun i => by simp [prepend_relation, energy_vector]; ring
  have e₂ : prepend_relation a (v + m.1) ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector m).2 = embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (energy_vector m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, prepend_relation, embed_real_to_complex_complex_exponential_fundamentals, energy_vector, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← complex_exp_two_mul_integer ((v + m.1) ⬝ᵥ m.2), ← complex_exp_add_complex_exponential_fundamentals,
    ← complex_exp_add_complex_exponential_fundamentals, Prod.snd_add, real_to_complex_additive]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem theta_series_symmetric_shift (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : power_series_ratio Ω (z + affine_transform Ω a) b =
    ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1 + 2 • (z + embed_real_to_complex_complex_exponential_fundamentals a.2)))) * ex (-(2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b.2))) * power_series_ratio Ω z (b + a) := by
  rw [power_series_ratio, power_series_ratio, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : prepend_relation (b + a) v = prepend_relation b v + embed_real_to_complex_complex_exponential_fundamentals a.1 := funext fun i => by simp [prepend_relation, embed_real_to_complex_complex_exponential_fundamentals]; ring
  rw [e₁, ← complex_exp_add_complex_exponential_fundamentals, ← complex_exp_add_complex_exponential_fundamentals, Prod.snd_add, real_to_complex_additive]
  simp only [affine_transform, two_smul, mulVec_add, dotProduct_add, add_dotProduct, symmetric_matrix_dot_product_comm_complex_exponential_fundamentals h (embed_real_to_complex_complex_exponential_fundamentals a.1) (prepend_relation b v)]
  congr 1
  ring

private theorem exp_integer_power (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem lattice_embedding_additive (l m : (Fin g → ℤ) × (Fin g → ℤ)) : scaled_lattice_vector_matrix_quadratic_forms_2 M (l + m) = scaled_lattice_vector_matrix_quadratic_forms_2 M l + scaled_lattice_vector_matrix_quadratic_forms_2 M m := by
  ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, mul_add]

theorem theta_series_modular_shift (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    twisted_matrix_coefficient M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * twisted_matrix_coefficient M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : scaled_lattice_vector_matrix_quadratic_forms_2 M (l + (M : ℤ) • m) = scaled_lattice_vector_matrix_quadratic_forms_2 M l + energy_vector m := by
    ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, mul_add, inv_mul_cancel_left₀ h]
  rw [theta_series_lattice_equiv, theta_series_lattice_equiv, e, theta_series_shift_factor, exp_integer_power]
  congr 2
  simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem theta_series_scale_invariance (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    twisted_matrix_coefficient (M * k) Ω z ((k : ℤ) • l) = twisted_matrix_coefficient M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : scaled_lattice_vector_matrix_quadratic_forms_2 (M * k) ((k : ℤ) • l) = scaled_lattice_vector_matrix_quadratic_forms_2 M l := by
    ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [theta_series_lattice_equiv, theta_series_lattice_equiv, e]

theorem theta_series_z_shift_formula (h : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    twisted_matrix_coefficient M Ω (z + affine_transform Ω (scaled_lattice_vector_matrix_quadratic_forms_2 M a)) l =
      ex (-(embed_real_to_complex_complex_exponential_fundamentals (scaled_lattice_vector_matrix_quadratic_forms_2 M a).1 ⬝ᵥ (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_lattice_vector_matrix_quadratic_forms_2 M a).1 + 2 • (z + embed_real_to_complex_complex_exponential_fundamentals (scaled_lattice_vector_matrix_quadratic_forms_2 M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * twisted_matrix_coefficient M Ω z (l + a) := by
  rw [theta_series_lattice_equiv, theta_series_lattice_equiv, lattice_embedding_additive, theta_series_symmetric_shift h.1, exp_integer_power]
  congr 3
  simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem theta_series_n_equals_one (h : symmetric_positive_definite_imaginary Ω) (z : Fin g → ℂ) : evaluation_map_def M 1 Ω z = theta_series_with_shift_gaussian_theta_transformations_3 M Ω z := by
  funext c
  have e : scaled_lattice_vector_matrix_quadratic_forms_2 M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = scaled_base_point c := by
    ext i <;> simp [scaled_lattice_vector_matrix_quadratic_forms_2, energy_vector, scaled_base_point, div_eq_inv_mul]
  rw [evaluation_map_def, twisted_matrix_coefficient, e]
  exact (congrFun (theta_inr_evaluation (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem theta_series_mod_congruence (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    evaluation_map_def (g := g) M n = evaluation_map_def M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [evaluation_map_def, evaluation_map_def, e, theta_series_modular_shift hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (exp_two_over_M_sq_is_primitive_root hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem primitive_root_mod_reduction {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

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

private theorem preserves_character_property_under_scaling (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : connected_decomposition_group_action (Fin g) 2 → connected_decomposition_group_action (Fin g) M}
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

theorem dual_element_existence (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M) (ε : derivation_rank_kernel_structure g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → covering_condition_matrix_quadratic_forms_2 (σ ∘ χ)) ∧ (∀ c, multivariate_power_series_matrix_quadratic_forms M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * multivariate_power_series_matrix_quadratic_forms M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, symmetric_positive_definite_imaginary Ω → evaluation_map_def M n Ω z c = ε c * theta_series_with_shift_gaussian_theta_transformations_3 M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := exp_two_over_M_sq_is_primitive_root hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (scale_lattice_injective hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => preserves_character_property_under_scaling hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, multivariate_power_series_matrix_quadratic_forms, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v boolean_component_weight => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 boolean_component_weight).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, primitive_root_mod_reduction hN hη, primitive_root_mod_reduction hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((scale_lattice_mod_M hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [mod_component_formula, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((scale_lattice_mod_M hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (scale_lattice_mod_M hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [scale_lattice_mod_M]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, mod_component_formula,
          Nat.cast_mul, sub_add_cancel]
    rw [← theta_series_n_equals_one h, evaluation_map_def, evaluation_map_def, e, theta_series_modular_shift hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end matrix_quadratic_forms
