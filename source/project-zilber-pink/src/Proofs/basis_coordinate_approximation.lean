module
public import Proofs.field_sieve_separation
public import Proofs.field_theta_lift_decomposition

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.basis_coordinate_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem repr_component_eq_val {D O : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O) {q : ℕ}
    (x : uniform_ball D q) (i : D) : b.repr (inv_apply_2 b x) i = ((x i).val : ℤ) := by
  rw [inv_apply_2, b.repr_sum_self]

theorem coordinate_bound_house_basis_coordinate_bounds (w : main_construction_data_additive_combinatorics_sieve L) {q : ℕ} [NeZero q] (u : 𝓞 L) {H : ℝ} (hu : NumberField.house (u : L) ≤ H)
    (x : uniform_ball w.D q) (i : w.D) :
    (|((w.ext_galois_basis 1).repr (u * inv_apply_2 (w.ext_galois_basis 1) x) i : ℝ)|) ≤ w.supported_by_K_only ^ 2 * Fintype.card w.D * H * q := by
  have hHL := w.entropy_admissible.house
  have hc0 : 0 < w.supported_by_K_only := by
    have h1 := (hHL 1 1).2
    have house_one_le_one_house_function_and_theta_polynomials : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
      simpa using NumberField.house_intCast (K := L) 1
    rw [house_one_le_one_house_function_and_theta_polynomials] at h1
    have hS : (0 : ℝ) ≤ ∑ j, (|((w.ext_galois_basis 1).repr 1 j : ℝ)|) := Finset.sum_nonneg fun j _ => abs_nonneg _
    by_contra hn
    push_neg at hn
    nlinarith
  set y : 𝓞 L := inv_apply_2 (w.ext_galois_basis 1) x with hy
  have hy1 : NumberField.house ((y : 𝓞 L) : L) ≤ w.supported_by_K_only * (Fintype.card w.D * q) := by
    refine (hHL 1 y).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    have hle : ∀ j ∈ (Finset.univ : Finset w.D), (|((w.ext_galois_basis 1).repr y j : ℝ)|) ≤ q := by
      intro j _
      rw [hy, repr_component_eq_val]
      have boolean_component_weight : (x j).val ≤ q := (ZMod.val_lt (x j)).le
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast boolean_component_weight
    calc ∑ j, (|((w.ext_galois_basis 1).repr y j : ℝ)|) ≤ ∑ _j : w.D, (q : ℝ) := Finset.sum_le_sum hle
      _ = Fintype.card w.D * q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmul : (((u * y : 𝓞 L)) : L) = (u : L) * (y : L) := by push_cast; rfl
  have h_alg_indep_apply : 0 ≤ NumberField.house ((y : 𝓞 L) : L) := NumberField.house_nonneg _
  have hu0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
  calc (|((w.ext_galois_basis 1).repr (u * y) i : ℝ)|) ≤ w.supported_by_K_only * NumberField.house (((u * y : 𝓞 L)) : L) := (hHL 1 (u * y)).1 i
    _ ≤ w.supported_by_K_only * (NumberField.house (u : L) * NumberField.house ((y : 𝓞 L) : L)) := by
        rw [hmul]; exact mul_le_mul_of_nonneg_left (NumberField.house_mul_le _ _) hc0.le
    _ ≤ w.supported_by_K_only * (H * (w.supported_by_K_only * (Fintype.card w.D * q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu hy1 h_alg_indep_apply (hu0.trans hu)) hc0.le
    _ = w.supported_by_K_only ^ 2 * Fintype.card w.D * H * q := by ring

theorem existence_of_threshold_for_approximation_bound : ∃ c₃ : ℕ, ∀ c : ℕ, c₃ ≤ c → ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (witt_vector_root_data hp_decomp : Type) [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
      (N : ℕ) [NeZero N] (algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)
      (u : 𝓞 L), NumberField.house (u : L) ≤ sc.T ^ 62 →
      probability_x (fun o => w.twisted_module_map 1 (w.elementary_row_map 1 signed_divisors.X (fun o => u * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o)) o ≠
        w.twisted_module_map 1 signed_divisors.X o + u * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
  refine ⟨1000, ?_⟩
  intro c hc w sc g hR σ₀ σ₁ _ _ _ _ witt_vector_root_data hp_decomp _ _ _ _ N _ algebraic_closure_Q_in_C _ signed_divisors u hu
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx_3 : 1 ≤ sc.T := by linarith
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := hR.2.2.2
  have hD : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 := signed_divisors.card
    have h0 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  have weight_sq_le_t : w.supported_by_K_only ^ 2 ≤ sc.T := by
    rcases le_total |w.supported_by_K_only| 1 with h | h
    · have : w.supported_by_K_only ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc w.supported_by_K_only ^ 2 = |w.supported_by_K_only| ^ 2 := (sq_abs _).symm
        _ ≤ |w.supported_by_K_only| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = w.supported_by_K_only ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ sc.T := supported_by_k_3
  set q : ℕ := algebraic_closure_Q_in_C (.inr signed_divisors.j) with hq
  set r : ℝ := w.supported_by_K_only ^ 2 * Fintype.card w.D * sc.T ^ 62 * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_repr_max_nat_abs (w.ext_galois_basis 1) (u * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_repr_max_nat_abs
    refine Finset.sup_le fun i _ => ?_
    have h := coordinate_bound_house_basis_coordinate_bounds w u hu (signed_divisors.U (.inr signed_divisors.j) o) i
    have h' : (((w.ext_galois_basis 1).repr (u * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : proper_analytic_action_data (pair_height_add signed_divisors.X fun o => (signed_divisors.T₀ o, signed_divisors.T₁ o)) := signed_divisors.equiv_extension_preserves_injectivity
  have hi : Indep signed_divisors.X fun o => u * w.twisted_module_map 1 (signed_divisors.U (.inr signed_divisors.j)) o := by
    refine modular_update_probability.indep_of_measurable_left h.indep_2 fun o o' h_support_finite_7 => ?_
    have h1 : signed_divisors.T₁ o = signed_divisors.T₁ o' := congrArg Prod.snd h_support_finite_7
    have h2 := signed_divisors.measurable_on_inr signed_divisors.j o o' h1
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h2]
  refine (lift_carry_failure_bound (w.ext_galois_basis 1) h.prod_fst_x hi hB).trans ?_
  have hN := signed_divisors.h_galois_bound_3.1
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ sc.T ^ 65 * q := by
    calc r = w.supported_by_K_only ^ 2 * Fintype.card w.D * sc.T ^ 62 * q := hr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q := by gcongr
      _ ≤ sc.T * sc.T * sc.T ^ 62 * q * sc.T := le_mul_of_one_le_right (by positivity) analytic_approx_3
      _ = sc.T ^ 65 * q := by ring
  have pow_succ_rewrite : (1 : ℝ) ≤ sc.T ^ 65 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx_3) integral_valued_implies_bounded_denominator
  have h_cd_positive : (0 : ℝ) < sc.T ^ 901 := by positivity
  have hc' : sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T ^ c := by
    calc sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 ≤ sc.T * (sc.T * sc.T ^ 65) * sc.T ^ 901 := by gcongr; linarith
      _ = sc.T ^ 968 := by ring
      _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx_3 (by omega)
  rw [div_le_iff₀ h_pos_n, inv_mul_eq_div, le_div_iff₀ h_cd_positive]
  calc (Fintype.card w.D : ℝ) * (⌈r⌉₊ : ℝ) * sc.T ^ 901 ≤ sc.T * (sc.T ^ 65 * q + sc.T ^ 65 * q) * sc.T ^ 901 := by
        gcongr
        linarith
    _ = sc.T * (2 * sc.T ^ 65) * sc.T ^ 901 * q := by ring
    _ ≤ sc.T ^ c * q := by gcongr
    _ = q * sc.T ^ c := by ring
    _ ≤ N := hN

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.basis_coordinate_bounds
