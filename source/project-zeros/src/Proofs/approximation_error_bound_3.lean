module

public import Proofs.special_embedding_existence
public import Proofs.spectral_approximation_main
public import Proofs.basis_repr_measure_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.structured_embedding_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction
open additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction.pair_extension_independence spectral_character_approximation.main_structure_spectral_character_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : main_structure_spectral_character_approximation L)

theorem approximation_error_bound_structured_embedding_approximation {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z)} (hX : E.family_independence X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    probability_x (fun o => E.w.twisted_module_map 1 (E.w.elementary_row_map 1 (X x) fun o => u * E.w.twisted_module_map 1 (X y) o) o ≠
      E.w.twisted_module_map 1 (X x) o + u * E.w.twisted_module_map 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := by linarith
  have supported_by_k_3 : E.w.supported_by_K_only ^ 10 ≤ E.sc.T := E.beta_T_bounds.2.2.2
  have weight_sq_le_t : E.w.supported_by_K_only ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.supported_by_K_only| 1 with h | h
    · have : E.w.supported_by_K_only ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.supported_by_K_only ^ 2 = |E.w.supported_by_K_only| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.supported_by_K_only| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.supported_by_K_only ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := supported_by_k_3
  set r : ℝ := E.w.supported_by_K_only ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, basis_repr_max_nat_abs (E.w.basis_poly_term 1) (u * E.w.twisted_module_map 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold basis_repr_max_nat_abs
    refine Finset.sup_le fun i _ => ?_
    have h := swap_structure.field_basis_repr_bounds.repr_scaled_element_bound E.w u hu (X y o) i
    have h' : (((E.w.basis_poly_term 1).repr (u * E.w.twisted_module_map 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : uniform_random_variable (shifted_pair (X x) fun o => ((fun γ : ne_pair_subtype x y => X γ.1 o), X y o)) := split_preserves_property hX hxy
  have hi : entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (X x) fun o => u * E.w.twisted_module_map 1 (X y) o := by
    refine modular_update_probability.indep_of_measurable_left h.indep_2 fun o o' h_support_finite_8 => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd h_support_finite_8
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
  have log_bound_8 := lift_carry_failure_bound (E.w.basis_poly_term 1) h.fst_2 hi hB
  refine le_trans (le_of_eq ?_) (log_bound_8.trans ?_)
  · rfl
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.supported_by_K_only ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) analytic_approx
      _ = E.sc.T ^ 65 * q y := by ring
  have pow_succ_rewrite : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ analytic_approx) integral_valued_implies_bounded_denominator
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have beta_ne_zero : 0 < E.g.β := E.g.beta_pos_x
  have h_tau_fixed_2 : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have g_nonzero_tau : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.tau_positive_2]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq g_nonzero_tau

end spectral_character_approximation.structured_embedding_approximation

end
