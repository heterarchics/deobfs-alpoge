module
public import Proofs.field_galois_weight_data
public import Proofs.sieve_data_structure
public import Proofs.sieve_approximation_estimate
public import Proofs.galois_approximation_bound_3
public import Proofs.scaled_vector_evasion
public import Proofs.injective_place_nonvanishing
public import Proofs.house_automorphism_invariance
public import Proofs.covering_contraction_bounds
public import Proofs.vojta_integral_functional
public import Proofs.poly_exp_bounds
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.power_sum_error_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

theorem field_power_bound {X Y Λ G M : ℝ} (h_log_height_nonneg_3 : 0 ≤ X) (log_height_nonneg_2 : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (h_kappa_prop : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have h_norm_nonzero : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) h_norm_nonzero
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero h_norm_nonzero h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem error_term_bound_power_sum_error_bounds {T β matrix_entrywise_analytic_analytic_matrix_implicit_function e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (h_sup_nonneg : 0 ≤ matrix_entrywise_analytic_analytic_matrix_implicit_function)
    (h_bound_21 : matrix_entrywise_analytic_analytic_matrix_implicit_function ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + matrix_entrywise_analytic_analytic_matrix_implicit_function * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, submatrix_from_rows, -, hε, -, -, h1, -⟩ :=
    _root_.additive_combinatorics_sieve.polynomial_exponential_bounds.auxiliary_inequalities_collection (hi := β * T ^ 2) hc hT hβ h_sup_nonneg h_bound_21 he0 he le_rfl hk
  have valuation_subring_integral : (0 : ℝ) < T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have beta_ne_zero : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have transition_matrix_existence : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ transition_matrix_existence (by positivity)]
    have h_lower_bound_l : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ analytic_approx_3 (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (h_lower_bound_l.trans hk) beta_ne_zero.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

open Classical in
theorem main_construction_bounds_power_sum_error_bounds {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k} {R B : ℝ}
    (hI : sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B signed_divisors.j signed_divisors.τ signed_divisors.b k signed_divisors.V cN D) :
    0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function ∧ 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + (B + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, h_bound_114, -, h_beta_lattice, -⟩, -⟩ := sieve_card_bound
  have hT := hI.hT
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_sum_bound_23 : 200 ≤ c := by omega
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have h_sup_nonneg : 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := g.beta_pos_x.le.trans signed_divisors.beta_le_complexity
  have hG : sc.T ≤ sc.G := sc.t_upper_bound
  have h_min_spec : 0 ≤ sc.G := by linarith
  have g_norm_bound : 0 ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G := mul_nonneg h_sup_nonneg h_min_spec
  have r_nonneg : 0 ≤ R := le_trans (by positivity) hI.approx_bound
  have k_at_least_three := hI.hk
  have hB0 : 0 ≤ B := (w.functional_nonneg (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have t_pow_le_k : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have h_ceil_t_pow_bound : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ analytic_approx_3
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have m_le_lambda : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans h_beta_lattice
  have alt_path_symplectic : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have power_bound : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ valuation_subring_integral.le alt_path_symplectic 187).trans (m_le_lambda 187 (by omega))
  have he0 := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := sc.degree_bound_under_map_over_morphism.trans ((div_le_one valuation_subring_integral).mpr analytic_approx_3)
  refine ⟨h_sup_nonneg, g_norm_bound, r_nonneg, hB0, t_pow_le_k, _root_.additive_combinatorics_sieve.polynomial_exponential_bounds.rational_function_bound_polynomial_exponential_bounds hT (Nat.cast_nonneg k) h_ceil_t_pow_bound power_bound, ?_,
    error_term_bound_power_sum_error_bounds h_sum_bound_23 hT h_bound_114 h_sup_nonneg signed_divisors.masking_complexity_bound he0 he t_pow_le_k⟩
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_log_height_nonneg_3 : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have h_analytic_closure : 0 ≤ 2 * (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have log_height_nonneg_2 : 0 ≤ ((k : ℝ) + 2) * (2 * (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) h_analytic_closure
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (m_le_lambda 10 (by omega))
  have h_pow_le_13 : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ h_min_spec (le_div_self h_min_spec he0 he1) 20).trans sc.scale_bound
  have h_kappa_prop : 2 * (((k : ℝ) + 2) * (2 * (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have transfer_prop_a : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ analytic_approx_3
      linarith
    have opaque_X_property_from_group_data : 2 * (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right signed_divisors.masking_complexity_bound h_min_spec
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have one_le_pow_eighteen : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ one_le_exp_beta (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos valuation_subring_integral 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul transfer_prop_a opaque_X_property_from_group_data h_analytic_closure (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left one_le_pow_eighteen h_min_spec
  have top_val_eq := field_power_bound h_log_height_nonneg_3 log_height_nonneg_2 hI.hΛ h4 h_pow_le_13 (m_le_lambda 1280 (by omega)) h_kappa_prop
  have hsum : ((k : ℝ) + 2) * (R + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G + (B + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact top_val_eq

end additive_combinatorics_sieve.Field.field_galois_approximation.power_sum_error_bounds

namespace additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
  {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]

open Classical in
theorem approximation_bound_nonzero_shift {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k} {R B : ℝ}
    (hI : sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B signed_divisors.j signed_divisors.τ signed_divisors.b k signed_divisors.V cN D) :
    ∀ u : 𝓞 L, (∀ v, signed_divisors.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : saturation_set → 𝓞 L, Loc V₀ → probability_x (fun o => V₀ o ≠ signed_divisors.V none o + u * signed_divisors.V (some (.inr signed_divisors.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.good_reduction_element sc signed_divisors.a (fun α => α.elim V₀ fun γ => w.twisted_module_map 1 (signed_divisors.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set ((((signed_divisors.τ • u : 𝓞 L)) : L), 1)).is_rat_of) (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu log_u_bound_2 V₀ v_bound term_zzwcgh x hx
  obtain ⟨h_sup_nonneg, g_norm_bound, r_nonneg, hB0, t_pow_le_k, h_log_cubed_eq_3, hΛ, hnum⟩ := power_sum_error_bounds.main_construction_bounds_power_sum_error_bounds hc sieve_card_bound signed_divisors hk hI
  have hT := hI.hT
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have h_norm_nonzero : 0 < sc.ω.Λ := sc.ω.h_lambda_positive
  obtain ⟨hx0, hxA, h_extra_41⟩ := main_construction_data_additive_combinatorics_sieve.scaled_vector_approximation w sc signed_divisors.iterative_join hx h_sup_nonneg
  have bound_le_t : (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • signed_divisors.a) = signed_divisors.b := by
    funext i m μ
    rfl
  have aeval_transfer_eq_sum : sc.ω.weight_exception_sum_bound (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => signed_divisors.V (some γ)) →
      dist (w.truncated_composition_in_kernel P (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x)) (w.omega_is_good.cone_module_from_family P sc.n signed_divisors.b E') ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e := by
    rw [← bound_le_t]
    exact h_extra_41
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ analytic_approx_3 (by norm_num)
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 moller_character_formula
    linarith only [h2, h3, h4, t_pow_le_k]
  have boolean_component_weight : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.weight_exception_sum_bound (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.gamma_existence_2 P 1 (signed_divisors.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have kernel_nonzero : signed_divisors.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((signed_divisors.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((signed_divisors.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((signed_divisors.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((signed_divisors.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, sieve_extension_and_house_invariance.house_invariance_on_ring_of_integers, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have height_bound_with_discriminant_height_and_lattice_definitions := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((signed_divisors.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((signed_divisors.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, height_bound_with_discriminant_height_and_lattice_definitions, ha0, mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [height_bound_with_discriminant_height_and_lattice_definitions] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add log_u_bound_2 (hI.nonvanishing_log_representation v)
        _ = 2 * sc.T ^ 2 := by ring
    refine prime_weight_structure.weight_exception_sum_bound.mono _ (nonvanishing_at_place w hI.hω kernel_nonzero (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.reduction_of_integer_cast (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have cubic_diophantine_bound_for_helper_fn := prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.gamma_existence_2 P 1 (signed_divisors.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) boolean_component_weight
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at cubic_diophantine_bound_for_helper_fn
  have homomorphism_lift_via_surjection : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ h_norm_nonzero.le
    have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, transition_matrix_existence, mul_nonneg transition_matrix_existence (sq_nonneg sc.T), sq_nonneg sc.T]
  have inverse_t_leq_sum : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_norm_nonzero.le)
  have injective_mod_p : sc.ω.weight_exception_sum_bound ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.gamma_existence_2 P 1 (signed_divisors.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.tower_le_prod _ hI.injective_mod_p cubic_diophantine_bound_for_helper_fn) (by linarith only [homomorphism_lift_via_surjection]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have almost_every := fun v => prime_weight_structure.weight_exception_sum_bound.mono _ (hI.almost_every v) inverse_t_leq_sum fun P _ hP => hP
  have last_component_5 := main_approximation_estimate_field_galois_approximation w (T := sc.T ^ 2) (poly_bounded_at := g.β * sc.T ^ 2)
    (e := signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) (B := B + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (radius_2 := 1 / 10) (one_le_pow₀ analytic_approx_3) (fun P hP => (hI.hn P hP).trans h_indep_family_2)
    signed_divisors.j signed_divisors.τ (hI.hcard.trans h_indep_family_2) signed_divisors.b hI.hb (le_trans (by norm_num) hI.homogeneous_approx_bound) hI.b_le_approximation hI.hsupp hI.prime_lower_bound hI.hint
    hI.hk hI.sieve_nonzero_cond hI.heq signed_divisors.V hI.hV hI.hω (hI.supported_by_k_3.trans h_indep_family_2) hI.evasion_condition cN hI.hc hI.nonvanishing_log_representation u hu log_u_bound_2 injective_mod_p D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) g_norm_bound) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) g_norm_bound) almost_every v_bound term_zzwcgh (by linarith only [sc.tau_positive]) hx0
    (main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hxA (le_add_of_nonneg_left r_nonneg) (le_add_of_nonneg_left hB0) le_rfl) aeval_transfer_eq_sum h_log_cubed_eq_3
    (by linarith only [sc.tau_positive]) (le_trans (mul_le_mul_of_nonneg_left hI.tau_le_bound (by positivity)) hI.h_bound_11) hΛ
  exact last_component_5.trans hnum

open Classical in
theorem approximation_bound_zero_shift {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (sieve_card_bound : w.full_approximation_property_field_sieve_construction c sc g)
    (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k} {R B : ℝ}
    (hI : sieve_data_structure_field_galois_approximation w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B signed_divisors.j signed_divisors.τ signed_divisors.b k signed_divisors.V cN D) :
    ∀ x : w.W.M.F,
    w.good_reduction_element sc (signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ)) signed_divisors.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.prime_power_vanishing.box_sum_over_finite_set (1, 0)).is_rat_of) (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨h_sup_nonneg, g_norm_bound, r_nonneg, hB0, -, h_log_cubed_eq_3, hΛ, hnum⟩ := power_sum_error_bounds.main_construction_bounds_power_sum_error_bounds hc sieve_card_bound signed_divisors hk hI
  have hT := hI.hT
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_indep_family_2 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have h_norm_nonzero : 0 < sc.ω.Λ := sc.ω.h_lambda_positive
  obtain ⟨hx0, hxA, h_extra_41⟩ := main_construction_data_additive_combinatorics_sieve.scaled_vector_approximation w sc (fun i => signed_divisors.iterative_join _) hx h_sup_nonneg
  have bound_le_t : (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal •
      (signed_divisors.a ∘ @Equiv.swap _ (Classical.decEq _) (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ))) =
      signed_divisors.b ∘ Equiv.swap (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ) := by
    have theta_series_eq : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, signed_divisors.τ)
        (some (Sum.inr signed_divisors.j), signed_divisors.τ) = Equiv.swap (none, signed_divisors.τ) (some (Sum.inr signed_divisors.j), signed_divisors.τ) := by
      convert rfl
    rw [theta_series_eq]
    funext i m μ
    rfl
  have aeval_transfer_eq_sum : sc.ω.weight_exception_sum_bound (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ sc.n),
      w.evasion_condition_field_sieve_construction_2 P sc.n (sc.τ / 4) E' signed_divisors.V →
      dist (w.truncated_composition_in_kernel P (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal • x))
        (w.omega_is_good.cone_module_from_family P sc.n (signed_divisors.b ∘ Equiv.swap (none, signed_divisors.τ) (some (.inr signed_divisors.j), signed_divisors.τ)) E') ≤ signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e := by
    rw [← bound_le_t]
    refine prime_weight_structure.weight_exception_sum_bound.mono _ h_extra_41 le_rfl fun P _ hP E' h_k_exists_3 => hP E' ⟨h_k_exists_3.1, fun α τ' => ?_⟩
    exact (h_k_exists_3.2 α τ').trans (by linarith only [sc.tau_positive])
  have inverse_t_leq_sum : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_norm_nonzero.le)
  have injective_mod_p := prime_weight_structure.weight_exception_sum_bound.mono _ hI.injective_mod_p inverse_t_leq_sum fun P _ hP => hP
  have almost_every := fun v => prime_weight_structure.weight_exception_sum_bound.mono _ (hI.almost_every v) inverse_t_leq_sum fun P _ hP => hP
  have last_component_5 := main_approximation_bound_field_galois_approximation_3 w (T := sc.T ^ 2) (poly_bounded_at := g.β * sc.T ^ 2)
    (e := signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G) (B := B + signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * sc.G)
    (radius_2 := 1 / 10) (one_le_pow₀ analytic_approx_3) (fun P hP => (hI.hn P hP).trans h_indep_family_2)
    signed_divisors.j signed_divisors.τ (hI.hcard.trans h_indep_family_2) signed_divisors.b hI.hb (le_trans (by norm_num) hI.homogeneous_approx_bound) hI.b_le_approximation hI.hsupp hI.prime_lower_bound hI.hint
    hI.hk hI.sieve_nonzero_cond hI.heq signed_divisors.V hI.hV hI.hω (hI.supported_by_k_3.trans h_indep_family_2) hI.evasion_condition cN hI.hc hI.nonvanishing_log_representation injective_mod_p D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) g_norm_bound) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) g_norm_bound) almost_every hx0
    (main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w hxA (le_add_of_nonneg_left r_nonneg) (le_add_of_nonneg_left hB0) le_rfl) aeval_transfer_eq_sum h_log_cubed_eq_3
    (by linarith only [sc.tau_positive]) (le_trans (mul_le_mul_of_nonneg_left hI.tau_le_bound (by positivity)) hI.h_bound_11) hΛ
  exact last_component_5.trans hnum

end additive_combinatorics_sieve.Field.field_galois_approximation.approximation_construction_bounds
