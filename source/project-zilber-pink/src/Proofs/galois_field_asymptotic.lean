module
public import Proofs.field_approximation_condition
public import Proofs.prime_ideal_asymptotic
public import Proofs.compatible_tower_mod_powers

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

theorem galois_field_asymptotic_existence (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : main_construction_data_additive_combinatorics_sieve L, C ≤ w.supported_by_K_only → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (Y : ℕ), w'.tomasking_structure = w.tomasking_structure ∧ w'.supported_by_K_only = w.supported_by_K_only ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.field_approximation_condition_field_sieve_construction ω Y ζ ∧ ω.bounded_support_step Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, homogeneous_form_eval_diophantine_approximation_main_2⟩ := additive_combinatorics_sieve.asymptotic_ideal_existence L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have c0_le_supported_by : C₀ ≤ w.supported_by_K_only := (le_max_left _ _).trans hw
  have h_place_bound : (m₀ : ℝ) ≤ w.supported_by_K_only := (le_max_right _ _).trans hw
  have eventually_seven_le_pow : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2, eventually_seven_le_pow, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 choose_last
  obtain ⟨Y, S, 𝔞, H, 𝔓, h_eval_nonzero_3, h_cone_fibration, map_witt_vector_eq, weighted_monomial_function, top_val_eq⟩ := hx ζ hζ1 choose_last
  obtain ⟨-, h_weighted_mono, -, hdvd, h_next_component, hS⟩ := weighted_monomial_function
  have zeta_nonneg : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have h_pow_lt_one : (7 : ℝ) ≤ Y := h7.trans h_eval_nonzero_3
  have log_height_nonneg_2 : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have h_log_bound_13 : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have c_pos : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos zeta_nonneg _) log_height_nonneg_2
  have h_lambda_pos : 0 < Λ := by
    rw [h_log_bound_13]
    exact lt_of_lt_of_le (div_pos hnum hC₀) top_val_eq
  have nonvanishing_log_representation : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : prime_weight_structure :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      h_lambda_positive := h_lambda_pos
      prime_lower_bound_2 := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (nonvanishing_log_representation P) h_lambda_pos.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      gaussian_sum_one_dim_bound := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_lambda_pos.ne']
      schwarz_lemma_with_log_term := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have cone_witt_cond : ∀ P ∈ (↑S' : Set Nat.Primes), good_function_structure_probabilistic_independence_bounds L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have h_weighted_homog_sum := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨ramified_implies_split h_weighted_homog_sum.1, h_weighted_homog_sum.2.2.2.1.1, prime_over_p_has_norm_p h_weighted_homog_sum.1 h_weighted_homog_sum.2.2.2.1⟩
  refine ⟨w.extend_with_split_primes (↑S') (fun P => 𝔓 (P : ℕ)) cone_witt_cond, ω, Y, rfl, rfl, rfl, h_eval_nonzero_3, h_cone_fibration, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.extend_with_split_primes (↑S') (fun P => 𝔓 (P : ℕ)) cone_witt_cond).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.extend_with_split_primes (↑S') (fun P => 𝔓 (P : ℕ)) cone_witt_cond).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, h_place_bound, h_weighted_mono, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := h_next_component φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right c0_le_supported_by hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right c0_le_supported_by (Real.rpow_nonneg log_height_nonneg_2.le _))
    · intro P hP
      have h_weighted_homog_sum := hS _ ((hmem P).1 hP)
      have mult_submult_prop : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := h_weighted_homog_sum.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.extend_reduction_vanishes_iff_ideal_power _ _ cone_witt_cond mult_submult_prop, pow_one]
        exact h_weighted_homog_sum.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.extend_reduction_vanishes_iff_ideal_power _ _ cone_witt_cond mult_submult_prop, pow_one]
        exact hu1
      · rw [Ne, w.extend_reduction_vanishes_iff_ideal_power _ _ cone_witt_cond mult_submult_prop]
        exact hu2
  · intro P hP
    have h_weighted_homog_sum := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h_weighted_homog_sum.2.1
    refine ⟨h1.le, h_weighted_homog_sum.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [h_log_bound_13]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans top_val_eq

end additive_combinatorics_sieve.Field.field_galois_approximation
