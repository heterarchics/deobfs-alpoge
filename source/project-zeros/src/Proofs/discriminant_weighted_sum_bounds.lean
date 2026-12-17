module

public import Proofs.combinatorial_prime_encoding
public import Proofs.large_sieve_estimate_2
public import Proofs.smoothed_partial_sums

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.prime_sum_bounded_measurable.galois_coefficient_smoothed_partial_sum_bounds

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def define_auxiliary_function (D : combinatorial_data_prime_sum_bounded_measurable F) (ideal_witness : ℕ) (η : ℝ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) : (L ≃ₐ[ℚ] L) → ℝ → ℝ :=
  group_indexed_step_sum η (averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start

structure discriminant_support_conditions (D : combinatorial_data_prime_sum_bounded_measurable F) (ideal_witness K0 : ℕ) (η β₀ : ℝ) : Prop where
  h_eta_pos_4 : 0 < η
  g_le_b : ∀ n t k, D.g n t k ≤ n
  dg_le_n : ∀ n t b k, D.g' n t b k ≤ n
  g_supp : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness
  k_range_bound : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness
  weight_formula_mid_range : (ideal_witness : ℝ) * η ≤ β₀
  h_beta_bound : β₀ ≤ Real.log 2
  h_beta_le_one : β₀ ≤ 1

theorem fiber_sum_weighted_identity (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (he : Function.Injective e)
    (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {ideal_witness K0 : ℕ} {η β₀ T : ℝ}
    (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (sh : (L ≃ₐ[ℚ] L) → ℕ → ℝ) :
    ∑ b, prime_expansion_integral sh K0 T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) =
      (Fintype.card F : ℝ) ^ 2 * prime_expansion_integral sh K0 T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) := by
  classical
  rw [Fintype.sum_sum_type]
  have hball : ∀ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k))),
      prime_expansion_integral sh K0 T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness)
        (.inr x)) = 0 := by
    rintro ⟨k, a, r, t⟩
    rw [evaluation_decomposition_at_inr, prime_sum_self_eq]
    have hz := fun τ : L ≃ₐ[ℚ] L => smoothed_partial_sum_properties h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range
      (h_theta_param_2.k_range_bound (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k))) (h_theta_param_2.dg_le_n (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k)))
      (start k)
    exact disjoint_support_integral_zero sh T h_theta_param_2.h_beta_bound (fun τ u hu => (hz τ).2.2.2 u hu)
      (fun τ u hu => (hz τ).2.2.2 u hu)
  rw [Finset.sum_eq_zero (fun x _ => hball x), add_zero]
  have key := commute_injective_map_transform sh K0 T h_theta_param_2.h_eta_pos_4 h_theta_param_2.h_beta_bound (fun n => Fin (D.power_bound_property n))
    (real_valued_g D ideal_witness) D.ρ (fun n t j hj => partial_sum_vanishes_beyond_support h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range (h_theta_param_2.g_supp n t) j hj)
    (fun n t j => by
      show |(reversed_projection ideal_witness (D.g n t) j : ℝ)| ≤ n
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_theta_param_2.g_le_b n t ((ideal_witness : ℤ) - 1 - j)) approximation_step_frobenius_approximation_convergence num start e he
  calc ∑ index_map_fin2_to_fin7 : F × F, prime_expansion_integral sh K0 T
        (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inl index_map_fin2_to_fin7))
      = ∑ index_map_fin2_to_fin7 : F × F, prime_expansion_integral sh K0 T (affine_combination_sum e
          (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7) := by
        refine Finset.sum_congr rfl fun index_map_fin2_to_fin7 _ => ?_
        obtain ⟨a, b⟩ := index_map_fin2_to_fin7
        rw [encoding_equivalence L D e he approximation_step_frobenius_approximation_convergence num start ideal_witness η a b]
    _ = _ := by rw [double_sum_average_identity, key]; rfl

theorem sum_weighted_identity_with_error (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (he : Function.Injective e)
    (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {ideal_witness K0 : ℕ} {η β₀ T : ℝ}
    (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (hT : 0 ≤ T) :
    ∃ E : ℝ, 0 ≤ E ∧
      E ≤ ∑ k, (Fintype.card F * D.Q (num k) * D.centralizer_extension (num k) : ℕ) * (num k : ℝ) * β₀ *
        Real.exp (-((start k : ℝ) * η)) * Fintype.card (L ≃ₐ[ℚ] L) ∧
      ∑ b, weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) =
        (Fintype.card F : ℝ) ^ 2 * weighted_integral_sum_spectral_character_approximation T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) + E := by
  classical
  have hL := fun i => sum_product_bound_galois_coefficient_smoothed_partial_sum_bounds L D h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range h_theta_param_2.g_le_b h_theta_param_2.g_supp approximation_step_frobenius_approximation_convergence num start T i
  have hB := aux_function_nonneg_and_bounded L D e approximation_step_frobenius_approximation_convergence num start h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range h_theta_param_2.dg_le_n h_theta_param_2.k_range_bound T
  refine ⟨∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k))),
      weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x)),
    Finset.sum_nonneg fun x _ => (hB x).1 hT, ?_, ?_⟩
  · calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k))),
          (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η))) :=
          Finset.sum_le_sum fun x _ => (le_abs_self _).trans (hB x).2.1
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  · rw [Fintype.sum_sum_type]
    congr 1
    calc ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T
          (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inl index_map_fin2_to_fin7))
        = ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T (affine_combination_sum e
            (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7) := by
          refine Finset.sum_congr rfl fun index_map_fin2_to_fin7 _ => ?_
          obtain ⟨a, b⟩ := index_map_fin2_to_fin7
          rw [encoding_equivalence L D e he approximation_step_frobenius_approximation_convergence num start ideal_witness η a b]
      _ = _ := by
          rw [double_sum_transform_identity T e _ fun i u => (hL i).1 u, sum_localized_eq_global_transform]
          rfl

theorem second_moment_upper_bound (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (he : Function.Injective e)
    (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {ideal_witness K0 : ℕ} {η β₀ T : ℝ}
    (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (hT : 0 ≤ T) :
    ∑ b, weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) *
        top_val T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) ≤
      (Fintype.card F : ℝ) ^ 2 * (weighted_integral_sum_spectral_character_approximation T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) *
          top_val T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start)) +
        ∑ k, (Fintype.card F * D.Q (num k) *
            (D.power_bound_property (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.centralizer_extension (num k)) : ℕ) *
          (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) := by
  classical
  have hL := fun i => sum_product_bound_galois_coefficient_smoothed_partial_sum_bounds L D h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range h_theta_param_2.g_le_b h_theta_param_2.g_supp approximation_step_frobenius_approximation_convergence num start T i
  have hB := aux_function_nonneg_and_bounded L D e approximation_step_frobenius_approximation_convergence num start h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range h_theta_param_2.dg_le_n h_theta_param_2.k_range_bound T
  set cG := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with power_series_homogenized_eval
  set cF := (Fintype.card F : ℝ) with hcF
  have hc : cF ≠ 0 := by rw [hcF]; exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ β₀ := le_trans (mul_nonneg (Nat.cast_nonneg _) h_theta_param_2.h_eta_pos_4.le) h_theta_param_2.weight_formula_mid_range
  rw [Fintype.sum_sum_type]
  have has_deriv_at_smul_single : ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T
        (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inl index_map_fin2_to_fin7)) *
        top_val T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inl index_map_fin2_to_fin7)) ≤
      cF ^ 2 * (weighted_integral_sum_spectral_character_approximation T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) * top_val T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start)) +
        ∑ k, cF * ((D.power_bound_property (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    have hm := product_subadditivity_bound T hT e he
      (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start)
      (fun i u => (hL i).1 u) (fun i u => (hL i).2.1 u)
    rw [sum_localized_eq_global_transform] at hm
    calc _ = ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T (affine_combination_sum e
            (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7) *
          top_val T (affine_combination_sum e
            (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7) := by
          refine Finset.sum_congr rfl fun index_map_fin2_to_fin7 _ => ?_
          obtain ⟨a, b⟩ := index_map_fin2_to_fin7
          rw [encoding_equivalence L D e he approximation_step_frobenius_approximation_convergence num start ideal_witness η a b]
      _ = cF ^ 2 * normalized_double_sum (fun index_map_fin2_to_fin7 => weighted_integral_sum_spectral_character_approximation T (affine_combination_sum e
            (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7) *
          top_val T (affine_combination_sum e
            (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start) index_map_fin2_to_fin7)) :=
          double_sum_average_identity _
      _ ≤ cF ^ 2 * (weighted_integral_sum_spectral_character_approximation T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) *
            top_val T (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) +
          ∑ i, cF⁻¹ * ∑ u, weighted_integral_sum_spectral_character_approximation T (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ
              approximation_step_frobenius_approximation_convergence num start i u) * top_val T (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness)
              D.ρ approximation_step_frobenius_approximation_convergence num start i u)) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ _ := by
          rw [mul_add, Finset.mul_sum]
          refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
          rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]
          exact mul_le_mul_of_nonneg_left (hL i).2.2 (by positivity)
  have hball : ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k))),
        weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x)) *
        top_val T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x)) ≤
      ∑ k, ((Fintype.card F * D.Q (num k) * D.centralizer_extension (num k) : ℕ) : ℝ) *
        (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    calc _ ≤ ∑ x : (Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k))),
          cG ^ 2 * ((num x.1 : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start x.1 : ℝ) * η))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          obtain ⟨-, h1, h2⟩ := hB x
          calc _ ≤ |weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1)
                  (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x)) * top_val T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num)
                  (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x))| := le_abs_self _
            _ = _ := abs_mul _ _
            _ ≤ (cG * (num x.1 * β₀ * Real.exp (-((start x.1 : ℝ) * η)))) * (cG * (num x.1 * β₀)) :=
                mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hw) (Real.exp_pos _).le))
            _ = _ := by ring
      _ = _ := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have heq : ∑ k, ((Fintype.card F * D.Q (num k) *
        (D.power_bound_property (num k) + Fintype.card (L ≃ₐ[ℚ] L) ^ 2 * D.centralizer_extension (num k)) : ℕ) : ℝ) *
        (num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)) =
      ∑ k, cF * ((D.power_bound_property (num k) * D.Q (num k) : ℕ) *
          ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) +
        ∑ k, ((Fintype.card F * D.Q (num k) * D.centralizer_extension (num k) : ℕ) : ℝ) *
          (cG ^ 2 * ((num k : ℝ) ^ 2 * β₀ ^ 2 * Real.exp (-((start k : ℝ) * η)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcF, power_series_homogenized_eval]
    push_cast
    ring
  rw [heq]
  linarith

theorem sum_expansion_integral_form (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) {ideal_witness K0 : ℕ} {η β₀ T : ℝ} (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) :
    ∑ b, weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) b) =
      ∑ k, ∑ a : F, ∑ r : Fin (D.Q (num k)), ∑ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, ∫ u in (0 : ℝ)..T,
          stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  classical
  rw [double_sum_galois_transform_identity L T η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness)
    (smoothed_galois_satisfies_property L D num approximation_step_frobenius_approximation_convergence start h_theta_param_2.h_eta_pos_4 h_theta_param_2.weight_formula_mid_range h_theta_param_2.g_le_b h_theta_param_2.dg_le_n h_theta_param_2.g_supp h_theta_param_2.k_range_bound)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

theorem index_reindexing_squared_exp_sum (D : combinatorial_data_prime_sum_bounded_measurable F) (num start : ι → ℕ) (η : ℝ) :
    ∑ n : extended_index_type_prime_sum_bounded_measurable D num, (num n.1 : ℝ) ^ 2 * Real.exp (-((start n.1 : ℝ) * η)) =
      ∑ k, (Fintype.card F * D.Q (num k) * (D.power_bound_property (num k) + D.centralizer_extension (num k)) : ℕ) *
        ((num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η))) := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  push_cast
  ring

open Classical in
theorem integral_substitution_log_x (D : combinatorial_data_prime_sum_bounded_measurable F) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ) {ideal_witness K0 K : ℕ}
    {η β₀ h x : ℝ} (h_theta_param_2 : discriminant_support_conditions D ideal_witness K0 η β₀) (hx : 0 < x) (hK : (K : ℝ) * η = Real.log x)
    (hs : ∀ k, start k + ideal_witness ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k))) :
    exponential_decay_factor h η K (start k) ideal_witness * ∑ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)),
        ∑ τ' : L ≃ₐ[ℚ] L, grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ'))
          η (num k) 0 ideal_witness =
      h * x * ∑ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
        ∫ u in (0 : ℝ)..Real.log x,
          stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness ⟨k, a, r, ν⟩ τ' j : ℝ)) (start k) u *
            Real.exp (-u) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ' _ => ?_
  obtain ⟨hle, hsupp⟩ := galois_coefficient_degree_and_support_bound L D h_theta_param_2.g_le_b h_theta_param_2.dg_le_n h_theta_param_2.g_supp h_theta_param_2.k_range_bound (num k)
    (approximation_step_frobenius_approximation_convergence k) ν τ'
  rw [galois_coefficient_as_partial_sum, exponential_decay_factor, mul_assoc, exponential_weighted_integral_identity hx h_theta_param_2.h_eta_pos_4 hK (hs k) _ hsupp hle, mul_assoc]

end spectral_character_approximation.prime_sum_bounded_measurable

