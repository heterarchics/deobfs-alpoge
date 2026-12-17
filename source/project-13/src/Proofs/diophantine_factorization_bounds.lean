import Proofs.weighted_homogenization_polynomials

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

def house_bound_and_subadditive_height : Prop := ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F),
  (x ≠ 0 → 1 ≤ house (x : F)) ∧ (∀ w : InfinitePlace F, w (x : F) ≤ house (x : F)) ∧
  (∃ w : InfinitePlace F, house (x : F) = w (x : F)) ∧
  0 ≤ normalized_norm x ∧ normalized_norm x ≤ log_house x ∧ normalized_norm (x * y) ≤ normalized_norm x + normalized_norm y

def auxiliary_weight_bounds : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l, (count_bound_formula n k : ℝ) * τ l ≤ sum_lo_sq_times n k τ l ∧ sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ l : index_type_v1 ι Unit s, 0 ≤ evaluation_with_poly_map (s := s) n k τ u l ∧ evaluation_with_poly_map (s := s) n k τ u l ≤ 1 / 4) ∧
  ∀ j : Fin s, evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () 1) = sum_lo_sq_times n k τ (u j) * node_scale_map n k

def main_factorization_bound_diophantine_approximation_main_9_2 : Prop := house_bound_and_subadditive_height → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k → s ≤ k →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 0 < J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (normalized_norm (z (u j)) / J)) →
    M ≠ 0 → normalized_norm M ≤ k * J →
  (∀ j < s, g j ≤ scaled_k_pow8 k ∧ z (u j) ≠ 0 ∧ z (u j) ∣ product_with_multiplier s z u M ∧ normalized_norm (z (u j)) ≤ four_times_k k * J / 4 ∧
    0 ≤ shifted_ratio k γ j ∧ shifted_ratio k γ j + 1 / (scaled_k_pow8 k : ℝ) ≤ g j * (normalized_norm (z (u j)) / (four_times_k k * J)) ∧ γ j ≤
        (k : ℝ) ^ 2 / 4) ∧
  product_with_multiplier s z u M ≠ 0 ∧ normalized_norm (product_with_multiplier s z u M) ≤ scaled_k_pow8 k * (four_times_k k * J)

def prime_log_inequality_base : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ), 0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ decay_rate_formula k * J → (∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  (∀ l : ι, degree_weight_assignment (s := s) n k q J τ z u (Sum.inl l) * Real.log q ≤
      evaluation_with_poly_map (s := s) n k τ u (Sum.inl l) * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c (Sum.inl l)) - degree_weight_assignment (s := s) n k q J τ z u
        (Sum.inl l) * Real.log q) ≤
      four_times_k k * J) ∧
  degree_weight_assignment (s := s) n k q J τ z u zero_label * Real.log q ≤ evaluation_with_poly_map (s := s) n k τ u zero_label * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c zero_label) - degree_weight_assignment (s := s) n k q J τ z u zero_label * Real.log q) ≤
        four_times_k k * J

def prime_log_inequality_cases_01 : Prop := house_bound_and_subadditive_height → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ decay_rate_formula k * J → Q' * Real.log q ≤ four_times_k k * J →
        (∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 0 ∨ a = 1 →
    degree_weight_assignment (s := s) n k q J τ z u (nonzero_label j () a) * Real.log q ≤
        evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () a) * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () a)) - degree_weight_assignment (s := s) n k q J τ z u
        (nonzero_label j () a) * Real.log q) ≤
      four_times_k k * J

def prime_log_inequality_cases_23 : Prop := house_bound_and_subadditive_height → ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ) (c : ℕ → 𝓞 F), 0 < J → q.Prime →
    Real.log q ≤ decay_rate_formula k * J → Q' * Real.log q ≤ four_times_k k * J → Q' * Real.log (3 + aux_diameter_fn F) ≤
        four_times_k k * J →
    (∀ l, log_house (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, z (u j) ≠ 0 ∧ ∀ φ : F →+* ℂ, house (z (u j) : F) ≤ 3 * ‖φ (z (u j))‖) →
    (∀ j : Fin s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (log_scaled_ceil_bound n k q J + degree_bound_polynomial_unit_cancellation q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤
          aux_diameter_fn F * w (z (u j) : F)) →
  ∀ j : Fin s, ∀ a : Fin 4, a = 2 ∨ a = 3 →
    degree_weight_assignment (s := s) n k q J τ z u (nonzero_label j () a) * Real.log q ≤
        evaluation_with_poly_map (s := s) n k τ u (nonzero_label j () a) * (four_times_k k * J) ∧
    Q' * (log_house (algebraic_value_assignment (s := s) n k q J z u c (nonzero_label j () a)) - degree_weight_assignment (s := s) n k q J τ z u
        (nonzero_label j () a) * Real.log q) ≤
      four_times_k k * J

def multivariate_polynomial_bound_diophantine_approximation_main_9 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ),
    0 < n → n ≤ k →
  ∀ (diophantine_condition Q' : ℕ) (J : ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ), 0 < J →
      Q' + 1 ≤ diophantine_condition →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 k diophantine_condition J (ρ i)) →
  ∀ i : index_type_v2 κ Unit s, bounded_polynomial_condition_algebraic_number_theory_minkowski_3 (scaled_k_pow8 k) Q' (four_times_k k * J) (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u i)

def aeval_vanishing_and_recovery : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n s k : ℕ)
  (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (τ : ι → ℝ) (q : ℕ)
  (c : ℕ → 𝓞 F), q.Prime →
    (∀ i, eval z (ρ i) = 0) →
  (∀ i : index_type_v2 κ Unit s,
    aeval (fun l => (algebraic_value_assignment n k q J z u c l : F) / (q : F) ^ degree_weight_assignment n k q J τ z u l)
        (generator_assignment n k τ (left_weight_function n k τ ρ) ρ u i) = 0) ∧
  ∀ j < s, algebraic_value_assignment n k q J z u c (index_injection (ι := ι) s j) = z (u j)

def map_commutes_with_construction_diophantine_approximation_main_9_3 : Prop := ∀ (ι : Type) (s : ℕ) (R R' : Type) [CommRing R] [CommRing R'] (σ : R →+* R')
    (w : ι → ℕ) (E : ℕ)
  (U : MvPolynomial ι R), MvPolynomial.map σ (weighted_homogenization_diophantine_approximation_main_9 (s := s) w E U) =
      weighted_homogenization_diophantine_approximation_main_9 (s := s) w E (MvPolynomial.map σ U)

def total_degree_and_weight_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (n k : ℕ)
  (τ : ι → ℝ) (ρ : κ → MvPolynomial ι (𝓞 F)) (R : Type) [CommRing R] (σ : 𝓞 F →+* R),
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ i, (ρ i).totalDegree ≤ k) →
  ∀ i, (MvPolynomial.map σ (ρ i)).totalDegree ≤ k ∧
    (∀ a ∈ (MvPolynomial.map σ (ρ i)).support, Finsupp.weight (sum_lo_sq_times n k τ) a ≤ left_weight_function n k τ ρ i) ∧
    left_weight_function n k τ ρ i ≤ (n + 1) * k ^ 3

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (index_type_v1 index_type_v2 zero_label nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times scaled_k_pow8 four_times_k node_scale_map weight_vector_witt_vector_weight_filtration shifted_ratio variable_index_mapping log_scaled_ceil_bound)

private theorem nonneg_t_from_height_bound {F : Type} [Field F] [NumberField F] {x : 𝓞 F} {t J : ℝ} (left_kernel_of_one_minus_eps : 0 < J)
    (h : log_house x ≤ t * J) : 0 ≤ t := by
  have h1 : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
  by_contra h2
  rw [not_le] at h2
  have : t * J < 0 := mul_neg_of_neg_of_pos h2 left_kernel_of_one_minus_eps
  linarith

theorem main_theorem_assembly_diophantine_approximation_main_9 (hH : house_bound_and_subadditive_height) (hW : auxiliary_weight_bounds) (hP : main_factorization_bound_diophantine_approximation_main_9_2) : valuation_degree_coefficient_bounds := by
  intro F _ _ ι _ n s k _ hn hnk hs J z u g τ γ M left_kernel_of_one_minus_eps hz hu hM h_main
  have g_nonzero_tau : ∀ l, 0 ≤ τ l := fun l => nonneg_t_from_height_bound left_kernel_of_one_minus_eps (hz l).1
  exact ⟨g_nonzero_tau, (hW ι n s k τ u hn hnk fun l => ⟨g_nonzero_tau l, (hz l).2⟩).2.1,
    hP hH F ι n s k hn hnk hs J z u g τ γ M left_kernel_of_one_minus_eps hz hu hM h_main⟩

theorem valuation_subring_result (hS : multivariate_polynomial_bound_diophantine_approximation_main_9) (hV : aeval_vanishing_and_recovery) : parametrization_helper_property := by
  intro F _ _ ι κ _ _ n s k _ _ hn hnk _ diophantine_condition Q' J z ρ u τ q c left_kernel_of_one_minus_eps hQ hτ hρ hq
  obtain ⟨h_homogeneous_in_set, intertwining_structured_decomposition_partition_3⟩ := hV F ι κ n s k J z ρ u τ q c hq fun i => (hρ i).2
  exact ⟨fun i => ⟨hS F ι κ n s k hn hnk diophantine_condition Q' J ρ u τ left_kernel_of_one_minus_eps hQ hτ (fun i => (hρ i).1) i, h_homogeneous_in_set i⟩, intertwining_structured_decomposition_partition_3⟩

theorem module_weight_result (hM : map_commutes_with_construction_diophantine_approximation_main_9_3) (hW : total_degree_and_weight_bounds) : ring_homomorphism_compatibility_property := by
  intro F _ _ ι κ _ _ n s k τ ρ u R _ σ hτ hρ
  refine ⟨?_, hW F ι κ n k τ ρ R σ hτ hρ⟩
  rintro (i | ⟨⟨j, ⟨⟩⟩, a⟩)
  · exact hM ι s (𝓞 F) R σ (sum_lo_sq_times n k τ) (left_weight_function n k τ ρ i) (ρ i)
  · fin_cases a <;> simp [generator_assignment]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open NumberField

namespace valuation_norm_bounds

theorem valuation_nonneg_witt_vector_weight_filtration (a : ℤ) : 0 ≤ negation_vector a := Real.log_nonneg (le_max_left _ _)

theorem p_adic_val_mul_le (a b : ℤ) : negation_vector (a * b) ≤ negation_vector a + negation_vector b := by
  unfold negation_vector
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  refine max_le (one_le_mul_of_one_le_of_one_le ha hb) ?_
  rw [Int.cast_mul, abs_mul]
  exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem norm_le_house_power_degree {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have h := norm_norm_le_norm_mul_house_pow (x : F) σ
  have hcast : ((Algebra.norm ℤ x : ℤ) : ℝ) = ((Algebra.norm ℚ (x : F) : ℚ) : ℝ) := by
    rw [← Algebra.coe_norm_int]; push_cast; rfl
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hcast, ← Real.norm_eq_abs]
  calc ‖((Algebra.norm ℚ (x : F) : ℚ) : ℝ)‖ = ‖Algebra.norm ℚ (x : F)‖ := Rat.norm_cast_real _
    _ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) := h
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) := by
        exact mul_le_mul_of_nonneg_right (norm_embedding_le_house (x : F) σ)
          (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

end valuation_norm_bounds

open valuation_norm_bounds in
theorem height_function_axioms_number_field_p_adic_transfer_3 : house_bound_and_subadditive_height := by
  intro F _ _ x y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨fun hx => one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe x)
      (RingOfIntegers.coe_ne_zero_iff.mpr hx), fun w => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← w.norm_embedding_eq]
    exact norm_embedding_le_house _ _
  · obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun φ : F →+* ℂ => ‖φ (x : F)‖₊)
    refine ⟨InfinitePlace.mk φ, ?_⟩
    rw [InfinitePlace.apply, house_eq_sup', hφ, coe_nnnorm]
  · exact div_nonneg (valuation_nonneg_witt_vector_weight_filtration _) hd.le
  · unfold normalized_norm bounded_height_framework.height_bound_monomial_system.log_house negation_vector
    rw [div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    refine max_le (one_le_pow₀ (le_max_left _ _)) ((norm_le_house_power_degree x).trans ?_)
    exact pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _
  · unfold normalized_norm
    rw [map_mul, ← add_div]
    exact div_le_div_of_nonneg_right (p_adic_val_mul_le _ _) hd.le

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_5 (nonzero_label count_bound_formula decay_rate_formula sum_lo_sq_times four_times_k node_scale_map weight_vector_witt_vector_weight_filtration max_poly_weight)

namespace count_bound_decay_rate

theorem formula_count_bound_decay_rate (n k : ℕ) : (count_bound_formula n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [count_bound_formula]

theorem weight_bound_n_plus_one_times_k_sq {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) :
    sum_lo_sq_times n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold sum_lo_sq_times
  rw [Nat.ceil_le, formula_count_bound_decay_rate]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem range_count_bound_decay_rate (k : ℕ) (hk : 1 ≤ k) : 0 < decay_rate_formula k ∧ decay_rate_formula k ≤ 1 / 40 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ hK
  unfold decay_rate_formula
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem inverse_range_x (n k : ℕ) (hk : 1 ≤ k) : 0 < 1 / (count_bound_formula n k : ℝ) ∧ 1 / (count_bound_formula n k : ℝ) ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have z_sub_x_ne_zero : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by nlinarith
  rw [formula_count_bound_decay_rate]
  exact ⟨div_pos one_pos (by linarith), one_div_le_one_div_of_le (by norm_num) z_sub_x_ne_zero⟩

theorem lower_bound_count_bound_decay_rate (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ four_times_k k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [four_times_k, Nat.cast_mul, Nat.cast_ofNat]
  linarith

theorem ratio_a_over_k_bounds (k : ℕ) (hk : 1 ≤ k) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    0 ≤ a / four_times_k k ∧ a / four_times_k k ≤ 1 / 4 := by
  have h4 := lower_bound_count_bound_decay_rate k hk
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem node_scale_map_bounds (n k : ℕ) (hk : 1 ≤ k) : 0 ≤ node_scale_map n k ∧ node_scale_map n k ≤ 1 / 4 := by
  have := range_count_bound_decay_rate k hk
  have := inverse_range_x n k hk
  exact ratio_a_over_k_bounds k hk (by linarith) (by linarith)

theorem quadratic_bound_coefficient_count_bound_decay_rate (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) :
    ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k ≤ 1 / 4 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have residue_ring_hom : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold node_scale_map decay_rate_formula four_times_k
    rw [formula_count_bound_decay_rate]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [e]
  have := ratio_a_over_k_bounds k hk (a := 1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) (by positivity)
      (by linarith)
  simpa [four_times_k] using this.2

theorem tau_weighted_bound_count_bound_decay_rate {ι : Type} (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) (τ : ι → ℝ) (l : ι)
    (h : τ l ≤ 1 / 4) : 0 ≤ (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ∧ (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ≤
        1 / 4 := by
  have ht := node_scale_map_bounds n k hk
  have hκ : (sum_lo_sq_times n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by exact_mod_cast weight_bound_n_plus_one_times_k_sq n k τ l h
  refine ⟨mul_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩
  calc (sum_lo_sq_times n k τ l : ℝ) * node_scale_map n k ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 * node_scale_map n k :=
        mul_le_mul_of_nonneg_right hκ ht.1
    _ ≤ 1 / 4 := quadratic_bound_coefficient_count_bound_decay_rate n k hk hnk

theorem weight_of_mv_polynomial_variable {ι : Type} (w : ι → ℕ) (i : ι) : max_poly_weight w (X i : MvPolynomial ι ℤ) = w i := by
  simp [max_poly_weight, support_X, Finsupp.weight_apply, Finsupp.sum_single_index]

end count_bound_decay_rate

open count_bound_decay_rate in
theorem main_theorem_diophantine_approximation_main_9 : auxiliary_weight_bounds := by
  intro ι n s k τ u hn hnk hτ
  have hk : 1 ≤ k := by omega
  have ht := node_scale_map_bounds n k hk
  have he := range_count_bound_decay_rate k hk
  have hr := inverse_range_x n k hk
  refine ⟨fun l => ⟨Nat.le_ceil _, weight_bound_n_plus_one_times_k_sq n k τ l (hτ l).2⟩, ?_, fun j => ?_⟩
  · intro l
    rcases l with l | (_ | ⟨⟨j, f⟩, a⟩)
    · exact tau_weighted_bound_count_bound_decay_rate n k hk hnk τ l (hτ l).2
    · exact ht
    · fin_cases a <;> simp only [evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, mv_poly_variable_map, weight_of_mv_polynomial_variable] <;> simp
      · exact inv_le_one_of_one_le₀ (by linarith [lower_bound_count_bound_decay_rate k hk])
      · simpa [one_div] using tau_weighted_bound_count_bound_decay_rate n k hk hnk τ (u j) (hτ (u j)).2
      · simpa [one_div] using ratio_a_over_k_bounds k hk (a := 1 / 4 + decay_rate_formula k) (by linarith) (by linarith)
      · simpa [one_div] using ratio_a_over_k_bounds k hk (a := 1 / (count_bound_formula n k : ℝ) + 2 * decay_rate_formula k) (by linarith)
            (by linarith)
  · simp [evaluation_with_poly_map, weight_vector_witt_vector_weight_filtration, nonzero_label, mv_poly_variable_map, weight_of_mv_polynomial_variable]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open NumberField
open bounded_height_framework.height_bound_monomial_system (log_house)
open bounded_height_framework.E.diophantine_approximation_main_5 (scaled_k_pow8 four_times_k shifted_ratio)

namespace mean_log_abs_norm_properties

variable {F : Type} [Field F] [NumberField F]

theorem mean_log_abs_norm_zero (hH : house_bound_and_subadditive_height) : normalized_norm (0 : 𝓞 F) = 0 := by
  obtain ⟨-, -, -, h0, h1, -⟩ := hH F 0 0
  have : log_house (0 : 𝓞 F) = 0 := by simp [bounded_height_framework.height_bound_monomial_system.log_house, NumberField.house]
  linarith

theorem weight_submultiplicative_product (hH : house_bound_and_subadditive_height) (M : 𝓞 F) (f : ℕ → 𝓞 F) (t : ℕ) :
    normalized_norm (M * ∏ i ∈ Finset.range t, f i) ≤ normalized_norm M + ∑ i ∈ Finset.range t, normalized_norm (f i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    have := (hH F (M * ∏ i ∈ Finset.range t, f i) (f t)).2.2.2.2.2
    linarith

end mean_log_abs_norm_properties

open mean_log_abs_norm_properties in
theorem main_factorization_bound_diophantine_approximation_main_9_3 : main_factorization_bound_diophantine_approximation_main_9_2 := by
  intro hH F _ _ ι n s k hn hnk hsk J z u g τ γ M left_kernel_of_one_minus_eps hz hg hM h_main
  have transition_matrix_existence : 0 < k := lt_of_lt_of_le hn hnk
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast transition_matrix_existence
  have h_k_pos : (0 : ℝ) < k := by linarith
  have k_ne_m : (k : ℝ) ≠ 0 := ne_of_gt h_k_pos
  have hinv : (0 : ℝ) < 1 / k := one_div_pos.mpr h_k_pos
  have hL : ∀ j, 0 ≤ normalized_norm (z (u j)) ∧ normalized_norm (z (u j)) ≤ J / 4 := by
    intro j
    obtain ⟨-, -, -, h0, h1, -⟩ := hH F (z (u j)) 1
    obtain ⟨h2, h3⟩ := hz (u j)
    exact ⟨h0, by nlinarith⟩
  have kernel_nonzero : ∀ j < s, z (u j) ≠ 0 := by
    intro j hj h0
    obtain ⟨-, hγ, hγ'⟩ := hg j hj
    rw [h0, mean_log_abs_norm_zero hH, zero_div, mul_zero] at hγ'
    linarith
  have hB : product_with_multiplier s z u M ≠ 0 := by
    unfold product_with_multiplier
    refine mul_ne_zero hM ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact kernel_nonzero j j.isLt
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ((four_times_k k : ℕ) : ℝ) = 4 * k := by simp [four_times_k]
  have scaled_k_pow8_eq : ((scaled_k_pow8 k : ℕ) : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [scaled_k_pow8]
  refine ⟨fun j hj => ?_, hB, ?_⟩
  · obtain ⟨h_gj_eq_zero, h_diag_bound, hγ'⟩ := hg j hj
    have four_k_positive : (0 : ℝ) < 4 * k := by linarith
    have e1 : shifted_ratio k γ j = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) := by simp [shifted_ratio, eval2_homogeneous_scaling_compatible_embedding_lifting]
    refine ⟨?_, kernel_nonzero j hj, ?_, ?_, ?_, ?_, ?_⟩
    · show g j ≤ 1000 * k ^ 8
      exact le_trans h_gj_eq_zero (le_trans (Nat.le_self_pow (by norm_num) k)
          (Nat.le_mul_of_pos_left _ (by norm_num)))
    · unfold product_with_multiplier
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun i : Fin s => z (u i))
          (Finset.mem_univ ⟨j, hj⟩)) M
    · rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      nlinarith [(hL j).2]
    · rw [e1]
      have : (0 : ℝ) < 1 / (2 * (k : ℝ)) := one_div_pos.mpr (by linarith)
      exact div_nonneg (by linarith) four_k_positive.le
    · have e2 : (g j : ℝ) * (normalized_norm (z (u j)) / ((four_times_k k : ℕ) * J)) =
          (g j * (normalized_norm (z (u j)) / J)) / (4 * k) := by
        rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; field_simp
      rw [e1, e2, scaled_k_pow8_eq]
      have hmid : (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (8 * (k : ℝ) ^ 2) =
          (γ j + 1 / k) / (4 * k) := by
        field_simp; ring
      have transfer_prop_a : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk (by norm_num)
      have h_j_bound_2 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (8 * (k : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have log_height_division_bound : (γ j + 1 / k) / (4 * k) ≤ (g j * (normalized_norm (z (u j)) / J)) / (4 * k) := by gcongr
      linarith
    · have length_le_diam : normalized_norm (z (u j)) / J ≤ 1 / 4 := by
        rw [div_le_iff₀ left_kernel_of_one_minus_eps]; linarith [(hL j).2]
      have h_div_nonneg_3 : 0 ≤ normalized_norm (z (u j)) / J := div_nonneg (hL j).1 left_kernel_of_one_minus_eps.le
      have hgk : (g j : ℝ) ≤ k := by exact_mod_cast h_gj_eq_zero
      have := mul_le_mul hgk length_le_diam h_div_nonneg_3 (by linarith)
      nlinarith
  · have h_alg_indep_basis : normalized_norm (product_with_multiplier s z u M) ≤ (k : ℝ) * J + k * (J / 4) := by
      unfold product_with_multiplier
      rw [Fin.prod_univ_eq_prod_range (fun j => z (u j)) s]
      refine (weight_submultiplicative_product hH M _ s).trans ?_
      have hsum : ∑ i ∈ Finset.range s, normalized_norm (z (u i)) ≤ ∑ _i ∈ Finset.range s, J / 4 :=
        Finset.sum_le_sum fun i _ => (hL i).2
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hs : (s : ℝ) ≤ k := by exact_mod_cast hsk
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ J / 4)
      linarith
    rw [scaled_k_pow8_eq, eval2_homogeneous_scaling_compatible_embedding_lifting]
    have truncated_lemma_2 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk
    have := mul_le_mul_of_nonneg_right truncated_lemma_2 (by positivity : (0 : ℝ) ≤ k * J)
    nlinarith

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5
open MvPolynomial

theorem Tag_map_monotone : map_commutes_with_construction_diophantine_approximation_main_9_3 := by
  intro ι s R R' _ _ σ w E U
  unfold weighted_homogenization_diophantine_approximation_main_9
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_5

end

end
