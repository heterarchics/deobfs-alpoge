module

public import Proofs.combinatorial_prime_encoding

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable.galois_coefficient_smoothed_partial_sum_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation Real

section dual_homogenization

variable {G : Type*} [Group G] [Fintype G]

open Classical in
noncomputable def single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds (f : G → ℝ → ℝ) (h_intro_28 : G) : G → ℝ → ℝ :=
  fun τ u => if τ = h_intro_28 then f h_intro_28 u else 0

theorem single_element_preserves_property {f : G → ℝ → ℝ} (hf : chain_and_tails_property f) (h_intro_28 : G) : chain_and_tails_property (single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28) := by
  intro τ
  by_cases h : τ = h_intro_28
  · have e : single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28 τ = f h_intro_28 := by funext u; simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h]
    rw [e]; exact hf h_intro_28
  · have e : single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28 τ = fun _ => 0 := by funext u; simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h]
    rw [e]; exact ⟨measurable_const, 0, fun _ =>     by simp⟩

theorem bounded_compactly_supported_integral_bound {f : G → ℝ → ℝ} (hf : chain_and_tails_property f) {n A w T : ℝ} (hw : 0 ≤ w)
    (hn : ∀ τ u, |f τ u| ≤ n) (hs : ∀ τ u, f τ u ≠ 0 → A ≤ u ∧ u < A + w) :
    |weighted_integral_sum_spectral_character_approximation T f| ≤ Fintype.card G * (n * w * rexp (-A)) ∧
      |top_val T f| ≤ Fintype.card G * (n * w) := by
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := (abs_nonneg _).trans (hn 1 0)
  have key : ∀ h_intro_28 : G, |∫ u in (0 : ℝ)..T, f h_intro_28 u * rexp (-u)| ≤ n * w * rexp (-A) ∧
      |∫ u in (0 : ℝ)..T, f h_intro_28 u| ≤ n * w := by
    intro h_intro_28
    obtain ⟨h1, h2⟩ := single_support_integral_bound (T := T) (single_element_preserves_property hf h_intro_28) hw
      (fun τ u => by
        by_cases h : τ = h_intro_28
        · rw [show single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28 τ u = f h_intro_28 u by simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h]]; exact hn h_intro_28 u
        · rw [show single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28 τ u = 0 by simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h], abs_zero]; exact quadratic_form_real_part_nonnegativity)
      h_intro_28 (fun τ h u => by simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h])
      (fun u hu => hs h_intro_28 u (by simpa [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds] using hu))
    have e1 : weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28) = ∫ u in (0 : ℝ)..T, f h_intro_28 u * rexp (-u) := by
      rw [weighted_integral_sum_spectral_character_approximation, Finset.sum_eq_single h_intro_28 (fun τ _ h => by simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h]) (by simp)]
      simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds]
    have e2 : top_val T (single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds f h_intro_28) = ∫ u in (0 : ℝ)..T, f h_intro_28 u := by
      rw [top_val, Finset.sum_eq_single h_intro_28 (fun τ _ h => by simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds, h]) (by simp)]
      simp [single_element_indicator_function_galois_coefficient_smoothed_partial_sum_bounds]
    rw [← e1, ← e2]
    exact ⟨h1, h2⟩
  constructor
  · calc |weighted_integral_sum_spectral_character_approximation T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u * rexp (-u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ alg_hom : G, n * w * rexp (-A) := Finset.sum_le_sum fun τ _ => (key τ).1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · calc |top_val T f| ≤ ∑ τ, |∫ u in (0 : ℝ)..T, f τ u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ alg_hom : G, n * w := Finset.sum_le_sum fun τ _ => (key τ).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem double_sum_transform_identity (T : ℝ) (e : ι → F) (X : ι → F → G → ℝ → ℝ)
    (hX : ∀ i u, chain_and_tails_property (X i u)) :
    ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T (affine_combination_sum e X index_map_fin2_to_fin7) =
      (Fintype.card F : ℝ) ^ 2 * weighted_integral_sum_spectral_character_approximation T (∑ i, average_over_f (X i)) := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have inner : ∀ i, ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T (X i (index_map_fin2_to_fin7.1 * e i + index_map_fin2_to_fin7.2)) =
      Fintype.card F * ∑ u, weighted_integral_sum_spectral_character_approximation T (X i u) := by
    intro i
    have h1 : ∀ a : F, ∑ b : F, weighted_integral_sum_spectral_character_approximation T (X i (a * e i + b)) = ∑ u, weighted_integral_sum_spectral_character_approximation T (X i u) :=
      fun a => Fintype.sum_equiv (Equiv.addLeft (a * e i)) _ _ fun b => rfl
    rw [Fintype.sum_prod_type' (fun a b => weighted_integral_sum_spectral_character_approximation T (X i (a * e i + b)))]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hm : ∀ i, chain_and_tails_property (average_over_f (X i)) := fun i =>
    chain_and_tails_property.smul _ (bounded_measurable_finsum _ _ fun u _ => hX i u)
  have rhs : weighted_integral_sum_spectral_character_approximation T (∑ i, average_over_f (X i)) =
      ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, weighted_integral_sum_spectral_character_approximation T (X i u) := by
    rw [transform_additive_finset T _ _ fun i _ => hm i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [average_over_f, transform_smul_prime_sum_bounded_measurable, transform_additive_finset T _ _ fun u _ => hX i u]
  calc ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T (affine_combination_sum e X index_map_fin2_to_fin7)
      = ∑ index_map_fin2_to_fin7 : F × F, ∑ i, weighted_integral_sum_spectral_character_approximation T (X i (index_map_fin2_to_fin7.1 * e i + index_map_fin2_to_fin7.2)) :=
        Finset.sum_congr rfl fun index_map_fin2_to_fin7 _ => transform_additive_finset T _ _ fun i _ => hX i _
    _ = ∑ i, ∑ index_map_fin2_to_fin7 : F × F, weighted_integral_sum_spectral_character_approximation T (X i (index_map_fin2_to_fin7.1 * e i + index_map_fin2_to_fin7.2)) := Finset.sum_comm
    _ = ∑ i, (Fintype.card F : ℝ) * ∑ u, weighted_integral_sum_spectral_character_approximation T (X i u) :=
        Finset.sum_congr rfl fun i _ => inner i
    _ = _ := by
        rw [rhs, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, mul_assoc, mul_inv_cancel_left₀ hc]

theorem double_sum_average_identity (Φ : F × F → ℝ) :
    ∑ index_map_fin2_to_fin7, Φ index_map_fin2_to_fin7 = (Fintype.card F : ℝ) ^ 2 * normalized_double_sum Φ := by
  have hc : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [normalized_double_sum, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end dual_homogenization

section measure_minkowski_constructions

theorem partial_sum_vanishes_beyond_support {ideal_witness : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (ideal_witness : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (j : ℕ) (hj : β₀ < ((j : ℝ) + 1) * η) :
    (reversed_projection ideal_witness f j : ℝ) = 0 := by
  by_contra h
  have h' : f ((ideal_witness : ℤ) - 1 - j) ≠ 0 := fun h0 => h (by simp [reversed_projection, h0])
  obtain ⟨h1, -⟩ := hf _ h'
  have h2 : ((j : ℝ) + 1) ≤ ideal_witness := by exact_mod_cast (by omega : j + 1 ≤ ideal_witness)
  have := mul_le_mul_of_nonneg_right h2 hη.le
  linarith

theorem smoothed_partial_sum_properties {ideal_witness m : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (ideal_witness : ℝ) * η ≤ β₀) {f : ℤ → ℕ}
    (hf : ∀ k, f k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (hm : ∀ k, f k ≤ m) (s : ℕ) :
    Measurable (stepped_function_value η (fun j => (reversed_projection ideal_witness f j : ℝ)) s) ∧
      (∀ u, |stepped_function_value η (fun j => (reversed_projection ideal_witness f j : ℝ)) s u| ≤ m) ∧
      (∀ u, 0 ≤ stepped_function_value η (fun j => (reversed_projection ideal_witness f j : ℝ)) s u) ∧
      ∀ u, stepped_function_value η (fun j => (reversed_projection ideal_witness f j : ℝ)) s u ≠ 0 → (s : ℝ) * η ≤ u ∧ u < s * η + β₀ := by
  refine ⟨measurable_partial_sum _ _ _, fun u => partial_sum_bounded (Nat.cast_nonneg _) (fun j => ?_) _ _,
    fun u => ?_, fun u hu => support_interval_membership hη (fun j hj => partial_sum_vanishes_beyond_support hη hβ hf j hj) hu⟩
  · show |(reversed_projection ideal_witness f j : ℝ)| ≤ m
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hm ((ideal_witness : ℤ) - 1 - j)
  · unfold stepped_function_value
    split_ifs
    · exact Nat.cast_nonneg _
    · exact le_rfl

theorem exponential_weighted_integral_identity {x η : ℝ} (hx : 0 < x) (hη : 0 < η) {K s ideal_witness m : ℕ}
    (hK : (K : ℝ) * η = Real.log x) (hs : s + ideal_witness ≤ K) (d : ℤ → ℕ)
    (hd : ∀ i, d i ≠ 0 → 0 ≤ i ∧ i < ideal_witness) (hdm : ∀ i, d i ≤ m) :
    Real.exp ((((K : ℤ) - s - ideal_witness : ℤ) : ℝ) * η) * grid_function_type.wt (grid_function_type.exists_J_prime_halved d) η m 0 ideal_witness =
      x * ∫ u in (0 : ℝ)..Real.log x, stepped_function_value η (fun j => (reversed_projection ideal_witness d j : ℝ)) s u * Real.exp (-u) := by
  have h1 := wt_integral_formula_prime_sum_bounded_measurable hx hη hK (s := s) (m := m) (ψ := reversed_projection ideal_witness d) (fun j => hdm _)
    (fun j hj => by
      have hj' : d ((ideal_witness : ℤ) - 1 - j) ≠ 0 := hj
      obtain ⟨h1, -⟩ := hd _ hj'
      omega)
  rw [← h1]
  have h2 : shifted_reversed_index K s (reversed_projection ideal_witness d) = fun i => d (i - ((K : ℤ) - s - ideal_witness)) :=
    reverse_index_prime_sum_bounded_measurable K s ideal_witness d hd hs
  rw [h2]
  show _ = grid_function_type.wt (fun j k => grid_function_type.exists_J_prime_halved d j (k - ((K : ℤ) - s - ideal_witness))) η m 0 K
  rw [wt_window_independent (fun j k => grid_function_type.exists_J_prime_halved d j (k - ((K : ℤ) - s - ideal_witness))) η m
    (k₀' := 0 + ((K : ℤ) - s - ideal_witness)) (k₁' := (ideal_witness : ℤ) + ((K : ℤ) - s - ideal_witness)) (fun j k hjk => ?_),
    wt_shift_index]
  have moller_character_formula : d (k - ((K : ℤ) - s - ideal_witness)) ≠ 0 := by
    intro h0
    apply hjk
    simp [grid_function_type.exists_J_prime_halved, h0]
  obtain ⟨h3, h4⟩ := hd _ moller_character_formula
  constructor <;> constructor <;> omega

end measure_minkowski_constructions

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
theorem galois_coefficient_degree_and_support_bound (D : combinatorial_data_prime_sum_bounded_measurable F) {ideal_witness : ℕ}
    (h_g_le_b : ∀ n t k, D.g n t k ≤ n) (g'_bound : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (n : ℕ) (τ : L ≃ₐ[ℚ] L)
    (ν : Fin (D.power_bound_property n) ⊕ Fin (D.centralizer_extension n)) (τ' : L ≃ₐ[ℚ] L) :
    (∀ k, galois_indexed_function L (D.g n) (D.g' n) τ ν τ' k ≤ n) ∧
      ∀ k, galois_indexed_function L (D.g n) (D.g' n) τ ν τ' k ≠ 0 → 0 ≤ k ∧ k < ideal_witness := by
  rcases ν with t | t
  · by_cases h : τ' = τ
    · have e : galois_indexed_function L (D.g n) (D.g' n) τ (.inl t) τ' = D.g n t := by simp [galois_indexed_function, h]
      rw [e]; exact ⟨h_g_le_b n t, hg n t⟩
    · have e : galois_indexed_function L (D.g n) (D.g' n) τ (.inl t) τ' = fun _ => 0 := by simp [galois_indexed_function, h]
      rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ hk => absurd rfl hk⟩
  · exact ⟨g'_bound n t _, hg' n t _⟩

open Classical in
theorem galois_coefficient_as_partial_sum (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (ideal_witness : ℕ) (k : ι) (a : F)
    (r : Fin (D.Q (num k))) (ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k))) (τ' : L ≃ₐ[ℚ] L) :
    coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness ⟨k, a, r, ν⟩ τ' =
      reversed_projection ideal_witness (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ') := by
  rcases ν with t | t
  · funext j
    by_cases h : τ' = approximation_step_frobenius_approximation_convergence k
    · simp [coefficient_function, galois_indexed_function, reversed_projection, h]
    · simp [coefficient_function, galois_indexed_function, reversed_projection, h]
  · rfl

theorem smoothed_galois_coefficient_properties (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {ideal_witness : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (ideal_witness : ℝ) * η ≤ β₀)
    (h_g_le_b : ∀ n t k, D.g n t k ≤ n) (g'_bound : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (n : extended_index_type_prime_sum_bounded_measurable D num) (τ : L ≃ₐ[ℚ] L) :
    Measurable (stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j : ℝ)) (start n.1)) ∧
      (∀ u, |stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j : ℝ)) (start n.1) u| ≤ num n.1) ∧
      (∀ u, 0 ≤ stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j : ℝ)) (start n.1) u) ∧
      ∀ u, stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j : ℝ)) (start n.1) u ≠ 0 →
        (start n.1 : ℝ) * η ≤ u ∧ u < start n.1 * η + β₀ := by
  obtain ⟨k, a, r, ν⟩ := n
  obtain ⟨hle, hsupp⟩ := galois_coefficient_degree_and_support_bound L D h_g_le_b g'_bound hg hg' (num k) (approximation_step_frobenius_approximation_convergence k) ν τ
  rw [galois_coefficient_as_partial_sum]
  exact smoothed_partial_sum_properties hη hβ hsupp hle (start k)

theorem smoothed_galois_satisfies_property (D : combinatorial_data_prime_sum_bounded_measurable F) (num : ι → ℕ) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (start : ι → ℕ)
    {ideal_witness : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (ideal_witness : ℝ) * η ≤ β₀)
    (h_g_le_b : ∀ n t k, D.g n t k ≤ n) (g'_bound : ∀ n t b k, D.g' n t b k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (n : extended_index_type_prime_sum_bounded_measurable D num) :
    chain_and_tails_property (fun τ u => stepped_function_value η (fun j => (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j : ℝ)) (start n.1) u) := fun τ =>
  let h := smoothed_galois_coefficient_properties L D num approximation_step_frobenius_approximation_convergence start hη hβ h_g_le_b g'_bound hg hg' n τ
  ⟨h.1, num n.1, h.2.1⟩

open Classical in
theorem double_sum_galois_transform_identity {ν β : Type} [Fintype ν] [Fintype β] (T η : ℝ) (block_diagonal_matrix_house_bound_infrastructure : ν → β)
    (start : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ)
    (hψ : ∀ n, chain_and_tails_property (fun τ u => stepped_function_value η (fun j => (ψ n τ j : ℝ)) (start n) u)) :
    ∑ b, weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) =
      ∑ n, weighted_integral_sum_spectral_character_approximation T (fun τ u => stepped_function_value η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
  calc ∑ b, weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b)
      = ∑ b, ∑ n ∈ Finset.univ.filter (fun n => block_diagonal_matrix_house_bound_infrastructure n = b),
          weighted_integral_sum_spectral_character_approximation T (fun τ u => stepped_function_value η (fun j => (ψ n τ j : ℝ)) (start n) u) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← transform_additive_finset T _ _ fun n _ => hψ n]
        congr 1
        funext τ u
        simp only [fiber_sum_definition_prime_sum_bounded_measurable, Finset.sum_apply]
    _ = _ := Finset.sum_fiberwise _ _ _

open Classical in
theorem aux_function_nonneg_and_bounded (D : combinatorial_data_prime_sum_bounded_measurable F) (e : ι → F) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ)
    {ideal_witness : ℕ} {η β₀ : ℝ} (hη : 0 < η) (hβ : (ideal_witness : ℝ) * η ≤ β₀)
    (g'_bound : ∀ n t b k, D.g' n t b k ≤ n)
    (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (T : ℝ)
    (x : Σ k : ι, F × Fin (D.Q (num k)) × Fin (D.centralizer_extension (num k))) :
    (0 ≤ T → 0 ≤ weighted_integral_sum_spectral_character_approximation T
        (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x))) ∧
      |weighted_integral_sum_spectral_character_approximation T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀ * rexp (-((start x.1 : ℝ) * η))) ∧
      |top_val T (fiber_sum_definition_prime_sum_bounded_measurable L η (encoding_map D e num) (fun n => start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness) (.inr x))| ≤
        Fintype.card (L ≃ₐ[ℚ] L) * (num x.1 * β₀) := by
  obtain ⟨k, a, r, t⟩ := x
  rw [evaluation_decomposition_at_inr]
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have fa := fun τ : L ≃ₐ[ℚ] L => smoothed_partial_sum_properties hη hβ (hg' (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k)))
    (g'_bound (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k))) (start k)
  have hf : chain_and_tails_property (fun τ u => stepped_function_value η
      (fun j => (reversed_projection ideal_witness (D.g' (num k) t (decide (τ = approximation_step_frobenius_approximation_convergence k))) j : ℝ)) (start k) u) :=
    fun τ => ⟨(fa τ).1, num k, (fa τ).2.1⟩
  obtain ⟨h1, h2⟩ := bounded_compactly_supported_integral_bound (T := T) hf hw (fun τ u => (fa τ).2.1 u)
    (fun τ u hu => (fa τ).2.2.2 u hu)
  refine ⟨fun hT => ?_, h1, h2⟩
  exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
    mul_nonneg ((fa τ).2.2.1 u) (Real.exp_pos _).le

open Classical in
theorem sum_product_bound_galois_coefficient_smoothed_partial_sum_bounds (D : combinatorial_data_prime_sum_bounded_measurable F) {ideal_witness : ℕ} {η β₀ : ℝ} (hη : 0 < η)
    (hβ : (ideal_witness : ℝ) * η ≤ β₀) (h_g_le_b : ∀ n t k, D.g n t k ≤ n)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness) (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L))
    (num start : ι → ℕ) (T : ℝ) (i : ι) :
    (∀ u, chain_and_tails_property (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start i u)) ∧
      (∀ u τ v, 0 ≤ localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start i u τ v) ∧
      ∑ u, weighted_integral_sum_spectral_character_approximation T (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start i u) *
          top_val T (localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start i u) ≤
        (D.power_bound_property (num i) * D.Q (num i) : ℕ) *
          ((num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η))) := by
  set X := localized_averaged_seq η (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ approximation_step_frobenius_approximation_convergence num start i with h_ratio_quantity_eq
  have hw : 0 ≤ β₀ := le_trans (by positivity) hβ
  have h_alg_independent : ∀ o : Option (Fin (D.power_bound_property (num i))), (∀ j, |option_to_seq (real_valued_g D ideal_witness (num i)) o j| ≤ num i) ∧
      (∀ j, 0 ≤ option_to_seq (real_valued_g D ideal_witness (num i)) o j) ∧
      ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → option_to_seq (real_valued_g D ideal_witness (num i)) o j = 0 := by
    intro o
    cases o with
    | none => exact ⟨fun _ => by simp [option_to_seq], fun _ => le_rfl, fun _ _ => rfl⟩
    | some t =>
      refine ⟨fun j => ?_, fun j => Nat.cast_nonneg _, fun j hj => partial_sum_vanishes_beyond_support hη hβ (hg _ t) j hj⟩
      show |(reversed_projection ideal_witness (D.g (num i) t) j : ℝ)| ≤ num i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h_g_le_b (num i) t ((ideal_witness : ℤ) - 1 - j)
  have hX : ∀ u, chain_and_tails_property (X u) := by
    intro u τ
    refine ⟨?_, num i, fun v => ?_⟩
    · rw [h_ratio_quantity_eq]; unfold localized_averaged_seq
      split_ifs
      · exact measurable_partial_sum _ _ _
      · exact measurable_const
    · rw [h_ratio_quantity_eq]; unfold localized_averaged_seq
      split_ifs
      · exact partial_sum_bounded (Nat.cast_nonneg _) (h_alg_independent _).1 _ _
      · simp
  have hpos : ∀ u τ v, 0 ≤ X u τ v := by
    intro u τ v
    rw [h_ratio_quantity_eq]; unfold localized_averaged_seq
    split_ifs
    · unfold stepped_function_value
      split_ifs
      · exact (h_alg_independent _).2.1 _
      · exact le_rfl
    · exact le_rfl
  refine ⟨hX, hpos, ?_⟩
  set b := (num i : ℝ) ^ 2 * β₀ ^ 2 * rexp (-((start i : ℝ) * η)) with hb
  have corollary_Q : 0 ≤ b := by positivity
  have hP : ∀ u, weighted_integral_sum_spectral_character_approximation T (X u) * top_val T (X u) ≤ if (∃ p, D.y (num i) p = u) then b else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨h1, h2⟩ := single_support_integral_bound (T := T) (hX u) hw (n := num i) (A := (start i : ℝ) * η)
        (fun τ v => by
          rw [h_ratio_quantity_eq]; unfold localized_averaged_seq
          split_ifs
          · exact partial_sum_bounded (Nat.cast_nonneg _) (h_alg_independent _).1 _ _
          · simp)
        (approximation_step_frobenius_approximation_convergence i) (fun τ hτ v => by rw [h_ratio_quantity_eq]; simp [localized_averaged_seq, Ne.symm hτ])
        (fun v boolean_component_weight => by
          rw [h_ratio_quantity_eq] at boolean_component_weight; unfold localized_averaged_seq at boolean_component_weight
          split_ifs at boolean_component_weight
          · exact support_interval_membership hη (h_alg_independent _).2.2 boolean_component_weight
          · exact absurd rfl boolean_component_weight)
      calc weighted_integral_sum_spectral_character_approximation T (X u) * top_val T (X u) ≤ |weighted_integral_sum_spectral_character_approximation T (X u) * top_val T (X u)| := le_abs_self _
        _ = |weighted_integral_sum_spectral_character_approximation T (X u)| * |top_val T (X u)| := abs_mul _ _
        _ ≤ (num i * β₀ * rexp (-((start i : ℝ) * η))) * (num i * β₀) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = b := by rw [hb]; ring
    · have h0 : X u = 0 := by
        funext τ v
        rw [h_ratio_quantity_eq]
        simp [localized_averaged_seq, combinatorial_data_prime_sum_bounded_measurable.ρ, hu, option_to_seq, stepped_function_value]
      simp [h0, weighted_integral_sum_spectral_character_approximation, top_val]
  have hcard : (Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card ≤
      D.power_bound_property (num i) * D.Q (num i) := by
    calc _ ≤ (Finset.univ.image (D.y (num i))).card :=
          Finset.card_le_card fun u hu => by simpa using hu
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  calc ∑ u, weighted_integral_sum_spectral_character_approximation T (X u) * top_val T (X u)
      ≤ ∑ u, (if (∃ p, D.y (num i) p = u) then b else 0) := Finset.sum_le_sum fun u _ => hP u
    _ = ((Finset.univ.filter fun u => ∃ p, D.y (num i) p = u).card : ℝ) * b := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) corollary_Q

end Field

end spectral_character_approximation.prime_sum_bounded_measurable.galois_coefficient_smoothed_partial_sum_bounds
