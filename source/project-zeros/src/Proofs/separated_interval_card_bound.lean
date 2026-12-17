module

public import Proofs.weighted_sum_bound_2
public import Proofs.filtration_coefficient_bounds
public import Proofs.asymptotic_growth_bounds

@[expose] public section

namespace spectral_character_approximation.prime_sum_bounded_measurable

open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.filtration_coefficient_bounds
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem card_bound_separated_starts {G ι : Type} [Fintype G] [Fintype ι] (approximation_step_frobenius_approximation_convergence : ι → G) (start : ι → ℕ)
    {η β l : ℝ} (hη : 0 < η) (hβ : 0 < β) (hl : 0 ≤ l) (hw : ∀ i, (start i : ℝ) * η + β ≤ l)
    (hd : ∀ i j, i ≠ j → approximation_step_frobenius_approximation_convergence i = approximation_step_frobenius_approximation_convergence j →
      (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) :
    (Fintype.card ι : ℝ) ≤ Fintype.card G * (l / β + 1) := by
  classical
  have key : ∀ a b : ι, (start a : ℝ) * η + β < start b * η →
      ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start b : ℝ) * η / β⌋₊ := by
    intro a b hab
    have h0 : 0 ≤ (start a : ℝ) * η / β := by positivity
    have h1 : (start a : ℝ) * η / β + 1 ≤ (start b : ℝ) * η / β := by
      rw [div_add_one hβ.ne', div_le_div_iff_of_pos_right hβ]
      linarith
    calc ⌊(start a : ℝ) * η / β⌋₊ < ⌊(start a : ℝ) * η / β⌋₊ + 1 := Nat.lt_succ_self _
      _ = ⌊(start a : ℝ) * η / β + 1⌋₊ := (Nat.floor_add_one h0).symm
      _ ≤ ⌊(start b : ℝ) * η / β⌋₊ := Nat.floor_le_floor h1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ g : G, (((Finset.univ.filter fun i => approximation_step_frobenius_approximation_convergence i = g).card : ℕ) : ℝ) ≤ l / β + 1 := by
    intro g
    have is_unit_preserved_under_ring_map : ∀ i ∈ Finset.univ.filter (fun i => approximation_step_frobenius_approximation_convergence i = g),
        ⌊(start i : ℝ) * η / β⌋₊ ∈ Finset.range (⌊l / β⌋₊ + 1) := by
      intro i _
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_floor
      rw [div_le_div_iff_of_pos_right hβ]
      linarith [hw i]
    have hinj : Set.InjOn (fun i => ⌊(start i : ℝ) * η / β⌋₊)
        (Finset.univ.filter (fun i => approximation_step_frobenius_approximation_convergence i = g) : Set ι) := by
      intro i hi j hj hij
      by_contra kernel_nonzero_2
      have hi' : approximation_step_frobenius_approximation_convergence i = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have hj' : approximation_step_frobenius_approximation_convergence j = g := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      rcases hd i j kernel_nonzero_2 (hi'.trans hj'.symm) with h | h
      · exact (key i j h).ne hij
      · exact (key j i h).ne hij.symm
    have hc := Finset.card_le_card_of_injOn _ (fun i hi => is_unit_preserved_under_ring_map i hi) hinj
    rw [Finset.card_range] at hc
    have hfl := Nat.floor_le (div_nonneg hl hβ.le)
    calc (((Finset.univ.filter fun i => approximation_step_frobenius_approximation_convergence i = g).card : ℕ) : ℝ) ≤ ((⌊l / β⌋₊ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
      _ ≤ l / β + 1 := by push_cast; linarith
  have hcard : Fintype.card ι = ∑ g : G, (Finset.univ.filter fun i => approximation_step_frobenius_approximation_convergence i = g).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_coe.2 (Finset.mem_univ (approximation_step_frobenius_approximation_convergence i)))
  rw [hcard, Nat.cast_sum]
  calc ∑ g : G, (((Finset.univ.filter fun i => approximation_step_frobenius_approximation_convergence i = g).card : ℕ) : ℝ) ≤ ∑ _g : G, (l / β + 1) :=
        Finset.sum_le_sum fun g _ => house_one_le_one_house_function_and_theta_polynomials g
    _ = Fintype.card G * (l / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

open Classical in
theorem main_inequality_estimate_prime_sum_bounded_measurable (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (q : ℕ) [NeZero q] (D : combinatorial_data_prime_sum_bounded_measurable F)
    {ideal_witness K₀ c : ℕ} {B x h η β ε δ a' false_paired_element_from_galois A integral_valuation_lift group_action_orbit_separation M : ℝ} (hx : 1 < x) (hg : g.β = h) (h_remainder_9 : g.η = η)
    (hK : (g.K : ℝ) * η = Real.log x) (h_theta_param_2 : discriminant_support_conditions D ideal_witness K₀ η β) (hh : 0 < h)
    (hε : 0 < ε) (hδ : 0 < δ) (h_divisibility_2 : 0 ≤ integral_valuation_lift) (orbit_separation_2 : 0 ≤ group_action_orbit_separation)
    (h_intro_21 : ∀ h' : ℝ, h ≤ h' → h' ≤ h * x → galois_siegel_lemma_conditions w c B x sc h')
    (h_m_le_j : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0, (∀ τ, decreasing_truncated_sequence_prop sc.n (a τ)) → (∀ τ, g.consistent_weighting (a τ)) →
      (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.valuation_lifting sc q a))
    (h_surj_2 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ, galois_siegel_lemma_conditions w c B x sc h' →
      ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.power_bound_property n) ⊕ Fin (D.centralizer_extension n), w.valuation_lifting sc ((fun _ => q) ν)
          fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g n) (D.g' n) τ ν τ')) h' η,
        large_sieve_condition w J (x ^ a')
          (h' * (∑ ν : Fin (D.power_bound_property n) ⊕ Fin (D.centralizer_extension n), ∑ τ' : L ≃ₐ[ℚ] L,
              grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g n) (D.g' n) τ ν τ')) η n 0 ideal_witness) * Real.log q +
            D.power_bound_property n * h' * n ^ 2 * (integral_valuation_lift * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))))
    (component_eval : ∀ (ν β' : Type) [Fintype ν] [DecidableEq ν] [Fintype β'] [DecidableEq β'] (block_diagonal_matrix_house_bound_infrastructure : ν → β'),
      (Fintype.card ν : ℝ) ≤ x ^ false_paired_element_from_galois → (Fintype.card β' : ℝ) ≤ x ^ false_paired_element_from_galois →
      (∀ b, ((Finset.univ.filter fun n => block_diagonal_matrix_house_bound_infrastructure n = b).card : ℝ) ≤ x) →
      ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β ≤ Real.log x) →
      (∀ n n', n ≠ n' → block_diagonal_matrix_house_bound_infrastructure n = block_diagonal_matrix_house_bound_infrastructure n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β < start n' * η ∨ (start n' : ℝ) * η + β < start n * η) →
      ∀ D' : ℝ, ∀ J : ∀ n : ν, w.valuation_lifting sc ((fun _ => q) n) fun τ' =>
          grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index g.K (start n) (ψ n τ'))) h η,
        large_sieve_condition w J (x ^ false_paired_element_from_galois) D' (x ^ (-A)) →
        ∑ b, prime_expansion_integral (arith_frob_density L) K₀ (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) ≤
          D' / (h * x) - Real.log q * ∑ b, weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) +
            ∑ b, (weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) *
                top_val (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
              Real.log x ^ 2 * weighted_integral_sum_spectral_character_approximation (Real.log x) (fiber_sum_definition_prime_sum_bounded_measurable L η block_diagonal_matrix_house_bound_infrastructure start ψ b)) +
            group_action_orbit_separation * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
            Fintype.card β' / Real.sqrt x)
    (hKc : ∀ n : ℕ, 1 ≤ D.power_bound_property n ∧ 2 * D.power_bound_property n ≤ Fintype.card F)
    (hQ : ∀ n : ℕ, D.Q n = Fintype.card F / D.power_bound_property n)
    (hBc : ∀ n : ℕ, (D.centralizer_extension n : ℝ) ≤ integral_valuation_lift * D.power_bound_property n)
    (hgx : ∀ n t k, D.g n t k ≤ n) (h_param_ineq_2 : (ideal_witness : ℝ) * η + η ≤ β)
    (hβ : 0 < β) (hM : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (Real.log x / β + 1) ≤ M) (h_eval_eq_zero : M ≤ x)
    (approx_eigen_valuation : M ≤ Fintype.card F)
    (h_factorization_6 : M * (Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift) * (2 * Real.log x * x ^ a' + 1) ≤ x ^ false_paired_element_from_galois)
    (hT : M * (Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift) * x ^ a' ≤ sc.T)
    (hxa : 1 ≤ x ^ a')
    (supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T) (log_support_bound : w.supported_by_K_only ≤ Real.log x) (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (h_sum_bound_3 : 4 * Real.log x * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A))
    (height_one_spectrum_bound_2 : ∀ n : ℕ, x ^ ε ≤ n → (1 + integral_valuation_lift) * (group_action_orbit_separation + Fintype.card (L ≃ₐ[ℚ] L) ^ 2) ≤ Real.log n)
    (h_eps_bound_6 : ∀ n : ℕ, x ^ ε ≤ n →
      Fintype.card (L ≃ₐ[ℚ] L) * integral_valuation_lift * Real.log x ^ 2 ≤ δ / 2 * Real.log x * n)
    (h_log_sq_le_eps : Real.log x ^ 2 ≤ x ^ ε)
    (h_log_bound_89 : Real.log x * sc.T ^ 3 / (h * x) + (1 + M * integral_valuation_lift) / Real.sqrt x ≤ x ^ ε) :
    ∀ (ι : Type) [Fintype ι] (approximation_step_frobenius_approximation_convergence : ι → (L ≃ₐ[ℚ] L)) (num start : ι → ℕ),
      (∀ i, x ^ ε ≤ num i ∧ (num i : ℝ) ≤ x ^ (0.9 : ℝ)) →
      (∀ i, (start i : ℝ) * η + β ≤ Real.log x) →
      (∀ i j, i ≠ j → approximation_step_frobenius_approximation_convergence i = approximation_step_frobenius_approximation_convergence j →
        (start i : ℝ) * η + β < start j * η ∨ (start j : ℝ) * η + β < start i * η) →
      prime_expansion_integral (arith_frob_density L) K₀ (Real.log x)
          (group_indexed_step_sum η (averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start) ≤
        weighted_integral_sum_spectral_character_approximation (Real.log x)
            (group_indexed_step_sum η (averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start) *
          top_val (Real.log x)
            (group_indexed_step_sum η (averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start) /
            Fintype.card (L ≃ₐ[ℚ] L) +
        ∑ i, (num i : ℝ) ^ 2 * Real.exp (-((start i : ℝ) * η)) *
          ((integral_valuation_lift + 1) * Real.log (num i) + δ * Real.log x) +
        Real.exp (ε * Real.log x) * (1 + weighted_integral_sum_spectral_character_approximation (Real.log x)
          (group_indexed_step_sum η (averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start)) := by
  intro ι _ approximation_step_frobenius_approximation_convergence num start hnum hstart hdisj
  classical
  have hx0 : 0 < x := by linarith
  have rank_subset_le : 0 < Real.log x := Real.log_pos hx
  have hη : 0 < η := h_theta_param_2.h_eta_pos_4
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  have hM1 : 1 ≤ M :=
    le_trans (one_le_mul_of_one_le_of_one_le wronskian_valuation_bounds_2 (by linarith [div_pos rank_subset_le hβ])) hM
  have omega1_relation : 0 ≤ M := by linarith
  have spectrum_map_composition_2 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hF0 : (0 : ℝ) ≤ Fintype.card F := by linarith
  have zmod_two_2 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ spectrum_map_composition_2
  have hxe : 1 ≤ x ^ ε := Real.one_le_rpow hx.le hε.le
  have h_log_height_nonneg_4 : 0 ≤ x ^ a' := by linarith
  have valuation_subring_integral : 0 ≤ sc.T := le_trans (by positivity) supported_by_k_3
  have triple_sum_card_le : (Fintype.card ι : ℝ) ≤ M :=
    (card_bound_separated_starts approximation_step_frobenius_approximation_convergence start hη hβ rank_subset_le.le hstart hdisj).trans hM
  have h_finite_dim_4 : Fintype.card ι ≤ Fintype.card F := by exact_mod_cast triple_sum_card_le.trans approx_eigen_valuation
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h_finite_dim_4
  have h_degree_bound_21 : ∀ k, 1 ≤ num k := fun k => by
    have : (1 : ℝ) ≤ num k := hxe.trans (hnum k).1
    exact_mod_cast this
  have h_pow_le_self : x ^ (0.9 : ℝ) ≤ x := by
    calc x ^ (0.9 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
      _ = x := Real.rpow_one x
  have h_num_le_x : ∀ k, (num k : ℝ) ≤ x := fun k => (hnum k).2.trans h_pow_le_self
  have hs : ∀ k, start k + ideal_witness ≤ g.K := by
    intro k
    have h1 : ((start k : ℝ) + ideal_witness + 1) * η ≤ (g.K : ℝ) * η := by
      calc ((start k : ℝ) + ideal_witness + 1) * η = (start k : ℝ) * η + ((ideal_witness : ℝ) * η + η) := by ring
        _ ≤ Real.log x := by linarith [hstart k, h_param_ineq_2]
        _ = (g.K : ℝ) * η := hK.symm
    have h2 : (start k : ℝ) + ideal_witness + 1 ≤ g.K := le_of_mul_le_mul_right h1 hη
    have : start k + ideal_witness + 1 ≤ g.K := by exact_mod_cast h2
    omega
  have h_rat_in_o : ∀ k, D.Q (num k) * D.power_bound_property (num k) ≤ Fintype.card F := fun k => by
    rw [hQ]; exact Nat.div_mul_le_self _ _
  have h_finrank_bound : ∀ (f : ι → ℝ) (c : ℝ), 0 ≤ c → (∀ k, f k ≤ c) → ∑ k, f k ≤ M * c := by
    intro f c hc hf
    calc ∑ k, f k ≤ ∑ _k : ι, c := Finset.sum_le_sum fun k _ => hf k
      _ = Fintype.card ι * c := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ M * c := mul_le_mul_of_nonneg_right triple_sum_card_le hc
  have hper : ∀ k, (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * ((D.power_bound_property (num k) : ℝ) +
        (D.centralizer_extension (num k) : ℝ))) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift) ∧
      (Fintype.card F : ℝ) * ((D.Q (num k) : ℝ) * (D.centralizer_extension (num k) : ℝ)) ≤
        (Fintype.card F : ℝ) ^ 2 * integral_valuation_lift ∧
      (Fintype.card F : ℝ) * (D.Q (num k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := by
    intro k
    have hB := hBc (num k)
    have hq : (D.Q (num k) : ℝ) * D.power_bound_property (num k) ≤ Fintype.card F := by exact_mod_cast h_rat_in_o k
    have hK1 : (1 : ℝ) ≤ D.power_bound_property (num k) := by exact_mod_cast (hKc (num k)).1
    have h_log_height_nonneg_2 : (0 : ℝ) ≤ D.Q (num k) := Nat.cast_nonneg _
    have e1 := mul_le_mul_of_nonneg_left hB (mul_nonneg hF0 h_log_height_nonneg_2)
    have e2 := mul_le_mul_of_nonneg_left hq hF0
    have eval_rename_sum_inr_eq_aeval_map := mul_le_mul_of_nonneg_left hq (mul_nonneg hF0 h_divisibility_2)
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_left hK1 (mul_nonneg hF0 h_log_height_nonneg_2)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have h_card_bound_51 : (Fintype.card (extended_index_type_prime_sum_bounded_measurable D num) : ℝ) ≤ M * ((Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift)) := by
    rw [card_finite_type_prime_sum_bounded_measurable_2]; push_cast
    exact h_finrank_bound _ _ (mul_nonneg (sq_nonneg _) (by linarith)) fun k => (hper k).1
  have card_lt_bound : (Fintype.card (target_type D num) : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 * (1 + M * integral_valuation_lift) := by
    rw [card_finite_type_prime_sum_bounded_measurable_3]; push_cast
    have := h_finrank_bound _ _ (mul_nonneg (sq_nonneg _) h_divisibility_2) fun k => (hper k).2.1
    linarith
  have h_card_sum_3 : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) ≤
      M * (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]; push_cast
    exact h_finrank_bound _ _ (sq_nonneg _) fun k => (hper k).2.2
  have hP0 : 0 ≤ M * (Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift) :=
    mul_nonneg (mul_nonneg omega1_relation (sq_nonneg _)) (by linarith)
  have h_det_norm_lower_bound : M * (Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift) ≤
      M * (Fintype.card F : ℝ) ^ 2 * (1 + integral_valuation_lift) * (2 * Real.log x * x ^ a' + 1) :=
    le_mul_of_one_le_right hP0 (by linarith [mul_nonneg rank_subset_le.le h_log_height_nonneg_4])
  have h_card_bound_34 : (Fintype.card (extended_index_type_prime_sum_bounded_measurable D num) : ℝ) ≤ x ^ false_paired_element_from_galois := by linarith
  have h_card_le_5 : (Fintype.card (target_type D num) : ℝ) ≤ x ^ false_paired_element_from_galois := by
    have bilinear_vanishing_main_implication := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant := mul_nonneg (mul_nonneg omega1_relation (sq_nonneg (Fintype.card F : ℝ))) h_divisibility_2
    linarith
  have hN : (Fintype.card (extended_index_type_prime_sum_bounded_measurable D num) : ℝ) ≤ sc.T := by
    have := le_mul_of_one_le_right hP0 hxa
    linarith
  have hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' ≤ sc.T := by
    have bounded_height_and_index_main_implication := mul_le_mul_of_nonneg_right h_card_sum_3 h_log_height_nonneg_4
    have nonzero_weight_existence_main_implication_chains_2 := mul_nonneg (mul_nonneg (mul_nonneg omega1_relation (sq_nonneg (Fintype.card F : ℝ))) h_log_height_nonneg_4) h_divisibility_2
    linarith
  have h_pos_zero_two : ∀ k, h ≤ exponential_decay_factor h η g.K (start k) ideal_witness ∧
      exponential_decay_factor h η g.K (start k) ideal_witness ≤ h * x := by
    intro k
    have hz : (0 : ℤ) ≤ (g.K : ℤ) - start k - ideal_witness := by have := hs k; omega
    have hz' : (((g.K : ℤ) - start k - ideal_witness : ℤ) : ℝ) * η ≤ Real.log x := by
      rw [← hK]
      apply mul_le_mul_of_nonneg_right _ hη.le
      push_cast
      linarith [(Nat.cast_nonneg (start k) : (0 : ℝ) ≤ start k),
        (Nat.cast_nonneg ideal_witness : (0 : ℝ) ≤ ideal_witness)]
    unfold exponential_decay_factor
    constructor
    · have : 0 ≤ (((g.K : ℤ) - start k - ideal_witness : ℤ) : ℝ) * η :=
        mul_nonneg (by exact_mod_cast hz) hη.le
      exact le_mul_of_one_le_right hh.le (Real.one_le_exp this)
    · have := Real.exp_le_exp.2 hz'
      rw [Real.exp_log hx0] at this
      exact mul_le_mul_of_nonneg_left this hh.le
  have hsn : sc.n = ⌈x⌉₊ := (h_intro_21 h le_rfl (le_mul_of_one_le_right hh.le hx.le)).n_eq
  have bounded_coeff_sum : ∀ (n : extended_index_type_prime_sum_bounded_measurable D num) (τ' : L ≃ₐ[ℚ] L),
      decreasing_truncated_sequence_prop sc.n (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ'))) h η) ∧
      g.consistent_weighting (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ'))) h η) ∧
      ∀ j μ, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ'))) h η j μ ≤ 1 := by
    intro n τ'
    have hbound : ∀ i, shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ') i ≤ num n.1 := by
      intro i
      unfold shifted_reversed_index
      split_ifs
      · exact bounded_by_num L D h_theta_param_2 num approximation_step_frobenius_approximation_convergence n τ' _
      · exact Nat.zero_le _
    have hsupp : ∀ i, shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ') i ≠ 0 →
        0 ≤ i ∧ i < g.K := by
      intro i hi
      unfold shifted_reversed_index at hi
      split_ifs at hi with hc
      · obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hc
        constructor <;> omega
      · exact absurd rfl hi
    obtain ⟨h1, h2, h3⟩ := constructed_function_satisfies_properties g _ hbound hsupp
    rw [hg, h_remainder_9] at h1 h2 h3
    refine ⟨?_, h2, h3⟩
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h1
    refine ⟨a1, a2, a3, fun m hm => a_le_t_minus_invR_times_J_with_Q m ?_⟩
    have : (num n.1 : ℝ) ≤ ⌈x⌉₊ := (h_num_le_x n.1).trans (Nat.le_ceil x)
    have : num n.1 ≤ ⌈x⌉₊ := by exact_mod_cast this
    omega
  obtain ⟨J⟩ : Nonempty (∀ n : extended_index_type_prime_sum_bounded_measurable D num, w.valuation_lifting sc ((fun _ => q) n) fun τ' =>
      grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ'))) h η) :=
    ⟨fun n => Classical.choice (h_m_le_j
      (fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (shifted_reversed_index g.K (start n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ'))) h η)
      (fun τ' => (bounded_coeff_sum n τ').1) (fun τ' => (bounded_coeff_sum n τ').2.1) (fun τ' => (bounded_coeff_sum n τ').2.2))⟩
  have h_final_bound_6 := main_estimate_assembly L D (⇑e) num start approximation_step_frobenius_approximation_convergence hh hη h_theta_param_2.g_supp h_theta_param_2.k_range_bound hs w sc q
    (R := x ^ a') (ε := x ^ (-(A + 2)))
    (fun k => exponential_decay_factor h η g.K (start k) ideal_witness *
        (∑ ν : Fin (D.power_bound_property (num k)) ⊕ Fin (D.centralizer_extension (num k)), ∑ τ' : L ≃ₐ[ℚ] L,
          grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g (num k)) (D.g' (num k)) (approximation_step_frobenius_approximation_convergence k) ν τ'))
            η (num k) 0 ideal_witness) * Real.log q +
      D.power_bound_property (num k) * exponential_decay_factor h η g.K (start k) ideal_witness * (num k : ℝ) ^ 2 *
        (integral_valuation_lift * Real.log (num k) + δ / 2 * Real.log x))
    (fun k J' => h_surj_2 (num k) (hnum k).1 (hnum k).2 _ (h_intro_21 _ (h_pos_zero_two k).1 (h_pos_zero_two k).2) (approximation_step_frobenius_approximation_convergence k) J')
    hxa (Real.rpow_nonneg hx0.le _) hRT hN supported_by_k_3 hΛ J
  have h_eventually_bound_2 : 2 * w.supported_by_K_only * (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a' + 1 ≤
      x ^ false_paired_element_from_galois := by
    have e1 : 2 * w.supported_by_K_only * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') ≤
        2 * Real.log x * ((Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * x ^ a') :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) h_log_height_nonneg_4)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_card_sum_3 h_log_height_nonneg_4)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) rank_subset_le.le)
    have eval_rename_sum_inr_eq_aeval_map := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg rank_subset_le.le omega1_relation)
      (sq_nonneg (Fintype.card F : ℝ))) h_log_height_nonneg_4) h_divisibility_2
    have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right hM1 (sq_nonneg (Fintype.card F : ℝ))
    have bounded_height_and_index_main_implication := mul_nonneg (mul_nonneg omega1_relation (sq_nonneg (Fintype.card F : ℝ))) h_divisibility_2
    linarith
  have h_epsilon_bound_3 : 4 * w.supported_by_K_only * (x ^ (-(A + 2)) + 1 / sc.T) ≤ x ^ (-A) := by
    have hnn : 0 ≤ x ^ (-(A + 2)) + 1 / sc.T :=
      add_nonneg (Real.rpow_nonneg hx0.le _) (div_nonneg zero_le_one valuation_subring_integral)
    exact (mul_le_mul_of_nonneg_right (by linarith) hnn).trans h_sum_bound_3
  have h_monotonicity := monotonicity_of_prime_sum_bounded_measurable L h_final_bound_6 h_eventually_bound_2 le_rfl h_epsilon_bound_3
  have h_pderiv_zero : ∀ (n : extended_index_type_prime_sum_bounded_measurable D num) (τ : L ≃ₐ[ℚ] L) (j : ℕ), β < ((j : ℝ) + 1) * η →
      coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness n τ j = 0 := by
    intro n τ j hj
    apply vanishes_above_threshold_filtration_coefficient_bounds L D h_theta_param_2 num approximation_step_frobenius_approximation_convergence
    by_contra hlt
    push_neg at hlt
    have h1 : j + 1 ≤ ideal_witness := hlt
    have h2 : ((j : ℝ) + 1) ≤ ideal_witness := by exact_mod_cast h1
    have := mul_le_mul_of_nonneg_right h2 hη.le
    linarith [h_theta_param_2.weight_formula_mid_range]
  have homogeneous_approx_4 := component_eval (extended_index_type_prime_sum_bounded_measurable D num) (target_type D num) (encoding_map D (⇑e) num) h_card_bound_34 h_card_le_5
    (fun b => le_trans (Nat.cast_le.2 (fiber_card_bound_by_index D (⇑e) num b)) (triple_sum_card_le.trans h_eval_eq_zero))
    (fun n => start n.1) (fun n => num n.1) (coefficient_function L D num approximation_step_frobenius_approximation_convergence ideal_witness)
    (fun n τ j => bounded_by_num L D h_theta_param_2 num approximation_step_frobenius_approximation_convergence n τ j) (fun n => h_num_le_x n.1) h_pderiv_zero
    (fun n => hstart n.1)
    (fun n n' kernel_nonzero_2 hb τ h1 h2 => by
      obtain ⟨hk, l_ne_one, linear_le_tower⟩ := distinct_elements_same_image_galois L D (⇑e) num approximation_step_frobenius_approximation_convergence ideal_witness n n' kernel_nonzero_2 hb τ h1 h2
      exact hdisj n.1 n'.1 hk (l_ne_one.trans linear_le_tower.symm))
    _ J h_monotonicity
  have construction_bound := number_field_sum_bound L D (⇑e) e.injective approximation_step_frobenius_approximation_convergence num start (K := g.K) (h := h) (lq := Real.log q)
    (group_action_orbit_separation := integral_valuation_lift) (CC := group_action_orbit_separation) (box_combined_bound := integral_valuation_lift) (δ := δ / 2) (supported_by_K_only := w.supported_by_K_only * sc.T ^ 3)
    h_theta_param_2 hx hK hs hh h_divisibility_2 orbit_separation_2 h_divisibility_2 (by linarith) h_degree_bound_21 h_rat_in_o (fun k => hBc (num k)) homogeneous_approx_4
  have hE : 0 ≤ weighted_integral_sum_spectral_character_approximation (Real.log x) (define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start) := by
    unfold weighted_integral_sum_spectral_character_approximation
    exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg rank_subset_le.le fun u _ =>
      mul_nonneg (nonneg_filtration_coefficient_bounds L D ideal_witness η approximation_step_frobenius_approximation_convergence num start τ u) (Real.exp_pos _).le
  have log_height_bound : ∀ k, (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        (integral_valuation_lift * Real.log (num k) + δ / 2 * Real.log x +
          (1 + integral_valuation_lift) * (group_action_orbit_separation + Fintype.card (L ≃ₐ[ℚ] L) ^ 2)) +
      Fintype.card (L ≃ₐ[ℚ] L) * integral_valuation_lift * Real.log x ^ 2 * num k *
        Real.exp (-((start k : ℝ) * η)) ≤
      (num k : ℝ) ^ 2 * Real.exp (-((start k : ℝ) * η)) *
        ((integral_valuation_lift + 1) * Real.log (num k) + δ * Real.log x) := by
    intro k
    have h1 := height_one_spectrum_bound_2 (num k) (hnum k).1
    have h2 := h_eps_bound_6 (num k) (hnum k).1
    have hex := Real.exp_pos (-((start k : ℝ) * η))
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ num k := Nat.cast_nonneg _
    have A1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg (num k : ℝ)) hex.le)
    have A2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg quadratic_form_real_part_nonnegativity hex.le)
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => log_height_bound k
  have mul_le_scaled := mul_le_mul_of_nonneg_right h_log_sq_le_eps hE
  have hlast : (w.supported_by_K_only * sc.T ^ 3 / (h * x) + Fintype.card (target_type D num) / Real.sqrt x) /
      (Fintype.card F : ℝ) ^ 2 ≤ x ^ ε := by
    have zmod_two_2 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 2 := one_le_pow₀ spectrum_map_composition_2
    have hhx : 0 < h * x := mul_pos hh hx0
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have implies_chain_step : 0 ≤ sc.T ^ 3 := pow_nonneg valuation_subring_integral 3
    have a1 : w.supported_by_K_only * sc.T ^ 3 / (h * x) ≤ Real.log x * sc.T ^ 3 / (h * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right log_support_bound implies_chain_step) hhx.le
    have a3 : 0 ≤ Real.log x * sc.T ^ 3 / (h * x) := div_nonneg (mul_nonneg rank_subset_le.le implies_chain_step) hhx.le
    have choice_2_aI1_n1_le_k0_2T : w.supported_by_K_only * sc.T ^ 3 / (h * x) / (Fintype.card F : ℝ) ^ 2 ≤
        Real.log x * sc.T ^ 3 / (h * x) :=
      (div_le_div_of_nonneg_right a1 (by positivity)).trans (div_le_self a3 zmod_two_2)
    have choice_a_n1_bound : (Fintype.card (target_type D num) : ℝ) / Real.sqrt x / (Fintype.card F : ℝ) ^ 2 ≤
        (1 + M * integral_valuation_lift) / Real.sqrt x := by
      rw [div_div, div_le_div_iff₀ (by positivity) hsx]
      linarith [mul_le_mul_of_nonneg_right card_lt_bound hsx.le]
    rw [add_div]
    linarith
  have h_remainder_4 : Real.exp (ε * Real.log x) = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  have h_gen_membership : group_indexed_step_sum η (averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start =
      define_auxiliary_function L D ideal_witness η approximation_step_frobenius_approximation_convergence num start := rfl
  rw [h_remainder_4, h_gen_membership]
  linarith

end spectral_character_approximation.prime_sum_bounded_measurable
