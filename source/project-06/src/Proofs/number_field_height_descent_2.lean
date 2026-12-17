import Proofs.irreducibility_height_bounds
import Proofs.bivariate_height_bound
import Proofs.bounded_height_number_field

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
open NumberField Polynomial entropy_decomposition_determinant IsDedekindDomain Module
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open D (eval_polynomial_at_pair)
open height_bound_monomial_system (log_house)
open algebraic_number_theory_minkowski (height_bound_constant_def local_height_weight nonzero_element_reduction_property)
open height_bound_transcendence (algebraic_closure_Q_galois_stabilizer_arithmetic step_function_structure_matrix_step_filtration_foundations extend_eval_to_K)

def average_log_norm_over_spectrum {F : Type} [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def auxiliary_polynomial_system_height_bound_transcendence : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  atlas_data_structure a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → eval_polynomial_at_pair G t s = 0 →
  ∃ (index_type_b_index_type_construction : (𝓞 F)[X][X]) (j : ℕ) (s' : F), weighted_shape_condition a N index_type_b_index_type_construction ∧ atlas_data_structure a N 0 (up index_type_b_index_type_construction) ∧
    Irreducible ((up index_type_b_index_type_construction).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    bounded_by_m index_type_b_index_type_construction (lift_to_extended_index a N 1 ^ 3 * (sum_of_coefficient_valuations G + Real.log (l + 1) + height_bound_constant_def F)) ∧
    eval_polynomial_at_pair (up index_type_b_index_type_construction) (t + j) s' = 0 ∧ j ≤ finrank ℚ F ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def valuation_exponent_bounds : Prop := ∀ (m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  height_bound_constant_def F + average_log_norm_over_spectrum S ≤ Y →
  ∃ x w u1 primrec_snd_unpair m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + primrec_snd_unpair * w ∧
    log_house x ≤ diophantine_approximation_height_bounds.ht t + 10 * m * Y ∧ m * log_house w ≤ diophantine_approximation_height_bounds.ht t + 10 * m * Y ∧ log_house u1 ≤ diophantine_approximation_height_bounds.ht t + 10 * m * Y ∧
    log_house primrec_snd_unpair ≤ diophantine_approximation_height_bounds.ht t + 10 * m * Y ∧ log_house m0 ≤ 10 * m * Y ∧ diophantine_approximation_height_bounds.ht t - 1 ≤ local_height_weight x

def common_factor_discriminant : Prop := ∀ (n N : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, log_house (A.coeff j) ≤ L) → (∀ j, log_house (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ log_house E ≤ 50 * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), φ E ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def irreducibility_preservation_mod_p : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → weighted_shape_condition a N index_type_b_index_type_construction → bounded_by_m index_type_b_index_type_construction Λ →
  Irreducible ((up index_type_b_index_type_construction).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : 𝓞 F, E ≠ 0 ∧ log_house E ≤ lift_to_extended_index a N 1 ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    φ E ≠ 0 → N < p → Irreducible (index_type_b_index_type_construction.map (mapRingHom φ))

def good_reduction_at_v_height_valuation_decomposition : Prop := ∀ (a N l : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), weighted_shape_condition a N index_type_b_index_type_construction → atlas_data_structure a N l (up index_type_b_index_type_construction) →
  Irreducible ((up index_type_b_index_type_construction).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → bounded_by_m index_type_b_index_type_construction Λ → Real.log (l + 1) ≤ Λ →
  log_house m0 ≤ Λ → log_house (z 0) ≤ L → 2 * N * log_house (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (poly_resultant (up index_type_b_index_type_construction) (derivative (up index_type_b_index_type_construction))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (density_x a N index_type_b_index_type_construction m0 q) = 0) →
  ∃ M : 𝓞 F, M ≠ 0 ∧ log_house M ≤ lift_to_extended_index a N 1 ^ 12 * (1 + Λ) + lift_to_extended_index a N 1 * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), IsUnit (σ M) → N < p →
      good_function_structure_probabilistic_independence_bounds a N l p (index_type_b_index_type_construction.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def galois_prime_series_summability : Prop := ∀ (a N l Q : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X])
  (S : Finset (HeightOneSpectrum (𝓞 F))) (s t : F) (T : ℝ), 0 ≤ T →
    (∀ J, T ≤ J → nonzero_element_reduction_property F (Fin 5) (Fin 2) 2 1 (coarse_degree_bound a N) Q J) → atlas_data_structure a N l G →
    Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → eval_polynomial_at_pair G t s = 0 →
    (∀ v ∉ S, v.valuation F t ≤ 1) →
    diophantine_approximation_height_bounds.ht t ≤ lift_to_extended_index a N 1 ^ 18 * (Q + 1) * (sum_of_coefficient_valuations G + Real.log (l + 1) + height_bound_constant_def F + average_log_norm_over_spectrum S) + T

def main_bivariate_statement : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) →
    ranked_field_data (MvPolynomial.map i G) x y →
    ∃ (M : height_bound_transcendence.auxiliary_polynomial_system_height_bound_transcendence K δ ((δ + 2) ^ 22 * (H + height_bound_constant_def K))) (C : step_function_structure_matrix_step_filtration_foundations Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧
      a₀ ≠ 0 ∧ log_house a₀ ≤ (δ + 2) ^ 22 * (H + height_bound_constant_def K) ∧ C.t = x - κ * y ∧
      M.good_hypothesis i C (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (i a₀) * y) ∧ energy_sum_def M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → extend_eval_to_K (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def height_bounds_4 : Prop := height_bound_transcendence.pi_transcendence_via_valuation → height_bound_transcendence.integrality_step → height_bound_transcendence.auxiliary_polynomial_construction_height_bound_transcendence → main_bivariate_statement →
  norm_degree_bound → shift_degree_preservation_statement → galois_prime_series_summability → reduction_mod_p_existence_bezout_approximation_main → height_bound_siegel_lemma

end bounded_height_framework.irreducibility_height_bounds.number_field_height_descent
