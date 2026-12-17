import Proofs.weighted_poly_irreducibility

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions IsDedekindDomain
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open D (uniform_degree_two witt_vector_constant_coeff bound_scaled_by_degree eval_polynomial_at_pair)
open height_bound_monomial_system (log_house)

def lift_to_extended_index (a N d : ℕ) : ℝ := 30 * a * N ^ 2 * d

section
variable {F : Type} [Field F] [NumberField F]
def bounded_by_m (G : (𝓞 F)[X][X]) (Λ : ℝ) : Prop := ∀ i j, log_house ((G.coeff i).coeff j) ≤ Λ
abbrev up (G : (𝓞 F)[X][X]) : F[X][X] := G.map (mapRingHom (algebraMap (𝓞 F) F))
end

def auxiliary_polynomial_system_height_bound_transcendence : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (G : F[X][X]) (s t : F),
  Module.finrank ℚ F = d → atlas_data_structure a N l G → Irreducible (G.map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  eval_polynomial_at_pair G t s = 0 →
  ∃ (index_type_b_index_type_construction : (𝓞 F)[X][X]) (l' j : ℕ) (s' : F), weighted_shape_condition a N index_type_b_index_type_construction ∧ atlas_data_structure a N l' (up index_type_b_index_type_construction) ∧
    Irreducible ((up index_type_b_index_type_construction).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) ∧
    bounded_by_m index_type_b_index_type_construction (lift_to_extended_index a N d ^ 3 * (1 + sum_of_coefficient_valuations G)) ∧ Real.log (l' + 1) ≤ Real.log (l + 1) + lift_to_extended_index a N d * (1 + sum_of_coefficient_valuations G) ∧
    eval_polynomial_at_pair (up index_type_b_index_type_construction) (t + j) s' = 0 ∧ j ≤ d ∧ ∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ (t + j)‖

def valuation_exponent_bounds : Prop := ∀ (d m : ℕ) (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (t : F)
  (Y : ℝ), Module.finrank ℚ F = d → 1 ≤ m → (∀ φ : F →+* ℂ, 1 / 2 ≤ ‖φ t‖) → (∀ v ∉ S, v.valuation F t ≤ 1) →
  1 + Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ Y →
  ∃ x w u1 primrec_snd_unpair m0 : 𝓞 F, (x : F) = t * (w : F) ^ m ∧ x ≠ 0 ∧ w ≠ 0 ∧ m0 ≠ 0 ∧ m0 = u1 * x + primrec_snd_unpair * w ∧
    log_house x ≤ diophantine_approximation_height_bounds.ht t + (10 * m * d) ^ 3 * Y ∧ m * log_house w ≤ diophantine_approximation_height_bounds.ht t + (10 * m * d) ^ 3 * Y ∧
    log_house u1 ≤ diophantine_approximation_height_bounds.ht t + (10 * m * d) ^ 3 * Y ∧ log_house primrec_snd_unpair ≤ diophantine_approximation_height_bounds.ht t + (10 * m * d) ^ 3 * Y ∧
    log_house m0 ≤ (10 * m * d) ^ 3 * Y ∧ d * (diophantine_approximation_height_bounds.ht t - 1) ≤ negation_vector (Algebra.norm ℤ x)

def fiber_count_coeff_bounds : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (𝓞 F)[X][X]) (s t : F)
  (x w u1 primrec_snd_unpair m0 : 𝓞 F) (Λ L : ℝ), 1 ≤ a → 2 ≤ N → weighted_shape_condition a N index_type_b_index_type_construction → bounded_by_m index_type_b_index_type_construction Λ → eval_polynomial_at_pair (up index_type_b_index_type_construction) t s = 0 →
  (x : F) = t * (w : F) ^ (2 * N) → m0 = u1 * x + primrec_snd_unpair * w → log_house x ≤ L → 2 * N * log_house w ≤ L → log_house m0 ≤ Λ →
  ∃ y : 𝓞 F, log_house y ≤ a * L + Λ + lift_to_extended_index a N 1 ∧ ∀ q, (density_x a N index_type_b_index_type_construction m0 q).totalDegree ≤ 2 * a * N ^ 2 ∧
    (∀ μ, log_house ((density_x a N index_type_b_index_type_construction m0 q).coeff μ) ≤ Λ + lift_to_extended_index a N 1) ∧
    MvPolynomial.eval ![x, y, w, u1, primrec_snd_unpair] (density_x a N index_type_b_index_type_construction m0 q) = 0

def resultant_degree_bounds : Prop := ∀ (a N : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction H : (𝓞 F)[X][X]) (Λ : ℝ),
  1 ≤ a → 2 ≤ N → weighted_shape_condition a N index_type_b_index_type_construction → H.natDegree ≤ N → (∀ i, (H.coeff i).natDegree ≤ a * (N - i)) → bounded_by_m index_type_b_index_type_construction Λ → bounded_by_m H Λ →
  (poly_resultant index_type_b_index_type_construction H).natDegree ≤ a * N ^ 2 ∧ ∀ j, log_house ((poly_resultant index_type_b_index_type_construction H).coeff j) ≤ lift_to_extended_index a N 1 ^ 4 * (1 + Λ)

def log_height_bounds_2 : Prop := ∀ (n : ℕ) (F : Type) [Field F] [NumberField F] (A : (𝓞 F)[X]) (t : F) (L : ℝ), A ≠ 0 →
  A.natDegree ≤ n → (∀ j, log_house (A.coeff j) ≤ L) → (A.map (algebraMap (𝓞 F) F)).eval t = 0 →
  diophantine_approximation_height_bounds.ht t ≤ 2 * (n + 1) * (1 + L)

def common_factor_discriminant : Prop := ∀ (n N d : ℕ) (F : Type) [Field F] [NumberField F] (A B : (𝓞 F)[X]) (L : ℝ),
  Module.finrank ℚ F = d → A ≠ 0 → A.natDegree ≤ n → B.natDegree ≤ n → (∀ j, log_house (A.coeff j) ≤ L) →
  (∀ j, log_house (B.coeff j) ≤ L) →
  (∀ h : F[X], h ∣ A.map (algebraMap (𝓞 F) F) → h ∣ B.map (algebraMap (𝓞 F) F) → h.natDegree + N < A.natDegree) →
  ∃ E : ℤ, E ≠ 0 ∧ negation_vector E ≤ 50 * d * (n + 1) ^ 2 * (1 + L) ∧ ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
    A.map φ ≠ 0 ∧ ∀ h : K[X], h ∣ A.map φ → h ∣ B.map φ → h.natDegree + N < (A.map φ).natDegree

def irreducibility_preservation_mod_p : Prop := ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (𝓞 F)[X][X]) (Λ : ℝ),
  Module.finrank ℚ F = d → 1 ≤ a → 2 ≤ N → weighted_shape_condition a N index_type_b_index_type_construction → bounded_by_m index_type_b_index_type_construction Λ →
  Irreducible ((up index_type_b_index_type_construction).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) →
  ∃ E : ℤ, E ≠ 0 ∧ negation_vector E ≤ lift_to_extended_index a N d ^ 10 * (1 + Λ) ∧ ∀ (p : ℕ) [Fact p.Prime] (φ : 𝓞 F →+* algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
    ¬ (p : ℤ) ∣ E → N < p → Irreducible (index_type_b_index_type_construction.map (mapRingHom φ))

def good_reduction_at_v_height_valuation_decomposition : Prop := ∀ (a N l d : ℕ) (F : Type) [Field F] [NumberField F] (index_type_b_index_type_construction : (𝓞 F)[X][X]) (m0 : 𝓞 F)
  (z : Fin 5 → 𝓞 F) (Λ L : ℝ), Module.finrank ℚ F = d → weighted_shape_condition a N index_type_b_index_type_construction → atlas_data_structure a N l (up index_type_b_index_type_construction) →
  Irreducible ((up index_type_b_index_type_construction).map (mapRingHom (algebraMap F (AlgebraicClosure F)))) → bounded_by_m index_type_b_index_type_construction Λ → Real.log (l + 1) ≤ Λ →
  log_house m0 ≤ Λ → log_house (z 0) ≤ L → 2 * N * log_house (z 2) ≤ L → z 0 ≠ 0 → z 2 ≠ 0 → m0 ≠ 0 →
  (poly_resultant (up index_type_b_index_type_construction) (derivative (up index_type_b_index_type_construction))).eval ((z 0 : F) / (z 2 : F) ^ (2 * N)) ≠ 0 →
  (∀ q, MvPolynomial.eval z (density_x a N index_type_b_index_type_construction m0 q) = 0) →
  ∃ M : ℤ, M ≠ 0 ∧ negation_vector M ≤ lift_to_extended_index a N d ^ 12 * (1 + Λ) + lift_to_extended_index a N d * L ∧
    ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ M → N < p →
      good_function_structure_probabilistic_independence_bounds a N l p (index_type_b_index_type_construction.map (mapRingHom σ)) (σ m0) fun i => σ (z i)

def commutation_map_ring_hom : Prop := ∀ (a N : ℕ) (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G : R[X][X]) (m0 : R)
  (q : Fin 2), density_x a N (G.map (mapRingHom φ)) (φ m0) q = MvPolynomial.map φ (density_x a N G m0 q)

def scaled_derivative_height_bounds : Prop := resultant_degree_bounds → common_factor_discriminant → irreducibility_preservation_mod_p → commutation_map_ring_hom → good_reduction_at_v_height_valuation_decomposition

end bounded_height_framework.irreducibility_height_bounds
