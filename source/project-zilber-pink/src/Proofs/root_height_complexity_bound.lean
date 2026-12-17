import Proofs.polynomial_divisibility_conditions

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set)

def complexity_measure_root_height_bounds_3 {F : Type} [Field F] [NumberField F] (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F) : ℝ :=
  1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|

abbrev lift_to_field {F : Type} [Field F] [NumberField F] (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (symplectic_change_of_basis F)[X] :=
  lie_subalgebra_carrier_condition.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev reduce_mod_p_witt {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (positive_valuation_set p))
    (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (symplectic_change_of_basis (positive_valuation_set p))[X] :=
  (lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)).map (MvPolynomial.map quotient_is_reduced)

def infinite_place_shift_bounds (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ complexity_measure_root_height_bounds_3 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ complexity_measure_root_height_bounds_3 G α β lam ∧
    (diophantine_approximation_height_bounds.ht t ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∨
     ∃ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_6 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition ∧ matrix_step_function_data_structure a N (lift_to_field lie_subalgebra_carrier_condition) (α₁ : F) (β₁ : F) (h_aux_6.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_aux_6.coeff m : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      (∀ i, (t_pow_r_eq lie_subalgebra_carrier_condition m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Real.log (max 1 (house (((t_pow_r_eq lie_subalgebra_carrier_condition m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
        MvPolynomial.eval z (t_pow_r_eq lie_subalgebra_carrier_condition m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam)) ∧
      (d : ℝ) * (diophantine_approximation_height_bounds.ht t - c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ≤ one_le_pow_2 (Algebra.norm ℤ (z 0)) ∧
      one_le_pow_2 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0)

def rank_preservation_statement : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ one_le_pow_2 E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def p_adic_factorization_statement (abs_le_one_cases : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_6 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition → matrix_step_function_data_structure a N (lift_to_field lie_subalgebra_carrier_condition) (α₁ : F) (β₁ : F) (h_aux_6.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_aux_6.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ one_le_pow_2 E ≤ abs_le_one_cases a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (positive_valuation_set p)), ¬ (p : ℤ) ∣ E → bound_scaled_by_degree a N d < p →
        hensel_type_irreducibility_structure a N (reduce_mod_p_witt σ lie_subalgebra_carrier_condition) (quotient_is_reduced (σ α₁)) (quotient_is_reduced (σ β₁)) (h_aux_6.map (quotient_is_reduced.comp σ))

def p_adic_lift_statement (linear_bound_coefficient : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition → (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (t_pow_r_eq lie_subalgebra_carrier_condition m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ one_le_pow_2 E ≤ one_le_pow_2 E₃ + linear_bound_coefficient a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (positive_valuation_set p)), ¬ (p : ℤ) ∣ E →
        monic_homogeneous_degree_structure a N (lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (reduce_mod_p_witt σ lie_subalgebra_carrier_condition) (derivative (reduce_mod_p_witt σ lie_subalgebra_carrier_condition))) ≠ 0 ∧
        MvPolynomial.eval ![quotient_is_reduced (σ (z 0)), quotient_is_reduced (σ (z 2))] (lift_zmod_equidistribution_approximation (reduce_mod_p_witt σ lie_subalgebra_carrier_condition) (derivative (reduce_mod_p_witt σ lie_subalgebra_carrier_condition))) ≠ 0 ∧
        quotient_is_reduced (σ (z 0)) ≠ 0 ∧ quotient_is_reduced (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (t_pow_r_eq (lie_subalgebra_carrier_condition.map (MvPolynomial.map σ)) (σ m0) q) = 0


def resultant_norm_root_height_bounds_3 {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) : MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

def resultant_map_commutes_statement : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]), G.Monic →
    MvPolynomial.map φ (resultant_norm_root_height_bounds_3 G H) = resultant_norm_root_height_bounds_3 (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ))

def resultant_height_bound_statement (cr : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G H : (MvPolynomial (Fin 2) (𝓞 F))[X]) (L : ℝ), 0 ≤ L → monic_homogeneous_degree_structure a N G → H.natDegree ≤ N →
    (∀ i, (H.coeff i).totalDegree ≤ a * N) →
    (∀ i m, Real.log (max 1 (house (((G.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    (∀ i m, Real.log (max 1 (house (((H.coeff i).coeff m : 𝓞 F) : F))) ≤ L) →
    ∀ m, Real.log (max 1 (house (((resultant_norm_root_height_bounds_3 G H).coeff m : 𝓞 F) : F))) ≤ cr a N d * (1 + L)

def formal_derivative_coeffwise {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def wronskian_like_expression_root_height_bounds_3_2 {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * formal_derivative_coeffwise u - formal_derivative_coeffwise G * derivative u

def irreducible_separability_statement_root_height_bounds_3_2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * wronskian_like_expression_root_height_bounds_3_2 G u - u * wronskian_like_expression_root_height_bounds_3_2 G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def p_adic_irreducibility_statement (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_6 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition → matrix_step_function_data_structure a N (lift_to_field lie_subalgebra_carrier_condition) (α₁ : F) (β₁ : F) (h_aux_6.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ one_le_pow_2 E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (positive_valuation_set p)), ¬ (p : ℤ) ∣ E → bound_scaled_by_degree a N d < p →
        Irreducible (reduce_mod_p_witt σ lie_subalgebra_carrier_condition)

def p_adic_gcd_degree_bound_statement (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_6 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition → matrix_step_function_data_structure a N (lift_to_field lie_subalgebra_carrier_condition) (α₁ : F) (β₁ : F) (h_aux_6.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_aux_6.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ one_le_pow_2 E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (positive_valuation_set p)), ¬ (p : ℤ) ∣ E → bound_scaled_by_degree a N d < p →
        ∀ h : symplectic_change_of_basis (positive_valuation_set p), h ∣ lift_zmod_equidistribution_approximation (reduce_mod_p_witt σ lie_subalgebra_carrier_condition) (derivative (reduce_mod_p_witt σ lie_subalgebra_carrier_condition)) →
          h ∣ lift_zmod_equidistribution_approximation (reduce_mod_p_witt σ lie_subalgebra_carrier_condition) (weighted_derivative_combination (reduce_mod_p_witt σ lie_subalgebra_carrier_condition) (quotient_is_reduced (σ α₁)) (quotient_is_reduced (σ β₁)) (h_aux_6.map (quotient_is_reduced.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def height_approximation_statement (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (symplectic_change_of_basis F)[X]) (α β : F) (lam : symplectic_change_of_basis F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    diophantine_approximation_height_bounds.ht t ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∨
    ∃ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_6 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition ∧ matrix_step_function_data_structure a N (lift_to_field lie_subalgebra_carrier_condition) (α₁ : F) (β₁ : F) (h_aux_6.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_aux_6.coeff m : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 ∧
      (lift_to_field lie_subalgebra_carrier_condition).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht t' + cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      diophantine_approximation_height_bounds.ht t' ≤ diophantine_approximation_height_bounds.ht t + cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def bounded_height_solution_existence_root_height_bounds_3 (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (lie_subalgebra_carrier_condition : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → monic_homogeneous_degree_structure a N lie_subalgebra_carrier_condition →
    (∀ i m, Real.log (max 1 (house (((lie_subalgebra_carrier_condition.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0 →
    (lift_to_field lie_subalgebra_carrier_condition).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (t_pow_r_eq lie_subalgebra_carrier_condition m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Real.log (max 1 (house (((t_pow_r_eq lie_subalgebra_carrier_condition m0 i).coeff m : 𝓞 F) : F))) ≤
          int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (t_pow_r_eq lie_subalgebra_carrier_condition m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (diophantine_approximation_height_bounds.ht t' + int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (diophantine_approximation_height_bounds.ht t' - int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ one_le_pow_2 (Algebra.norm ℤ (z 0)) ∧
      one_le_pow_2 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (diophantine_approximation_height_bounds.ht t' + int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (lift_zmod_equidistribution_approximation (lift_to_field lie_subalgebra_carrier_condition) (derivative (lift_to_field lie_subalgebra_carrier_condition))) ≠ 0

def combined_degree_bound_root_height_bounds_3 (c1 abs_le_one_cases linear_bound_coefficient : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (abs_le_one_cases a N d + linear_bound_coefficient a N d + 1) * (4 * d_scaler_nonzero a N + 4)

def auxiliary_inequality_system (c1 abs_le_one_cases linear_bound_coefficient : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((combined_degree_bound_root_height_bounds_3 c1 abs_le_one_cases linear_bound_coefficient a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (abs_le_one_cases a N d : ℝ) * (1 + c1 a N d * X) + linear_bound_coefficient a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * d_scaler_nonzero a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / bound_scaled_by_degree a N d ≤
      (d_scaler_nonzero a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ bound_scaled_by_degree a N d * ((10 * max a d : ℕ) * h)


theorem main_diophantine_result_root_height_bounds_3 {cm int_to_rat_coe cr cg ci c1 abs_le_one_cases linear_bound_coefficient : ℕ → ℕ → ℕ → ℕ} (hm : height_approximation_statement cm) (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) (hr : resultant_map_commutes_statement)
    (hs : resultant_height_bound_statement cr)
    (h_coeff_eq_15 : height_approximation_statement cm → bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe → infinite_place_shift_bounds c1) (h2 : rank_preservation_statement) (hk : irreducible_separability_statement_root_height_bounds_3_2)
    (hg : rank_preservation_statement → resultant_map_commutes_statement → resultant_height_bound_statement cr → p_adic_gcd_degree_bound_statement cg) (hw : valuation_factor_preservation)
    (hi : rank_preservation_statement → resultant_map_commutes_statement → resultant_height_bound_statement cr → irreducible_separability_statement_root_height_bounds_3_2 → valuation_factor_preservation → p_adic_irreducibility_statement ci)
    (h_g3_fixed : p_adic_gcd_degree_bound_statement cg → p_adic_irreducibility_statement ci → p_adic_factorization_statement abs_le_one_cases) (h4 : auxiliary_inequality_system c1 abs_le_one_cases linear_bound_coefficient)
    (h_rank_bound : resultant_map_commutes_statement → resultant_height_bound_statement cr → p_adic_lift_statement linear_bound_coefficient) :
    main_reduction_property_root_height_bounds_3 (combined_degree_bound_root_height_bounds_3 c1 abs_le_one_cases linear_bound_coefficient) := by
  have h1 := h_coeff_eq_15 hm hq
  have h3 := h_g3_fixed (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h_rank_bound hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_det_norm_lower_bound
  obtain ⟨moller_column_decomposition, hX1, hXD, P_holds_for_algebra_map⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_cell_property : ((combined_degree_bound_root_height_bounds_3 c1 abs_le_one_cases linear_bound_coefficient a N d * (J₀ + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam < diophantine_approximation_height_bounds.ht t := h_det_norm_lower_bound
  have pow_le_house_pow : c1 a N d ≤ combined_degree_bound_root_height_bounds_3 c1 abs_le_one_cases linear_bound_coefficient a N d * (J₀ + Q + 1) := by
    unfold combined_degree_bound_root_height_bounds_3
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((abs_le_one_cases a N d + linear_bound_coefficient a N d + 1) * (4 * d_scaler_nonzero a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * complexity_measure_root_height_bounds_3 G α β lam ≤ ((combined_degree_bound_root_height_bounds_3 c1 abs_le_one_cases linear_bound_coefficient a N d * (J₀ + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast pow_le_house_pow) (by linarith)
  rcases P_holds_for_algebra_map with h_j_bound_2 | ⟨lie_subalgebra_carrier_condition, α₁, β₁, h_aux_6, m0, z, h_ring, h_nonvanishing_3, power_series_homogenized_eval, nonvanishing_persists_2, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, preservation, h_preservation, hz, hlo, bound_monotone_exponent, hm0, norm_nonneg_z,
    height_zero_one_bound_2, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * complexity_measure_root_height_bounds_3 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by linarith
  obtain ⟨E₃, lie_adj_intertwining, obtain_e3_result, h_frobenius_result_2⟩ := h3 a N d F hd lie_subalgebra_carrier_condition α₁ β₁ h_aux_6 _ hΛ h_ring h_nonvanishing_3 height_zero_one_bound_2 power_series_homogenized_eval nonvanishing_persists_2 h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  have h_z_ne_zero : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by
    simpa [wt] using hz 0
  have log_house_bound_4 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_e_eq_zero, h_e_exists, h_log_bound_5, h_trunc_error_bound⟩ := h5 a N d F hd lie_subalgebra_carrier_condition m0 z E₃ _ _ hΛ hL lie_adj_intertwining h_ring power_series_homogenized_eval preservation h_z_ne_zero log_house_bound_4 hm0 norm_nonneg_z height_zero_one_bound_2 hxz
    (fun q => (h_preservation q).2.2)
  obtain ⟨h_pos_2, j_squared_eq_neg_one, image_bound, one_minus_eps_commutes_with_ad, g_nonzero_tau, h_entropy_bound_14, h_eps_prop, comm_cond, rank_subset_le, h_mem_11, term_grxpoo⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 moller_column_decomposition (complexity_measure_root_height_bounds_3 G α β lam) (diophantine_approximation_height_bounds.ht t) (one_le_pow_2 (Algebra.norm ℤ (z 0))) (one_le_pow_2 E) hX1 h_cell_property hlo bound_monotone_exponent
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t = J at *
  generalize (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) / J = τ at *
  refine ⟨J, lie_subalgebra_carrier_condition, m0, z, τ, E, j_squared_eq_neg_one, ?_, g_nonzero_tau, ?_, ?_, rank_subset_le, h_mem_11, h_e_eq_zero, term_grxpoo, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) image_bound
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_entropy_bound_14
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_preservation i).1, fun m => ?_, (h_preservation i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_preservation i).2.1 m) (Nat.cast_nonneg Q)) one_minus_eps_commutes_with_ad
  · intro p _ σ h_mem_filter_snd hkp
    obtain ⟨h_first, h_sigma_prop_4, h_bound_35, hx', hm', h_alg_extension_eq⟩ := h_trunc_error_bound p σ h_mem_filter_snd
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_mem_filter_snd (dvd_trans h h_e_exists)
    exact ⟨_, _, _, h_first, h_frobenius_result_2 p σ hp3 hkp, h_sigma_prop_4, h_bound_35, hx', hm', h_alg_extension_eq⟩

end bounded_height_framework.D
