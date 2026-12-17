import Proofs.polynomial_divisibility_conditions

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def complexity_measure_root_height_bounds_3 {F : Type} [Field F] [NumberField F] (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : ℝ :=
  1 + polynomial_in_X_height G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|

abbrev lift_to_field {F : Type} [Field F] [NumberField F] (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (analytic_growth_bounds F)[X] :=
  index_type_b_index_type_construction.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev reduce_mod_p_witt {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))[X] :=
  (index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_vector_constant_coeff)

def infinite_place_shift_bounds (c1 : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    1 ≤ d ∧ 1 ≤ complexity_measure_root_height_bounds_3 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ complexity_measure_root_height_bounds_3 G α β lam ∧
    (diophantine_approximation_height_bounds.ht t ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∨
     ∃ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_5 : MvPolynomial (Fin 2) (𝓞 F)) (m0 : 𝓞 F)
       (z : Fin 5 → 𝓞 F),
      monic_homogeneous_degree_structure a N index_type_b_index_type_construction ∧ matrix_step_function_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_aux_5.coeff m : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      (∀ i, (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Real.log (max 1 (house (((valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤ c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
        MvPolynomial.eval z (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i) = 0) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam)) ∧
      (d : ℝ) * (diophantine_approximation_height_bounds.ht t - c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ≤ negation_vector (Algebra.norm ℤ (z 0)) ∧
      negation_vector (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0)

def rank_preservation_statement : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
    (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
    ∃ E : ℤ, E ≠ 0 ∧ negation_vector E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
      ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
        (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank

def p_adic_factorization_statement (matrix_divisibility_implies_subspace_preservation : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_5 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N index_type_b_index_type_construction → matrix_step_function_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_aux_5.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ negation_vector E ≤ matrix_divisibility_implies_subspace_preservation a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E → bound_scaled_by_degree a N d < p →
        hensel_type_irreducibility_structure a N (reduce_mod_p_witt σ index_type_b_index_type_construction) (witt_vector_constant_coeff (σ α₁)) (witt_vector_constant_coeff (σ β₁)) (h_aux_5.map (witt_vector_constant_coeff.comp σ))

def p_adic_lift_statement (shifted_cl_index : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (E₃ : ℤ) (Λ L : ℝ), 0 ≤ Λ → 0 ≤ L → E₃ ≠ 0 →
    monic_homogeneous_degree_structure a N index_type_b_index_type_construction → (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ Λ →
    Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ L → Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ L →
    m0 ≠ 0 → z 0 ≠ 0 →
    MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    (∀ q, MvPolynomial.eval z (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 q) = 0) →
    ∃ E : ℤ, E ≠ 0 ∧ E₃ ∣ E ∧ negation_vector E ≤ negation_vector E₃ + shifted_cl_index a N d * (1 + Λ) + 2 * d * (a * N ^ 2 + 1) * L ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E →
        monic_homogeneous_degree_structure a N (index_type_b_index_type_construction.map (MvPolynomial.map σ)) ∧
        MvPolynomial.eval ![0, 1] (residue_map_abbrev (reduce_mod_p_witt σ index_type_b_index_type_construction) (derivative (reduce_mod_p_witt σ index_type_b_index_type_construction))) ≠ 0 ∧
        MvPolynomial.eval ![witt_vector_constant_coeff (σ (z 0)), witt_vector_constant_coeff (σ (z 2))] (residue_map_abbrev (reduce_mod_p_witt σ index_type_b_index_type_construction) (derivative (reduce_mod_p_witt σ index_type_b_index_type_construction))) ≠ 0 ∧
        witt_vector_constant_coeff (σ (z 0)) ≠ 0 ∧ witt_vector_constant_coeff (σ m0) ≠ 0 ∧
        ∀ q, MvPolynomial.eval (fun l => σ (z l)) (valuation_subring_ring_hom_quadratic_adjoin_valuation (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0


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

def twisted_derivative {K : Type} [Field K] (u : K[X][X]) : K[X][X] := ∑ j ∈ u.support, monomial j (derivative (u.coeff j))

def aeval_zero_on_nonvanishing_polys {K : Type} [Field K] (G u : K[X][X]) : K[X][X] := derivative G * twisted_derivative u - twisted_derivative G * derivative u

def irreducible_separability_statement_root_height_bounds_3_2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (G u : K[X][X]), G.Monic → Irreducible G →
    G ∣ derivative G * aeval_zero_on_nonvanishing_polys G u - u * aeval_zero_on_nonvanishing_polys G (derivative G) → ∃ c : K, G ∣ u - C (C c) * derivative G

def p_adic_irreducibility_statement (ci : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_5 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N index_type_b_index_type_construction → matrix_step_function_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ negation_vector E ≤ ci a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E → bound_scaled_by_degree a N d < p →
        Irreducible (reduce_mod_p_witt σ index_type_b_index_type_construction)

def p_adic_gcd_degree_bound_statement (cg : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_5 : MvPolynomial (Fin 2) (𝓞 F)) (Λ : ℝ), 0 ≤ Λ →
    monic_homogeneous_degree_structure a N index_type_b_index_type_construction → matrix_step_function_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F)) →
    MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ Λ → Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ Λ →
    (∀ m, Real.log (max 1 (house ((h_aux_5.coeff m : 𝓞 F) : F))) ≤ Λ) →
    ∃ E : ℤ, E ≠ 0 ∧ negation_vector E ≤ cg a N d * (1 + Λ) ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ E → bound_scaled_by_degree a N d < p →
        ∀ h : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), h ∣ residue_map_abbrev (reduce_mod_p_witt σ index_type_b_index_type_construction) (derivative (reduce_mod_p_witt σ index_type_b_index_type_construction)) →
          h ∣ residue_map_abbrev (reduce_mod_p_witt σ index_type_b_index_type_construction) (weighted_derivative_combination (reduce_mod_p_witt σ index_type_b_index_type_construction) (witt_vector_constant_coeff (σ α₁)) (witt_vector_constant_coeff (σ β₁)) (h_aux_5.map (witt_vector_constant_coeff.comp σ))) →
          h.totalDegree + 2 * N < a * N * (N - 1)

def height_approximation_statement (cm : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    diophantine_approximation_height_bounds.ht t ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∨
    ∃ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_aux_5 : MvPolynomial (Fin 2) (𝓞 F)) (s' t' : F),
      monic_homogeneous_degree_structure a N index_type_b_index_type_construction ∧ matrix_step_function_data_structure a N (lift_to_field index_type_b_index_type_construction) (α₁ : F) (β₁ : F) (h_aux_5.map (algebraMap (𝓞 F) F)) ∧
      (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      (∀ m, Real.log (max 1 (house ((h_aux_5.coeff m : 𝓞 F) : F))) ≤ cm a N d * complexity_measure_root_height_bounds_3 G α β lam) ∧
      MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 ∧
      MvPolynomial.eval ![1, t'] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 ∧
      (lift_to_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 ∧
      diophantine_approximation_height_bounds.ht t ≤ diophantine_approximation_height_bounds.ht t' + cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      diophantine_approximation_height_bounds.ht t' ≤ diophantine_approximation_height_bounds.ht t + cm a N d * complexity_measure_root_height_bounds_3 G α β lam ∧
      ∀ w : InfinitePlace F, w t' ≤ 2

def bounded_height_solution_existence_root_height_bounds_3 (int_to_rat_coe : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (s' t' : F) (Λ : ℝ), 0 ≤ Λ → 1 ≤ a → 2 ≤ N → monic_homogeneous_degree_structure a N index_type_b_index_type_construction →
    (∀ i m, Real.log (max 1 (house (((index_type_b_index_type_construction.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) →
    MvPolynomial.eval ![0, 1] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    MvPolynomial.eval ![1, t'] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0 →
    (lift_to_field index_type_b_index_type_construction).eval₂ (MvPolynomial.eval ![1, t']) s' = 0 → (∀ w : InfinitePlace F, w t' ≤ 2) →
    ∃ (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F),
      (∀ i, (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).totalDegree ≤ bound_scaled_by_degree a N d ∧
        (∀ m, Real.log (max 1 (house (((valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤
          int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
        MvPolynomial.eval z (valuation_subring_ring_hom_quadratic_adjoin_valuation index_type_b_index_type_construction m0 i) = 0) ∧
      Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|) ∧
      (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤
        wt a l * (diophantine_approximation_height_bounds.ht t' + int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|))) ∧
      (d : ℝ) * (diophantine_approximation_height_bounds.ht t' - int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ≤ negation_vector (Algebra.norm ℤ (z 0)) ∧
      negation_vector (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (diophantine_approximation_height_bounds.ht t' + int_to_rat_coe a N d * (1 + Λ + Real.log |(discr F : ℝ)|)) ∧
      m0 ≠ 0 ∧ z 0 ≠ 0 ∧
      MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (residue_map_abbrev (lift_to_field index_type_b_index_type_construction) (derivative (lift_to_field index_type_b_index_type_construction))) ≠ 0

def combined_degree_bound_root_height_bounds_3 (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ := (c1 a N d + 1) * (matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d + 1) * (4 * bound_intermediate a N + 4)

def auxiliary_inequality_system (c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
    ((combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
    (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
    lE ≤ (matrix_divisibility_implies_subspace_preservation a N d : ℝ) * (1 + c1 a N d * X) + shifted_cl_index a N d * (1 + c1 a N d * X) +
      2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
    0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d : ℕ) * h ∧
    (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
    0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
    (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
    lx ≤ (10 * max a d : ℕ) * h / 5 ∧
    (d * bound_intermediate a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) + 1 / bound_scaled_by_degree a N d ≤
      (bound_intermediate a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
    lE ≤ bound_scaled_by_degree a N d * ((10 * max a d : ℕ) * h)


theorem main_diophantine_result_root_height_bounds_3 {cm int_to_rat_coe cr cg ci c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index : ℕ → ℕ → ℕ → ℕ} (hm : height_approximation_statement cm) (hq : bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe) (hr : resultant_map_commutes_statement)
    (hs : resultant_height_bound_statement cr)
    (h_coeff_eq_15 : height_approximation_statement cm → bounded_height_solution_existence_root_height_bounds_3 int_to_rat_coe → infinite_place_shift_bounds c1) (h2 : rank_preservation_statement) (hk : irreducible_separability_statement_root_height_bounds_3_2)
    (hg : rank_preservation_statement → resultant_map_commutes_statement → resultant_height_bound_statement cr → p_adic_gcd_degree_bound_statement cg) (hw : valuation_factor_preservation)
    (hi : rank_preservation_statement → resultant_map_commutes_statement → resultant_height_bound_statement cr → irreducible_separability_statement_root_height_bounds_3_2 → valuation_factor_preservation → p_adic_irreducibility_statement ci)
    (h_g3_fixed : p_adic_gcd_degree_bound_statement cg → p_adic_irreducibility_statement ci → p_adic_factorization_statement matrix_divisibility_implies_subspace_preservation) (h4 : auxiliary_inequality_system c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index)
    (h_rank_bound : resultant_map_commutes_statement → resultant_height_bound_statement cr → p_adic_lift_statement shifted_cl_index) :
    main_reduction_property_root_height_bounds_3 (combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index) := by
  have h1 := h_coeff_eq_15 hm hq
  have h3 := h_g3_fixed (hg h2 hr hs) (hi h2 hr hs hk hw)
  have h5 := h_rank_bound hr hs
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_det_norm_lower_bound
  obtain ⟨moller_column_decomposition, hX1, hXD, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := h1 a N d F hd G α β lam hD s t hst
  have h_cell_property : ((combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam < diophantine_approximation_height_bounds.ht t := h_det_norm_lower_bound
  have pow_le_house_pow : c1 a N d ≤ combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) := by
    unfold combined_degree_bound_root_height_bounds_3
    calc c1 a N d ≤ c1 a N d + 1 := Nat.le_succ _
      _ ≤ (c1 a N d + 1) * ((matrix_divisibility_implies_subspace_preservation a N d + shifted_cl_index a N d + 1) * (4 * bound_intermediate a N + 4) * (J₀ + Q + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have hcR : (c1 a N d : ℝ) * complexity_measure_root_height_bounds_3 G α β lam ≤ ((combined_degree_bound_root_height_bounds_3 c1 matrix_divisibility_implies_subspace_preservation shifted_cl_index a N d * (J₀ + Q + 1) : ℕ) : ℝ) * complexity_measure_root_height_bounds_3 G α β lam :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast pow_le_house_pow) (by linarith)
  rcases aeval_homogeneous_scaling_span_integrality_transcendence with h_j_bound_5 | ⟨index_type_b_index_type_construction, α₁, β₁, h_aux_5, m0, z, h_ring, h_nonvanishing_4, power_series_homogenized_eval, nonvanishing_persists, h_conjugation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, preservation, h_preservation_2, hz, hlo, bound_monotone_exponent, hm0, norm_nonneg_z,
    height_zero_one_bound, hxz⟩
  · exfalso
    linarith
  have hΛ : 0 ≤ (c1 a N d : ℝ) * complexity_measure_root_height_bounds_3 G α β lam := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hL : 0 ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by linarith
  obtain ⟨E₃, lie_adj_intertwining, obtain_e3_result, h_frobenius_result⟩ := h3 a N d F hd index_type_b_index_type_construction α₁ β₁ h_aux_5 _ hΛ h_ring h_nonvanishing_4 height_zero_one_bound power_series_homogenized_eval nonvanishing_persists h_conjugation_transfer nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
  have h_z_ne_zero_2 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by
    simpa [wt] using hz 0
  have log_house_bound_4 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤ diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam := by
    simpa [wt] using hz 2
  obtain ⟨E, h_e_eq_zero, h_e_exists, h_log_bound_5, h_trunc_error_bound⟩ := h5 a N d F hd index_type_b_index_type_construction m0 z E₃ _ _ hΛ hL lie_adj_intertwining h_ring power_series_homogenized_eval preservation h_z_ne_zero_2 log_house_bound_4 hm0 norm_nonneg_z height_zero_one_bound hxz
    (fun q => (h_preservation_2 q).2.2)
  obtain ⟨h_pos_2, j_squared_eq_neg_one, image_bound_2, one_minus_eps_commutes_with_ad, g_nonzero_tau, h_entropy_bound_8, h_eps_prop, comm_cond, rank_subset_le, h_mem_12, term_erkdhj⟩ :=
    h4 a N d J₀ Q hD.a1 hD.N2 moller_column_decomposition (complexity_measure_root_height_bounds_3 G α β lam) (diophantine_approximation_height_bounds.ht t) (negation_vector (Algebra.norm ℤ (z 0))) (negation_vector E) hX1 h_cell_property hlo bound_monotone_exponent
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * diophantine_approximation_height_bounds.ht t = J at *
  generalize (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) / J = τ at *
  refine ⟨J, index_type_b_index_type_construction, m0, z, τ, E, j_squared_eq_neg_one, ?_, g_nonzero_tau, ?_, ?_, rank_subset_le, h_mem_12, h_e_eq_zero, term_erkdhj, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)) image_bound_2
  · intro l
    constructor
    · calc Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ wt a l * (diophantine_approximation_height_bounds.ht t + c1 a N d * complexity_measure_root_height_bounds_3 G α β lam) := hz l
        _ = _ := by linear_combination (-(wt a l)) * h_entropy_bound_8
    · fin_cases l <;> simp [wt] <;> linarith
  · intro i
    refine ⟨(h_preservation_2 i).1, fun m => ?_, (h_preservation_2 i).2.2⟩
    exact le_trans (mul_le_mul_of_nonneg_left ((h_preservation_2 i).2.1 m) (Nat.cast_nonneg Q)) one_minus_eps_commutes_with_ad
  · intro p _ σ h_mem_filter_snd hkp
    obtain ⟨h_first_2, h_sigma_prop_5, h_bound_30, hx', hm', h_alg_extension_eq⟩ := h_trunc_error_bound p σ h_mem_filter_snd
    have hp3 : ¬ (p : ℤ) ∣ E₃ := fun h => h_mem_filter_snd (dvd_trans h h_e_exists)
    exact ⟨_, _, _, h_first_2, h_frobenius_result p σ hp3 hkp, h_sigma_prop_5, h_bound_30, hx', hm', h_alg_extension_eq⟩

end bounded_height_framework.D
