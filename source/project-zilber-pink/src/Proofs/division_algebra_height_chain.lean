import Mathlib
import Proofs.normalized_log_height
import Proofs.elliptic_torsion_bound_3
import Proofs.weierstrass_curve_points
import Proofs.weierstrass_period_bounds
import Proofs.weierstrass_curve_parametrization_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain

noncomputable section

def division_algebra_existence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), isomorphic_over_algebraic_closure W l → has_galois_stable_order W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : lattice_relation_data (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (division_algebra_bound : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), division_algebra_bound l1 = ι l ∧
          Λ.A_factorial_bound 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (division_algebra_bound (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def field_embedding_preservation_division_algebra_main_chain : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    weighted_sum_sieve_parameters_and_approximation (φ x) = weighted_sum_sieve_parameters_and_approximation x

def height_bound_division_points : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.A_factorial_bound 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (discrete_gaussian_lattice l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * weighted_sum_sieve_parameters_and_approximation l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def main_chain_part1 : Prop := auxiliary_condition_f → main_conjecture_unfolded → U.non_integer_endomorphism_implies_property → division_algebra_existence → field_embedding_preservation_division_algebra_main_chain → height_bound_division_points → conductor_bound_conjecture

def main_chain_part2 : Prop := matrix_reduction_relation → conductor_bound_conjecture → j_invariant_height_bound_weierstrass_period_bounds → log_linear_bound_weierstrass_period_bounds → torsion_bound_conjecture_instance

def full_implication_chain_division_algebra_main_chain_2 : Prop :=
  auxiliary_condition_f → main_conjecture_unfolded → U.non_integer_endomorphism_implies_property → division_algebra_existence → field_embedding_preservation_division_algebra_main_chain → height_bound_division_points → matrix_reduction_relation → j_invariant_height_bound_weierstrass_period_bounds → log_linear_bound_weierstrass_period_bounds → torsion_bound_conjecture_instance

open IntermediateField in
theorem nonneg_division_algebra_main_chain {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ weighted_sum_sieve_parameters_and_approximation x := by
  unfold weighted_sum_sieve_parameters_and_approximation NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem one_lt_log_six : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem main_chain_part_one : main_chain_part1 := by
  intro intro_hyp_2 h_lattice_bound_3 h_pow_le_pow_19 h_intro_var_31 h_preservation_2 h_def_eq_2 K _ _ W _ N l h_witness_6 preservation hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, division_alg_witness, K1, _, _, division_algebra_bound, l1, r, l_ne_one, hg, moller_column_decomposition⟩ := h_intro_var_31 K W N l h_witness_6 hst hN
  have h_weighted_sum_eq : weighted_sum_sieve_parameters_and_approximation l1 = weighted_sum_sieve_parameters_and_approximation l := by
    rw [← h_preservation_2 K1 ℂ division_algebra_bound l1, l_ne_one, h_preservation_2 _ ℂ ι l]
  have hnn : 0 ≤ weighted_sum_sieve_parameters_and_approximation l := nonneg_division_algebra_main_chain l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have finrank_bound_2 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast moller_column_decomposition
  have h_reduction_bound : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have log_bound_8 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_reduction_bound
  have h_log_mul_split : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have reduction_coordinate_height_dichotomy := one_lt_log_six
  have hH : 26 ≤ 3 * weighted_sum_sieve_parameters_and_approximation l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_log_mul_split]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * weighted_sum_sieve_parameters_and_approximation l + 26 * Real.log (6 * (N : ℝ))) ≤
      (height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K) (weighted_sum_sieve_parameters_and_approximation l) N : ℝ) := Nat.le_ceil _
  have height_bound_with_discriminant_height_and_lattice_definitions : h_nonzero l1 Λ.N = 3 * weighted_sum_sieve_parameters_and_approximation l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_nonzero, h_weighted_sum_eq, division_alg_witness]
  generalize hℓ : height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K) (weighted_sum_sieve_parameters_and_approximation l) N = ℓ at hceil ⊢
  have ell_lower_bound : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have h_lower_bound_l : 46000 ≤ ℓ := by exact_mod_cast ell_lower_bound
  have h_finrank_bound_6 : 1000 * (Module.finrank ℚ K1 : ℝ) * h_nonzero l1 Λ.N ≤ ℓ := by
    rw [height_bound_with_discriminant_height_and_lattice_definitions]; nlinarith
  have h_approx_bound_22 : Height.logHeight (discrete_gaussian_lattice l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h_nonzero l1 Λ.N := by
    have := h_def_eq_2 (ι l) Λ K1 division_algebra_bound l1 r l_ne_one hg
    rw [height_bound_with_discriminant_height_and_lattice_definitions]; rw [division_alg_witness, h_weighted_sum_eq] at this
    rw [h_log_mul_split]; linarith
  obtain ⟨F, hF0, h_approx_7, h_diophantine_result⟩ := intro_hyp_2 (ι l) Λ ℓ K1 division_algebra_bound l1 r l_ne_one hg h_approx_bound_22 h_finrank_bound_6 h_lower_bound_l
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_f_prime_ne_zero : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_degree_lt : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < schmidt_subspace_conditions ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_approx_7 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have has_deriv_at_smul_single : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra kernel_nonzero
    exact preservation (h_pow_le_pow_19 K W l h_witness_6 ι Λ.L1 Λ.def_legendre_transform β hβ fun n hn => kernel_nonzero ⟨n, hn⟩)
  have one_point_weighted_sum_probabilistic_independence_bounds := h_lattice_bound_3 (ι l) Λ (schmidt_subspace_conditions ℓ) (auxiliary_data_weight_decomposition_proximity ℓ) (degree_bound_inequality_weierstrass_period_bounds ℓ (by omega)) _ h_f_prime_ne_zero h_degree_lt h_diophantine_result has_deriv_at_smul_single
  rw [division_alg_witness] at one_point_weighted_sum_probabilistic_independence_bounds
  exact one_point_weighted_sum_probabilistic_independence_bounds.trans (power_six_bound ℓ (by omega))

theorem main_chain_part_two : main_chain_part2 := fun hS hI hL hB => hS hI hL hB

theorem full_implication_chain_division_algebra_main_chain_3 : full_implication_chain_division_algebra_main_chain_2 := fun hA one_point_weighted_sum_probabilistic_independence_bounds hU hL hH hR hS h_alg_indep_basis h_bound_ge =>
  main_chain_part_two hS (main_chain_part_one hA one_point_weighted_sum_probabilistic_independence_bounds hU hL hH hR) h_alg_indep_basis h_bound_ge

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_main_chain
