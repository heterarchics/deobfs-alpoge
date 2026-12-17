import Mathlib
import Proofs.block_matrix_v_property
import Proofs.namespace_membership
import Proofs.elliptic_curve_tangent_ratio
import Proofs.eisenstein_series_lattice
import Proofs.period_pair_lattice_2
import Proofs.weierstrass_p_sigma_lattice
import Proofs.height_field_extension_3
import Proofs.elliptic_curve_j_invariant
import Proofs.cm_algebraic_invariants
import Proofs.j_invariant_elliptic_curve
import Proofs.hilbert_irreducibility_height_bounds
import Proofs.algebraic_number_log_height
import Proofs.algebraic_degree_subadditive

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_height_bounds_elliptic

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem log_height_one_le_log_height {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (elliptic_torsion_conjecture.V.vector_of_six_elements l C i) ≤ Height.logHeight (elliptic_torsion_conjecture.V.vector_of_six_elements l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![elliptic_torsion_conjecture.V.vector_of_six_elements l C i, 1] = elliptic_torsion_conjecture.V.vector_of_six_elements l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem log_height_one_rational_function_bound {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem g_coefficients_formula {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] (l : product_finite_type)
    (C : AddSubgroup (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) :
    (elliptic_torsion_conjecture.g l C).coeff 1 = l - 5 * elliptic_torsion_conjecture.analytic_one l C ∧
      (elliptic_torsion_conjecture.g l C).coeff 0 = -4 * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l * elliptic_torsion_conjecture.analytic_one l C - 7 * elliptic_torsion_conjecture.two_nat_definable l C := by
  constructor <;> simp [elliptic_torsion_conjecture.g, coeff_X, coeff_C, coeff_X_pow]

theorem curve_map_ring_homomorphism {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (elliptic_torsion_conjecture.augmented_label l).map φ = elliptic_torsion_conjecture.augmented_label (φ l) := by
  ext <;> simp [elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]

theorem index_type_constructor (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (integral_operator_analytic : F)
    (h_last_bound_2 : algebraMap F ℂ integral_operator_analytic ≠ 0) (l_ne_one : algebraMap F ℂ integral_operator_analytic ≠ 1) (L : PeriodPair)
    (hc : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (algebraMap F ℂ integral_operator_analytic)) = elliptic_torsion_conjecture.f (algebraMap F ℂ integral_operator_analytic))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_beta_nat_multiple : (N : ℂ) * w ∈ L.lattice)
    (exists_orthogonal_nilpotent_element : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : abc_analytic_foundation.G.lattice_congruence_mod L L' w)
    (spec_condition_a : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Point)
    (valuation_subring_integral : ∀ m : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Point →+ (elliptic_torsion_conjecture.augmented_label (algebraMap F ℂ integral_operator_analytic)).toAffine.Point,
      (∀ (x y : F) (h : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Nonsingular x y),
        ∃ h' : (elliptic_torsion_conjecture.augmented_label (algebraMap F ℂ integral_operator_analytic)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m spec_condition_a = abc_analytic_foundation.G.period_pair_point L (algebraMap F ℂ integral_operator_analytic) w) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (abc_analytic_foundation.P.j_invariant_from_period_pair L') ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (1728 : ℂ) + Real.log 2 +
      8 * (5 * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap F ℂ integral_operator_analytic) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with h_renamed_2
  obtain ⟨m, hm_bound, h_trivial_namespace⟩ := elliptic_torsion_conjecture.C.trivial_namespace_membership F ℂ ι integral_operator_analytic
  have h_applied_15 := valuation_subring_integral m h_trivial_namespace
  have hao : addOrderOf (abc_analytic_foundation.G.period_pair_point L (ι integral_operator_analytic) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(abc_analytic_foundation.G.formally_etale_derivation_extension.map_nat_scalar_mul (ι integral_operator_analytic) L hc w N).1 h_beta_nat_multiple, fun k hk transition_matrix_existence h => ?_⟩
    exact absurd (exists_orthogonal_nilpotent_element k transition_matrix_existence ((abc_analytic_foundation.G.formally_etale_derivation_extension.map_nat_scalar_mul (ι integral_operator_analytic) L hc w k).2 h)) (not_le.2 hk)
  have add_order_eq_n : addOrderOf spec_condition_a = N := by
    rw [← addOrderOf_injective m hm_bound, h_applied_15, hao]
  have h_span_finite : IsOfFinAddOrder spec_condition_a := addOrderOf_pos_iff.1 (add_order_eq_n ▸ hN)
  have : Finite (AddSubgroup.zmultiples spec_condition_a) := h_span_finite.finite_zmultiples
  have add_order_eq_n_2 : elliptic_torsion_conjecture.to_fin_conversion integral_operator_analytic (AddSubgroup.zmultiples spec_condition_a) = N := by
    unfold elliptic_torsion_conjecture.to_fin_conversion
    rw [Nat.card_zmultiples, add_order_eq_n]
  have ratio_le_sum_cross := (elliptic_torsion_conjecture.F.ring_hom_preserves_extended_invariants_restated F ℂ ι integral_operator_analytic m h_trivial_namespace (AddSubgroup.zmultiples spec_condition_a)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, h_applied_15] at ratio_le_sum_cross
  have existence_n_tau : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := elliptic_torsion_conjecture.weierstrass_period_bounds.utility_lemma_2 (ι integral_operator_analytic) L L' hc existence_n_tau
  rw [abc_analytic_foundation.G.formally_etale_derivation_extension.kernel_is_zmultiples (ι integral_operator_analytic) L L' hc w hL'] at h1
  have shifted_poly_eq : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L' (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι integral_operator_analytic)) = (elliptic_torsion_conjecture.g integral_operator_analytic (AddSubgroup.zmultiples spec_condition_a)).map ι := by
    rw [h1]
    convert ratio_le_sum_cross using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) shifted_poly_eq
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) shifted_poly_eq
  simp only [coeff_map, (abc_analytic_foundation.G.formally_etale_derivation_extension.coefficients_of_transformed_polynomial L' _).1, (abc_analytic_foundation.G.formally_etale_derivation_extension.coefficients_of_transformed_polynomial L' _).2] at c1 c0
  have ha : elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one (ι integral_operator_analytic) = ι (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic) := by simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples spec_condition_a with valuation_compat_3
  obtain ⟨e1, e0⟩ := g_coefficients_formula integral_operator_analytic C0
  rw [e1] at c1
  rw [e0] at c0
  set A := elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one integral_operator_analytic
  set t1 := elliptic_torsion_conjecture.analytic_one integral_operator_analytic C0
  set t2 := elliptic_torsion_conjecture.two_nat_definable integral_operator_analytic C0
  set G2 : F := 4 * (A ^ 2 / 3 - (integral_operator_analytic - 5 * t1)) with term_wlvqbu
  set field_torsion_bound : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (integral_operator_analytic - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with field_descent_to_valuation
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [term_wlvqbu, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι field_torsion_bound := by
    simp only [field_descent_to_valuation, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have log_lead_exists : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := elliptic_torsion_conjecture.Q integral_operator_analytic C0 with hq
  set r := elliptic_torsion_conjecture.R integral_operator_analytic C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, elliptic_torsion_conjecture.Q, add_order_eq_n_2, term_wlvqbu]
    field_simp
    ring
  have hr' : field_torsion_bound = -8 * (N : F) ^ 3 * r := by
    rw [hr, elliptic_torsion_conjecture.R, add_order_eq_n_2, field_descent_to_valuation]
    field_simp
    ring
  have h_remaining_7 : abc_analytic_foundation.P.j_invariant_from_period_pair L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * field_torsion_bound ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ log_lead_exists)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold abc_analytic_foundation.P.j_invariant_from_period_pair
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * field_torsion_bound ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι field_torsion_bound ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have h_measure_nonzero : integral_operator_analytic ≠ 0 := fun h => h_last_bound_2 (by rw [h, map_zero])
  have h_measure_ne_one : integral_operator_analytic ≠ 1 := fun h => l_ne_one (by rw [h, map_one])
  have hV := elliptic_torsion_conjecture.V.V_property_instance F integral_operator_analytic h_measure_nonzero h_measure_ne_one C0
  rw [add_order_eq_n_2] at hV
  have hq4 := log_height_one_le_log_height integral_operator_analytic C0 4
  have h_log_height_le := log_height_one_le_log_height integral_operator_analytic C0 5
  have log_height_bound_7 : Height.logHeight₁ q ≤ Height.logHeight (elliptic_torsion_conjecture.V.vector_of_six_elements integral_operator_analytic C0) := hq4
  have h_log_height_bound_13 : Height.logHeight₁ r ≤ Height.logHeight (elliptic_torsion_conjecture.V.vector_of_six_elements integral_operator_analytic C0) := h_log_height_le
  have hz := log_height_one_rational_function_bound q r
  have hd := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.finrank_positive_valuation_height_bounds_5_2 F
  have h_diff_3 : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (ι integral_operator_analytic) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.norm_dominated_by_generator F, elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations F ℂ ι integral_operator_analytic]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h_1728_ne_zero : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [h_remaining_7]
  have hm := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_degree_subadditive _ _ h_1728_ne_zero halg
  linarith

theorem height_bound_algebraic_complex (l : ℂ) (hl : IsAlgebraic ℚ l) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (L : PeriodPair)
    (hc : elliptic_torsion_conjecture.weierstrass_period_bounds.shifted_weierstrass_polynomial L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = elliptic_torsion_conjecture.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_beta_nat_multiple : (N : ℂ) * w ∈ L.lattice)
    (exists_orthogonal_nilpotent_element : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : abc_analytic_foundation.G.lattice_congruence_mod L L' w) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (abc_analytic_foundation.P.j_invariant_from_period_pair L') ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (1728 : ℂ) + Real.log 2 +
      8 * (5 * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := abc_analytic_foundation.G.formally_etale_derivation_extension.finite_additive_order_from_lattice l L hc w N hN h_beta_nat_multiple
  obtain ⟨S, hS, h_smooth_number_bound, h_finset_exists_2⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (elliptic_torsion_conjecture.augmented_label l).toAffine.Nonsingular x y),
        abc_analytic_foundation.G.period_pair_point L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : abc_analytic_foundation.G.period_pair_point L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have add_order_eq_n_2 : addOrderOf (Point.some x y h : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.sub_result_instance l hl x y h add_order_eq_n_2
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.finite_dim_intermediate_field_exists S hS
  obtain ⟨integral_operator_analytic, rfl⟩ : ∃ integral_operator_analytic : F, algebraMap F ℂ integral_operator_analytic = l := ⟨⟨l, hm l h_smooth_number_bound⟩, rfl⟩
  have valuation_subring_integral : ∃ spec_condition_a : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Point,
      ∀ m : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Point →+ (elliptic_torsion_conjecture.augmented_label (algebraMap F ℂ integral_operator_analytic)).toAffine.Point,
        (∀ (x y : F) (h : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Nonsingular x y),
          ∃ h' : (elliptic_torsion_conjecture.augmented_label (algebraMap F ℂ integral_operator_analytic)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m spec_condition_a = abc_analytic_foundation.G.period_pair_point L (algebraMap F ℂ integral_operator_analytic) w := by
    cases hT : abc_analytic_foundation.G.period_pair_point L (algebraMap F ℂ integral_operator_analytic) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := h_finset_exists_2 x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨residual_vector, rfl⟩ : ∃ residual_vector : F, algebraMap F ℂ residual_vector = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine.Nonsingular x0 residual_vector := by
        refine (WeierstrassCurve.Affine.map_nonsingular (elliptic_torsion_conjecture.augmented_label integral_operator_analytic).toAffine
          (algebraMap F ℂ).injective x0 residual_vector).1 ?_
        convert h using 2
        exact curve_map_ring_homomorphism (algebraMap F ℂ) integral_operator_analytic
      refine ⟨.some x0 residual_vector h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 residual_vector h0
      rw [e]
  obtain ⟨spec_condition_a, valuation_subring_integral⟩ := valuation_subring_integral
  exact index_type_constructor F integral_operator_analytic h_last_bound_2 l_ne_one L hc w N hN h_beta_nat_multiple exists_orthogonal_nilpotent_element L' hL' spec_condition_a valuation_subring_integral

def cyclotomic_poly_cubed : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def quartic_base_poly : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem height_bound_for_algebraic_ratio : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation l ≤ 7 * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((cyclotomic_poly_cubed.coeff i : ℤ) : ℂ) +
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (-((quartic_base_poly.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := cyclotomic_poly_cubed.map (Int.castRingHom ℂ) - C x * quartic_base_poly.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((cyclotomic_poly_cubed.coeff i : ℤ) : ℂ) + x * (-((quartic_base_poly.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have coeff_is_algebraic : ∀ i, IsAlgebraic ℚ ((cyclotomic_poly_cubed.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((quartic_base_poly.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have coeff_algebraic : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (coeff_is_algebraic i).add (hx.mul (hBi i))
  have f_eval_zero : f.eval 0 = 256 := by
    simp [hf, cyclotomic_poly_cubed, quartic_base_poly]
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at f_eval_zero
    norm_num at f_eval_zero
  have eval_eq_zero_3 : f.eval l = 0 := by
    simp only [hf, cyclotomic_poly_cubed, quartic_base_poly, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : cyclotomic_poly_cubed.natDegree ≤ 6 := by
    unfold cyclotomic_poly_cubed
    compute_degree
  have hB : quartic_base_poly.natDegree ≤ 6 := by
    unfold quartic_base_poly
    compute_degree
    norm_num
  have total_coeff_degree : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have bounded_integral_power_and_root := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.algebraic_number_height_bound f rational_in_zmultiples_implies_zero coeff_algebraic l eval_eq_zero_3
  have log_height_bound_2 : ∀ i, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x + (Real.log 2 +
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((cyclotomic_poly_cubed.coeff i : ℤ) : ℂ) + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (-((quartic_base_poly.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.height_additive_bound_holds _ _ (coeff_is_algebraic i) (hx.mul (hBi i))
    have h2 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_degree_subadditive _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (coeff_algebraic i))
  have h_sum_eq_2 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => log_height_bound_2 i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_sum_eq_2
  have nonvanishing_log_representation : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast total_coeff_degree)
  push_cast at h_sum_eq_2
  linarith

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_height_bounds_elliptic

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds

theorem main_result_78 : ideal_geometry_conjectures.height_diophantine_ideal_bounds.finrank_bound_by := by
  obtain ⟨c1, hc1⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_height_bounds_elliptic.height_bound_for_algebraic_ratio
  set c0 := elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_n_ne_zero : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨ackermann_13, hF0, hm0⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.finite_dim_intermediate_field_exists {abc_analytic_foundation.j_invariant_abc_analytic_foundation τ} (by simpa using hx)
  obtain ⟨l, h_last_bound_2, l_ne_one, hlj, F', -, obtain_remainder, hF', -⟩ :=
    abc_analytic_foundation.G.j_invariant_field_extension_global ackermann_13 hF0 (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) (hm0 _ (by simp))
  have h_is_algebraic_9 : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, obtain_remainder⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = abc_analytic_foundation.j_invariant_abc_analytic_foundation τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [abc_analytic_foundation.G.formally_etale_derivation_extension.c4_cubed_over_delta_formula] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_last_bound_2) (pow_ne_zero _ (sub_ne_zero.mpr l_ne_one))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.u_modular_parametrization_property_theorem l h_last_bound_2 l_ne_one
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : abc_analytic_foundation.P.j_invariant_from_period_pair (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ) = abc_analytic_foundation.j_invariant_abc_analytic_foundation τ := by
    rw [abc_analytic_foundation.G.formally_etale_derivation_extension.j_invariant_of_standard_lattice, div_one, abc_analytic_foundation.j_invariant_coeq]
  have h_s_lt_j_plus_l : abc_analytic_foundation.P.j_invariant_from_period_pair L = abc_analytic_foundation.j_invariant_abc_analytic_foundation τ := (abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_decomposition_2⟩ := abc_analytic_foundation.J.j_invariant_lattice_correspondence_alt.2.2 _ L (hj0.trans h_s_lt_j_plus_l.symm)
  have vec_mem_adjoin_range : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane 1 τ hτ).lattice : Set ℂ) := by
      rw [h_decomposition_2]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_n_ne_zero
  have h_beta_nat_multiple : (N : ℂ) * (s / N) ∈ L.lattice := (vec_mem_adjoin_range _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have exists_orthogonal_nilpotent_element : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_nk_plus_k_bound
    obtain ⟨m, n, e⟩ := (vec_mem_adjoin_range _).1 h_nk_plus_k_bound
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have phi_preserves_sum_condition : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := abc_analytic_foundation.J.weierstrass_p_lattice_equality.period_pair_integer_independence τ phi_preserves_sum_condition
    have hk' : (k : ℤ) = N * m := by linarith
    have theta_nonvanishing : (0 : ℤ) < N := by exact_mod_cast hN
    have h_k_lt_z : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := elliptic_torsion_conjecture.weierstrass_period_bounds.division_algebra_existence_2.lattice_extension_by_element L (s / N) N hN h_beta_nat_multiple
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have lattice_eq_2 : (elliptic_torsion_conjecture.weierstrass_period_bounds.eisenstein_series_modular_parametrization.mk_period_pair_of_upper_half_plane (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (vec_mem_adjoin_range _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (vec_mem_adjoin_range _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_j_invariant_eq_2 : abc_analytic_foundation.P.j_invariant_from_period_pair L' = abc_analytic_foundation.j_invariant_abc_analytic_foundation τ' := by
    rw [← abc_analytic_foundation.G.formally_etale_derivation_extension.j_invariant_depends_only_on_lattice _ _ lattice_eq_2, abc_analytic_foundation.G.formally_etale_derivation_extension.j_invariant_of_standard_lattice, hq, abc_analytic_foundation.j_invariant_coeq]
  have hb := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_height_bounds_elliptic.height_bound_algebraic_complex l h_is_algebraic_9 h_last_bound_2 l_ne_one L hc (s / N) N hN h_beta_nat_multiple exists_orthogonal_nilpotent_element L' hL'
  rw [h_j_invariant_eq_2] at hb
  have hlh := hc1 _ l hx he
  have abs_log_height_nonneg_2 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ hx
  have log_bound_3 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h_minkowski_approx : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [h_minkowski_approx] at hb
  have habs := le_abs_self c0
  have nat_index_eq : 0 ≤ |c0| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) := mul_nonneg (abs_nonneg _) abs_log_height_nonneg_2
  have pair_two_eq_add : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) log_bound_3
  have exp_nilpotent_intertiner : (280 + |c0|) * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) + Real.log (N : ℝ) + 1) =
      280 * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (abc_analytic_foundation.j_invariant_abc_analytic_foundation τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [exp_nilpotent_intertiner]
  linarith

end ideal_geometry_conjectures.height_diophantine_ideal_bounds
