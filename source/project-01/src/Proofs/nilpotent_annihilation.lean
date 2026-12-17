import Proofs.diophantine_axiom_framework
import Proofs.char_p_valuation_poly

noncomputable section

open MvPolynomial IsLocalRing derivation_frame_existence

namespace ideal_saturation_main_theorems

theorem polynomial_action_implies_nilpotent_annihilation : polynomial_action_properties → nilpotent_matrix_annihilation := by
  intro lower_half_digit s N d
  refine ⟨(N + N * ((s + 1) * d)).factorial, Nat.factorial_pos _, ?_⟩
  intro k _ _ F Y hq hF hT hY hact
  have hm : ∀ m : ℕ, m < N + N * ((s + 1) * d) → (m : k) + 1 ≠ 0 := by
    intro m h h0
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.succ_pos m) (Nat.succ_le_of_lt h)
    apply hq
    rw [hc, Nat.cast_mul, Nat.cast_succ, h0, zero_mul]
  obtain ⟨K, _, _, O, u, _, hO, hu⟩ := approximation_valuation_bounds.var_selector k
  obtain ⟨g, total_coeff_degree, h0, hD, h1⟩ := approximation_valuation_bounds.finsupp_of_fin_function Y hY fun m h => hm m (by omega)
  let c : k →+* Polynomial k := Polynomial.C
  let φ : Polynomial k →+* K := (Polynomial.aeval u : Polynomial k →ₐ[k] K).toRingHom
  let D : Derivation k (Polynomial k) (Polynomial k) := Polynomial.derivative'
  have hφ : map φ (map c F) = map (algebraMap k K) F := by
    rw [map_map]
    congr 2
    ext a
    simp [φ, c]
  obtain ⟨box_power, -, -, -, -, box_scalar_multiple, -⟩ := lower_half_digit s N k F
  obtain ⟨-, -, -, -, -, a2, -, a3, -, a_le_t_minus_invR_times_J_with_Q⟩ := lower_half_digit s N (Polynomial k) (map c F)
  obtain ⟨-, -, -, e1, -, -, -, -, e2, -⟩ := lower_half_digit s N K (map (algebraMap k K) F)
  have hz : ∀ h : Matrix (Fin N) (Fin N) (Polynomial k), matrix_substitution_polynomial h (0 : approximate_eigen_valuation s N (Polynomial k)) = 0 := fun h => map_zero _
  have moller_character_formula : derivation_coefficient_map_ideal_saturation_main_theorems D (map c F) = 0 := by
    ext1 α
    rw [(a_le_t_minus_invR_times_J_with_Q k D).1, coeff_map]
    exact Polynomial.derivative_C
  have hd : derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val (map c F)) = 0 := by
    rw [(a_le_t_minus_invR_times_J_with_Q k D).2.2.2 g, moller_character_formula, hz, zero_add, a3, hD, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv,
      mul_one, ← (box_scalar_multiple _ c).2.1, hact, map_zero, hz]
  have hB : ∀ α, ((matrix_substitution_polynomial g.val (map c F)).coeff α).natDegree ≤ N * ((s + 1) * d) := by
    intro α
    rw [← approximation_valuation_bounds.valuation_integrality_degree_bound O hO hu]
    have h2 := e2 O.toSubring (u⁻¹ ^ N • g.val.map φ) (fun β => by
      rw [coeff_map]
      exact hO _) (fun i j => (approximation_valuation_bounds.valuation_integrality_degree_bound O hO hu _ _).2 (total_coeff_degree i j)) α
    rw [(e1 d ((box_scalar_multiple K (algebraMap k K)).2.2.2.2 d hF)).2.1, coeff_C_mul, ← pow_mul, ← hφ, ← (a2 K φ).1, coeff_map] at h2
    exact h2
  have hP : matrix_substitution_polynomial g.val (map c F) = map c F := by
    have h3 : map (Polynomial.constantCoeff : Polynomial k →+* k) (map c F) = F := by
      ext α
      simp [coeff_map, c]
    have h2 := (a2 k Polynomial.constantCoeff).1 g.val
    rw [h0, h3, box_power] at h2
    ext1 α
    have h4 : Polynomial.derivative ((matrix_substitution_polynomial g.val (map c F)).coeff α) = 0 := by
      have h5 := ((lower_half_digit s N (Polynomial k) (matrix_substitution_polynomial g.val (map c F))).2.2.2.2.2.2.2.2.2 k D).1 α
      rw [hd] at h5
      exact h5.symm
    have reduction_coordinate_height_dichotomy : ((matrix_substitution_polynomial g.val (map c F)).coeff α).coeff 0 = F.coeff α := by
      rw [← Polynomial.constantCoeff_apply, ← coeff_map, h2]
    rw [approximation_valuation_bounds.const (fun m h => hm m (by omega)) (hB α) h4, reduction_coordinate_height_dichotomy, coeff_map]
  have hg := hT K O (Units.map (φ.mapMatrix : Matrix (Fin N) (Fin N) (Polynomial k) →+* _).toMonoidHom g) hO (by
    have h2 := (a2 K φ).1 g.val
    rw [hP, hφ] at h2
    exact h2.symm)
  ext i j
  have h2 : (g.val i j).natDegree ≤ 0 := by
    rw [← approximation_valuation_bounds.valuation_integrality_degree_bound O hO hu, pow_zero, one_mul]
    exact hg i j
  rw [← h1]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end ideal_saturation_main_theorems
