import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace main_theorem_assembled_holds

def nonneg_of_admissible (t : ℤ) : ℤ := 6 * t * (t + 1) * (3 * t - 1) * (t - 3)

theorem valuation_map_compat {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (combined_field_map t).map f = combined_field_map (f t) := by
  simp [combined_field_map, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow]

theorem poly_natDegree_le_6 {Λ : Type} [CommRing Λ] (t : Λ) : (combined_field_map t).natDegree ≤ 6 := by
  unfold combined_field_map
  compute_degree

theorem derivation_vanishing_transfer {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') {R : Λ} {G : Λ[X]}
    (h : kernel_vanishing_condition R G) : kernel_vanishing_condition (f R) (G.map f) := by
  unfold kernel_vanishing_condition at *
  have := Ideal.mem_map_of_mem (Polynomial.mapRingHom f) h
  rw [Ideal.map_span, Set.image_pair] at this
  simpa [Polynomial.derivative_map] using this

theorem pow_add_eisenstein_valuation_and_integrality {Λ : Type} [CommRing Λ] {N : Λ} {G : Λ[X]} {a : ℕ} (h : kernel_vanishing_condition (N ^ a) G)
    (b : ℕ) : kernel_vanishing_condition (N ^ (a + b)) G := by
  unfold kernel_vanishing_condition at *
  rw [pow_add, C_mul]
  exact Ideal.mul_mem_right _ _ h

theorem exists_common_power_divisor (rev : reflect_preserves_solution_pair_mordell_heights_and_laurent_derivatives_2) (max_distance : finite_place_integrality) (h_genus_two_prop : specific_polynomial_genus_two_property) :
    ∃ e : ℕ, ∀ t : ℤ, kernel_vanishing_condition (nonneg_of_admissible t ^ e) (combined_field_map t) ∧ kernel_vanishing_condition (nonneg_of_admissible t ^ e) (reflect 6 (combined_field_map t)) := by
  set N : ℤ[X] := 6 * X * (X + 1) * (3 * X - 1) * (X - 3) with hN
  have cone_satisfaction : ∀ (κ : Type) [Field κ] (ρ : ℤ[X] →+* κ), ρ N ≠ 0 →
      degree_preservation_with_transcendental 2 ((combined_field_map (X : ℤ[X])).map ρ) := by
    intro κ _ ρ hρ
    rw [valuation_map_compat]
    have h_rho_le_wide_d : ρ N = 6 * (ρ X * (ρ X + 1) * (3 * ρ X - 1) * (ρ X - 3)) := by
      simp only [hN, map_mul, map_add, map_sub, map_ofNat, map_one]
      ring
    rw [h_rho_le_wide_d] at hρ
    exact (h_genus_two_prop κ (ρ X) (left_ne_zero_of_mul hρ)).1 (right_ne_zero_of_mul hρ)
  obtain ⟨e₁, h₁⟩ := max_distance ℤ[X] (combined_field_map X) N fun κ _ ρ h => (cone_satisfaction κ ρ h).2.1
  obtain ⟨e₂, h₂⟩ := max_distance ℤ[X] (reflect 6 (combined_field_map X)) N fun κ _ ρ h => by
    rw [← reflect_map]
    exact (rev κ κ 2 _ (cone_satisfaction κ ρ h)).1
  refine ⟨e₁ + e₂, fun t => ?_⟩
  have hφ : Polynomial.evalRingHom t N = nonneg_of_admissible t := by simp [hN, nonneg_of_admissible]
  have hf : (combined_field_map (X : ℤ[X])).map (Polynomial.evalRingHom t) = combined_field_map t := by
    rw [valuation_map_compat]; simp
  constructor
  · have := derivation_vanishing_transfer (Polynomial.evalRingHom t) (pow_add_eisenstein_valuation_and_integrality h₁ e₂)
    rwa [map_pow, hφ, hf] at this
  · have := derivation_vanishing_transfer (Polynomial.evalRingHom t) (add_comm e₂ e₁ ▸ pow_add_eisenstein_valuation_and_integrality h₂ e₁)
    rwa [map_pow, hφ, ← reflect_map, hf] at this

section valuation
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_int_le_one_eisenstein_valuation_and_integrality (m : ℤ) : O.valuation (m : L) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O m)

theorem valuation_antitone_eisenstein_valuation_and_integrality {D : Derivation ℤ L L} {x y η η' : L} (h : has_bounded_lift O D x y η')
    (hle : O.valuation η ≤ O.valuation η') : has_bounded_lift O D x y η := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, hu, hle.trans h⟩

theorem mul_integral {D : Derivation ℤ L L} {x y η c : L} (hc : c ∈ O) (h : has_bounded_lift O D x y η) :
    has_bounded_lift O D x y (c * η) := by
  refine valuation_antitone_eisenstein_valuation_and_integrality O h ?_
  rw [map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)

theorem valuation_aDu_le_Du_over_u (D : Derivation ℤ L L) {a u : L} (ha : a ∈ O) (hu : u ∈ O) :
    O.valuation (a * D u) ≤ O.valuation (D u / u) := by
  by_cases h0 : u = 0
  · simp [h0]
  · have : a * D u = (a * u) * (D u / u) := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem ha hu))

theorem linear_combination_eisenstein_valuation_and_integrality (D : Derivation ℤ L L) {x y η a b u v : L} (ha : a ∈ O) (hb : b ∈ O)
    (hu : u ∈ O) (frame_derivative_formula : v ∈ O) (huc : u ∈ Subfield.closure {x, y})
    (hvc : v ∈ Subfield.closure {x, y}) (h : η = a * D u + b * D v) : has_bounded_lift O D x y η := by
  rcases le_total (O.valuation (D u / u)) (O.valuation (D v / v)) with h1 | h1
  · refine ⟨v, hvc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((valuation_aDu_le_Du_over_u O D ha hu).trans h1) (valuation_aDu_le_Du_over_u O D hb frame_derivative_formula))
  · refine ⟨u, huc, ?_⟩
    rw [h]
    exact (Valuation.map_add _ _ _).trans
      (max_le (valuation_aDu_le_Du_over_u O D ha hu) ((valuation_aDu_le_Du_over_u O D hb frame_derivative_formula).trans h1))

theorem valuation_six_m_plus_s (reduction_coordinate_height_dichotomy : O.valuation (6 : L) < 1) (m : ℤ) {s : L} (hs : O.valuation s = 1) :
    O.valuation (6 * (m : L) + s) = 1 := by
  rw [Valuation.map_add_eq_of_lt_right _ ?_, hs]
  rw [hs, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_int_le_one_eisenstein_valuation_and_integrality O m)) reduction_coordinate_height_dichotomy

theorem valuation_48e_eq (reduction_coordinate_height_dichotomy : O.valuation (6 : L) < 1) (t : ℤ) (ht : t % 12 = 1) (e : ℕ) (w : L) :
    O.valuation (((48 ^ e : ℕ) : L) * w) = O.valuation (algebraMap ℤ L (nonneg_of_admissible t ^ e) * w) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 12 * k + 1 := ⟨t / 12, by omega⟩
  have hfac : nonneg_of_admissible (12 * k + 1) =
      48 * ((6 * (2 * k) + 1) * (6 * k + 1) * (6 * (3 * k) + 1) * (6 * k + -1)) := by
    unfold nonneg_of_admissible; ring
  have house_one_le_one_house_function_and_theta_polynomials : O.valuation (1 : L) = 1 := map_one _
  have h_valuation_neg_one : O.valuation (-1 : L) = 1 := by rw [Valuation.map_neg, map_one]
  rw [algebraMap_int_eq, eq_intCast, hfac]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    Nat.cast_pow, Nat.cast_ofNat, map_mul, map_pow]
  rw [show (6 : L) * (2 * (k : L)) = 6 * ((2 * k : ℤ) : L) by push_cast; ring,
    show (6 : L) * (3 * (k : L)) = 6 * ((3 * k : ℤ) : L) by push_cast; ring,
    valuation_six_m_plus_s O reduction_coordinate_height_dichotomy _ house_one_le_one_house_function_and_theta_polynomials, valuation_six_m_plus_s O reduction_coordinate_height_dichotomy _ house_one_le_one_house_function_and_theta_polynomials, valuation_six_m_plus_s O reduction_coordinate_height_dichotomy _ house_one_le_one_house_function_and_theta_polynomials,
    valuation_six_m_plus_s O reduction_coordinate_height_dichotomy _ h_valuation_neg_one]
  simp

end valuation

section residue
variable {L : Type} [Field L] (O : ValuationSubring L)

theorem valuation_eq_one_iff_mem_and_inv_mem (w : O) : O.valuation (w : L) = 1 ↔ IsLocalRing.residue O w ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]

theorem valuation_lt_one_iff_valuation_ring_lifting_residue (w : O) : O.valuation (w : L) < 1 ↔ IsLocalRing.residue O w = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff]

theorem valuation_int_eq_one_iff_residue_nonzero (m : ℤ) :
    O.valuation (m : L) = 1 ↔ (m : IsLocalRing.ResidueField O) ≠ 0 := by
  have := valuation_eq_one_iff_mem_and_inv_mem O (m : O)
  simpa using this

theorem valuation_int_lt_one_iff_residue_zero (m : ℤ) :
    O.valuation (m : L) < 1 ↔ (m : IsLocalRing.ResidueField O) = 0 := by
  have := valuation_lt_one_iff_valuation_ring_lifting_residue O (m : O)
  simpa using this

theorem valuation_aeval_eq_one_iff_eval_residue_nonzero (P : ℤ[X]) (w : O) :
    O.valuation (aeval (w : L) P) = 1 ↔
      (P.map (Int.castRingHom (IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O w) ≠ 0 := by
  have h1 : aeval (w : L) P = ((aeval w P : O) : L) := by
    have := Polynomial.aeval_algebraMap_apply L w P
    exact this
  have h2 : IsLocalRing.residue O (aeval w P) =
      (P.map (Int.castRingHom _)).eval (IsLocalRing.residue O w) := by
    rw [aeval_def, Polynomial.hom_eval₂, eval_map]
    congr 1
  rw [h1, valuation_eq_one_iff_mem_and_inv_mem, h2]

end residue

theorem derivative_integrality_t_mod_12_eq_1 (res : derivation_integral_point_decomposition) {L : Type} [Field L] (D : Derivation ℤ L L)
    (O : ValuationSubring L) (e : ℕ) (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (combined_field_map t))
    (hk : kernel_vanishing_condition (nonneg_of_admissible t ^ e) (combined_field_map t) ∧ kernel_vanishing_condition (nonneg_of_admissible t ^ e) (reflect 6 (combined_field_map t)))
    (reduction_coordinate_height_dichotomy : O.valuation (6 : L) < 1) (p : ℤ[X]) (hp : p.natDegree + 1 ≤ 2) :
    has_bounded_lift O D x y (((48 ^ e : ℕ) : L) * (aeval x p / y * D x)) := by
  obtain ⟨a, ha, b, hb, u, hu, v, frame_derivative_formula, huc, hvc, heq⟩ :=
    res ℤ L L D O 2 (combined_field_map t) p (nonneg_of_admissible t ^ e) x y (fun c => by simp [intCast_mem])
      (poly_natDegree_le_6 t) hp hk.1 hk.2 hy hxy
  have nonvanishing_log_representation : has_bounded_lift O D x y (algebraMap ℤ L (nonneg_of_admissible t ^ e) * (aeval x p / y * D x)) := by
    refine linear_combination_eisenstein_valuation_and_integrality O D ha hb hu frame_derivative_formula huc hvc ?_
    rw [← smul_eq_mul a, ← smul_eq_mul b, ← heq, smul_eq_mul]
    ring
  exact valuation_antitone_eisenstein_valuation_and_integrality O nonvanishing_log_representation (valuation_48e_eq O reduction_coordinate_height_dichotomy t ht e _).le

theorem derivative_integrality_valuation_six_eq_one (charpoly_transfer_corollary : closed_point_data) (h_genus_two_prop : specific_polynomial_genus_two_property) (uniform_bound_product_norm : normal_form_local) {L : Type} [Field L]
    (D : Derivation ℤ L L) (O : ValuationSubring L) (t : ℤ) (x y : L) (hy : y ≠ 0)
    (hxy : y ^ 2 = aeval x (combined_field_map t)) (reduction_coordinate_height_dichotomy : O.valuation (6 : L) = 1) {c : L} (hc : c ∈ O) :
    has_bounded_lift O D x y (c * x / y * D x) ∧
      (O.valuation (t : L) = 1 → has_bounded_lift O D x y (c / y * D x)) := by
  have h2 : O.valuation (2 : L) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) ?_
    calc (1 : _) = O.valuation (6 : L) := reduction_coordinate_height_dichotomy.symm
      _ = O.valuation (2 : L) * O.valuation (3 : L) := by rw [← map_mul]; norm_num
      _ ≤ O.valuation (2 : L) :=
        mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (ofNat_mem O 3))
  have h_six_ne_zero : (6 : IsLocalRing.ResidueField O) ≠ 0 := by
    have := (valuation_int_eq_one_iff_residue_nonzero O 6).1 (by exact_mod_cast reduction_coordinate_height_dichotomy)
    exact_mod_cast this
  have weighted_monomial_function : combined_field_map (t : IsLocalRing.ResidueField O) =
      (combined_field_map t).map (Int.castRingHom (IsLocalRing.ResidueField O)) := by
    rw [valuation_map_compat]; simp
  obtain ⟨-, hroots, hinf⟩ := h_genus_two_prop _ (t : IsLocalRing.ResidueField O) h_six_ne_zero
  by_cases hx : x ∈ O
  · by_cases cubic_diophantine_bound_for_helper_fn : ∀ i ≤ 2, (derivative^[i] (combined_field_map (t : IsLocalRing.ResidueField O))).eval
        (IsLocalRing.residue O ⟨x, hx⟩) = 0
    · obtain ⟨height_of_finite_family_nonneg, hx0⟩ := hroots _ cubic_diophantine_bound_for_helper_fn
      have htv : O.valuation (t : L) < 1 := (valuation_int_lt_one_iff_residue_zero O t).2 height_of_finite_family_nonneg
      have hxv : O.valuation x < 1 := (valuation_lt_one_iff_valuation_ring_lifting_residue O ⟨x, hx⟩).2 hx0
      have hcusp := uniform_bound_product_norm L D O t x y hy hxy reduction_coordinate_height_dichotomy htv hxv
      refine ⟨?_, fun h => absurd h htv.ne⟩
      rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact mul_integral O hc hcusp
    · push Not at cubic_diophantine_bound_for_helper_fn
      obtain ⟨i, hi, kernel_nonzero⟩ := cubic_diophantine_bound_for_helper_fn
      have hunit : O.valuation (aeval x (derivative^[i] (combined_field_map t))) = 1 := by
        rw [show x = ((⟨x, hx⟩ : O) : L) from rfl, valuation_aeval_eq_one_iff_eval_residue_nonzero,
          ← iterate_derivative_map, ← weighted_monomial_function]
        exact kernel_nonzero
      have extended_node_to_base := charpoly_transfer_corollary L D O (combined_field_map t) x y hx hy hxy h2 ⟨i, hi, hunit⟩
      refine ⟨?_, fun _ => ?_⟩
      · rw [show c * x / y * D x = (c * x) * (1 / y * D x) by ring]
        exact mul_integral O (mul_mem hc hx) extended_node_to_base
      · rw [show c / y * D x = c * (1 / y * D x) by ring]
        exact mul_integral O hc extended_node_to_base
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem O)
    have morphism_evaluation_at_points : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have weight_component : O.valuation x⁻¹ < 1 := by
      refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 morphism_evaluation_at_points) fun h => hx ?_
      rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h, inv_one]
    have h_z_nonneg : IsLocalRing.residue O ⟨x⁻¹, morphism_evaluation_at_points⟩ = 0 := (valuation_lt_one_iff_valuation_ring_lifting_residue O ⟨x⁻¹, morphism_evaluation_at_points⟩).1 weight_component
    have hY : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (combined_field_map t)) := by
      let := invertibleOfNonzero hx0
      have := eval₂_reflect_mul_pow (algebraMap ℤ L) x 6 (combined_field_map t) (poly_natDegree_le_6 t)
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← hxy] at this
      rw [div_pow, ← this, ← pow_mul]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    obtain ⟨i, hi, kernel_nonzero⟩ := hinf
    have hunit : O.valuation (aeval x⁻¹ (derivative^[i] (reflect 6 (combined_field_map t)))) = 1 := by
      rw [show x⁻¹ = ((⟨x⁻¹, morphism_evaluation_at_points⟩ : O) : L) from rfl, valuation_aeval_eq_one_iff_eval_residue_nonzero, h_z_nonneg,
        ← iterate_derivative_map, ← reflect_map, ← weighted_monomial_function]
      exact kernel_nonzero
    have h_second_7 : y / x ^ 3 ≠ 0 := div_ne_zero hy (pow_ne_zero _ hx0)
    obtain ⟨u, hu, hle⟩ :=
      charpoly_transfer_corollary L D O (reflect 6 (combined_field_map t)) x⁻¹ (y / x ^ 3) morphism_evaluation_at_points h_second_7 hY h2 ⟨i, hi, hunit⟩
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure {x⁻¹, y / x ^ 3} ≤ Subfield.closure {x, y} := by
      rw [Subfield.closure_le]
      rintro z (rfl | rfl)
      · exact inv_mem (Subfield.subset_closure (by simp))
      · exact div_mem (Subfield.subset_closure (by simp))
          (pow_mem (Subfield.subset_closure (by simp)) _)
    have group_convolution_form : 1 / (y / x ^ 3) * D x⁻¹ = -(x / y * D x) := by
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
    have nonvanishing_log_representation : has_bounded_lift O D x y (x / y * D x) :=
      ⟨u, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hu, by rw [← Valuation.map_neg, ← group_convolution_form]; exact hle⟩
    refine ⟨?_, fun _ => ?_⟩
    · rw [show c * x / y * D x = c * (x / y * D x) by ring]
      exact mul_integral O hc nonvanishing_log_representation
    · rw [show c / y * D x = (c * x⁻¹) * (x / y * D x) by field_simp]
      exact mul_integral O (mul_mem hc morphism_evaluation_at_points) nonvanishing_log_representation

end main_theorem_assembled_holds

theorem main_theorem_assembled_holds : main_hypothesis_chain_b_mordell_heights_and_laurent_derivatives := by
  intro rev max_distance res charpoly_transfer_corollary h_genus_two_prop uniform_bound_product_norm
  obtain ⟨e, hk⟩ := main_theorem_assembled_holds.exists_common_power_divisor rev max_distance h_genus_two_prop
  refine ⟨48 ^ e, by positivity, fun t L _ D O x y ht hy hxy => ?_⟩
  have hR : ((48 ^ e : ℕ) : L) ∈ O := natCast_mem O _
  by_cases reduction_coordinate_height_dichotomy : O.valuation (6 : L) < 1
  · refine ⟨?_, fun _ => ?_⟩
    · have := main_theorem_assembled_holds.derivative_integrality_t_mod_12_eq_1 res D O e t x y ht hy hxy (hk t) reduction_coordinate_height_dichotomy X (by simp)
      rw [aeval_X] at this
      rw [show ((48 ^ e : ℕ) : L) * x / y * D x = ((48 ^ e : ℕ) : L) * (x / y * D x) by ring]
      exact this
    · have := main_theorem_assembled_holds.derivative_integrality_t_mod_12_eq_1 res D O e t x y ht hy hxy (hk t) reduction_coordinate_height_dichotomy 1 (by simp)
      rw [map_one] at this
      rw [show ((48 ^ e : ℕ) : L) / y * D x = ((48 ^ e : ℕ) : L) * (1 / y * D x) by ring]
      exact this
  · have a6_ne_zero : O.valuation (6 : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).2 (ofNat_mem O 6)) (not_lt.1 reduction_coordinate_height_dichotomy)
    exact main_theorem_assembled_holds.derivative_integrality_valuation_six_eq_one charpoly_transfer_corollary h_genus_two_prop uniform_bound_product_norm D O t x y hy hxy a6_ne_zero hR

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
