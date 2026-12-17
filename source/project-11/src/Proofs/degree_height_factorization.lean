import Proofs.shift_eval_degree_bounds
import Proofs.homogeneous_wronskian_divisibility
import Proofs.bivariate_coeff_extraction

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open Polynomial

private theorem degree_bound_implies_height_bound {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : weighted_degree_bound_root_height_bound_homogenization_3 a n u)
    (hA : u.natDegree ≤ A) : bivariate_degree_bound_multivariate_polynomial_homogeneous A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem derivative_preserves_height_bound_root_height_bound_homogenization {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) : bivariate_degree_bound_multivariate_polynomial_homogeneous (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivative_preserves.2⟩

theorem irreducible_polynomial_factorization_property :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → wronskian_divisibility G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G h_nat_degree_bound hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := h_nat_degree_bound.map _
  have h_sc_reaches : (G.map (mapRingHom ι)).natDegree = N := by rw [h_nat_degree_bound.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    monic_poly_derivative_nonzero_multivariate_polynomial_homogeneous hmb (by omega) (by rw [h_sc_reaches]; exact_mod_cast (by omega : N ≠ 0))
  have main_theorem_assembly_3 : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [h_sc_reaches])
  constructor
  · intro u w hu hR
    have hRb := pseudo_division_relation_preserved_under_hom ι hR
    obtain ⟨tuple_2, hcb⟩ := main_irreducible_monic_divisibility (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have house_zero_eq_zero_house_function_and_theta_polynomials : u.map (mapRingHom ι) = C (C tuple_2) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [h_sc_reaches]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans main_theorem_assembly_3))) (by omega)
    have g_in_closure : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, h_nat_degree_bound.coeff_natDegree,
        one_mul]
    have co_intertwining := congrArg (fun q => (q.coeff (N - 1)).coeff 0) house_zero_eq_zero_house_function_and_theta_polynomials
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, g_in_closure, Polynomial.map_natCast,
      natCast_coeff_zero] at co_intertwining
    have valuation_bound_submodule_2 : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have h_coeff_bound_10 : tuple_2 = ι c := by
      rw [map_div₀, co_intertwining, map_natCast, mul_div_cancel_right₀ tuple_2 (by exact_mod_cast valuation_bound_submodule_2)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← h_coeff_bound_10, ← derivative_map]
      exact house_zero_eq_zero_house_function_and_theta_polynomials
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [wronskian_divisibility, iterated_wronskian_multivariate_polynomial_homogeneous, hu', pseudo_division_scalar_mul] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left h_nat_degree_bound.ne_zero
  · intro x y hy hxy
    have mapped_x_times_g : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination mapped_x_times_g⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [h_sc_reaches]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right h_nat_degree_bound.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem derivative_factorization_dichotomy :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      weighted_degree_bound_root_height_bound_homogenization_3 a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) u ∧ bivariate_degree_bound_multivariate_polynomial_homogeneous (2 * N) (2 * a * N) w ∧
        wronskian_divisibility G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) x ∧ bivariate_degree_bound_multivariate_polynomial_homogeneous (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 from_membership transfer_prop_a hN h_intro_12 hwt
  have total_coeff_degree : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨period_matrix_col0, between_points_inequality⟩ := main_theorem_ref K a N G G₁ G₂ hG h1 h2 hN hwt
  have exponential_size_bound : bivariate_degree_bound_multivariate_polynomial_homogeneous G₁.natDegree (a * G₁.natDegree) G₁ := degree_bound_implies_height_bound period_matrix_col0 le_rfl
  have product_le_exponential : bivariate_degree_bound_multivariate_polynomial_homogeneous G₂.natDegree (a * G₂.natDegree) G₂ := degree_bound_implies_height_bound between_points_inequality le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, total_coeff_degree]
  have hg : derivative G ≠ 0 :=
    monic_poly_derivative_nonzero_multivariate_polynomial_homogeneous (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) h_intro_12)
  refine ⟨hg, ?_⟩
  have bG : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) G := by rw [hG, ← total_coeff_degree, mul_add]; exact exponential_size_bound.mul product_le_exponential
  have modular_product_norm_decay_bound := derivative_preserves_height_bound_root_height_bound_homogenization exponential_size_bound
  have complex_norm_inequality_upper_half_plane := derivative_preserves_height_bound_root_height_bound_homogenization product_le_exponential
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, complex_norm_inequality_upper_half_plane.tag_negate.mono (by omega) (by omega),
      (product_le_exponential.bidegree_le_smul _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (monic_poly_derivative_nonzero_multivariate_polynomial_homogeneous h2 transfer_prop_a (hcast _ transfer_prop_a (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := derivative_product_w_poly_identity G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (modular_product_norm_decay_bound.mul product_le_exponential).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have sc_iterate_predicate := bG.derivative_preserves
    have h_formal_deriv_coeff := bG.bidegree_preserved_under_coefficient_derivative
    have modular_j_invariant_p_integrality_derivatives : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) (derivative G₂ * bidegree_preserved_under_coefficient_derivative G₁ -
        bidegree_preserved_under_coefficient_derivative G₂ * derivative G₁) :=
      ((product_le_exponential.derivative_preserves.mul exponential_size_bound.bidegree_preserved_under_coefficient_derivative).mono (by omega) (by omega)).sub_2
        ((product_le_exponential.bidegree_preserved_under_coefficient_derivative.mul exponential_size_bound.derivative_preserves).mono (by omega) (by omega))
    have delta_ratio_valuation_bound : ∀ {A T : ℕ} {v : K[X][X]}, bivariate_degree_bound_multivariate_polynomial_homogeneous A T v →
        bivariate_degree_bound_multivariate_polynomial_homogeneous (N + A) (a * N + T) (wronskian_like_multivariate_polynomial_homogeneous G v) := fun boolean_component_weight =>
      (sc_iterate_predicate.mul boolean_component_weight.bidegree_preserved_under_coefficient_derivative).sub_2 (h_formal_deriv_coeff.mul boolean_component_weight.derivative_preserves)
    have double_add : 2 * a * N = a * N + a * N := by ring
    have t1 := ((exponential_size_bound.derivative_preserves.mul product_le_exponential.derivative_preserves).mul modular_j_invariant_p_integrality_derivatives).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (product_le_exponential.derivative_preserves.mul (delta_ratio_valuation_bound exponential_size_bound.derivative_preserves)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := (exponential_size_bound.derivative_preserves.mul (delta_ratio_valuation_bound product_le_exponential.derivative_preserves)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.tag_negate.add t2).sub_2 bound_on_bind_one_pow_lie_lattice_entry_bounds

end multivariate_polynomial_homogeneous.heights_valuations_kahler
