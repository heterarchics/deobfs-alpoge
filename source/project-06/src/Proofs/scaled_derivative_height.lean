import Proofs.irreducibility_height_bounds
import Proofs.linear_diff_operator
import Proofs.house_function_properties
import Proofs.bivariate_coeff_encoding
import Proofs.adjoin_root_matrix_norm

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.scaled_derivative_height_bounds
open NumberField Polynomial entropy_decomposition_determinant
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_monomial_system (log_house)

section Ring
variable {R : Type} [CommRing R]

def scaled_derivative_minus_D (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.partial_derivative_x G

theorem resultant_map_commutes_scaled_derivative_height_bounds {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (poly_resultant G H).map f = poly_resultant (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.norm_commutes_with_ring_hom_root_height_bounds_3 (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem height_bound_preserved_under_map {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : weighted_shape_condition a N G) : weighted_shape_condition a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem map_map_composition_scaled_derivative_height_bounds {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem scaled_derivative_minus_D_map {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (scaled_derivative_minus_D l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.partial_derivative_x (G.map (mapRingHom f)) := by
  rw [scaled_derivative_minus_D, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.reverse_commutes_with_ring_map]

theorem derivative_coeff_natDegree_bound_scaled_derivative_height_bounds {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem D_coeff_natDegree_bound {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) (i : ℕ) :
    ((D.partial_derivative_x G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.derivative_coeff_commute]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem scaled_derivative_minus_D_coeff_bound {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) (l i : ℕ) :
    ((scaled_derivative_minus_D l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [scaled_derivative_minus_D, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (D_coeff_natDegree_bound hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (derivative_coeff_natDegree_bound_scaled_derivative_height_bounds hG i)

theorem scaled_derivative_minus_D_natDegree_le_N {a N : ℕ} {G : R[X][X]} (hG : weighted_shape_condition a N G) (l : ℕ) :
    (scaled_derivative_minus_D l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.degree_bound_root_height_bounds_3.partial_derivative_x (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem weighted_sum_eval_identity {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have h_wm_formula : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem mvPolynomial_eval_map_commutes {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section approximation_condition_weighted_triple_approximation
variable {F : Type} [Field F] [NumberField F]

theorem house_le_exp_of_log_le {v : 𝓞 F} {b : ℝ} (h : log_house v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (log_house v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem mahler_measure_log_bound {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : log_house v ≤ b := by
  unfold height_bound_monomial_system.log_house
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem height_mul_le_add_height_bounds_and_polynomial_evaluation (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := D.house_integral_mul_log x y

theorem one_is_zero_in_ring_int : log_house (1 : 𝓞 F) = 0 := by
  unfold height_bound_monomial_system.log_house
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem pow_subadditive (x : 𝓞 F) (k : ℕ) : log_house (x ^ k) ≤ k * log_house x := by
  induction k with
  | zero => rw [pow_zero, one_is_zero_in_ring_int]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [height_mul_le_add_height_bounds_and_polynomial_evaluation (x ^ k) x]

theorem height_bound_implies_exp_bound {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : bounded_by_m G Λ) : D.bounded_coeff_house G (Real.exp Λ) :=
  fun e => house_le_exp_of_log_le (h e.1 e.2)

theorem exp_bound_implies_height_bound {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.bounded_coeff_house G (Real.exp Λ)) : bounded_by_m G Λ :=
  fun i j => mahler_measure_log_bound hΛ (h (i, j))

theorem d_bound_scalar_multiple {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.bounded_coeff_house P B) :
    D.bounded_coeff_house ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.coeff_pair_root_height_bounds_3 ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.coeff_pair_root_height_bounds_3 P (i, j) := by
    unfold D.coeff_pair_root_height_bounds_3
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.coeff_pair_root_height_bounds_3 P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.coeff_pair_root_height_bounds_3 P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem height_bound_triple_consequence {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : weighted_shape_condition a N G) (hB : bounded_by_m G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    bounded_by_m (scaled_derivative_minus_D l G) (2 * Λ + lift_to_extended_index a N 1) ∧ bounded_by_m (derivative G) (2 * Λ + lift_to_extended_index a N 1) ∧
      bounded_by_m G (2 * Λ + lift_to_extended_index a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : lift_to_extended_index a N 1 = 30 * a * N ^ 2 := by simp [lift_to_extended_index]
  have h_sc_reaches : (N : ℝ) ≤ lift_to_extended_index a N 1 := by rw [hb]; nlinarith
  have an_le_lift : ((a * N : ℕ) : ℝ) ≤ lift_to_extended_index a N 1 := by push_cast; rw [hb]; nlinarith
  have corollary_Q : 0 ≤ lift_to_extended_index a N 1 := by rw [hb]; positivity
  have hbe : lift_to_extended_index a N 1 ≤ Real.exp (lift_to_extended_index a N 1) := by linarith [Real.add_one_le_exp (lift_to_extended_index a N 1)]
  have fourier_parity : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have h_log_bound_3 : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have exp_nilpotent_intertiner : Real.exp (2 * Λ + lift_to_extended_index a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (lift_to_extended_index a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have h_lambda_nonneg_3 : 0 ≤ 2 * Λ + lift_to_extended_index a N 1 := by linarith
  have hC := height_bound_implies_exp_bound hB
  have height_product_bound_height_invariance_and_dependence : D.degree_bound_root_height_bounds_3 N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have h_theta_transform := D.bounded_coeff_house.bounded_complexity_derivative height_product_bound_height_invariance_and_dependence hC
  have h_moller := D.bounded_coeff_house.partial_derivative_x height_product_bound_height_invariance_and_dependence hC
  have hH := (d_bound_scalar_multiple l h_theta_transform).sub_2 h_moller
  have h_sum_elim_comp : 1 ≤ Real.exp (lift_to_extended_index a N 1) := Real.one_le_exp corollary_Q
  have h_e_eq_zero : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨exp_bound_implies_height_bound h_lambda_nonneg_3 (hH.mono ?_), exp_bound_implies_height_bound h_lambda_nonneg_3 (h_theta_transform.mono ?_), exp_bound_implies_height_bound h_lambda_nonneg_3 (hC.mono ?_)⟩
  · rw [exp_nilpotent_intertiner]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * lift_to_extended_index a N 1 * Real.exp Λ := by
      have h_last_bound : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left h_sc_reaches h_last_bound]
    have h2 : ((l : ℝ) + 1) * lift_to_extended_index a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (lift_to_extended_index a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [exp_nilpotent_intertiner]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (lift_to_extended_index a N 1) := by nlinarith
    nlinarith
  · rw [exp_nilpotent_intertiner]
    nlinarith

end approximation_condition_weighted_triple_approximation

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem witt_vector_nonzero {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.witt_vector_constant_coeff (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, boolean_component_weight⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = 0 := by
    have := congrArg (D.witt_vector_constant_coeff.comp σ) boolean_component_weight
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem exp_sum_inequality {c e Λ L good_covering_of_matrices : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (h_witness_33 : good_covering_of_matrices = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + good_covering_of_matrices) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (good_covering_of_matrices + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have h_remainder_9 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have h_120_le_30ce : 120 ≤ 30 * c * e := by nlinarith
  have h_anti_derivation_nonneg : 0 ≤ good_covering_of_matrices := by rw [h_witness_33]; exact mul_nonneg (by positivity) (by linarith)
  have h_convex_comb_2 : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have analytic_approx : 1 ≤ T := by linarith
  have corollary_Q : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have opaque_X_property_from_group_data : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have anti_derivation_bound : good_covering_of_matrices ≤ 3 * b ^ 5 * T := by
    rw [h_witness_33]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 opaque_X_property_from_group_data (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have w_lower_bound : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have h_b_le_pow : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have h_p_ge_eight : 0 < b ^ 8 := pow_pos corollary_Q 8
  have w_nonneg_product : 0 < b ^ 6 := pow_pos corollary_Q 6
  have power_eight_le_two_pow : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 h_p_ge_eight.le
  have hecke_Hv_satisfies_condition : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this w_nonneg_product.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + good_covering_of_matrices) ≤ b ^ 10 * T := by
    have h1 : 1 + good_covering_of_matrices ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul h_remainder_9 this (by positivity) corollary_Q.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + good_covering_of_matrices) = 50 * (e * (c + 1) ^ 2) * (1 + good_covering_of_matrices) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right power_eight_le_two_pow (by linarith)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : e * Λ ≤ b ^ 10 * T := by nlinarith
  have symplectic_action_implies_matrix_en : e * (good_covering_of_matrices + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : good_covering_of_matrices + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (good_covering_of_matrices + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul h_remainder_9 h1 (by linarith) corollary_Q.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right hecke_Hv_satisfies_condition (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (good_covering_of_matrices + c * L + (c + 1)) = e * (good_covering_of_matrices + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end bounded_height_framework.irreducibility_height_bounds.scaled_derivative_height_bounds
