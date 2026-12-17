import Proofs.dual_basis_norm_bound
import Proofs.house_embedding_norm

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module MvPolynomial

private theorem mv_poly_bound_sum (hA : norm_bound_closure_properties) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, bounded_degree_coeff_condition ℓ k (f j) B) :
    bounded_degree_coeff_condition ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem number_field_exp_bounds {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : good_frame_structure_algebraic_number_theory_minkowski s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ house_bound_algebraic_number_theory_minkowski F ≤ Real.exp Λ ∧
      house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨nonneg_l, ell_r_le_ell_r, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have h_cast_ne_zero : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := Real.one_le_exp hL
  have hS : 1 ≤ house_bound_algebraic_number_theory_minkowski F := Real.one_le_exp (by positivity)
  have positive_definite_lattice_reduction_holds : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have modular_difference_expression_derivative : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ moller_column_decomposition
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) := by positivity
  have log_bound_2 : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) *
      Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, log_three_times_bound_plus_house, Real.exp_add, approximation_constant, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) :=
    one_le_mul_of_one_le_of_one_le modular_difference_expression_derivative h_cast_ne_zero
  have h_finrank_le_s : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F := one_le_mul_of_one_le_of_one_le h_cast_ne_zero hS
  have sl_condition : house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ Real.exp Λ := by
    calc house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) * Real.exp r) *
          (house_bound_algebraic_number_theory_minkowski F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := log_bound_2
  refine ⟨?_, ?_, sl_condition, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F) :=
            one_le_mul_of_one_le_of_one_le h_cast_ne_zero h_finrank_le_s
          nlinarith
      _ = _ := by ring
      _ ≤ _ := log_bound_2
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) *
          (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := log_bound_2

theorem main_implication_chain_3 : main_implication_chain_algebraic_number_theory_minkowski_4 := by
  intro hT left_kernel_of_one_minus_eps hA hN hV F _ _ r s ℓ Λ δ hP hδ h_delta_bound_6 i
  obtain ⟨ω, hω⟩ := good_basis_exists_for_number_field F
  obtain ⟨ω', -, hsum, hmul, h_t_diff_bound, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨h_exp_bound_10, h_intro_103, sl_condition, h_exp_bounds_2, h_alg_map_nonzero⟩ := number_field_exp_bounds hP i.pos
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      bounded_degree_coeff_condition ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.house_bound_by_infinite_places_place_valuation_product_bounds).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω sym_implies ha_eq using fun j => lift (ω j)
  choose power_series_to_laurent ps_eq_z laurent_lift_witness using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [ha_eq]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (power_series_to_laurent k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (power_series_to_laurent j) := by
    intro k
    simp only [laurent_lift_witness]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (power_series_to_laurent j) = δ := by
    simp only [ha_eq, laurent_lift_witness]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, left_kernel_of_one_minus_eps F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω power_series_to_laurent δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have eight_le_e : 8 ≤ E := by nlinarith
  have fourier_parity : 1 ≤ E := by linarith
  have d_le_e : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have implies_euclidean_plane : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have desc_factor : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h_alg_map_nonzero k
  have reduce_polynomial_identity_to_S : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      bounded_degree_coeff_condition ℓ k P B → bounded_degree_coeff_condition ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have h_log_height : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.house_bound_by_infinite_places_place_valuation_product_bounds j).trans sl_condition
  have h_house_bound_5 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul h_delta_bound_6 (by linarith [h_t_diff_bound j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.house_bound_by_infinite_places_place_valuation_product_bounds i).trans h_exp_bounds_2) (h_log_height j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ house_bound_algebraic_number_theory_minkowski F * house (((s i * ω j : 𝓞 F)) : F) := hω.repr_coeff_bound _ k
      _ ≤ E * (E * E) := mul_le_mul h_intro_103 hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have bounded_degree_coeff : ∀ j, bounded_degree_coeff_condition ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [implies_euclidean_plane]
      have := mul_le_mul h_exp_bound_10 (h_log_height j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := reduce_polynomial_identity_to_S 2 2 (by linarith)
      linarith) (sym_implies j)
  have analytic_coord_subalg : ∀ j, bounded_degree_coeff_condition ℓ 1 (power_series_to_laurent j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [implies_euclidean_plane]
      have := mul_le_mul h_exp_bound_10 (h_house_bound_5 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := reduce_polynomial_identity_to_S 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ fourier_parity (by norm_num)
      linarith) (ps_eq_z j)
  have hX : bounded_degree_coeff_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl h_exp_bounds_2 ((hA r 1 1 ℓ 0 0).2.1 i)
  have h_bounded_deg_coeff : ∀ j, bounded_degree_coeff_condition ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (desc_factor 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.house_bound_by_infinite_places_place_valuation_product_bounds).2.1 _ _ hX (bounded_degree_coeff j))
  have h_bounded_coeff : ∀ j, bounded_degree_coeff_condition ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact reduce_polynomial_identity_to_S _ 6 d_le_e) (mv_poly_bound_sum hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (bounded_degree_coeff k)))
  have hκ : ∀ j, bounded_degree_coeff_condition ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (h_bounded_coeff j)
    have bound_add_diophantine_approximation_bounds_7 := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (h_bounded_deg_coeff j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at bound_add_diophantine_approximation_bounds_7
    refine mono 2 2 _ _ _ le_rfl ?_ bound_add_diophantine_approximation_bounds_7
    have : 2 * E ^ 7 ≤ E ^ 8 := reduce_polynomial_identity_to_S 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ fourier_parity (by norm_num)
    norm_num
    linarith
  have alg_map_compat : ∀ j, bounded_degree_coeff_condition ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * power_series_to_laurent j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (desc_factor 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.house_bound_by_infinite_places_place_valuation_product_bounds).2.1 _ _ (hκ j) (analytic_coord_subalg j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (mv_poly_bound_sum hA Finset.univ _ fun j _ => alg_map_compat j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (reduce_polynomial_identity_to_S _ 14 d_le_e).trans (pow_le_pow_right₀ fourier_parity (by norm_num))

end bounded_height_framework.algebraic_number_theory_minkowski
