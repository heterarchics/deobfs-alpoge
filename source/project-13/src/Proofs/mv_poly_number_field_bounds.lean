import Proofs.integral_trace_approximation
import Proofs.minkowski_lattice_bound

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
    {ℓ Λ : ℝ} (hP : frame_structure_algebraic_number_theory_minkowski s ℓ Λ) (hr : 0 < r) :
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
  have log_bound : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) *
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
      _ ≤ _ := log_bound
  refine ⟨?_, ?_, sl_condition, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F) :=
            one_le_mul_of_one_le_of_one_le h_cast_ne_zero h_finrank_le_s
          nlinarith
      _ = _ := by ring
      _ ≤ _ := log_bound
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F)) *
          (Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) * house_bound_algebraic_number_theory_minkowski F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := log_bound

theorem main_implication_chain : main_implication_chain_algebraic_number_theory_minkowski_4 := by
  intro hT left_kernel_of_one_minus_eps hA hN hV F _ _ r s ℓ Λ δ hP hδ h_delta_bound_4 i
  obtain ⟨ω, hω⟩ := good_basis_exists_instance F
  obtain ⟨ω', -, hsum, hmul, h_t_diff_bound, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨h_exp_bound_6, h_intro_37, sl_condition, h_exp_bounds_2, h_alg_map_nonzero⟩ := number_field_exp_bounds hP i.pos
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      bounded_degree_coeff_condition ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.house_bounded_by_infinite_places_place_valuation_product_bounds).2.2 c hw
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
  have h_log_height : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.house_bounded_by_infinite_places_place_valuation_product_bounds j).trans sl_condition
  have h_house_bound_4 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul h_delta_bound_4 (by linarith [h_t_diff_bound j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.house_bounded_by_infinite_places_place_valuation_product_bounds i).trans h_exp_bounds_2) (h_log_height j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ house_bound_algebraic_number_theory_minkowski F * house (((s i * ω j : 𝓞 F)) : F) := hω.repr_coeff_bound _ k
      _ ≤ E * (E * E) := mul_le_mul h_intro_37 hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have bounded_degree_coeff : ∀ j, bounded_degree_coeff_condition ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [implies_euclidean_plane]
      have := mul_le_mul h_exp_bound_6 (h_log_height j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := reduce_polynomial_identity_to_S 2 2 (by linarith)
      linarith) (sym_implies j)
  have analytic_coord_subalg : ∀ j, bounded_degree_coeff_condition ℓ 1 (power_series_to_laurent j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [implies_euclidean_plane]
      have := mul_le_mul h_exp_bound_6 (h_house_bound_4 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := reduce_polynomial_identity_to_S 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ fourier_parity (by norm_num)
      linarith) (ps_eq_z j)
  have hX : bounded_degree_coeff_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl h_exp_bounds_2 ((hA r 1 1 ℓ 0 0).2.1 i)
  have h_bounded_deg_coeff : ∀ j, bounded_degree_coeff_condition ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (desc_factor 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.house_bounded_by_infinite_places_place_valuation_product_bounds).2.1 _ _ hX (bounded_degree_coeff j))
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
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.house_bounded_by_infinite_places_place_valuation_product_bounds).2.1 _ _ (hκ j) (analytic_coord_subalg j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (mv_poly_bound_sum hA Finset.univ _ fun j _ => alg_map_compat j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (reduce_polynomial_identity_to_S _ 14 d_le_e).trans (pow_le_pow_right₀ fourier_parity (by norm_num))

end bounded_height_framework.algebraic_number_theory_minkowski

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField MvPolynomial

private theorem mv_coeff_degree_one_mul {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem constant_coeff_aeval_substitution {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem alias_of_mv_coeff_degree_one : polynomial_relation_property_algebraic_number_theory_minkowski := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have valuation_subring_integral_2 : ∀ P : MvPolynomial (Fin r) ℤ, (polynomial_evaluation_shift s P).coeff 0 = aeval s P := fun P => by
    exact constant_coeff_aeval_substitution s P
  have h_nonneg_expression : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : polynomial_evaluation_shift s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, polynomial_evaluation_shift s (X i * ω j - ∑ k, C (t j k) * ω k) * polynomial_evaluation_shift s (L j) := by
    simp only [polynomial_evaluation_shift, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, valuation_subring_integral_2, h_nonneg_expression, zero_mul]
  · simp only [coeff_sum, mv_coeff_degree_one_mul h, valuation_subring_integral_2, h_nonneg_expression, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have h_linear_map_2 : ∀ j, (polynomial_evaluation_shift s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (polynomial_evaluation_shift s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ := by
      intro j
      have e : polynomial_evaluation_shift s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * polynomial_evaluation_shift s (ω j) - ∑ k, C (t j k : 𝓞 F) * polynomial_evaluation_shift s (ω k) := by
        simp [polynomial_evaluation_shift]
      rw [e, coeff_sub, mv_coeff_degree_one_mul h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, valuation_subring_integral_2]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (polynomial_evaluation_shift s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (polynomial_evaluation_shift s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (polynomial_evaluation_shift s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (polynomial_evaluation_shift s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (polynomial_evaluation_shift s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (polynomial_evaluation_shift s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [h_linear_map_2 j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem alias_of_mv_coeff_degree_one_2 : polynomial_relation_property_algebraic_number_theory_minkowski := alias_of_mv_coeff_degree_one

end bounded_height_framework.algebraic_number_theory_minkowski

end

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open MvPolynomial

private lemma norm_zero_poly {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    bounded_degree_coeff_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma norm_variable_exp {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    bounded_degree_coeff_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma mv_poly_bound_add {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : bounded_degree_coeff_condition ℓ k P B) (hQ : bounded_degree_coeff_condition ℓ k Q B') : bounded_degree_coeff_condition ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma norm_const_mul_le {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : bounded_degree_coeff_condition ℓ k P B) : bounded_degree_coeff_condition ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma norm_mono_x {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : bounded_degree_coeff_condition ℓ k P B) : bounded_degree_coeff_condition ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem norm_bound_closure_properties_main_a : norm_bound_closure_properties := fun _ _ _ ℓ _ _ =>
  ⟨norm_zero_poly ℓ _, norm_variable_exp ℓ, fun _ _ hP hQ => mv_poly_bound_add hP hQ,
    fun _ n hP => norm_const_mul_le n hP, fun _ hk hB hP => norm_mono_x hk hB hP⟩

theorem norm_bound_closure_properties_main_b : norm_bound_closure_properties := norm_bound_closure_properties_main_a

end bounded_height_framework.algebraic_number_theory_minkowski

end

namespace bounded_height_framework.algebraic_number_theory_minkowski
open Polynomial

private theorem jacobian_ring_polynomial_maximal_ideal_finite_gen {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    _root_.Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have existence_of_differentiable_determinant_function : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => Polynomial.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have h_c0_le_n : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (h_c0_le_n (existence_of_differentiable_determinant_function hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ h_c0_le_n
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have h_phi_eval_eq : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at h_phi_eval_eq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h_phi_eval_eq
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (existence_of_differentiable_determinant_function hdiff)

private theorem int_is_jacobian_ring : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := _root_.IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem mv_polynomial_int_maximal_ideal_finite_gen (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := int_is_jacobian_ring
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := jacobian_ring_polynomial_maximal_ideal_finite_gen ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]

theorem maximal_ideal_finitely_generated_over_Z_algebraic_number_theory_minkowski_2 : maximal_ideal_finitely_generated_algebraic_number_theory_minkowski :=
  fun r M _ hM _ _ => mv_polynomial_int_maximal_ideal_finite_gen r M hM

end bounded_height_framework.algebraic_number_theory_minkowski
