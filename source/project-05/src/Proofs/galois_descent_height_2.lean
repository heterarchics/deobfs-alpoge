module
public import Proofs.conditional_derivative_prop
public import Proofs.projective_aeval_jacobian
public import Proofs.iterate_height_bound
public import Proofs.homogeneous_eval_ideal
public import Proofs.degree_r_compositions

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial

namespace power_derivative_property

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {τ : Type} {q : MvPolynomial τ ℤ} (h : bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q) (hg : g ≤ g') :
    bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g' q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem number_field_degree_bound_monotone {g g' : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} (h : bounded_complexity_condition_derivation_height_main g θ ρ ω) (hg : g ≤ g') :
    bounded_complexity_condition_derivation_height_main g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := h
  refine ⟨h1, ⟨μ, hμ, poly_degree_monotone_algebraic_independence_bounding mu_factor hg, poly_vanishing_at_theta⟩, h3.trans hg, h4.trans hg, h5.trans hg, reduction_coordinate_height_dichotomy.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i
    exact ⟨q, poly_degree_monotone_algebraic_independence_bounding hq hg, e⟩
  · obtain ⟨q, hq, e⟩ := z_sub_x_ne_zero a b l
    exact ⟨q, poly_degree_monotone_algebraic_independence_bounding hq hg, e⟩

theorem bound_le_galois_descent_height_bounds (g : ℕ) : g ≤ explicit_height_bound_coeff g := by
  unfold explicit_height_bound_coeff
  calc g ≤ g + 2 := by omega
    _ = (g + 2) ^ 1 := (pow_one _).symm
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem polynomial_lower_bound {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ explicit_height_bound_coeff g := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  unfold explicit_height_bound_coeff
  calc (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ 2 * ((g + 2) ^ 2) ^ g :=
        Nat.mul_le_mul h1 ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr))
    _ = (g + 2) ^ (2 * g + 2) := by generalize g + 2 = x; ring
    _ ≤ (g + 2) ^ (4 * g + 16) := Nat.pow_le_pow_right (by omega) (by omega)

theorem power_lower_bounds {g r : ℕ} (hr : r + 1 ≤ g) :
    (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g) ≤ explicit_height_bound_coeff g ^ 4 ∧
      (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
        ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2) ≤ explicit_height_bound_coeff g ^ 5 := by
  have h1 : g ^ 2 + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : g ^ 2 + g ≤ (g + 2) ^ 2 := by nlinarith
  have h3 : g + 1 ≤ g + 2 := by omega
  have hN : (g ^ 2 + 1) ^ (r + 1) ≤ (g + 2) ^ (2 * g) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hr)
  have hb : 1 ≤ g + 2 := by omega
  unfold explicit_height_bound_coeff
  constructor
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 3 * (g ^ 2 + g)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 3 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 3)) h2
      _ = (g + 2) ^ (6 * g + 4) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ ((4 * g + 16) * 4) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ((g + 2) ^ (4 * g + 16)) ^ 4 := pow_mul _ _ _
  · calc (g ^ 2 + 1) * ((g ^ 2 + 1) ^ (r + 1)) ^ 2 *
          ((g ^ 2 + 1) ^ (r + 1) * ((g ^ 2 + g) * (g + 1)) + ((g ^ 2 + 1) ^ (r + 1)) ^ 2)
        ≤ (g + 2) ^ 2 * ((g + 2) ^ (2 * g)) ^ 2 *
          ((g + 2) ^ (2 * g) * ((g + 2) ^ 2 * (g + 2)) + ((g + 2) ^ (2 * g)) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left hN 2))
            (Nat.add_le_add (Nat.mul_le_mul hN (Nat.mul_le_mul h2 h3)) (Nat.pow_le_pow_left hN 2))
      _ = (g + 2) ^ (6 * g + 5) + (g + 2) ^ (8 * g + 2) := by generalize g + 2 = x; ring
      _ ≤ (g + 2) ^ (20 * g + 79) + (g + 2) ^ (20 * g + 79) :=
          Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ (g + 2) ^ (20 * g + 79) * (g + 2) := by
          have := Nat.mul_le_mul_left ((g + 2) ^ (20 * g + 79)) (show 2 ≤ g + 2 by omega)
          omega
      _ = (g + 2) ^ (20 * g + 80) := (pow_succ _ _).symm
      _ = ((g + 2) ^ (4 * g + 16)) ^ 5 := by rw [← pow_mul]; congr 1; ring

variable {F : Type} [Field F] {r d : ℕ}

theorem sum_log_height_bound_galois_descent_height_bounds [NumberField F] {g : ℕ} (hr : r + 1 ≤ g) {s : Fin (g ^ 2 + 1) → ℕ}
    (w : ∀ d : Fin (g ^ 2 + 1), Fin (s d) → degree_r_compositions r d → F)
    (hs : ∀ d, s d ≤ Fintype.card (degree_r_compositions r d)) {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ d i e, logHeight₁ (w d i e) ≤
      s d * ((g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * finrank ℚ F) + (s d) ^ 2 * finrank ℚ F) :
    ∑ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), ∑ α ∈ (homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2)).support,
        logHeight₁ ((homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2)).coeff α) ≤
      (explicit_height_bound_coeff g : ℝ) ^ 4 * t + (explicit_height_bound_coeff g : ℝ) ^ 5 * finrank ℚ F := by
  classical
  obtain ⟨hK1, hK2⟩ := power_lower_bounds hr
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (degree_r_compositions r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_degree_r_compositions_bound r d).trans (Nat.pow_le_pow_left (by omega) _)
  have h_card_bound_30 : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ (g ^ 2 + 1) * (g ^ 2 + 1) ^ (r + 1) := by
    rw [Fintype.card_sigma]
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  obtain ⟨N, card_def_x⟩ : ∃ N : ℕ, N = (g ^ 2 + 1) ^ (r + 1) := ⟨_, rfl⟩
  rw [← card_def_x] at hN h_card_bound_30 hK1 hK2
  obtain ⟨vec_val_fin_to_nat_valued, h_finrank_eq⟩ : ∃ vec_val_fin_to_nat_valued : ℝ, vec_val_fin_to_nat_valued = (finrank ℚ F : ℝ) := ⟨_, rfl⟩
  rw [← h_finrank_eq] at hw ⊢
  have h_g_bound_4 : 0 ≤ vec_val_fin_to_nat_valued := by
    rw [h_finrank_eq]
    exact Nat.cast_nonneg _
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y : ℝ, Y = (g ^ 2 + g) * t + (g ^ 2 + g) * (g + 1) * vec_val_fin_to_nat_valued := ⟨_, rfl⟩
  rw [← h_y_def_3] at hw
  have hY : 0 ≤ Y := by
    rw [h_y_def_3]
    have hg : (0 : ℝ) ≤ g ^ 2 + g := add_nonneg (pow_nonneg (Nat.cast_nonneg g) 2) (Nat.cast_nonneg g)
    exact add_nonneg (mul_nonneg hg ht)
      (mul_nonneg (mul_nonneg hg (add_nonneg (Nat.cast_nonneg g) zero_le_one)) h_g_bound_4)
  have hper : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)),
      ∑ α ∈ (homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2)).support, logHeight₁ ((homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2)).coeff α) ≤
        N * (N * Y + N ^ 2 * vec_val_fin_to_nat_valued) := by
    rintro ⟨d, i⟩
    have hsN : (s d : ℝ) ≤ N := by exact_mod_cast (hs d).trans (hN d)
    have pow_le_house_pow : (Fintype.card (degree_r_compositions r d) : ℝ) ≤ N := by exact_mod_cast hN d
    have hX : (s d : ℝ) * Y + (s d : ℝ) ^ 2 * vec_val_fin_to_nat_valued ≤ N * Y + N ^ 2 * vec_val_fin_to_nat_valued :=
      add_le_add (mul_le_mul_of_nonneg_right hsN hY)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hsN 2) h_g_bound_4)
    calc ∑ α ∈ (homogeneous_poly_from_coeffs_galois_descent_height_bounds (w d i)).support, logHeight₁ ((homogeneous_poly_from_coeffs_galois_descent_height_bounds (w d i)).coeff α)
        ≤ ∑ e, logHeight₁ (w d i e) := log_height_coefficient_bound_galois_descent_height_bounds _
      _ ≤ ∑ _e : degree_r_compositions r d, ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * vec_val_fin_to_nat_valued) :=
          Finset.sum_le_sum fun e _ => hw d i e
      _ = (Fintype.card (degree_r_compositions r d) : ℝ) * ((s d : ℝ) * Y + (s d : ℝ) ^ 2 * vec_val_fin_to_nat_valued) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * (N * Y + N ^ 2 * vec_val_fin_to_nat_valued) := mul_le_mul pow_le_house_pow hX
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_g_bound_4)) (Nat.cast_nonneg _)
  have hcR : (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) ≤ (g ^ 2 + 1) * N := by
    exact_mod_cast h_card_bound_30
  calc _ ≤ ∑ _p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (N : ℝ) * (N * Y + N ^ 2 * vec_val_fin_to_nat_valued) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = (Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) : ℝ) * (N * (N * Y + N ^ 2 * vec_val_fin_to_nat_valued)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((g ^ 2 + 1) * N : ℝ) * (N * (N * Y + N ^ 2 * vec_val_fin_to_nat_valued)) :=
        mul_le_mul_of_nonneg_right hcR (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hY) (mul_nonneg (sq_nonneg _) h_g_bound_4)))
    _ = ((g ^ 2 + 1) * N ^ 3 * (g ^ 2 + g) : ℝ) * t +
          ((g ^ 2 + 1) * N ^ 2 * (N * ((g ^ 2 + g) * (g + 1)) + N ^ 2) : ℝ) * vec_val_fin_to_nat_valued := by
        rw [h_y_def_3]
        ring
    _ ≤ (explicit_height_bound_coeff g : ℝ) ^ 4 * t + (explicit_height_bound_coeff g : ℝ) ^ 5 * vec_val_fin_to_nat_valued :=
        add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) ht)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hK2) h_g_bound_4)

theorem real_inequality_substitution {a c S t δ vec_val_fin_to_nat_valued q binomial_gap_polynomial bounded_by_m : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h_g_bound_4 : 0 ≤ vec_val_fin_to_nat_valued) (hq : 1 ≤ q)
    (hδ : 1 ≤ δ)
    (hS : S ≤ q ^ 4 * t + q ^ 5 * vec_val_fin_to_nat_valued) (h : binomial_gap_polynomial ≤ a * (c + S) + bounded_by_m * δ) :
    binomial_gap_polynomial ≤ a * q ^ 4 * (c + t) + (bounded_by_m + a * q ^ 5 * vec_val_fin_to_nat_valued) * δ := by
  have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
  have e1 : c ≤ q ^ 4 * c := le_mul_of_one_le_left hc hq4
  have e2 : q ^ 5 * vec_val_fin_to_nat_valued ≤ q ^ 5 * vec_val_fin_to_nat_valued * δ := le_mul_of_one_le_right (mul_nonneg (pow_nonneg (by linarith) 5) h_g_bound_4) hδ
  have key : c + S ≤ q ^ 4 * (c + t) + q ^ 5 * vec_val_fin_to_nat_valued * δ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key ha]

end power_derivative_property

open power_derivative_property gluing_data_structure_derivation_height_main in
theorem main_theorem_13 : power_derivative_property := by
  intro A B h_intro_66 g k _ _ θ r ι ι' _ _ ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hD analyticity_hyp σ h_total_coeff_4 hσ F F' E _ _ _ _ _ _ _ _ _ _ _ _ _
    z y P Q hP hQ hPQ
  classical
  obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hQ.ne_zero_of_equiv (funext fun l => by simp [h l])
  obtain ⟨y', hy'⟩ : ∃ y' : Fin (r + 1) → F', y' = (y b)⁻¹ • y := ⟨_, rfl⟩
  have h_extra_hyp : y' b = 1 := by simp [hy', hb]
  have hQ' : Q.compatibility_condition_extension_data_boundedness fun l => algebraMap F' E (y' l) := by
    have := hQ.smul (u := algebraMap F' E (y b)⁻¹) ((map_ne_zero _).2 (inv_ne_zero hb))
    convert this using 1
    funext l
    simp [hy', Pi.smul_apply]
  have hhy : logHeight y' = logHeight y := by rw [hy']; exact logHeight_smul_eq_logHeight y (inv_ne_zero hb)
  have hy0 : 0 ≤ logHeight y := logHeight_nonneg y
  obtain ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩ := hD.2.1
  have hr : r + 1 ≤ g := hD.2.2.2.1
  choose s w hs house_zero_eq_zero_house_function_and_theta_polynomials h_approx_bound_12 using fun d : Fin (g ^ 2 + 1) =>
    rank_implies_independent_rows hμ mu_factor poly_vanishing_at_theta hσ analyticity_hyp F F' E y' b h_extra_hyp (d : ℕ)
  have abelian_data_2 : aeval_scaling_coefficients fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2) :=
    fun p => ⟨_, homogeneous_poly_is_homogeneous_galois_descent_height_bounds _⟩
  have hN : ∀ d : Fin (g ^ 2 + 1), Fintype.card (degree_r_compositions r d) ≤ (g ^ 2 + 1) ^ (r + 1) := fun d =>
    (card_degree_r_compositions_bound r d).trans (Nat.pow_le_pow_left (by omega) _)
  have hcard : Fintype.card (Σ d : Fin (g ^ 2 + 1), Fin (s d)) ≤ explicit_height_bound_coeff g := by
    rw [Fintype.card_sigma]
    refine le_trans ?_ (polynomial_lower_bound hr)
    calc ∑ d, Fintype.card (Fin (s d)) ≤ ∑ _d : Fin (g ^ 2 + 1), (g ^ 2 + 1) ^ (r + 1) :=
          Finset.sum_le_sum fun d _ => by simpa using (hs d).trans (hN d)
      _ = _ := by simp
  have total_coeff_degree : ∀ p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)), (homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2)).totalDegree ≤ explicit_height_bound_coeff g :=
    fun p => (homogeneous_poly_is_homogeneous_galois_descent_height_bounds _).totalDegree_le.trans (by
      have := p.1.2
      have h2 : g ^ 2 ≤ explicit_height_bound_coeff g := (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero _)))).trans (polynomial_lower_bound hr))
      omega)
  have limit_of_frobenius_twists : Infinite E := by
    haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    exact Infinite.of_injective (fun n : ℕ => (n : E)) Nat.cast_injective
  have h_main_implication_3 : P.is_pull_family fun p : (Σ d : Fin (g ^ 2 + 1), Fin (s d)) => homogeneous_poly_from_coeffs_galois_descent_height_bounds (w p.1 p.2) := by
    rw [pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset abelian_data_2 hP]
    rintro ⟨d, i⟩
    rw [aeval_homogeneous_poly]
    refine (house_zero_eq_zero_house_function_and_theta_polynomials d _).2 (fun f i' j => ?_) i
    obtain ⟨Q', h_q_prime_3, hPQ'⟩ := algebra_map_preserves_ideal_membership hρ G h_total_coeff_4 ((f.liftNormal E).restrictScalars k) hP
      (fun l => by simp) hQ' hPQ
    have h := homogeneous_component_vanishes_galois_descent_height_bounds hρ G h_total_coeff_4 hP h_q_prime_3 hPQ' i' j d
    have hf : (fun l => ((f.liftNormal E).restrictScalars k) (algebraMap F' E (y' l))) = fun l => f (y' l) := by
      funext l
      simp [AlgHom.liftNormal_commutes]
    rwa [hf] at h
  rcases h_intro_66 (explicit_height_bound_coeff g) k θ r ι _ ρ hρ ω G homogeneous_submodule_as_span nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (number_field_degree_bound_monotone hD (bound_le_galois_descent_height_bounds g)) F E _ abelian_data_2 hcard
    total_coeff_degree z P hP h_main_implication_3 with ⟨H, hH, h_coeff_degree_2⟩ | hbound
  ·
    refine Or.inl ⟨H, hH, fun c hc => ?_⟩
    have hon := h_coeff_degree_2 c hc
    rw [show P - Q + c = P + c - Q by abel]
    have hx := pointed_stalk_hom.representative_satisfies_representative_relation (P + c)
    rw [pointed_stalk_hom.compatibility_condition_extension_data_boundedness.membership_iff_range_subset abelian_data_2 hx] at hon
    refine ideal_membership_from_vanishing_galois_descent_height_bounds hρ G h_total_coeff_4 hx hQ' fun i j => ?_
    have hcomp : ∀ d ≤ g ^ 2, aeval (P + c).1.rep
        (homogeneousComponent d (substitute_law_into_polynomial (σ i) (G.law j) fun l => algebraMap F' E (y' l))) = 0 := by
      intro d hd
      have := (house_zero_eq_zero_house_function_and_theta_polynomials ⟨d, by omega⟩ (P + c).1.rep).1 (fun i' => by
        rw [← aeval_homogeneous_poly]; exact hon ⟨⟨d, by omega⟩, i'⟩) (IsScalarTower.toAlgHom F F' E) i j
      simpa using this
    rw [← sum_homogeneousComponent (substitute_law_into_polynomial (σ i) (G.law j) fun l => algebraMap F' E (y' l)), map_sum]
    refine Finset.sum_eq_zero fun d hd => hcomp d ?_
    have := total_degree_bound_g_squared (hσ i) (analyticity_hyp j) (fun l => algebraMap F' E (y' l))
    simp only [Finset.mem_range] at hd
    omega
  ·
    right
    have hsum := sum_log_height_bound_galois_descent_height_bounds hr w hs (t := logHeight y / finrank F F')
      (div_nonneg hy0 (Nat.cast_nonneg _)) fun d i e => by
        have := h_approx_bound_12 d i e
        rw [hhy, mul_div_assoc] at this
        exact this
    have hδ : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ explicit_height_bound_coeff g := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by unfold explicit_height_bound_coeff; positivity)
    have := real_inequality_substitution (Nat.cast_nonneg _) (ω.height_nonneg_derivation_height_main z) (Nat.cast_nonneg _) integral_valued_implies_bounded_denominator hδ hsum hbound
    beta_reduce
    push_cast
    exact this

end valuation_height_bounds_4.derivation_height_main
