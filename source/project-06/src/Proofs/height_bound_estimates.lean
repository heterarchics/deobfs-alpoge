import Proofs.bivariate_height_bound
import Proofs.root_height_bounds_3
import Proofs.root_height_house_bounds
import Proofs.height_house_sum_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds.height_bounds_4
open NumberField Polynomial Module height_bound_transcendence
open D.approximation_condition_weighted_triple_approximation (height_nonneg_height_and_house_sum_bounds)

section measure_minkowski_constructions
variable {K : Type} [Field K] [NumberField K]

theorem height_subadditive_multiplication (x y : K) : diophantine_approximation_height_bounds.ht (x * y) ≤ diophantine_approximation_height_bounds.ht x + diophantine_approximation_height_bounds.ht y := by
  unfold diophantine_approximation_height_bounds.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem height_sum_bound_height_bounds_4 {ι : Type} (s : Finset ι) (x : ι → K) :
    diophantine_approximation_height_bounds.ht (∑ i ∈ s, x i) ≤ s.card + ∑ i ∈ s, diophantine_approximation_height_bounds.ht (x i) := by
  have hd : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have h := Height.logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at h
  have h2 := mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg s.card)) hd.le
  unfold diophantine_approximation_height_bounds.ht
  rw [← Finset.sum_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem ht_bound_by_log {a : 𝓞 K} {Λ : ℝ} (h : Real.log (max 1 (house (a : K))) ≤ Λ) : diophantine_approximation_height_bounds.ht (a : K) ≤ Λ + 1 := by
  have h0 : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) h
  have h1 := house_bound_from_coeff_log (P := X + C a) (Λ := Λ) (t₀ := -(a : K)) (X_add_C_ne_zero a) (fun k => by
    rcases k with _ | _ | k
    · simpa using h
    · simpa [D.approximation_condition_weighted_triple_approximation.house_one_height_and_house_sum_bounds] using h0
    · simpa [coeff_X, D.approximation_condition_weighted_triple_approximation.house_zero_height_and_house_sum_bounds] using h0) (by simp)
  simpa only [diophantine_approximation_height_bounds.ht, Height.logHeight₁_neg] using h1

theorem root_height_bound_monic_poly_height_bounds_4 {g : (𝓞 K)[X][X]} (hg : g.Monic) {n : ℕ} {Λ : ℝ} (hs : height_bound_transcendence.field_extension_data g n Λ) {t y : K}
    (h : extend_eval_to_K (RingHom.id K) t y g = 0) :
    diophantine_approximation_height_bounds.ht y ≤ (n + 1) * ((n + 1) * (Λ + 2 + n * diophantine_approximation_height_bounds.ht t)) + 1 := by
  have h0 : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) ((hs.2 0).2 0)
  have ht := height_nonneg_height_and_house_sum_bounds t
  rw [extend_eval_to_K, ← eval_map] at h
  refine (height_root_bound_height_bound_transcendence (hg.map _).ne_zero h).trans (add_le_add ?_ (by
    linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]))
  refine (Finset.sum_le_card_nsmul _ _ ((n + 1) * (Λ + 2 + n * diophantine_approximation_height_bounds.ht t)) fun i _ => ?_).trans ?_
  · rw [coeff_map, coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (hs.2 i).1)]
    refine (height_sum_bound_height_bounds_4 _ _).trans ((add_le_add le_rfl
      (Finset.sum_le_card_nsmul _ _ (Λ + 1 + n * diophantine_approximation_height_bounds.ht t) fun j hj => ?_)).trans (le_of_eq ?_))
    · refine (height_subadditive_multiplication _ _).trans (add_le_add (ht_bound_by_log ((hs.2 i).2 j)) ?_)
      rw [diophantine_approximation_height_bounds.ht, Height.logHeight₁_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) ht
    · rw [Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_supp_le_succ_natDegree _).trans (Nat.succ_le_succ (natDegree_map_le.trans hs.1))

theorem height_bound_pair_components {a₀ : 𝓞 K} (ha : a₀ ≠ 0) {Λ : ℝ} (hΛ : Real.log (max 1 (house (a₀ : K))) ≤ Λ) (κ : ℕ)
    (P : Fin 2 → K) (j : Fin 2) :
    diophantine_approximation_height_bounds.ht (P j) ≤ diophantine_approximation_height_bounds.ht (a₀ * P 1) + Λ + 3 + diophantine_approximation_height_bounds.ht (P 0 - κ * P 1) + κ := by
  have ha' : (a₀ : K) ≠ 0 := by exact_mod_cast ha
  have h1 := height_subadditive_multiplication (a₀ : K)⁻¹ (a₀ * P 1)
  rw [inv_mul_cancel_left₀ ha', show diophantine_approximation_height_bounds.ht (a₀ : K)⁻¹ = diophantine_approximation_height_bounds.ht (a₀ : K) by
    rw [diophantine_approximation_height_bounds.ht, Height.logHeight₁_inv]; rfl] at h1
  have h2 := ht_bound_by_log hΛ
  have h3 := height_sum_bound_height_bounds_4 Finset.univ ![P 0 - κ * P 1, κ * P 1]
  have h4 := height_subadditive_multiplication (κ : K) (P 1)
  have h5 := height_sum_bound_height_bounds_4 (Finset.range κ) fun _ => (1 : K)
  have reduction_coordinate_height_dichotomy := height_nonneg_height_and_house_sum_bounds (P 0 - κ * P 1)
  have h7 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have z_sub_x_ne_zero : diophantine_approximation_height_bounds.ht (1 : K) = 0 := by simp [diophantine_approximation_height_bounds.ht]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel, Finset.card_univ,
    Fintype.card_fin, Nat.cast_succ, Nat.cast_zero] at h3
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, z_sub_x_ne_zero, mul_zero, add_zero] at h5
  fin_cases j
  · show diophantine_approximation_height_bounds.ht (P 0) ≤ _
    linarith
  · show diophantine_approximation_height_bounds.ht (P 1) ≤ _
    linarith

theorem valuation_root_bound_height_bounds_4 (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic) {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (v : theory_with_continuous_lub Ω) {t y : Ω}
    {g : (𝓞 K)[X][X]} (hg : g.Monic) (h : extend_eval_to_K ((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i) t y g = 0) (ht : v.1 t ≤ 1) : v.1 y ≤ 1 := by
  have hc : ∀ a : algebraic_closure_Q_galois_stabilizer_arithmetic, v.1 (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω a) ≤ 1 := fun a => by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (v.2.2 a ha).le
  let φ : (𝓞 K)[X] →+* v.1.integer := eval₂RingHom
    ((((algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω).comp i).comp (algebraMap (𝓞 K) K)).codRestrict v.1.integer fun a => hc _) ⟨t, ht⟩
  refine (Valuation.integer.integers v.1).mem_of_integral ⟨g.map φ, hg.map φ, ?_⟩
  rw [eval₂_map, ← h, extend_eval_to_K]
  congr 1
  exact Polynomial.ringHom_ext (fun a => by simp [φ]; rfl) (by simp [φ]; rfl)

end measure_minkowski_constructions

theorem real_inequality_absorption {X n T H Λ κ h : ℝ} (hX : 30 ≤ X) (quadratic_form_real_part_nonnegativity : 0 ≤ n) (hn : n + 1 ≤ X ^ 3) (hκ : κ ≤ X) (hT : 0 ≤ T)
    (hH : 0 ≤ H) (h_norm_nonzero : 0 ≤ Λ) (hΛ : Λ ≤ X ^ 20 * (H + 1))
    (hh : h ≤ (n + 1) * ((n + 1) * (Λ + 2 + n * T)) + 1 + Λ + 3 + T + κ) : h ≤ X ^ 200 * (1 + H + T) := by
  have h1 : 1 ≤ X := by linarith
  have a1 : X ≤ X ^ 20 := le_self_pow₀ h1 (by norm_num)
  have a2 : X ^ 3 ≤ X ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have a3 : X ^ 27 ≤ X ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have a_le_t_minus_invR_times_J_with_Q : 1 ≤ X ^ 3 * X ^ 3 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h1)
  have e : X ^ 27 * (1 + H + T) = X * (X ^ 3 * X ^ 3 * (X ^ 20 * (1 + H + T))) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a3 (by linarith))
  rw [e]
  generalize X ^ 20 = c at *
  generalize X ^ 3 = b at *
  have u1 : c ≤ c * (1 + H + T) := le_mul_of_one_le_right (by linarith) (by linarith)
  have primrec_snd_unpair : Λ ≤ c * (1 + H + T) := hΛ.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have witt_vector_generator_root_height_bounds_3_2 : (n + 1) * T ≤ c * (1 + H + T) := mul_le_mul (by linarith) (by linarith) hT (by linarith)
  have u0 : 0 ≤ n * T := mul_nonneg quadratic_form_real_part_nonnegativity hT
  generalize c * (1 + H + T) = U at *
  have u4 : (n + 1) * ((n + 1) * (Λ + 2 + n * T)) ≤ b * (b * (3 * U)) :=
    mul_le_mul hn (mul_le_mul hn (by linarith) (by positivity) (by linarith)) (by positivity) (by linarith)
  have h_snd_bound : U ≤ b * b * U := le_mul_of_one_le_left (by linarith) a_le_t_minus_invR_times_J_with_Q
  have h_inv_pow6_lower : 30 * (b * b * U) ≤ X * (b * b * U) := mul_le_mul_of_nonneg_right hX (by linarith)
  nlinarith

theorem real_inequality_absorption_two {X δ H Λ g l : ℝ} (hδ : 2 ≤ δ) (hX : 15 * δ ≤ X) (hH : 0 ≤ H) (h_norm_nonzero : 0 ≤ Λ)
    (hΛ : Λ ≤ X ^ 20 * (H + 1)) (hg : g ≤ (14 * δ ^ 8 + δ + 2) ^ 14 * ((δ + 2) ^ 12 * (Λ + 1) + Λ + 1))
    (hl : l ≤ 2 * δ ^ 4) : g + l ≤ X ^ 200 * (1 + H) := by
  have h1 : 1 ≤ X := by linarith
  have exponential_size_bound : δ ≤ δ ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have product_le_exponential : δ ^ 4 ≤ δ ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have card_le_two_pow_threshold : (15 * δ) ^ 8 ≤ X ^ 8 := pow_le_pow_left₀ (by linarith) hX 8
  rw [mul_pow] at card_le_two_pow_threshold
  have complex_expression_le_bound : (14 * δ ^ 8 + δ + 2) ^ 14 ≤ (X ^ 8) ^ 14 := pow_le_pow_left₀ (by positivity) (by linarith) 14
  have bound_le_two_pow_threshold : (δ + 2) ^ 12 ≤ X ^ 12 := pow_le_pow_left₀ (by linarith) (by linarith) 12
  have poly_struct_invariance : X ^ 8 ≤ X ^ 20 := pow_le_pow_right₀ h1 (by norm_num)
  have p_adic_quotient_comp : X ^ 145 ≤ X ^ 200 := pow_le_pow_right₀ h1 (by norm_num)
  have h_bound_le_threshold : 1 ≤ X ^ 12 := one_le_pow₀ h1
  have implies_nine_le : 1 ≤ (X ^ 8) ^ 14 := one_le_pow₀ (one_le_pow₀ h1)
  have e : X ^ 145 * (1 + H) = X * ((X ^ 8) ^ 14 * (X ^ 12 * (X ^ 20 * (H + 1)))) := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p_adic_quotient_comp (by linarith))
  rw [e]
  have u1 : X ^ 20 ≤ X ^ 20 * (H + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  generalize X ^ 20 * (H + 1) = V at *
  have primrec_snd_unpair : V ≤ X ^ 12 * V := le_mul_of_one_le_left (by linarith) h_bound_le_threshold
  have witt_vector_generator_root_height_bounds_3_2 : (δ + 2) ^ 12 * (Λ + 1) ≤ X ^ 12 * (2 * V) := mul_le_mul bound_le_two_pow_threshold (by linarith) (by linarith) (by linarith)
  have u4 := hg.trans (mul_le_mul complex_expression_le_bound (show _ ≤ 4 * (X ^ 12 * V) by linarith) (by positivity) (by linarith))
  have h_snd_bound : X ^ 12 * V ≤ (X ^ 8) ^ 14 * (X ^ 12 * V) := le_mul_of_one_le_left (by linarith) implies_nine_le
  have h_inv_pow6_lower := mul_le_mul_of_nonneg_right (show 30 ≤ X by linarith) (show 0 ≤ (X ^ 8) ^ 14 * (X ^ 12 * V) by linarith)
  rw [mul_left_comm] at u4
  generalize (X ^ 8) ^ 14 * (X ^ 12 * V) = Z at *
  generalize X ^ 12 * V = Y at *
  linarith

end bounded_height_framework.irreducibility_height_bounds.height_bounds_4
