import Proofs.minkowski_aux_polynomials

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module

private lemma product_over_empty_index {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) (J : Finset (Fin r)) :
    subset_product_x s ∅ J = ∏ i ∈ J, s i := by
  simp [subset_product_x]

private def extend_coefficient_by_embedding {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) : ℤ :=
  if (J.preimage f f.injective.injOn).map f = J then c (J.preimage f f.injective.injOn) else 0

private lemma extend_coefficient_on_image {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin a)) : extend_coefficient_by_embedding f c (J.map f) = c J := by
  simp [extend_coefficient_by_embedding, Finset.preimage_map]

private lemma extend_coefficient_outside_image {a b : ℕ} (f : Fin a ↪ Fin b) (c : Finset (Fin a) → ℤ)
    (J : Finset (Fin b)) (left_kernel_of_one_minus_eps : ¬ ∃ J₀ : Finset (Fin a), J₀.map f = J) : extend_coefficient_by_embedding f c J = 0 := by
  unfold extend_coefficient_by_embedding
  split_ifs with h
  · exact absurd ⟨_, h⟩ left_kernel_of_one_minus_eps
  · rfl

private lemma product_composition_with_embedding {R : Type} [CommRing R] {a b : ℕ} (f : Fin a ↪ Fin b)
    (s : Fin b → R) (c : Finset (Fin a) → ℤ) : tensor_table_evaluate s (extend_coefficient_by_embedding f c) = tensor_table_evaluate (s ∘ f) c := by
  unfold tensor_table_evaluate
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map (Finset.mapEmbedding f).toEmbedding))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, extend_coefficient_on_image,
      product_over_empty_index, Finset.prod_map, Function.comp_apply]
  · intro J _ left_kernel_of_one_minus_eps
    rw [extend_coefficient_outside_image f c J, Int.cast_zero, zero_mul]
    rintro ⟨J₀, rfl⟩
    exact left_kernel_of_one_minus_eps (Finset.mem_map_of_mem _ (Finset.mem_univ J₀))

private lemma preserve_weight_bound_under_extension {a b : ℕ} (f : Fin a ↪ Fin b) {c : Finset (Fin a) → ℤ}
    {ℓ B : ℝ} (hB : 0 ≤ B) (h : mv_poly_weight_bounded ℓ c B) : mv_poly_weight_bounded ℓ (extend_coefficient_by_embedding f c) B := by
  intro J
  by_cases left_kernel_of_one_minus_eps : ∃ J₀ : Finset (Fin a), J₀.map f = J
  · obtain ⟨J₀, rfl⟩ := left_kernel_of_one_minus_eps
    rw [extend_coefficient_on_image, Finset.card_map]
    exact h J₀
  · rw [extend_coefficient_outside_image f c J left_kernel_of_one_minus_eps]
    simpa using hB

private lemma monotone_weight_bound {F : Type} [Field F] [NumberField F] {r : ℕ}
    {s : Fin r → 𝓞 F} {Λ Λ' : ℝ} (h : integral_basis_property_algebraic_number_theory_minkowski s Λ) (hΛ : Λ ≤ Λ') :
    integral_basis_property_algebraic_number_theory_minkowski s Λ' := by
  have he : Real.exp Λ ≤ Real.exp Λ' := Real.exp_le_exp.mpr hΛ
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨c, hc, hle⟩ := h.lift x
    refine ⟨c, hc, fun J => (hle J).trans ?_⟩
    have : 0 ≤ 1 + house (x : F) := by linarith [house_nonneg (x : F)]
    gcongr
  · obtain ⟨c, hc, hle⟩ := h.Z_satisfies_relation x hx
    exact ⟨c, hc, fun J => (hle J).trans he⟩

private lemma integer_cast_compatibility {F : Type} [Field F] (u : ℤ) :
    ((u : 𝓞 F) : F) = (u : F) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_intCast]

private lemma add_integer_cast_compatibility {F : Type} [Field F] (x : 𝓞 F) (u : ℤ) :
    ((x + u : 𝓞 F) : F) = (x : F) + u := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_intCast]

private def shift_by_house_bound {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) : ℤ :=
  K + 1 + ⌈house (x : F)⌉

private lemma shift_avoids_small_integer {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) (u : ℤ)
    (hu : |u| ≤ K) : x + (shift_by_house_bound K x : 𝓞 F) ≠ u := by
  intro h
  have hF : (x : F) = ((u - shift_by_house_bound K x : ℤ) : F) := by
    have := congrArg (fun y : 𝓞 F => (y : F)) h
    rw [add_integer_cast_compatibility, integer_cast_compatibility] at this
    push_cast
    linear_combination this
  have hh := congrArg house hF
  rw [house_intCast] at hh
  have hc : house (x : F) ≤ (⌈house (x : F)⌉ : ℝ) := Int.le_ceil _
  have hu' : (u : ℝ) ≤ K := by
    have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
    linarith [le_abs_self (u : ℝ)]
  have habs : ((shift_by_house_bound K x : ℤ) : ℝ) - u ≤ |(u : ℝ) - shift_by_house_bound K x| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  push_cast at hh
  simp only [shift_by_house_bound] at habs hh
  push_cast at habs hh
  linarith

private lemma abs_correction_bounded_by_house_plus_K {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    |(shift_by_house_bound K x : ℝ)| ≤ house (x : F) + K + 2 := by
  have h0 : 0 ≤ house (x : F) := house_nonneg _
  have hc0 : (0 : ℝ) ≤ ⌈house (x : F)⌉ := by exact_mod_cast Int.ceil_nonneg h0
  have hc1 : (⌈house (x : F)⌉ : ℝ) < house (x : F) + 1 := Int.ceil_lt_add_one _
  unfold shift_by_house_bound
  push_cast
  rw [abs_of_nonneg (by positivity)]
  linarith

private lemma house_of_shifted_element_bound {F : Type} [Field F] [NumberField F] (K : ℕ) (x : 𝓞 F) :
    house (((x + (shift_by_house_bound K x : 𝓞 F) : 𝓞 F)) : F) ≤ 2 * house (x : F) + K + 2 := by
  have h := house_add_le (x : F) ((shift_by_house_bound K x : ℤ) : F)
  rw [house_intCast] at h
  have := abs_correction_bounded_by_house_plus_K K x
  rw [add_integer_cast_compatibility]
  push_cast at h
  linarith

private lemma real_inequality_exp_bound {H X Y g : ℝ} (hH : H ≤ X) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (hg : Real.exp 1 * X * Y ≤ g) : 2 * H + Y + 1 ≤ 2 * g := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY),
    mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ X * Y)]

private lemma house_degree_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma finrank_at_least_one (F : Type) [Field F] [NumberField F] : (1 : ℝ) ≤ finrank ℚ F := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)

private lemma at_least_one_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] :
    1 ≤ log_three_times_bound_plus_house F := by
  have hl := house_degree_nonneg F
  have hn := finrank_at_least_one F
  have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ 3 * approximation_constant F := by
    unfold approximation_constant
    nlinarith [Real.one_le_exp hl, mul_le_mul hn hn zero_le_one (by linarith)]
  have h1 : (1 : ℝ) < Real.log 6 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  unfold log_three_times_bound_plus_house
  linarith [Real.log_le_log (by norm_num) reduction_coordinate_height_dichotomy]

private lemma exp_bound_degree_and_rootseparability (F : Type) [Field F] [NumberField F] :
    (finrank ℚ F : ℝ) ≤ Real.exp (log_three_times_bound_plus_house F) ∧
      approximation_constant F ≤ Real.exp (log_three_times_bound_plus_house F) := by
  have hl := house_degree_nonneg F
  have hn := finrank_at_least_one F
  have hc : 0 < approximation_constant F := by unfold approximation_constant; positivity
  have he : Real.exp (log_three_times_bound_plus_house F) = 3 * approximation_constant F * Real.exp (normalized_log_discriminant_algebraic_number_theory_minkowski F) := by
    unfold log_three_times_bound_plus_house
    rw [Real.exp_add, Real.exp_log (by positivity)]
  have h1 := Real.one_le_exp hl
  have derivation_valuation_transfer_from_hypotheses : (finrank ℚ F : ℝ) ≤ approximation_constant F := by
    unfold approximation_constant
    nlinarith [mul_le_mul hn hn zero_le_one (by linarith)]
  constructor <;> nlinarith

private lemma log_degree_lower_bound (F : Type) [Field F] [NumberField F] :
    1 + Real.log (finrank ℚ F) ≤ scaled_convolution_partition_identity F := by
  have hn := finrank_at_least_one F
  have hp : (finrank ℚ F : ℝ) ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num) (finrank ℚ F)
  have hl : Real.log (finrank ℚ F) ≤ Nat.clog 2 (finrank ℚ F) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hp
  have h2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h0 : (0 : ℝ) ≤ Nat.clog 2 (finrank ℚ F) := Nat.cast_nonneg _
  unfold scaled_convolution_partition_identity
  push_cast
  nlinarith

private lemma product_bound_by_exponential_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] :
    8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F ≤
      Real.exp (10 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) := by
  obtain ⟨hn, hc⟩ := exp_bound_degree_and_rootseparability F
  have hD := at_least_one_algebraic_number_theory_minkowski F
  have hd : (2 : ℝ) ≤ scaled_convolution_partition_identity F := by
    have : 2 ≤ scaled_convolution_partition_identity F := Nat.le_add_left 2 _
    exact_mod_cast this
  have z_sub_x_ne_zero : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  have iterated_deriv_eq : (scaled_convolution_partition_identity F : ℝ) ≤ Real.exp (scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) := by
    have := Real.add_one_le_exp ((scaled_convolution_partition_identity F : ℝ) * log_three_times_bound_plus_house F)
    nlinarith
  calc 8 * (scaled_convolution_partition_identity F : ℝ) * finrank ℚ F * approximation_constant F
      ≤ Real.exp 7 * Real.exp (scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) * Real.exp (log_three_times_bound_plus_house F) *
          Real.exp (log_three_times_bound_plus_house F) := by
        gcongr
        unfold approximation_constant
        have := house_degree_nonneg F
        positivity
    _ = Real.exp (7 + scaled_convolution_partition_identity F * log_three_times_bound_plus_house F + log_three_times_bound_plus_house F + log_three_times_bound_plus_house F) := by
        simp only [Real.exp_add]
    _ ≤ Real.exp (10 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) := by
        apply Real.exp_le_exp.mpr
        nlinarith

private lemma polynomial_inequalities_for_d_D_L {d D L : ℝ} (hd : 2 ≤ d) (hD : 1 ≤ D) (hDL : D ≤ L) :
    1 + 200 * d * D + (L - D) ≤ 300 * d * L ∧ 10 * d * D ≤ 300 * d * L ∧
      3 * D ≤ 200 * d * D ∧ 1 ≤ 300 * d * L ∧
      (300 * d * L + 2) * (9 * d) ≤ 10 ^ 5 * d ^ 2 * L ∧ 10 ^ 5 * d ^ 2 * D ≤ 10 ^ 5 * d ^ 2 * L ∧
      10 * (10 ^ 5 * d ^ 2 * L) + 5 ≤ 2 * 10 ^ 6 * d ^ 2 * L ∧
      D + 4 * d ^ 2 + 9 * d ≤ 2 * 10 ^ 6 * d ^ 2 * L := by
  have h1 : 2 ≤ d * D := by nlinarith
  have h3 : d * D ≤ d * L := mul_le_mul_of_nonneg_left hDL (by linarith)
  have h4 : 4 ≤ d ^ 2 := by nlinarith
  have h5 : d ≤ d ^ 2 := by nlinarith
  have reduction_coordinate_height_dichotomy : d ^ 2 ≤ d ^ 2 * L := le_mul_of_one_le_right (by positivity) (by linarith)
  have h7 : d ^ 2 * D ≤ d ^ 2 * L := mul_le_mul_of_nonneg_left hDL (by positivity)
  have z_sub_x_ne_zero : d ≤ d * L := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_sub_ne_zero : d ^ 2 * L = d * (d * L) := by ring
  have eval_sum_result : d * L ≤ d * (d * L) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hd_one_one : L ≤ d * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have h12 : D ≤ d * D := le_mul_of_one_le_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, by linarith, by linarith,
    by linarith⟩
  nlinarith

theorem main_result_first_proof_algebraic_number_theory_minkowski_2 : main_implication_chain_algebraic_number_theory_minkowski_2 := by
  intro h_contradiction hCF hSE F _ _ K θ hθ
  obtain ⟨r₀, s₀, hr₀, hs₀, h_remainder_15⟩ := h_contradiction F
  have modular_difference_expression_derivative : 2 ≤ scaled_convolution_partition_identity F := Nat.le_add_left 2 _
  have hd : (2 : ℝ) ≤ scaled_convolution_partition_identity F := by exact_mod_cast modular_difference_expression_derivative
  have hD := at_least_one_algebraic_number_theory_minkowski F
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  have hK : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg hK1
  set L : ℝ := log_three_times_bound_plus_house F + Real.log ((K : ℝ) + 1) with hL
  have complexification_tensor_lift_2 : 1 ≤ L := by linarith
  obtain ⟨uniform_quadratic_bound, h_quadratic_bound_2, h_quadratic_bound_3, h_fourth_bound, h_decomp_7, h_sixth_2, h_last_bound_7, h_is_reduced⟩ :=
    polynomial_inequalities_for_d_D_L (d := (scaled_convolution_partition_identity F : ℝ)) (D := log_three_times_bound_plus_house F) (L := L) hd hD (by linarith)
  set A : ℝ := 300 * scaled_convolution_partition_identity F * L with hA
  set g : ℕ := ⌈Real.exp A⌉₊ with hg
  have hgA : Real.exp A ≤ g := Nat.le_ceil _
  have h_g_lt_exp_add_one : (g : ℝ) < Real.exp A + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h_det_norm_lower_bound : Real.exp 1 * Real.exp (200 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ hgA
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (K : ℝ) + 1), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hX1 : 1 ≤ Real.exp (200 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) := Real.one_le_exp (by positivity)
  have e2_intertwining : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXY : 1 ≤ Real.exp (200 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) * ((K : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hX1 hK1
  have he1 : Real.exp 1 ≤ g := by
    refine le_trans ?_ h_det_norm_lower_bound
    rw [mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos 1).le hXY
  have h2K : 2 * ((K : ℝ) + 1) ≤ g := by
    refine le_trans ?_ h_det_norm_lower_bound
    have entropy_subadditive_bound : 2 ≤ Real.exp 1 * Real.exp (200 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) := by
      have := mul_le_mul e2_intertwining hX1 zero_le_one (Real.exp_pos 1).le
      linarith
    exact mul_le_mul_of_nonneg_right entropy_subadditive_bound (by linarith)
  have h_le_add : 2 * (K : ℝ) < g := by linarith
  have hg1 : (1 : ℝ) ≤ g := by linarith
  have h_height_error_eq : 8 * scaled_convolution_partition_identity F * finrank ℚ F * approximation_constant F ≤ (g : ℝ) := by
    refine (product_bound_by_exponential_algebraic_number_theory_minkowski F).trans (le_trans ?_ hgA)
    apply Real.exp_le_exp.mpr
    linarith
  obtain ⟨t, c, ht, hframe, h_inv_weight_sq⟩ := hCF F g h_height_error_eq
  set ℓ : ℝ := Real.log (2 * (g : ℝ)) with hℓ
  have exp_eq_two_g : Real.exp ℓ = 2 * g := Real.exp_log (by positivity)
  have h_one_le_l : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by positivity)]
    linarith
  have h_ell_le_bound : ℓ ≤ A + 2 := by
    rw [hℓ, Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hA2 : (2 : ℝ) ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos A).le
    linarith
  let v₀ : Fin r₀ → ℤ := fun i => shift_by_house_bound K (s₀ i)
  let s' : Fin (r₀ + (scaled_convolution_partition_identity F + 1) + 1) → 𝓞 F :=
    Fin.append (Fin.append (fun i => s₀ i + (v₀ i : 𝓞 F)) t)
      (fun _ : Fin 1 => θ + (shift_by_house_bound K θ : 𝓞 F))
  let e₀ : Fin r₀ ↪ Fin (r₀ + (scaled_convolution_partition_identity F + 1) + 1) :=
    ⟨fun i => Fin.castAdd 1 (Fin.castAdd (scaled_convolution_partition_identity F + 1) i), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  let e₁ : Fin (scaled_convolution_partition_identity F + 1) ↪ Fin (r₀ + (scaled_convolution_partition_identity F + 1) + 1) :=
    ⟨fun j => Fin.castAdd 1 (Fin.natAdd r₀ j), fun a b h => by
      simpa [Fin.ext_iff] using h⟩
  have hs'₀ : ∀ i, s' (Fin.castAdd 1 (Fin.castAdd (scaled_convolution_partition_identity F + 1) i)) = s₀ i + (v₀ i : 𝓞 F) :=
    fun i => by simp only [s', Fin.append_left]
  have h_cast_add_eq_t : ∀ j, s' (Fin.castAdd 1 (Fin.natAdd r₀ j)) = t j := fun j => by
    simp only [s', Fin.append_left, Fin.append_right]
  have s_prime_eq_shift : s' (Fin.natAdd (r₀ + (scaled_convolution_partition_identity F + 1)) 0) = θ + (shift_by_house_bound K θ : 𝓞 F) := by
    simp [s', Fin.append_right]
  have h_theta_4 : house ((θ : 𝓞 F) : F) ≤ Real.exp (200 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) :=
    hθ.trans (Real.exp_le_exp.mpr (by linarith))
  have sieve_card_bound : ∀ x : 𝓞 F, house (x : F) ≤ Real.exp (200 * scaled_convolution_partition_identity F * log_three_times_bound_plus_house F) →
      2 * house (x : F) + K + 2 ≤ 2 * g := fun x hx => by
    have := real_inequality_exp_bound hx hX1 hK1 h_det_norm_lower_bound
    linarith
  have h_coeff_bound_2 : ∀ i, house ((s' i : 𝓞 F) : F) ≤ Real.exp ℓ := by
    intro i
    rw [exp_eq_two_g]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact (house_of_shifted_element_bound K (s₀ i)).trans (sieve_card_bound _ (hs₀ i))
      · rw [h_cast_add_eq_t j]
        exact (ht j).1
    · rw [Subsingleton.elim j 0, s_prime_eq_shift]
      exact (house_of_shifted_element_bound K θ).trans (sieve_card_bound _ h_theta_4)
  set Λ₁ : ℝ := 10 ^ 5 * (scaled_convolution_partition_identity F : ℝ) ^ 2 * L with h_lambda1
  have hr' : ((r₀ + (scaled_convolution_partition_identity F + 1) + 1 : ℕ) : ℝ) ≤ 9 * scaled_convolution_partition_identity F := by
    have : r₀ + (scaled_convolution_partition_identity F + 1) + 1 ≤ 9 * scaled_convolution_partition_identity F := by omega
    exact_mod_cast this
  have ell_r_le_ell_r : ℓ * ((r₀ + (scaled_convolution_partition_identity F + 1) + 1 : ℕ) : ℝ) ≤ Λ₁ := by
    have h0 : (0 : ℝ) ≤ ((r₀ + (scaled_convolution_partition_identity F + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ℓ * ((r₀ + (scaled_convolution_partition_identity F + 1) + 1 : ℕ) : ℝ) ≤ (A + 2) * (9 * scaled_convolution_partition_identity F) := by
          gcongr
      _ ≤ Λ₁ := by rw [hA, h_lambda1]; exact h_decomp_7
  have h_integral_basis : integral_basis_property_algebraic_number_theory_minkowski s₀ Λ₁ := monotone_weight_bound h_remainder_15 (by rw [h_lambda1]; exact h_sixth_2)
  have aeval_vanishes : integral_basis_property_algebraic_number_theory_minkowski s' (10 * Λ₁ + 5) :=
    hSE F r₀ _ s₀ s' e₀ v₀ Λ₁ ℓ h_integral_basis (fun i => hs'₀ i) h_one_le_l ell_r_le_ell_r
      (fun i => by
        rw [exp_eq_two_g]
        have := abs_correction_bounded_by_house_plus_K K (s₀ i)
        have := sieve_card_bound _ (hs₀ i)
        have := house_nonneg ((s₀ i : 𝓞 F) : F)
        simp only [v₀]
        linarith)
      h_coeff_bound_2
  have hΛ : 10 * Λ₁ + 5 ≤ 2 * 10 ^ 6 * (scaled_convolution_partition_identity F : ℝ) ^ 2 * L := by rw [h_lambda1]; exact h_last_bound_7
  have hG : (0 : ℝ) < (2 * g) ^ scaled_convolution_partition_identity F * g := by positivity
  refine ⟨r₀ + (scaled_convolution_partition_identity F + 1) + 1, s', Fin.natAdd (r₀ + (scaled_convolution_partition_identity F + 1)) 0,
    Fin.castAdd 1 (Fin.natAdd r₀ 0), shift_by_house_bound K θ, ℓ, ?_, ?_, s_prime_eq_shift, ?_, ?_⟩
  · omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd, Fin.val_zero] at h'
    omega
  · intro i u hu
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hs'₀ i]
        exact shift_avoids_small_integer K (s₀ i) u hu
      · rw [h_cast_add_eq_t j]
        intro h
        obtain w : InfinitePlace F := Classical.arbitrary _
        have hw := (ht j).2 w
        have hu' : w ((t j : 𝓞 F) : F) = |(u : ℝ)| := by
          rw [h, ← InfinitePlace.norm_embedding_eq]
          simp
        have : (|u| : ℝ) ≤ K := by exact_mod_cast hu
        rw [hu'] at hw
        linarith
    · rw [Subsingleton.elim j 0, s_prime_eq_shift]
      exact shift_avoids_small_integer K θ u hu
  · refine ⟨monotone_weight_bound aeval_vanishes hΛ, h_coeff_bound_2, ⟨by linarith, ?_, ?_⟩, ?_⟩
    · linarith
    · have hb := log_degree_lower_bound F
      have corollary_Q : 0 ≤ 1 + Real.log (finrank ℚ F) := by
        linarith [Real.log_natCast_nonneg (finrank ℚ F)]
      have hsq : (1 + Real.log (finrank ℚ F)) ^ 2 ≤ (scaled_convolution_partition_identity F : ℝ) ^ 2 := by gcongr
      unfold house_bound_algebraic_number_theory_minkowski
      rw [Real.log_exp]
      linarith
    · refine ⟨fun i => extend_coefficient_by_embedding e₁ (c i), (2 * g) ^ scaled_convolution_partition_identity F * g, hG, ?_, fun i => ?_⟩
      · have : (fun i => tensor_table_evaluate s' (extend_coefficient_by_embedding e₁ (c i))) = fun i => tensor_table_evaluate t (c i) :=
          funext fun i => by rw [product_composition_with_embedding, show s' ∘ e₁ = t from funext h_cast_add_eq_t]
        rw [this]
        exact hframe
      · exact preserve_weight_bound_under_extension e₁ (by positivity) (h_inv_weight_sq i)

theorem main_result_second_proof_algebraic_number_theory_minkowski_2 : main_implication_chain_algebraic_number_theory_minkowski_2 := main_result_first_proof_algebraic_number_theory_minkowski_2

end bounded_height_framework.algebraic_number_theory_minkowski
