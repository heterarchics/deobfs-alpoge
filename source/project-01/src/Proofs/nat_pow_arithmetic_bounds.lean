import Proofs.number_field_approximation
import Proofs.number_field_height_lemmas

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module bounded_height_framework_2.height_bound_implications.ratio_in_submodule
open bounded_height_framework_2.number_field_data (log_house discr_log_bound_height_bound_monomial_system)
open bounded_height_framework_2.V.number_field_p_adic_transfer bounded_height_framework_2.V.number_field_p_adic_transfer.polynomial_specialize_rename_compat bounded_height_framework_2.V.number_field_p_adic_transfer.p_adic_valuation_height_identities
open bounded_height_framework_2.V.number_field_p_adic_transfer.height_norm_existence_bounds bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.matrix_word_data bounded_height_framework_2.V.primcodable_structure.matrix_word_data.growth_degree_bounds
open Fintype (card)

private theorem nat_pow_sum_bound {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem nat_linear_pow_bound {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem nat_pow_product_bound {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem le_pow_mul_le_pow_mul {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem nat_self_leq_pow_self {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem le_pow_mono_exponent {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem factorial_le_pow_sq {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (nat_self_leq_pow_self hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem growth_lower_bound_schanuel_height_main {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem growth_function_dominates {a : ℕ} {G : ℕ → ℕ} (hG : dominates_tower a G) (x : ℕ) : x < G x :=
  growth_lower_bound_schanuel_height_main hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

private theorem g_prime_lower_bound {a z d k b a' κ E m homogeneous_dynamical_system c₀ N₂ Gg conjunction_prop_special_vectors_and_weights matrix_rank_factorization W₀ fixed_point_automorphism T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (hc_le_n : homogeneous_dynamical_system ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (h_thousand_le : Gg ≤ z) (h_g_exists_2 : conjunction_prop_special_vectors_and_weights ≤ z)
    (hGX : matrix_rank_factorization ≤ z) (h_min_model : W₀ = κ * k + homogeneous_dynamical_system + 2) (h_find_spec_5 : fixed_point_automorphism = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * fixed_point_automorphism + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (h_regulator_bound : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * conjunction_prop_special_vectors_and_weights + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (homogeneous_dynamical_system + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * matrix_rank_factorization) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have relation_G_section : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => le_pow_mono_exponent hy1 h hij
  have det_nonzero := relation_G_section d (by omega)
  have h_k_lt_z := relation_G_section k (by omega)
  have h_g_section := relation_G_section (k + 1) (by omega)
  have hbz := relation_G_section b (by omega)
  have relation_g_section_2 := relation_G_section a' (by omega)
  have relation_g_sec := relation_G_section κ (by omega)
  have he_apply := relation_G_section E (by omega)
  have h_convolution_2 := relation_G_section m (by omega)
  have h_shifted_threshold := relation_G_section homogeneous_dynamical_system (by omega)
  have relation_section := relation_G_section c₀ (by omega)
  have theta_nonvanishing := relation_G_section N₂ (by omega)
  have relation_g_section_4 := relation_G_section Gg (by omega)
  have relation_g_section_3 := relation_G_section conjunction_prop_special_vectors_and_weights (by omega)
  have h_rank_section := relation_G_section matrix_rank_factorization (by omega)
  have h_section_relation := relation_G_section 2 (by omega)
  have h_section_17 := relation_G_section 4 (by omega)
  have relation_g_section := relation_G_section 8 (by omega)
  have h_relation_section := relation_G_section 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (nat_pow_product_bound relation_g_sec h_k_lt_z) 2 (by norm_num)
    have h2 := up h_shifted_threshold 2 (by norm_num)
    have h3 := up h_section_relation 2 (by norm_num)
    exact nat_linear_pow_bound hy 2 (by omega) (by rw [h_min_model]; linarith)
  have hP : fixed_point_automorphism ≤ (z + 2) ^ 5 := by
    have h1 := up (nat_pow_product_bound relation_g_section_4 h_g_section) 2 (by norm_num)
    have h2 := up (nat_pow_product_bound h_section_relation det_nonzero) 2 (by norm_num)
    exact nat_linear_pow_bound hy 2 (by omega) (by rw [h_find_spec_5]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := nat_linear_pow_bound hy 1 (by omega) (by linarith)
  have h_indep_family : T ≤ (z + 2) ^ 12 := by
    have h1 := up h_k_lt_z 9 (by norm_num)
    have h2 := up (nat_pow_product_bound hbz h_k_lt_z) 9 (by norm_num)
    have h3 := up (nat_pow_product_bound hD1 hP) 9 (by norm_num)
    have h4 := up (nat_pow_product_bound h_section_relation hW) 9 (by norm_num)
    exact nat_linear_pow_bound hy 9 (by omega) (by rw [hT]; linarith)
  have exp_cancel : A ≤ (z + 2) ^ 16 := by
    have h1 := up (nat_pow_product_bound relation_section h_indep_family) 13 (by norm_num)
    have h2 := up h_relation_section 13 (by norm_num)
    have h3 := up (nat_pow_product_bound relation_g_section_2 hW) 13 (by norm_num)
    have h4 := up (nat_pow_product_bound (nat_pow_product_bound det_nonzero relation_g_section_2) hW) 13 (by norm_num)
    exact nat_linear_pow_bound hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (nat_pow_product_bound (nat_pow_product_bound h_section_17 hW) det_nonzero) 7 (by norm_num)
    have h2 := up h_relation_section 7 (by norm_num)
    exact nat_linear_pow_bound hy 7 (by omega) (by linarith)
  have s0_le_bound : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [h_regulator_bound]
    exact up (nat_pow_product_bound (nat_pow_product_bound (nat_pow_product_bound h_section_17 det_nonzero) exp_cancel) (le_pow_mul_le_pow_mul hV a))
      _ (by omega)
  have h_bound_exp : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up det_nonzero (18 + 10 * a) (by omega)
    have h3 := up h_section_relation (18 + 10 * a) (by omega)
    exact nat_linear_pow_bound hy (18 + 10 * a) (by omega) (by linarith)
  have k_plus_t_bound : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up h_k_lt_z 12 (by norm_num)
    have h2 := up h_section_relation 12 (by norm_num)
    exact nat_linear_pow_bound hy 12 (by omega) (by linarith)
  have h_degree_bound_48 : k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have opaque_X_property_from_group_data : 2 * fixed_point_automorphism + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (nat_pow_product_bound h_section_relation hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (nat_pow_product_bound h_convolution_2 hW) 6 (by norm_num)
      have h4 := up h_relation_section 6 (by norm_num)
      exact nat_linear_pow_bound hy 6 (by omega) (by linarith)
    have h1 := up (nat_pow_product_bound det_nonzero opaque_X_property_from_group_data) 13 (by norm_num)
    have h2 := up h_k_lt_z 13 (by norm_num)
    have h3 := up (nat_pow_product_bound h_convolution_2 h_convolution_2) 13 (by norm_num)
    exact nat_linear_pow_bound hy 13 (by omega) (by linarith)
  have h_m_le_z : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (nat_pow_product_bound h_bound_exp relation_g_section_3) (22 + 10 * a) (by omega)
    have h2 := up k_plus_t_bound (22 + 10 * a) (by omega)
    have h3 := up h_bound_exp (22 + 10 * a) (by omega)
    have h4 := up theta_nonvanishing (22 + 10 * a) (by omega)
    have h5 := up h_degree_bound_48 (22 + 10 * a) (by omega)
    exact nat_linear_pow_bound hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (relation_G_section 3 (by omega)) (25 + 10 * a) (by omega)
    exact nat_linear_pow_bound hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (nat_pow_product_bound hM3 h_rank_section) (29 + 10 * a) (by omega)
  have h2 := up h_section_17 (29 + 10 * a) (by omega)
  have h3 := up h_relation_section (29 + 10 * a) (by omega)
  have h4 := up (relation_G_section (homogeneous_dynamical_system + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (nat_pow_product_bound (nat_pow_product_bound relation_g_section he_apply) (le_pow_mul_le_pow_mul det_nonzero 2))
    (29 + 10 * a) (by omega)
  have reduction_coordinate_height_dichotomy := up (relation_G_section (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (relation_G_section 3 (by omega)) (29 + 10 * a) (by omega)
  exact nat_linear_pow_bound hy (29 + 10 * a) (by omega) (by linarith)


set_option maxHeartbeats 1000000 in
theorem main_result_9 : step_algebra_to_rational := by
  intro a G G' reduce_polynomial_identity_to_S size_bound_3 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ sigma_threshold hn hsize hden hnum hr₁
  classical
  have hF : dominates_tower a G := reduce_polynomial_identity_to_S.1
  have hlt : ∀ x, x < G x := growth_function_dominates hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with h_r_def
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h_r_def, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) with hm
  have remainder_bound : m ≤ (κ + 1) ^ Fintype.card σ := card_bounded_degree_exponents σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have c0_le_t1 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set homogeneous_dynamical_system : ℕ := G (d + m) with hc_le_n
  have h_extend_scalars : (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose ≤ homogeneous_dynamical_system :=
    (short d (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + homogeneous_dynamical_system + 2 with h_min_model
  set fixed_point_automorphism : ℕ := G g * (k + 1) + 2 * d with h_find_spec_5
  set T : ℕ := k + b * k + (d + 1 + E) * fixed_point_automorphism + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have partial_sum_bound : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    geometric_series_bound_iterate_growth_coefficient A W₀ d (Q + 1) hr
  set gamma_sum : ℕ := ∑ j ∈ Finset.range d, Γ j with eq_sum_gamma
  set K₁ : ℕ := k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + gamma_sum) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + gamma_sum + N₂ + K₁ with hk'
  have k_pos : 0 < k' := by omega
  set ρ' := (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
    (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose with h_one_le_rho
  have h_rho_prime_prop := (wide d (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ))
    (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) n (d + 1) k' hn k_pos).choose_spec.1
  set X : ℕ := d + Fintype.card (variable_index_type_number_field_p_adic_transfer α β (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (bounded_degree_exponent_type_iterate_growth_coefficient σ κ) × (bounded_degree_exponent_type_iterate_growth_coefficient σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (homogeneous_dynamical_system + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have h_smul_collinear : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have c_le_sq : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have sigma_a_def : Fintype.card σ ≤ a := by omega
    have height_zero_one_bound : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have exists_homogeneous_representative : m ≤ (g + 2) ^ a := remainder_bound.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) sigma_a_def))
    have hm1 : m ≤ G g := growth_lower_bound_schanuel_height_main hF exists_homogeneous_representative (c_le_sq _ (by omega))
    have hdm : d + m ≤ G g :=
      growth_lower_bound_schanuel_height_main hF (nat_pow_sum_bound (by omega) (hda.trans (nat_self_leq_pow_self (by omega) a)) exists_homogeneous_representative)
        (c_le_sq _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      growth_lower_bound_schanuel_height_main hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (c_le_sq _ (by omega))
    have h_mono_compose : homogeneous_dynamical_system ≤ G (G g) := hmono hdm
    have h_c0_le_2 : c₀ ≤ G (G g) := c0_le_t1.trans (hmono hy0)
    have h_g_exists_2 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have n2_le_g : N₂ ≤ G (G g) :=
      hmono (growth_lower_bound_schanuel_height_main hF (c := 1) (by rw [pow_one]; omega) (c_le_sq _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine growth_lower_bound_schanuel_height_main hF (Z := G g) (c := 3) ?_ (c_le_sq _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have main_theorem_assembly_3 : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, main_theorem_assembly_3, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have h_z_lower : 100 ≤ z := growth_lower_bound_schanuel_height_main hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (c_le_sq _ (by omega))
    obtain ⟨S₀, h_regulator_bound⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, h_e_def⟩ : ∃ e, e = 4 + 1 + (homogeneous_dynamical_system + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have h_cubic_bound_3 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [h_e_def]
      exact g_prime_lower_bound h_z_lower (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX h_min_model h_find_spec_5 hT hA h_regulator_bound hM
    have is_match_at : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (reduce_polynomial_identity_to_S.2 g)
    have hfin : e₃ + 3 ≤ G' g := (growth_lower_bound_schanuel_height_main hF h_cubic_bound_3 (c_le_sq _ (by omega))).trans is_match_at
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have q_diagonal_mul_b : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have eq_sum_gamma : gamma_sum ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have h_gamma_bound_3 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc gamma_sum ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => h_gamma_bound_3 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, h_regulator_bound]
            ring
    have he₁ : gamma_sum + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := eq_sum_gamma.trans (nat_pow_product_bound (nat_self_leq_pow_self hB S₀) (le_pow_mul_le_pow_mul q_diagonal_mul_b (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact le_pow_mono_exponent hB1 (nat_pow_sum_bound hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (size_bound_3 (d + g + n + k + b + a' + κ + E) gamma_sum).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * fixed_point_automorphism + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * fixed_point_automorphism + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (nat_pow_product_bound (nat_self_leq_pow_self hB _) (factorial_le_pow_sq hB m))
    have h_degree_bound_26 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := le_pow_mono_exponent (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := le_pow_mono_exponent (j := M) hB1 (nat_self_leq_pow_self hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := le_pow_mono_exponent hB1 he₁ hM2
      have h4 := le_pow_mono_exponent (j := M) hB1 (nat_self_leq_pow_self hB N₂) (by rw [hM]; omega)
      have h5 := le_pow_mono_exponent (j := M) hB1 hK (by rw [hM]; omega)
      have reduction_coordinate_height_dichotomy := le_pow_mono_exponent (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact nat_linear_pow_bound hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy])
    have h_subalgebra_le : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := le_pow_mono_exponent (j := e₃) hB1 (nat_pow_product_bound (nat_pow_product_bound (nat_self_leq_pow_self hB 4) q_diagonal_mul_b)
        (nat_self_leq_pow_self hB (homogeneous_dynamical_system + 1))) (by rw [h_e_def]; omega)
      have h2 := le_pow_mono_exponent (j := e₃) hB1 (nat_self_leq_pow_self hB (8 * E * d ^ 2 + 1))
        (by rw [h_e_def]; omega)
      have h3 := le_pow_mono_exponent (j := e₃) hB1 (nat_pow_product_bound (nat_self_leq_pow_self hB (N₂ + 1))
        (le_pow_mul_le_pow_mul h_degree_bound_26 (G X))) (by rw [h_e_def]; omega)
      exact nat_linear_pow_bound hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact h_subalgebra_le.trans (Nat.pow_le_pow_right hB1 hfin)
  have h_r_pos : 0 < R := by rw [hR]; positivity
  have h_r_nonneg : (0 : ℝ) < R := Nat.cast_pos.mpr h_r_pos
  have h_matrix_eq : (R : ℝ) = 4 * (Q + 1) * (homogeneous_dynamical_system + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have h_one_le_kp2 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have h_rho_prime_pos : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le h_rho_prime_prop) (pow_nonneg h_one_le_kp2 _)
  set ρ : ℝ := 1 / R with hρ
  have h_delta_bound_7 : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr h_r_nonneg
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (homogeneous_dynamical_system + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have h_remaining_26 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg h_one_le_kp2 _)
  have rho_cont_diff : ρ ≤ 1 := by
    rw [hρ, div_le_one h_r_nonneg, h_matrix_eq]
    linarith
  have rho_le_bound_2 : ρ ≤ r / (4 * (homogeneous_dynamical_system + 1)) := by
    rw [hρ, div_le_div_iff₀ h_r_nonneg (by positivity), one_mul]
    have r_ge_four : (4 * (Q + 1) * (homogeneous_dynamical_system + 1) : ℝ) ≤ R := by rw [h_matrix_eq]; linarith
    have h1 : r * (4 * (Q + 1) * (homogeneous_dynamical_system + 1)) ≤ r * R := mul_le_mul_of_nonneg_left r_ge_four hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (homogeneous_dynamical_system + 1))
    linarith
  have jacobian_criterion_eq_ghost : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [h_matrix_eq]
    linarith
  have h_rho_le_wide_d : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ h_r_nonneg (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [h_matrix_eq]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h_rho_prime_pos.le
    have h3 := mul_le_mul_of_nonneg_left h_rho_prime_prop (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, main_approximation_theorem_number_field_approximation_and_witt_vectors (theorem_b_approximate_element_in_ideal height_function_axioms_number_field_p_adic_transfer_3 minkowski_lattice_existence_main) hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) h_extend_scalars
    h_min_model h_find_spec_5 hT hA partial_sum_bound hK₁ le_rfl k_pos h_delta_bound_7 rho_cont_diff rho_le_bound_2 jacobian_criterion_eq_ghost h_rho_le_wide_d⟩
  rw [hρ, mul_one_div, le_div_iff₀ h_r_nonneg, one_mul]
  exact_mod_cast h_smul_collinear

end bounded_height_framework_2.V.four_distinct_indices
