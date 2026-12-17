module
public import Proofs.field_compatibility_data
public import Proofs.galois_twist_weighted
public import Proofs.sieve_constant_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace galois_decomposition_bounds
theorem power_sum_bound_galois_decomposition_bounds {B u : ℝ} (hB : 2 ≤ B) (hu : 1 ≤ u) {a b e : ℕ} (ha : a < e) (hb : b < e) :
    u * B ^ a + B ^ b ≤ u * B ^ e := by
  have hB1 : 1 ≤ B := by linarith
  have h1 : B ^ a ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : B ^ b ≤ B ^ (e - 1) := pow_le_pow_right₀ hB1 (by omega)
  have he : B ^ e = B ^ (e - 1) * B := by rw [← pow_succ]; congr 1; omega
  have h0 : 0 ≤ B ^ (e - 1) := by positivity
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ u), mul_nonneg (sub_nonneg.2 hu) h0,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ u) h0) (by linarith : (0 : ℝ) ≤ B - 2)]

theorem sqrt_k_tau_S_upper_bound {Y β T Γ q : ℝ} {n e cF k m : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T) (h_conj_product : 0 ≤ Γ)
    (hΓ : Γ ≤ (β * T) ^ 4) (hk : 4 * k + 30 * cF < e) (hm : 4 * m < e) (hq : Y ^ n * (β * T) ^ e ≤ q) :
    Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k + Γ ^ m ≤ q := by
  have hB : 2 ≤ β * T := by nlinarith
  have hB0 : 0 ≤ β * T := by linarith
  have hu : 1 ≤ Y ^ n := one_le_pow₀ hY
  have beta_ne_zero : 0 ≤ β * T ^ 30 := mul_nonneg (by linarith) (by positivity)
  have beta_in_t : β * T ^ 30 ≤ (β * T) ^ 30 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
  have hF : (β * T ^ 30) ^ cF ≤ (β * T) ^ (30 * cF) := by
    rw [pow_mul]; exact pow_le_pow_left₀ beta_ne_zero beta_in_t cF
  have h_snd : ∀ i : ℕ, Γ ^ i ≤ (β * T) ^ (4 * i) := fun i => by
    rw [pow_mul]; exact pow_le_pow_left₀ h_conj_product hΓ i
  have h1 : Y ^ n * (β * T ^ 30) ^ cF * Γ ^ k ≤ Y ^ n * (β * T) ^ (30 * cF + 4 * k) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF (by linarith)) (h_snd k) (pow_nonneg h_conj_product _)
      (mul_nonneg (by linarith) (pow_nonneg hB0 _))
  have h3 := power_sum_bound_galois_decomposition_bounds hB hu (a := 30 * cF + 4 * k) (b := 4 * m) (e := e) (by omega) hm
  linarith [h_snd m]
theorem prime_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c₂ cF : ℕ} {sc₂ : sieve_parameter_context} {g : Parameters} {T : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c₂ cF sc₂ (filter_params g T) T σ p κ) (hβ : 1 ≤ g.β)
    (h_gamma_eq : K.Γ = power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g T)) :
    2 ≤ prime_ideal_degree p ∧ 1 < cubic_parameter g T ∧ 100 ≤ T ∧ (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g T) : ℝ) ≤ (g.β * T) ^ 4 ∧
      1 ≤ power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g T) := by
  have hT : 100 ≤ T := K.h_lower_bound_25
  have hB : 100 ≤ g.β * T := by nlinarith
  have hle : (K.Γ : ℝ) ≤ (g.β * T) ^ 4 := K.gamma_bound
  have independent_on_Z : (g.β * T) ^ 3 ≤ (K.Γ : ℝ) := K.cubic_bound_8
  rw [h_gamma_eq] at hle independent_on_Z
  have p_adic_instances : g.β * T ≤ (g.β * T) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hx : 1 < cubic_parameter g T := by unfold cubic_parameter; linarith
  have term_pfijol : (2 : ℝ) ≤ (power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g T) : ℝ) := by linarith
  have g2_bound : 2 ≤ power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g T) := by exact_mod_cast term_pfijol
  obtain ⟨k, hk⟩ := K.h_gamma_pow
  rw [h_gamma_eq] at hk
  have hP2 : 2 ≤ prime_ideal_degree p := by
    by_contra h
    have h1 := Nat.pow_le_pow_left (show prime_ideal_degree p ≤ 1 by omega) k
    rw [one_pow, ← hk] at h1
    omega
  exact ⟨hP2, hx, hT, hle, by omega⟩
theorem extended_index_modulus_identity {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} (g : Parameters) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2 * n + 1) :
    extended_index_modulus (Ps := Ps) g T n q (extended_index_from_prime p j α) = approximation_numerator (prime_ideal_degree p.1) (cubic_parameter g T) n (q α) j := by
  have h0 : j ≠ 0 := by omega
  simp only [extended_index_from_prime, if_neg h0, extended_index_modulus, Sum.elim_inr]
  rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

theorem index_zero_identity {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} (g : Parameters) (T : ℝ) (n : ℕ) (q : κ → ℕ) (p : Ps)
    (α : κ) : extended_index_modulus (Ps := Ps) g T n q (extended_index_from_prime p 0 α) = q α := by
  simp only [extended_index_from_prime, ↓reduceIte, extended_index_modulus, Sum.elim_inl]

theorem valuation_weight_galois_decomposition {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} (g : Parameters) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1) (n : ℕ)
    (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (p : Ps) (α : κ) {j : ℕ} (h2 : j ≤ 2 * n + 1) (τ' : L ≃ₐ[ℚ] L) :
    valuation_weight_function (Ps := Ps) g σ n iA exponential_map_definition S (extended_index_from_prime p j α, τ') =
      (g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j τ').iterative_join := by
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · simp only [extended_index_from_prime, ↓reduceIte, valuation_weight_function]
    rw [operator_base_case]
  · simp only [extended_index_from_prime, if_neg (show j ≠ 0 by omega), valuation_weight_function, if_neg hσ]
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel h1]

def extend_coefficient_data (g : Parameters) (T : ℝ) (A : CoefficientData g) : CoefficientData (filter_params g T) where
  φ := A.φ
  f := fun i => if i < g.K then A.f i else 0
  phi_le_one := A.phi_le_one
  φ_one := fun i h => A.φ_one i (by split_ifs at h <;> omega)

theorem extend_preserves_second_component (g : Parameters) (T : ℝ) (A : CoefficientData g) : (extend_coefficient_data g T A).iterative_join = A.iterative_join := by
  funext m μ
  have hK : (filter_params g T).K = g.K + ⌈Real.log T / g.η⌉₊ := rfl
  show ∑ i ∈ Finset.range (filter_params g T).K,
      (if m < (if i < g.K then A.f i else 0) then A.φ i * (g.pairing_map i).indicator 1 μ else 0) =
    ∑ i ∈ Finset.range g.K, (if m < A.f i then A.φ i * (g.pairing_map i).indicator 1 μ else 0)
  rw [hK, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range ⌈Real.log T / g.η⌉₊,
      (if m < (if g.K + x < g.K then A.f (g.K + x) else 0) then A.φ (g.K + x) * (g.pairing_map (g.K + x)).indicator 1 μ
        else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]

theorem extend_preserves_interval_bound (g : Parameters) (T : ℝ) {A B : CoefficientData g} {lo hi : ℝ} (h : compatible_pair_with_bounds A B lo hi) :
    compatible_pair_with_bounds (extend_coefficient_data g T A) (extend_coefficient_data g T B) lo hi := by
  intro i
  obtain ⟨h1, h2, h3, h4⟩ := h i
  by_cases hi : i < g.K
  · simp only [extend_coefficient_data, if_pos hi]
    exact ⟨h1, h2, h3, h4⟩
  · simp only [extend_coefficient_data, if_neg hi]
    exact ⟨h1, le_rfl, by omega, fun h => absurd rfl h⟩

theorem galois_interval_bound_transfer {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} (g : Parameters) (T : ℝ) {σ : L ≃ₐ[ℚ] L} (hσ : σ ≠ 1)
    (n : ℕ) (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (p : Ps) (α : κ) {j₁ j₂ : ℕ} (h₁ : j₁ ≤ 2 * n + 1)
    (h₂ : j₂ ≤ 2 * n + 1) (τ : L ≃ₐ[ℚ] L) (lo hi : ℝ)
    (hoff : ∀ τ', τ' ≠ τ → g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j₂ τ' =
      g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j₁ τ')
    (homogeneous_component_preserved_under_move : compatible_pair_with_bounds (g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j₁ τ)
      (g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j₂ τ) lo hi) :
    is_trivial_section (g := filter_params g T) (valuation_weight_function (Ps := Ps) g σ n iA exponential_map_definition S) (extended_index_from_prime p j₁ α) (extended_index_from_prime p j₂ α) τ
      lo hi := by
  refine ⟨fun τ' => extend_coefficient_data g T (g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j₁ τ'),
    fun τ' => extend_coefficient_data g T (g_interpolation_def g σ n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p.1)) (S α) j₂ τ'),
    fun τ' => ?_, fun τ' => ?_, fun τ' h => ?_, fun i => rfl, extend_preserves_interval_bound g T homogeneous_component_preserved_under_move⟩
  · rw [valuation_weight_galois_decomposition g hσ n iA exponential_map_definition S p α h₁, extend_preserves_second_component]
  · rw [valuation_weight_galois_decomposition g hσ n iA exponential_map_definition S p α h₂, extend_preserves_second_component]
  · simp only [hoff τ' h]

theorem lower_bound_on_galois_decomposition_bounds {P : ℕ} {x Y β T : ℝ} {n c cF qα j : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (power_bound_main_existence_theorem P x : ℝ) ≤ (β * T) ^ 4) (wronskian_valuation_bounds_2 : 1 ≤ power_bound_main_existence_theorem P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hj : j ≤ 2 * n + 1) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF * (power_bound_main_existence_theorem P x : ℝ) ^ 4 ≤ (approximation_numerator P x n qα j : ℝ) := by
  have h_min_spec : (0 : ℝ) ≤ power_bound_main_existence_theorem P x := Nat.cast_nonneg _
  have norm_pos_x : (0 : ℝ) < power_bound_main_existence_theorem P x := by exact_mod_cast wronskian_valuation_bounds_2
  have derivation_valuation_transfer_from_hypotheses : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hnum := sqrt_k_tau_S_upper_bound (cF := cF) (e := c * (n + 1)) (k := 4 + j) (m := n + 3 + j) hY hβ hT h_min_spec hG (by omega) (by omega) hq
  have hb := (approximation_error_bounds_main_existence_theorem P x n qα j).2
  have hs : (scaled_power_cubed P x n : ℝ) = (power_bound_main_existence_theorem P x : ℝ) ^ (n + 3) := by rw [scaled_power_cubed, Nat.cast_pow]
  rw [hs] at hb
  have e1 : Y ^ n * (β * T ^ 30) ^ cF * (power_bound_main_existence_theorem P x : ℝ) ^ 4 * (power_bound_main_existence_theorem P x : ℝ) ^ j =
      Y ^ n * (β * T ^ 30) ^ cF * (power_bound_main_existence_theorem P x : ℝ) ^ (4 + j) := by ring
  have e2 : (power_bound_main_existence_theorem P x : ℝ) ^ (n + 3) * (power_bound_main_existence_theorem P x : ℝ) ^ j = (power_bound_main_existence_theorem P x : ℝ) ^ (n + 3 + j) := by ring
  rw [e2] at hb
  refine le_of_mul_le_mul_right ?_ (pow_pos norm_pos_x j)
  rw [e1]
  linarith

theorem upper_and_lower_bounds_on_q {P : ℕ} {x Y β T : ℝ} {n c cF qα : ℕ} (hY : 1 ≤ Y) (hβ : 1 ≤ β) (hT : 100 ≤ T)
    (hG : (power_bound_main_existence_theorem P x : ℝ) ≤ (β * T) ^ 4) (wronskian_valuation_bounds_2 : 1 ≤ power_bound_main_existence_theorem P x) (hn : 1 ≤ n) (hc : 30 * cF + 60 ≤ c)
    (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ (qα : ℝ)) :
    Y ^ n * (β * T ^ 30) ^ cF < ((qα / (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ n) : ℕ) : ℝ) ∧
      scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ (2 * n + 1) ≤ qα := by
  have h_min_spec : (0 : ℝ) ≤ power_bound_main_existence_theorem P x := Nat.cast_nonneg _
  have norm_pos_x : (0 : ℝ) < power_bound_main_existence_theorem P x := by exact_mod_cast wronskian_valuation_bounds_2
  have derivation_valuation_transfer_from_hypotheses : 60 * n ≤ c * n := Nat.mul_le_mul_right n (by omega)
  have he : c * (n + 1) = c * n + c := by ring
  have hD : ((scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ n : ℕ) : ℝ) = (power_bound_main_existence_theorem P x : ℝ) ^ (2 * n + 3) := by
    rw [scaled_power_cubed]; push_cast; ring
  have discriminant_pos : 0 < scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ n := by
    unfold scaled_power_cubed; positivity
  have hlt := Nat.lt_mul_div_succ qα discriminant_pos
  have hlt' : (qα : ℝ) < ((scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ n : ℕ) : ℝ) *
      (((qα / (scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ n) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
  rw [hD] at hlt'
  have hnum := sqrt_k_tau_S_upper_bound (cF := cF) (e := c * (n + 1)) (k := 2 * n + 3) (m := 2 * n + 3) hY hβ hT h_min_spec hG (by omega) (by omega) hq
  have omega1_relation : 0 ≤ Y ^ n * (β * T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  have point_map_eval : 0 < (power_bound_main_existence_theorem P x : ℝ) ^ (2 * n + 3) := pow_pos norm_pos_x _
  refine ⟨lt_of_mul_lt_mul_right (a := (power_bound_main_existence_theorem P x : ℝ) ^ (2 * n + 3)) ?_ point_map_eval.le, ?_⟩
  · nlinarith
  · have degree_bound_ineq := sqrt_k_tau_S_upper_bound (cF := cF) (e := c * (n + 1)) (k := 0) (m := 3 * n + 4) hY hβ hT h_min_spec hG (by omega) (by omega) hq
    have hr : ((scaled_power_cubed P x n * power_bound_main_existence_theorem P x ^ (2 * n + 1) : ℕ) : ℝ) ≤ (qα : ℝ) := by
      rw [scaled_power_cubed]; push_cast
      have eval_rename_sum_inr_eq_aeval_map : (power_bound_main_existence_theorem P x : ℝ) ^ (n + 3) * (power_bound_main_existence_theorem P x : ℝ) ^ (2 * n + 1) =
          (power_bound_main_existence_theorem P x : ℝ) ^ (3 * n + 4) := by ring
      rw [eval_rename_sum_inr_eq_aeval_map]; simp only [pow_zero, mul_one] at degree_bound_ineq; linarith
    exact_mod_cast hr

end galois_decomposition_bounds

theorem main_existence_for_large_c : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : Fin (2 * sc.n + 1)), (U.ctx p hp).good_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j))) := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hC U p hp α j
  have hj := j.isLt
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.sc_T_lower_bound] : (1 : ℝ) ≤ sc.T)).trans hC.beta_T_bounds.1.2.2.2.1
  obtain ⟨hP2, hx, hT, h_dim_bound_6, wronskian_valuation_bounds_2⟩ := galois_decomposition_bounds.prime_bounds (U.ctx p hp) one_le_exp_beta (U.gamma_power_bound p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have hN : extended_index_modulus (Ps := Ps) g sc.T sc.n q (Sum.inr (⟨p, hp⟩, α, j)) =
      approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (j.1 + 1) := rfl
  obtain ⟨kernel_nonzero_2, -, nonvanishing_log_representation⟩ := (U.bounded_family_cond p hp).2 (Sum.inr (⟨p, hp⟩, α, j))
  obtain ⟨-, quadratic_form_real_part_nonnegativity, log_height_nonneg, valuation_subring_integral, -⟩ := (U.ctx p hp).h_params_match
  obtain ⟨⟨-, hn2, -, h_bound_plus_kappa, iterated_tower_bounds_2⟩, -⟩ := U.inner
  refine ⟨kernel_nonzero_2, ?_, ?_, nonvanishing_log_representation⟩
  · rw [U.gamma_power_bound p hp, hN]
    unfold approximation_numerator scaled_power_cubed
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
  · rw [quadratic_form_real_part_nonnegativity, log_height_nonneg, valuation_subring_integral, hn2, h_bound_plus_kappa, iterated_tower_bounds_2, U.gamma_power_bound p hp, hN, Real.rpow_natCast]
    exact galois_decomposition_bounds.lower_bound_on_galois_decomposition_bounds hY one_le_exp_beta hT h_dim_bound_6 wronskian_valuation_bounds_2 sc.n_at_least_one hc (by omega) (hC.side α)

theorem monotonicity_in_index_main_existence_theorem : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ (α : κ) (j : ℕ), j ≤ 2 * sc.n →
        extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ (j + 1) α) * (U.ctx p hp).Γ ≤ extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ j α) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hC U p hp α j hj
  have hA : extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ (j + 1) α) =
      approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (j + 1) :=
    galois_decomposition_bounds.extended_index_modulus_identity g sc.T sc.n q ⟨p, hp⟩ α (by omega) (by omega)
  rw [U.gamma_power_bound p hp, hA]
  rcases Nat.eq_zero_or_pos j with rfl | h1
  · rw [galois_decomposition_bounds.index_zero_identity]
    have h := (approximation_error_bounds_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (0 + 1)).1
    simpa using h
  · have hB : extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ j α) =
        approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) j :=
      galois_decomposition_bounds.extended_index_modulus_identity g sc.T sc.n q ⟨p, hp⟩ α h1 (by omega)
    rw [hB]
    exact approximation_monotone_decreasing _ _ _ _ _

theorem existence_of_threshold_constant_for_approximation_bound : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, ∀ p (hp : p ∈ Ps),
      ∀ α : κ,
        let s₀ := scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n
        let ω := scaled_power_times_base (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n
        let satisfies_system := extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ sc.n α)
        let Nf := extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ (2 * sc.n + 1) α)
        prime_ideal_degree p ∣ s₀ ∧ s₀ ∣ ω ∧ s₀ ∣ satisfies_system ∧ s₀ ∣ Nf ∧ (U.ctx p hp).weak_norm_condition satisfies_system ∧ (U.ctx p hp).weak_norm_condition Nf ∧
          (U.ctx p hp).weak_norm_condition (satisfies_system / s₀) ∧ satisfies_system / s₀ * (U.ctx p hp).Γ ≤ 2 * Nf ∧ Nf * (U.ctx p hp).Γ ≤ satisfies_system := by
  intro c₂ cF
  refine ⟨30 * cF + 60, ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hC U p hp α
  dsimp only
  have hn1 := sc.n_at_least_one
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ (by linarith [sc.sc_T_lower_bound] : (1 : ℝ) ≤ sc.T)).trans hC.beta_T_bounds.1.2.2.2.1
  obtain ⟨hP2, hx, hT, h_dim_bound_6, wronskian_valuation_bounds_2⟩ := galois_decomposition_bounds.prime_bounds (U.ctx p hp) one_le_exp_beta (U.gamma_power_bound p hp)
  have hY : (1 : ℝ) ≤ sc.Y := by linarith [sc.Y_lower_bound_seven]
  have h_intro_20 : extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ sc.n α) =
      approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n :=
    galois_decomposition_bounds.extended_index_modulus_identity g sc.T sc.n q ⟨p, hp⟩ α hn1 (by omega)
  have nf_exists : extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ (2 * sc.n + 1) α) =
      approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (2 * sc.n + 1) :=
    galois_decomposition_bounds.extended_index_modulus_identity g sc.T sc.n q ⟨p, hp⟩ α (by omega) le_rfl
  have hSp := (U.bounded_family_cond p hp).2 (extended_index_from_prime ⟨p, hp⟩ sc.n α)
  have h_finite_4 := (U.bounded_family_cond p hp).2 (extended_index_from_prime ⟨p, hp⟩ (2 * sc.n + 1) α)
  rw [h_intro_20] at hSp
  rw [nf_exists] at h_finite_4
  rw [h_intro_20, nf_exists, U.gamma_power_bound p hp]
  obtain ⟨h_val_nonneg, -, h_bound_52⟩ := divisibility_chain (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n
  have h_g_bound_2 := (divisibility_chain (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (2 * sc.n + 1)).1
  have norm_pos_x : 0 < power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) := by omega
  have scaled_power_pos : 0 < scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n := by unfold scaled_power_cubed; exact pow_pos norm_pos_x _
  have log_height_division_bound : approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n / scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n =
      q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ sc.n) := by
    unfold approximation_numerator; exact Nat.mul_div_cancel_left _ scaled_power_pos
  obtain ⟨h_det_norm_lower_bound, local_cont_diff_congruence_2⟩ := galois_decomposition_bounds.upper_and_lower_bounds_on_q hY one_le_exp_beta hT h_dim_bound_6 wronskian_valuation_bounds_2 hn1 hc (hC.side α)
  have omega1_relation : 0 ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ cF :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
  obtain ⟨-, quadratic_form_real_part_nonnegativity, log_height_nonneg, valuation_subring_integral, -⟩ := (U.ctx p hp).h_params_match
  obtain ⟨⟨-, hn2, -, h_bound_plus_kappa, iterated_tower_bounds_2⟩, -⟩ := U.inner
  refine ⟨(power_bound_properties hP2 hx).2.2.trans h_bound_52, (divisibility_chain (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n 0 0).2.1, h_val_nonneg, h_g_bound_2,
    hSp, h_finite_4, ?_, ?_, ?_⟩
  · rw [log_height_division_bound]
    have ha0 := lt_of_le_of_lt omega1_relation h_det_norm_lower_bound
    refine ⟨Nat.cast_ne_zero.mp ha0.ne', ?_, ?_⟩
    · rw [quadratic_form_real_part_nonnegativity, log_height_nonneg, valuation_subring_integral, hn2, h_bound_plus_kappa, iterated_tower_bounds_2, Real.rpow_natCast]
      exact h_det_norm_lower_bound.le
    · have hle : ((q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ sc.n) : ℕ) : ℝ) ≤
          (approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n : ℝ) := by
        exact_mod_cast (by unfold approximation_numerator; exact Nat.le_mul_of_pos_left _ scaled_power_pos)
      exact le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ha0 hle) (Nat.cast_nonneg _)) hSp.2.2
  · rw [log_height_division_bound]
    have hb1 : 0 < q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (2 * sc.n + 1)) :=
      Nat.div_pos local_cont_diff_congruence_2 (Nat.mul_pos scaled_power_pos (pow_pos norm_pos_x _))
    have hab : q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ sc.n) /
        power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (sc.n + 1) =
        q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (2 * sc.n + 1)) := by
      rw [Nat.div_div_eq_div_mul]; congr 1; ring
    have hlt := Nat.lt_mul_div_succ
      (q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ sc.n))
      (pow_pos norm_pos_x (sc.n + 1))
    rw [hab] at hlt
    calc q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ sc.n) *
          power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T)
        ≤ power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (sc.n + 1) *
          (q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (2 * sc.n + 1)) + 1) *
          power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) := Nat.mul_le_mul_right _ hlt.le
      _ = power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (sc.n + 2) *
          (q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (2 * sc.n + 1)) + 1) := by
        ring
      _ ≤ power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (sc.n + 3) *
          (2 * (q α / (scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) ^ (2 * sc.n + 1)))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right norm_pos_x (by omega)) (by omega)
      _ = 2 * approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (2 * sc.n + 1) := by
        simp only [approximation_numerator, scaled_power_cubed]; ring
  · calc approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (2 * sc.n + 1) * power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T)
        ≤ approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) (2 * sc.n) := approximation_monotone_decreasing _ _ _ _ _
      _ ≤ approximation_numerator (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n (q α) sc.n := by
        unfold approximation_numerator
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right norm_pos_x (by omega)))
          (Nat.mul_pos scaled_power_pos (pow_pos norm_pos_x _)))

theorem existence_of_threshold_constant_for_transition_bound : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, ∀ p (hp : p ∈ Ps),
      σ ≠ 1 → ∀ α : κ,
        (∀ j < sc.n, is_trivial_section (g := filter_params g sc.T) (valuation_weight_function g σ sc.n iA exponential_map_definition S)
          (extended_index_from_prime ⟨p, hp⟩ j α) (extended_index_from_prime ⟨p, hp⟩ (j + 1) α) σ g.β (exponential_weight_main_existence_theorem g (shifted_index_lower_bound g (iA α) (prime_ideal_degree p)))) ∧
        is_trivial_section (g := filter_params g sc.T) (valuation_weight_function g σ sc.n iA exponential_map_definition S)
          (extended_index_from_prime ⟨p, hp⟩ sc.n α) (extended_index_from_prime ⟨p, hp⟩ (sc.n + 1) α) 1 (exponential_weight_main_existence_theorem g (iA α)) (exponential_weight_main_existence_theorem g (exponential_map_definition α)) ∧
        ∀ r < sc.n, is_trivial_section (g := filter_params g sc.T) (valuation_weight_function g σ sc.n iA exponential_map_definition S)
          (extended_index_from_prime ⟨p, hp⟩ (sc.n + 1 + r) α) (extended_index_from_prime ⟨p, hp⟩ (sc.n + 2 + r) α) σ
          (exponential_weight_main_existence_theorem g (shifted_index_lower_bound g (iA α) (prime_ideal_degree p))) (exponential_weight_main_existence_theorem g (iA α)) := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hC U p hp hσ α
  have hS := hC.depth α
  have hS0 := hC.below α
  refine ⟨fun j hj => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨h1, h2⟩ := operator_step_stabilization_and_approx g hσ sc.n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p)) (S α) hj
    exact galois_decomposition_bounds.galois_interval_bound_transfer g sc.T hσ sc.n iA exponential_map_definition S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2
  · obtain ⟨h1, h2⟩ := operator_step_at_n g hσ sc.n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p)) (S α) hS
    exact galois_decomposition_bounds.galois_interval_bound_transfer g sc.T hσ sc.n iA exponential_map_definition S ⟨p, hp⟩ α (by omega) (by omega) 1 _ _ h1 h2
  · obtain ⟨h1, h2⟩ := operator_step_beyond_n g hσ sc.n (iA α) (exponential_map_definition α) (shifted_index_lower_bound g (iA α) (prime_ideal_degree p)) (S α) hS0 hr
    exact galois_decomposition_bounds.galois_interval_bound_transfer g sc.T hσ sc.n iA exponential_map_definition S ⟨p, hp⟩ α (by omega) (by omega) σ _ _ h1 h2

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

