import Proofs.valuation_bounds_ideals
import Proofs.place_height_structures

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField bounded_height_framework

def ideal_product_over_places {F : Type} [Field F] [NumberField F] {N q : ℕ} (r : ℕ) (T : Finset (FinitePlace F))
    (main_upper_bound_expression : FinitePlace F → Fin q) (a : FinitePlace F → Fin N → ℕ) (g : Fin q × Fin N) :
                                 Ideal (𝓞 F) :=
  ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = g.1), v.maximalIdeal.asIdeal ^ (a v g.2 / r)

theorem fractional_bound_nat_real {c m r : ℕ} (a : ℕ) (hc : 0 < c) (hr : r = c * (m + 1)) :
    (1 - 1 / (c : ℝ)) * a - r ≤ ((r - m : ℕ) : ℝ) * (a / r : ℕ) := by
  have hm : m + 1 ≤ r := hr ▸ Nat.le_mul_of_pos_left _ hc
  have h₁ : (a : ℝ) ≤ r * (a / r : ℕ) + r := by
    exact_mod_cast (Nat.div_add_mod a r).symm.trans_le
        (Nat.add_le_add_left (Nat.mod_lt a (by omega)).le _)
  have h₂ : (m : ℝ) * (a / r : ℕ) ≤ 1 / c * a := by
    rw [one_div_mul_eq_div, le_div_iff₀' (by exact_mod_cast hc), ← mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_right _ (hr ▸ Nat.mul_le_mul_left c m.le_succ)).trans
        (Nat.mul_div_le a r)
  rw [Nat.cast_sub (by omega)]
  linarith

theorem valuation_of_product_le_sum {F ι : Type} [Field F] [NumberField F] (s : Finset ι) (x : ι → 𝓞 F) :
    height_bound_monomial_system.log_house (∏ i ∈ s, x i) ≤ ∑ i ∈ s, height_bound_monomial_system.log_house (x i) := by
  refine (valuation_bounded_by_log_bound _ (∏ i ∈ s, max 1 (house (x i : F)))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
        le_max_left _ _)
    fun φ => ?_).trans_eq (Real.log_prod fun _ _ => by positivity)
  simp only [RingOfIntegers.coe_eq_algebraMap, map_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_embedding_le_house _ φ).trans (le_max_right _ _)

theorem bounding_function_two_sided (N q d t : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    6 * N * (d + 2) * diff_times_count N q t + 1 ≤ composite_bound_expression_witt_vector_filtration_2 N q d t ∧ 3 + 6 * N * linear_in_derived_param N q t * d ≤ composite_bound_expression_witt_vector_filtration_2 N q d t := by
  have hr : 0 < linear_in_derived_param N q t := by unfold linear_in_derived_param; positivity
  have hl : 1 ≤ scaled_offset N q t := by
    show 0 < _
    unfold scaled_offset
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by unfold offset_bound_height_and_lattice_definitions; omega))
        (by omega)
  have h4 : 2 ≤ q_times_N N q t := hN.trans (Nat.le_mul_of_pos_left N hq)
  have hgs : count_times_N_times_f N q t = scaled_offset N q t * N * linear_in_derived_param N q t := rfl
  have hw : count_times_N_times_f N q t * q_times_N N q t * (8 * d * N + 8) + 4 * N + 4 ≤ composite_bound_expression_witt_vector_filtration_2 N q d t := by
    unfold composite_bound_expression_witt_vector_filtration_2; omega
  constructor
  · have hG : 2 * diff_times_count N q t ≤ count_times_N_times_f N q t :=
      calc _ ≤ N * (linear_in_derived_param N q t * scaled_offset N q t) := Nat.mul_le_mul hN
            (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = _ := by rw [hgs]; ring
    have : 6 * N * (d + 2) * diff_times_count N q t ≤ count_times_N_times_f N q t * q_times_N N q t * (8 * d * N + 8) :=
      calc _ = 2 * diff_times_count N q t * (3 * N * (d + 2)) := by ring
        _ ≤ count_times_N_times_f N q t * (2 * (8 * d * N + 8)) := Nat.mul_le_mul hG (by nlinarith)
        _ ≤ _ := (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4)).trans_eq (mul_assoc _ _ _).symm
    omega
  · have hA : 6 * N * linear_in_derived_param N q t * d ≤ N * linear_in_derived_param N q t * (8 * d * N) := by
      have h0 : 6 * (N * linear_in_derived_param N q t * d) ≤ (8 * N) * (N * linear_in_derived_param N q t * d) :=
          Nat.mul_le_mul_right _ (by omega)
      calc 6 * N * linear_in_derived_param N q t * d = 6 * (N * linear_in_derived_param N q t * d) := by ring
        _ ≤ (8 * N) * (N * linear_in_derived_param N q t * d) := h0
        _ = N * linear_in_derived_param N q t * (8 * d * N) := by ring
    have hB : 1 ≤ N * linear_in_derived_param N q t := Nat.mul_pos (by omega) hr
    have hln : 1 ≤ scaled_offset N q t * q_times_N N q t := Nat.mul_pos hl (by omega)
    have : 3 + 6 * N * linear_in_derived_param N q t * d ≤ count_times_N_times_f N q t * q_times_N N q t * (8 * d * N + 8) := by
      calc 3 + 6 * N * linear_in_derived_param N q t * d ≤ N * linear_in_derived_param N q t * (8 * d * N) + N * linear_in_derived_param N q t * 8 := by omega
        _ = N * linear_in_derived_param N q t * (8 * d * N + 8) := by ring
        _ ≤ (scaled_offset N q t * q_times_N N q t) * (N * linear_in_derived_param N q t * (8 * d * N + 8)) :=
            Nat.le_mul_of_pos_left _ hln
        _ = count_times_N_times_f N q t * q_times_N N q t * (8 * d * N + 8) := by rw [hgs]; ring
    omega

theorem trivial_implication_witt_vector_filtration_2 (h_etale_chart : partial_fraction_decomposition_polynomial_system_degree_bounds) : finite_place_bound_exists degree_bound_formula_witt_vector_filtration_2 := by
  classical
  intro N q d t u hN F _ _ hd B _hB T main_upper_bound_expression y _hy a J h_remaining_3 h_main h_transfer_2 add_order_eq_n complex_sign_to_zmod2 h_transfer left_kernel_of_one_minus_eps h_case
  replace h_case := PLift.up h_case
  have hN1 : 1 ≤ N := by omega
  have moller_column_decomposition : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast moller_column_decomposition
  have h_reduction_bound : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have card : Fintype.card (Fin q × Fin N) = q_times_N N q t := by simp [q_times_N]
  obtain ⟨v₀⟩ := finite_place_nonempty (F := F)
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact (main_upper_bound_expression v₀).elim0)
  have scalar_point_eq_zero : ∀ v : FinitePlace F, (1 : ℝ) < Ideal.absNorm v.maximalIdeal.asIdeal := fun v => by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hlg : ∀ v : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := fun v =>
    Real.log_nonneg (scalar_point_eq_zero v).le
  have h_param_bound_3 : ∀ g, (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) : ℝ) =
      ∏ v ∈ T.filter (fun v => main_upper_bound_expression v = g.1), (Ideal.absNorm v.maximalIdeal.asIdeal :
          ℝ) ^ (a v g.2 / linear_in_derived_param N q t) := by
    intro g
    simp only [ideal_product_over_places, map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  have abs_norm_positive : ∀ g, (0 : ℝ) < Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) := by
    intro g
    rw [h_param_bound_3]
    exact Finset.prod_pos fun v _ => pow_pos (by linarith [scalar_point_eq_zero v]) _
  have abs_norm_ge_one : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) := by
    intro g
    have h : 0 < Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) := by exact_mod_cast abs_norm_positive g
    exact_mod_cast h
  have h_nonzero_2 : ∀ g, ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g ≠ ⊥ := by
    intro g h
    have h1 := abs_norm_positive g
    rw [h, Ideal.absNorm_bot] at h1
    simp at h1
  have h_log_height_eq_2 : ∀ g, Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) =
      ∑ v ∈ T.filter (fun v => main_upper_bound_expression v = g.1),
      ((a v g.2 / linear_in_derived_param N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    intro g
    rw [h_param_bound_3, Real.log_prod (fun v _ => (pow_pos (by linarith [scalar_point_eq_zero v]) _).ne')]
    exact Finset.sum_congr rfl fun v _ => Real.log_pow _ _
  have h_sum_eq_zero_2 : ∑ g, Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) = ∑ v ∈ T,
      ((∑ i, a v i / linear_in_derived_param N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) := by
    simp_rw [h_log_height_eq_2, Nat.cast_sum, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right, Finset.sum_comm (s := T)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_fiberwise T main_upper_bound_expression fun v =>
      ((a v i / linear_in_derived_param N q t : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
  have h_sum_eq : ∑ g, Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) ≤ 6 * (d : ℝ) * N * J :=
    h_sum_eq_zero_2.trans_le (le_trans (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (Finset.sum_le_sum fun i _ => Nat.div_le_self _ _)) (hlg v)) add_order_eq_n)
  have h_log_abs_norm_2 : ∀ g, Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) ≤
      6 * (d : ℝ) * N * J := fun g =>
    (Finset.single_le_sum (fun g' _ => Real.log_nonneg (abs_norm_ge_one g')) (Finset.mem_univ g)).trans h_sum_eq
  have hdisc : (0 : ℝ) ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have h := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast h
  have max_house_ge_one : 1 ≤ max_house_of_matrix_entries B := le_max_left _ _
  have h_le_maximal : 0 ≤ Real.log (max_house_of_matrix_entries B) := Real.log_nonneg max_house_ge_one
  have hH : discriminant_log_bound_height_and_lattice_definitions_3 B = 1 + Real.log |(discr F : ℝ)| + Real.log (max_house_of_matrix_entries B) := rfl
  have one_le_h : 1 ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by rw [hH]; linarith
  have hS0 : 0 ≤ exponential_error_bound_height_and_lattice_definitions F d := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_bound_11 : exponential_error_bound_height_and_lattice_definitions F d ≤ error_bound_coefficient d * discriminant_log_bound_height_and_lattice_definitions_3 B :=
    mul_le_mul_of_nonneg_left (by rw [hH]; linarith) (Nat.cast_nonneg _)
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (by linarith)) left_kernel_of_one_minus_eps
  have pow_le_house_pow : ∀ X Y : ℕ, X ≤ 2 + q_times_N N q t * d + (d + 2) * count_times_N_times_f N q t * q_times_N N q t +
      count_times_N_times_f N q t * q_times_N N q t * d + q_times_N N q t + linear_in_derived_param N q t * q_times_N N q t * d + linear_in_derived_param N q t * d →
      Y ≤ N + 1 → error_bound_coefficient d * X + Y ≤ degree_bound_formula_witt_vector_filtration_2 N q d t u := by
    intro X Y hX hY
    unfold degree_bound_formula_witt_vector_filtration_2
    have := Nat.mul_le_mul_left (error_bound_coefficient d) hX
    omega
  have height_and_eval_zero : ∀ X Y : ℕ, error_bound_coefficient d * X + Y ≤ degree_bound_formula_witt_vector_filtration_2 N q d t u →
      (X : ℝ) * exponential_error_bound_height_and_lattice_definitions F d + Y * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ (degree_bound_formula_witt_vector_filtration_2 N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    intro X Y h
    have h1 : ((error_bound_coefficient d * X + Y : ℕ) : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B ≤ (degree_bound_formula_witt_vector_filtration_2 N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith)
    have h2 : (X : ℝ) * exponential_error_bound_height_and_lattice_definitions F d ≤ X * (error_bound_coefficient d * discriminant_log_bound_height_and_lattice_definitions_3 B) :=
        mul_le_mul_of_nonneg_left h_bound_11 (Nat.cast_nonneg _)
    push_cast at h1
    linarith
  have h_intro_7 : exponential_error_bound_height_and_lattice_definitions F d ≤ J := by
    have h := height_and_eval_zero 1 0 (pow_le_house_pow 1 0 (by omega) (by omega))
    push_cast at h
    linarith

  have hsg : ∀ g, ∃ x ∈ ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g, x ≠ 0 ∧ ∀ w : InfinitePlace F,
      w (x : F) ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) * (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) :
          ℝ) ^ ((1 : ℝ) / d) :=
    fun g => ideal_element_small_bound_instance d F hd (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) (h_nonzero_2 g)
  choose psi_alpha h_u_exists_2 u_ne_zero h_witness_34 using hsg
  have ideal_factorization : ∀ g, ∃ m : Ideal (𝓞 F), Ideal.span {psi_alpha g} = ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g * m :=
      fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)).mpr
        (h_u_exists_2 g))
  choose m hm using ideal_factorization
  have normalize_never_zero : ∀ g, m g ≠ ⊥ := by
    intro g h
    have h1 := hm g
    rw [h, Ideal.mul_bot, Ideal.span_singleton_eq_bot] at h1
    exact u_ne_zero g h1
  have mem_adjoin_inverse_eval : ∀ g, 0 < Ideal.absNorm (m g) := fun g =>
    Nat.pos_of_ne_zero fun h => normalize_never_zero g (Ideal.absNorm_eq_zero_iff.mp h)
  have h_abs_norm_ge_one_2 : ∀ g, (1 : ℝ) ≤ Ideal.absNorm (m g) := fun g => by exact_mod_cast mem_adjoin_inverse_eval g
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℤ, M = ∏ g, (Ideal.absNorm (m g) : ℤ) := ⟨_, rfl⟩
  have h_m_pos : 0 < M := by
    rw [matrix_def_proof]
    exact Finset.prod_pos fun g _ => by exact_mod_cast mem_adjoin_inverse_eval g
  have ideal_divisibility : ∀ g, m g ∣ Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} := fun g =>
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (m g)).mpr
        (by simpa using Ideal.absNorm_mem (m g)))
  have hmM : ∀ g, m g ∣ Ideal.span {(M : 𝓞 F)} := fun g =>
    (ideal_divisibility g).trans (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr
      (Int.cast_dvd_cast _ _ (by rw [matrix_def_proof]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ g))))
  have hnorm : ∀ g, |(Algebra.norm ℤ (psi_alpha g) : ℝ)| =
      (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) : ℝ) * Ideal.absNorm (m g) := by
    intro g
    have h1 := congrArg Ideal.absNorm (hm g)
    rw [Ideal.absNorm_span_singleton, map_mul] at h1
    have h2 : ((Algebra.norm ℤ (psi_alpha g)).natAbs : ℝ) = |(Algebra.norm ℤ (psi_alpha g) : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [← h2]
    exact_mod_cast h1
  have h_log_house_bound_4 : ∀ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ exponential_error_bound_height_and_lattice_definitions F d + Real.log
      (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) / d := by
    intro g
    have hR1 : 1 ≤ Real.exp (exponential_error_bound_height_and_lattice_definitions F d) * (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g) :
        ℝ) ^ ((1 : ℝ) / d) :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp hS0)
          (Real.one_le_rpow (abs_norm_ge_one g) (by positivity))
    refine (valuation_bounded_by_log_bound (psi_alpha g) _ hR1 fun φ => ?_).trans (le_of_eq ?_)
    · rw [← InfinitePlace.apply]
      exact h_witness_34 g (InfinitePlace.mk φ)
    · rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos (abs_norm_positive g) _).ne', Real.log_exp,
        Real.log_rpow (abs_norm_positive g)]
      ring
  have h_log_house_bound : ∀ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ exponential_error_bound_height_and_lattice_definitions F d + 6 * N * J := by
    intro g
    have h1 := h_log_house_bound_4 g
    have h2 : Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_log_abs_norm_2 g]
    linarith
  have log_house_sum_bound : ∑ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ q_times_N N q t * exponential_error_bound_height_and_lattice_definitions F d + 6 * N * J := by
    have h1 : (∑ g, Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g))) / d ≤ 6 * N * J := by
      rw [div_le_iff₀ (by positivity)]
      linarith [h_sum_eq]
    calc ∑ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ ∑ g, (exponential_error_bound_height_and_lattice_definitions F d + Real.log
          (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) / d) :=
          Finset.sum_le_sum fun g _ => h_log_house_bound_4 g
      _ = q_times_N N q t * exponential_error_bound_height_and_lattice_definitions F d + (∑ g, Real.log
          (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g))) / d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card, Finset.sum_div,
            nsmul_eq_mul]
      _ ≤ _ := by linarith
  have h_log_decomposition : ∀ g, Real.log (Ideal.absNorm (m g)) ≤ d * exponential_error_bound_height_and_lattice_definitions F d := by
    intro g
    have h1 := (norm_height_bound_proof d F hd (psi_alpha g)).1
    have hpos : 0 < |(Algebra.norm ℤ (psi_alpha g) : ℝ)| := by
      rw [hnorm]
      exact mul_pos (abs_norm_positive g) (by linarith [h_abs_norm_ge_one_2 g])
    have h2 : Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)| ≤ bounded_height_framework.negation_vector (Algebra.norm ℤ (psi_alpha g)) :=
      Real.log_le_log hpos (le_max_right _ _)
    rw [hnorm, Real.log_mul (abs_norm_positive g).ne' (by linarith [h_abs_norm_ge_one_2 g])] at h2
    have h3 := mul_le_mul_of_nonneg_left (h_log_house_bound_4 g) (by positivity : (0 : ℝ) ≤ d)
    have h4 : (d : ℝ) * (exponential_error_bound_height_and_lattice_definitions F d + Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) / d) =
        d * exponential_error_bound_height_and_lattice_definitions F d + Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) := by
      field_simp
    linarith
  have h_log_nonneg_4 : Real.log (M : ℝ) ≤ q_times_N N q t * d * exponential_error_bound_height_and_lattice_definitions F d := by
    have e : Real.log (M : ℝ) = ∑ g, Real.log (Ideal.absNorm (m g)) := by
      rw [matrix_def_proof, Int.cast_prod, Real.log_prod]
      · simp
      · intro g _
        exact_mod_cast (mem_adjoin_inverse_eval g).ne'
    rw [e]
    calc ∑ g, Real.log (Ideal.absNorm (m g)) ≤ ∑ _g : Fin q × Fin N, (d : ℝ) * exponential_error_bound_height_and_lattice_definitions F d :=
          Finset.sum_le_sum fun g _ => h_log_decomposition g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]; ring
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℤ) ≤ M := by omega
    exact_mod_cast this
  have neg_vec_bound_2 : bounded_height_framework.negation_vector M = Real.log M := by
    unfold bounded_height_framework.negation_vector
    rw [abs_of_pos (by linarith), max_eq_right hM1]

  have hrel : ∀ (g : Fin q) (i : Fin N) (b : Fin (N - 1)), ∃ z : 𝓞 F,
      (M : 𝓞 F) ^ linear_in_derived_param N q t * ∑ j, B g i j * y b j = psi_alpha (g, i) ^ linear_in_derived_param N q t * z := by
    intro g i b
    have h_intro_22 : ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a (g, i) ^ linear_in_derived_param N q t ∣ Ideal.span
        {∑ j, B g i j * y b j} := by
      unfold ideal_product_over_places
      rw [← Finset.prod_pow]
      simp_rw [← pow_mul]
      apply Finset.prod_dvd_of_coprime
      · intro v _ v' _ h_mul_self_sqrt
        exact (Ideal.isCoprime_of_isMaximal fun h =>
          h_mul_self_sqrt ((FinitePlace.maximalIdeal_inj v v').mp
                          (IsDedekindDomain.HeightOneSpectrum.ext h))).pow
      · intro v boolean_component_weight
        obtain ⟨h_intro_20, injective_power_product⟩ := Finset.mem_filter.mp boolean_component_weight
        apply valuation_bound_implies_ideal_div
        have hf : main_upper_bound_expression v = g := injective_power_product
        have h1 := complex_sign_to_zmod2 v h_intro_20 i b
        rw [hf] at h1
        have h_row_vector_product : matrix_row_vector_product B g i (fun j => ((y b j : 𝓞 F) : F)) =
            ((∑ j, B g i j * y b j : 𝓞 F) : F) := by
          simp only [matrix_row_vector_product, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
        rw [h_row_vector_product] at h1
        have val_transform_under_rational_map : a v i / linear_in_derived_param N q t * linear_in_derived_param N q t ≤ a v i := Nat.div_mul_le_self _ _
        exact h1.trans (inv_anti₀ (pow_pos (by linarith [scalar_point_eq_zero v]) _)
            (pow_le_pow_right₀ (scalar_point_eq_zero v).le val_transform_under_rational_map))
    have h_dvd_span : m (g, i) ^ linear_in_derived_param N q t ∣ Ideal.span {(M : 𝓞 F) ^ linear_in_derived_param N q t} := by
      rw [← Ideal.span_singleton_pow]
      exact pow_dvd_pow_of_dvd (hmM (g, i)) _
    have log_height_division_bound : Ideal.span {psi_alpha (g, i) ^ linear_in_derived_param N q t} ∣
        Ideal.span {(M : 𝓞 F) ^ linear_in_derived_param N q t * ∑ j, B g i j * y b j} := by
      rw [← Ideal.span_singleton_pow, hm (g, i), mul_pow, ← Ideal.span_singleton_mul_span_singleton,
        mul_comm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a (g, i) ^ _)]
      exact mul_dvd_mul h_dvd_span h_intro_22
    exact Ideal.span_singleton_dvd_span_singleton_iff_dvd.mp log_height_division_bound
  choose indexed_scalar_family h_eval_pair using hrel
  have hW : ∀ v : FinitePlace F, ∃ f, v (((M ^ count_times_N_times_f N q t : ℤ) : 𝓞 F) : F) ≤
      v ((∏ f' ∈ Finset.univ.erase f, ∏ i, psi_alpha (f', i) ^ diff_times_count N q t : 𝓞 F) : F) := by
    intro v
    refine ⟨main_upper_bound_expression v, ?_⟩
    rw [← Finset.prod_product' (f := fun f' i => psi_alpha (f', i) ^ diff_times_count N q t)]
    generalize hs : Finset.univ.erase (main_upper_bound_expression v) ×ˢ (Finset.univ : Finset (Fin N)) = s
    have hnot : ¬ (∏ g ∈ s, ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g ^ diff_times_count N q t) ≤ v.maximalIdeal.asIdeal := by
      intro hle
      obtain ⟨g, hg, hle'⟩ := (Ideal.IsPrime.prod_le v.maximalIdeal.isPrime).mp hle
      have boolean_component_weight := place_in_finset_from_ideal_product v _ _ (Ideal.IsPrime.le_of_pow_le hle')
      exact (Finset.mem_erase.mp (Finset.mem_product.mp (hs ▸ hg)).1).1
          (Finset.mem_filter.mp boolean_component_weight).2.symm
    obtain ⟨z, h_mem_u, element_in_b⟩ := SetLike.not_le_iff_exists.mp hnot
    apply valuation_bound_from_span_height_and_lattice_definitions v z _ _ element_in_b
    have e1 : ∀ g, Ideal.span {psi_alpha g ^ diff_times_count N q t} =
        ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g ^ diff_times_count N q t * m g ^ diff_times_count N q t := by
      intro g
      rw [← Ideal.span_singleton_pow, hm g, mul_pow]
    have log_height_division_bound : Ideal.span {∏ g ∈ s, psi_alpha g ^ diff_times_count N q t} ∣
        (∏ g ∈ s, ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g ^ diff_times_count N q t) * Ideal.span
            {((M ^ count_times_N_times_f N q t : ℤ) : 𝓞 F)} := by
      rw [← Ideal.prod_span_singleton]
      simp_rw [e1]
      rw [Finset.prod_mul_distrib]
      apply mul_dvd_mul_left
      calc ∏ g ∈ s, m g ^ diff_times_count N q t ∣ ∏ g ∈ s,
            Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ count_times_N_times_f N q t :=
            Finset.prod_dvd_prod_of_dvd _ _ fun g _ =>
              (pow_dvd_pow_of_dvd (ideal_divisibility g) _).trans (pow_dvd_pow _ (diff_bound_by_product q t hN1))
        _ ∣ ∏ g, Ideal.span {((Ideal.absNorm (m g) : ℤ) : 𝓞 F)} ^ count_times_N_times_f N q t :=
            Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
        _ = Ideal.span {((M ^ count_times_N_times_f N q t : ℤ) : 𝓞 F)} := by
            rw [Finset.prod_pow, Ideal.prod_span_singleton, Ideal.span_singleton_pow, matrix_def_proof]
            push_cast
            rfl
    exact Ideal.dvd_iff_le.mp log_height_division_bound (Ideal.mul_mem_mul h_mem_u (Ideal.mem_span_singleton_self _))
  obtain ⟨A, h_a_exists, h_house_bound_4⟩ := h_etale_chart d F hd (Fin q) (fun f => ∏ i, psi_alpha (f, i) ^ diff_times_count N q t)
      (M ^ count_times_N_times_f N q t)
    (fun f => Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (u_ne_zero _))
        (pow_ne_zero _ h_m_pos.ne') hW
  have log_house_nonneg_2 : ∀ g, 0 ≤ height_bound_monomial_system.log_house (psi_alpha g) := fun g => valuation_nonneg_height_and_lattice_definitions (psi_alpha g)
  have hwb := bounding_function_two_sided N q d t hN hq moller_column_decomposition
  have negation_vector_bound_2 : bounded_height_framework.negation_vector M ≤ (degree_bound_formula_witt_vector_filtration_2 N q d t u : ℝ) * discriminant_log_bound_height_and_lattice_definitions_3 B := by
    have h := height_and_eval_zero (q_times_N N q t * d) 0 (pow_le_house_pow _ 0 (by omega) (by omega))
    push_cast at h
    rw [neg_vec_bound_2]
    linarith
  have log_house_psi_bound : ∀ g, height_bound_monomial_system.log_house (psi_alpha g) ≤ (8 * (d : ℝ) * N + 8) * J := by
    intro g
    have h1 := h_log_house_bound g
    have h2 : (N : ℝ) * J ≤ d * (N * J) := le_mul_of_one_le_left
        (mul_nonneg (by positivity) j_squared_eq_neg_one) hdR
    have h3 : 0 ≤ (N : ℝ) * J := mul_nonneg (by positivity) j_squared_eq_neg_one
    linarith
  have bdd_dependence : ∀ g, height_bound_monomial_system.log_house (A g) ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J := by
    intro g
    have h1 := h_house_bound_4 g
    have hV : ∑ f, height_bound_monomial_system.log_house (∏ i, psi_alpha (f, i) ^ diff_times_count N q t) ≤
        count_times_N_times_f N q t * (q_times_N N q t * exponential_error_bound_height_and_lattice_definitions F d) + diff_times_count N q t * (6 * N * J) :=
      calc _ ≤ ∑ f, ∑ i, (diff_times_count N q t : ℝ) * height_bound_monomial_system.log_house (psi_alpha (f, i)) := Finset.sum_le_sum fun f _ =>
            (valuation_of_product_le_sum _ _).trans (Finset.sum_le_sum fun i _ => valuation_power_submultiplicative_height_and_lattice_definitions _ _)
        _ = diff_times_count N q t * ∑ g', height_bound_monomial_system.log_house (psi_alpha g') := by rw [Finset.mul_sum, Fintype.sum_prod_type]
        _ ≤ diff_times_count N q t * (q_times_N N q t * exponential_error_bound_height_and_lattice_definitions F d) + diff_times_count N q t * (6 * N * J) :=
            (mul_le_mul_of_nonneg_left log_house_sum_bound (Nat.cast_nonneg _)).trans_eq (mul_add _ _ _)
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (diff_bound_by_product q t hN1))
            (by positivity)) le_rfl
    have h_q_exists_3 := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ).2 (show q ≤ q_times_N N q t from Nat.le_mul_of_pos_right q hN1)) hS0
    have hx : bounded_height_framework.negation_vector (M ^ count_times_N_times_f N q t) ≤ count_times_N_times_f N q t * (q_times_N N q t * d * exponential_error_bound_height_and_lattice_definitions F d) := by
      have h_m_ge_one : (1 : ℝ) ≤ ((M ^ count_times_N_times_f N q t : ℤ) : ℝ) := by push_cast; exact one_le_pow₀ hM1
      unfold bounded_height_framework.negation_vector
      rw [abs_of_pos (by linarith), max_eq_right h_m_ge_one]
      push_cast
      rw [Real.log_pow]
      exact mul_le_mul_of_nonneg_left h_log_nonneg_4 (Nat.cast_nonneg _)
    simp only [Fintype.card_fin] at h1
    have h3 := mul_le_mul_of_nonneg_left hV (by positivity : (0 : ℝ) ≤ (d : ℝ) + 2)
    have h4 := height_and_eval_zero ((d + 2) * count_times_N_times_f N q t * q_times_N N q t + count_times_N_times_f N q t * q_times_N N q t * d + q_times_N N q
        t + 1) 0
      (pow_le_house_pow _ 0 (by omega) (by omega))
    push_cast at h4
    have h5 : ((6 * N * (d + 2) * diff_times_count N q t + 1 : ℕ) : ℝ) * J ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.1) j_squared_eq_neg_one
    push_cast at h5
    linarith
  have h_log_house_bound_11 : ∀ g i b, height_bound_monomial_system.log_house (indexed_scalar_family g i b) ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J := by
    intro g i b
    have hhy : ∀ b' j, house ((y b' j : 𝓞 F) : F) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
        fun b' j =>
      (le_max_right _ _).trans ((Real.log_le_iff_le_exp
          (lt_of_lt_of_le one_pos (le_max_left _ _))).mp (h_transfer b' j))
    have card_bound_5 : ∀ j, house ((B g i j : 𝓞 F) : F) ≤ max_house_of_matrix_entries B := fun j => by
      unfold max_house_of_matrix_entries
      refine le_max_of_le_right ?_
      refine le_ciSup_of_le (Set.finite_range fun f' : Fin q => ⨆ i' : Fin N, ⨆ j' : Fin N,
        house ((B f' i' j' : 𝓞 F) : F)).bddAbove g ?_
      refine le_ciSup_of_le (Set.finite_range fun i' : Fin N => ⨆ j' : Fin N,
        house ((B g i' j' : 𝓞 F) : F)).bddAbove i ?_
      exact le_ciSup (Set.finite_range fun j' : Fin N => house ((B g i j' : 𝓞 F) : F)).bddAbove j
    have h_star_proj : house (((∑ j, B g i j * y b j : 𝓞 F)) : F) ≤
        N * (max_house_of_matrix_entries B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) := by
      simp only [map_sum, map_mul]
      refine (house_sum_le_sum_house _ _).trans ?_
      calc ∑ j, house (algebraMap (𝓞 F) F (B g i j) * algebraMap (𝓞 F) F (y b j)) ≤
            ∑ _j : Fin N, max_house_of_matrix_entries B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
            Finset.sum_le_sum fun j _ => (house_mul_le _ _).trans
              (mul_le_mul (card_bound_5 j) (hhy b j) (house_nonneg _) (by linarith))
        _ = _ := by simp
    set c0 := Real.exp (-(((d : ℝ) - 1) * height_bound_monomial_system.log_house (psi_alpha (g, i)))) with hc0
    have c0_pos : 0 < c0 := Real.exp_pos _
    have nat_le_mul_height := (norm_height_bound_proof d F hd (psi_alpha (g, i))).2 (u_ne_zero (g, i))
    set Q := (M : ℝ) ^ linear_in_derived_param N q t * (N * (max_house_of_matrix_entries B * Real.exp
        ((1 + 1 / (8 * (N : ℝ))) * J))) with hQ
    set E := Real.exp (linear_in_derived_param N q t * (((d : ℝ) - 1) * height_bound_monomial_system.log_house (psi_alpha (g, i)))) with hE
    have h_ce_upper : c0 ^ linear_in_derived_param N q t * E = 1 := by
      rw [hc0, hE, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]
      ring
    have h_q_plus_one_bound : 1 ≤ Q := by
      rw [hQ]
      have e1 : (1 : ℝ) ≤ Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) := Real.one_le_exp (by positivity)
      have e2 : (1 : ℝ) ≤ max_house_of_matrix_entries B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          one_le_mul_of_one_le_of_one_le max_house_ge_one e1
      have eval_rename_sum_inr_eq_aeval_map : (1 : ℝ) ≤ N * (max_house_of_matrix_entries B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
        one_le_mul_of_one_le_of_one_le (by linarith) e2
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) eval_rename_sum_inr_eq_aeval_map
    have fourier_parity : 1 ≤ E := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (log_house_nonneg_2 (g, i))))
    have h_z_eval : ∀ φ : F →+* ℂ, ‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ ≤ Q * E := by
      intro φ
      have hw : c0 ≤ ‖φ ((psi_alpha (g, i) : 𝓞 F) : F)‖ := by
        have h := nat_le_mul_height (InfinitePlace.mk φ)
        rw [InfinitePlace.apply] at h
        have hpos : 0 < ‖φ ((psi_alpha (g, i) : 𝓞 F) : F)‖ :=
          norm_pos_iff.mpr ((map_ne_zero φ).mpr
              ((RingOfIntegers.coe_ne_zero_iff).mpr (u_ne_zero (g, i))))
        calc c0 ≤ Real.exp (Real.log ‖φ ((psi_alpha (g, i) : 𝓞 F) : F)‖) := Real.exp_le_exp.mpr h
          _ = _ := Real.exp_log hpos
      have entropy_inv_eq : ((M : ℤ) : F) ^ linear_in_derived_param N q t * ((∑ j, B g i j * y b j : 𝓞 F) : F) =
          ((psi_alpha (g, i) : 𝓞 F) : F) ^ linear_in_derived_param N q t * ((indexed_scalar_family g i b : 𝓞 F) : F) := by
        have := congrArg (algebraMap (𝓞 F) F) (h_eval_pair g i b)
        simpa only [map_mul, map_pow, map_intCast] using this
      have hn := congrArg (fun z : F => ‖φ z‖) entropy_inv_eq
      simp only [map_mul, map_pow, map_intCast, norm_mul, norm_pow, Complex.norm_intCast] at hn
      have hL := norm_embedding_le_house (((∑ j, B g i j * y b j : 𝓞 F)) : F) φ
      have hce : c0 ^ linear_in_derived_param N q t ≤ ‖φ ((psi_alpha (g, i) : 𝓞 F) : F)‖ ^ linear_in_derived_param N q t :=
        pow_le_pow_left₀ c0_pos.le hw _
      have abs_of_pos_m : |(M : ℝ)| = M := abs_of_pos (by linarith)
      rw [abs_of_pos_m] at hn
      have h_y_pow_ne_zero := norm_nonneg (φ ((indexed_scalar_family g i b : 𝓞 F) : F))
      have hQ' : ‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ * c0 ^ linear_in_derived_param N q t ≤ Q := by
        rw [hQ]
        calc ‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ * c0 ^ linear_in_derived_param N q t ≤
              ‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ * ‖φ ((psi_alpha (g, i) : 𝓞 F) : F)‖ ^ linear_in_derived_param N q t :=
              mul_le_mul_of_nonneg_left hce h_y_pow_ne_zero
          _ = (M : ℝ) ^ linear_in_derived_param N q t * ‖φ (((∑ j, B g i j * y b j : 𝓞 F)) : F)‖ := by rw [hn]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans h_star_proj) (pow_nonneg (by linarith) _)
      calc ‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ = ‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ * (c0 ^ linear_in_derived_param N q t * E) := by
            rw [h_ce_upper, mul_one]
        _ = (‖φ ((indexed_scalar_family g i b : 𝓞 F) : F)‖ * c0 ^ linear_in_derived_param N q t) * E := by ring
        _ ≤ Q * E := mul_le_mul_of_nonneg_right hQ' (by linarith)
    have nonvanishing_log_representation := valuation_bounded_by_log_bound (indexed_scalar_family g i b) (Q * E)
        (one_le_mul_of_one_le_of_one_le h_q_plus_one_bound fourier_parity) h_z_eval
    have log_product_eq : Real.log (Q * E) = linear_in_derived_param N q t * Real.log M + (Real.log N + (Real.log (max_house_of_matrix_entries B) +
        (1 + 1 / (8 * (N : ℝ))) * J)) + linear_in_derived_param N q t * (((d : ℝ) - 1) * height_bound_monomial_system.log_house (psi_alpha (g, i))) := by
      have hMr : (0 : ℝ) < (M : ℝ) ^ linear_in_derived_param N q t := pow_pos (by linarith) _
      have hBe : (0 : ℝ) < max_house_of_matrix_entries B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J) :=
          mul_pos (by linarith) (Real.exp_pos _)
      have h_pos_product : (0 : ℝ) < N * (max_house_of_matrix_entries B * Real.exp ((1 + 1 / (8 * (N : ℝ))) * J)) :=
          mul_pos (by linarith) hBe
      rw [hQ, hE, Real.log_mul (mul_pos hMr h_pos_product).ne' (Real.exp_pos _).ne',
          Real.log_mul hMr.ne' h_pos_product.ne',
        Real.log_pow, Real.log_mul (ne_of_gt (by linarith)) hBe.ne',
            Real.log_mul (ne_of_gt (by linarith)) (Real.exp_pos _).ne',
        Real.log_exp, Real.log_exp]
    rw [log_product_eq] at nonvanishing_log_representation
    have ceiling_quotient_formula : (linear_in_derived_param N q t : ℝ) * Real.log M ≤ linear_in_derived_param N q t * (q_times_N N q t * d * exponential_error_bound_height_and_lattice_definitions F d) :=
      mul_le_mul_of_nonneg_left h_log_nonneg_4 (Nat.cast_nonneg _)
    have degree_formula_local_embedding_approximation : Real.log N ≤ N := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have unit_shift_lemma : Real.log (max_house_of_matrix_entries B) ≤ discriminant_log_bound_height_and_lattice_definitions_3 B := by rw [hH]; linarith
    have pair_four_eq_neg_2 : (1 / (8 * (N : ℝ))) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h_mul_le_mul := mul_le_mul_of_nonneg_right pair_four_eq_neg_2 j_squared_eq_neg_one
    have pair_five_eq_inv : (1 + 1 / (8 * (N : ℝ))) * J ≤ 2 * J := by linarith
    have bounded_isotropic_set_cardinality : ((d : ℝ) - 1) * height_bound_monomial_system.log_house (psi_alpha (g, i)) ≤ d * (exponential_error_bound_height_and_lattice_definitions F d + 6 * N * J) :=
      mul_le_mul (by linarith) (h_log_house_bound (g, i)) (log_house_nonneg_2 (g, i)) (by positivity)
    have ackermann_7_realization := mul_le_mul_of_nonneg_left bounded_isotropic_set_cardinality (Nat.cast_nonneg (linear_in_derived_param N q t))
    have ackermann_8_realization : (N : ℝ) ≤ N * discriminant_log_bound_height_and_lattice_definitions_3 B := le_mul_of_one_le_right (by positivity) one_le_h
    have h4 := height_and_eval_zero (linear_in_derived_param N q t * q_times_N N q t * d + linear_in_derived_param N q t * d) (N + 1)
        (pow_le_house_pow _ _ (by omega) (by omega))
    push_cast at h4
    have h5 : ((3 + 6 * N * linear_in_derived_param N q t * d : ℕ) : ℝ) * J ≤ composite_bound_expression_witt_vector_filtration_2 N q d t * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hwb.2) j_squared_eq_neg_one
    push_cast at h5
    linarith

  have cl_plus_aj_bound : (scaled_offset N q t : ℝ) * finite_place_log_sum_minus_one T a - scaled_offset N q t * d * J / (4 * ((t : ℝ) + 1)) -
      6 * d * N * offset_bound_height_and_lattice_definitions N q * J ≤ ∑ g, (diff_times_count N q t : ℝ) * Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)| := by
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hl : (0 : ℝ) ≤ scaled_offset N q t := Nat.cast_nonneg _
    have hT : Real.log (product_abs_norms_finite_places T) = ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) :=
      Real.log_prod fun v _ => (one_pos.trans (scalar_point_eq_zero v)).ne'
    have h1 : (1 - 1 / (48 * N * (t + 1))) * finite_place_log_sum_height_and_lattice_definitions T a - N * linear_in_derived_param N q t * Real.log (product_abs_norms_finite_places T) ≤
        ((linear_in_derived_param N q t - squared_base_times_linear_param N q t : ℕ) : ℝ) * ∑ g,
            Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) := by
      rw [h_sum_eq_zero_2, hT, finite_place_log_sum_height_and_lattice_definitions, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
          Finset.mul_sum]
      refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ =>
        fractional_bound_nat_real (c := 48 * N * (t + 1)) (a v i) (by positivity)
            (by unfold linear_in_derived_param; ring))) (hlg v)
      simp [Finset.sum_sub_distrib]
    have h2 : finite_place_log_sum_minus_one T a ≤ finite_place_log_sum_height_and_lattice_definitions T a := Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) (hlg v)
    have h3 : 1 / (48 * N * (t + 1)) * finite_place_log_sum_height_and_lattice_definitions T a ≤ d * J / (8 * (t + 1)) :=
      (mul_le_mul_of_nonneg_left add_order_eq_n (by positivity)).trans_eq (by field_simp; ring)
    have h4 : N * linear_in_derived_param N q t * Real.log (product_abs_norms_finite_places T) ≤ d * J / (8 * (t + 1)) := by
      have h := h_case.down
      simp only [eight_N_f_t_plus_one, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
      rw [le_div_iff₀ (by positivity)]
      linarith only [h, le_mul_of_one_le_left j_squared_eq_neg_one hdR]
    have h5 : ∑ g, Real.log (Ideal.absNorm (ideal_product_over_places (linear_in_derived_param N q t) T main_upper_bound_expression a g)) ≤
        ∑ g, Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)| := Finset.sum_le_sum fun g _ => by
      rw [hnorm]
      exact Real.log_le_log (abs_norm_positive g) (le_mul_of_one_le_right (abs_norm_positive g).le (h_abs_norm_ge_one_2 g))
    calc _ ≤ scaled_offset N q t * (finite_place_log_sum_minus_one T a - 2 * (d * J / (8 * (t + 1)))) :=
          (sub_le_self _ (by positivity)).trans_eq (by field_simp; ring)
      _ ≤ scaled_offset N q t * (((linear_in_derived_param N q t - squared_base_times_linear_param N q t : ℕ) : ℝ) * ∑ g,
          Real.log |(Algebra.norm ℤ (psi_alpha g) : ℝ)|) :=
          mul_le_mul_of_nonneg_left (le_trans (by linarith only [h2, h3, h4])
            (h1.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)))) hl
      _ = _ := by rw [← Finset.mul_sum, diff_times_count, Nat.cast_mul]; ring
  refine ⟨psi_alpha, fun x => indexed_scalar_family x.1 x.2.1 x.2.2, A, M, ?_⟩
  exact
    { m_ne_zero := h_m_pos.ne'
      negation_vector_le_2 := negation_vector_bound_2
      unit_val_ne_zero := u_ne_zero
      matrix_eq_relation := fun g i b => h_eval_pair g i b
      sum_product_eq := by
        have h := h_a_exists
        push_cast at h
        exact h
      h_log_house_bound_12 := log_house_psi_bound
      log_house_bound_2 := fun x => h_log_house_bound_11 x.1 x.2.1 x.2.2
      log_house_bound_11 := bdd_dependence
      power_param := cl_plus_aj_bound }

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
