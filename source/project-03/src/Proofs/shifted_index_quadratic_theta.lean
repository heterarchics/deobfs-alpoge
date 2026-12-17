module
public import Proofs.shifted_coordinate_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

open Matrix Complex

variable {g M : ℕ}

private def shifted_index_frame_existence_vanishing_bounds (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def quadratic_form_value_frame_existence_vanishing_bounds (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (p : upper_triangle_indices g) : ℤ :=
  shifted_index_frame_existence_vanishing_bounds M c n p.1.1 * shifted_index_frame_existence_vanishing_bounds M c n p.1.2

private def linear_term_sum (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℤ :=
  8 * ∑ j, shifted_index_frame_existence_vanishing_bounds M c n j * ((c.2 j : ℕ) : ℤ)

private def multiset_product_shifted (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℤ :=
  (s.map fun j => shifted_index_frame_existence_vanishing_bounds M c n j).prod

private def theta_term_frame_existence_vanishing_bounds (s : Multiset (Fin g)) (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) : ℂ :=
  multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) * root_of_unity_exponential M ^ linear_term_sum M c n

private theorem shifted_index_complex_cast (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    (shifted_index_frame_existence_vanishing_bounds M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [shifted_index_frame_existence_vanishing_bounds]
  push_cast
  field_simp

private theorem quadratic_form_positive_frame_existence_vanishing_bounds (M : ℕ) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    subadditivity_condition_gaussian_theta_transformations (quadratic_form_value_frame_existence_vanishing_bounds M c n) := by
  intro p
  simp only [quadratic_form_value_frame_existence_vanishing_bounds, diagonal_index_gaussian_theta_transformations, abs_mul]
  have h := two_mul_le_add_sq |shifted_index_frame_existence_vanishing_bounds M c n p.1.1| |shifted_index_frame_existence_vanishing_bounds M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem shifted_index_bounded (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) (j : Fin g) :
    |shifted_index_frame_existence_vanishing_bounds M c n j| ≤ diagonal_sum_gaussian_theta_transformations_3 (quadratic_form_value_frame_existence_vanishing_bounds M c n) := by
  have h1 : shifted_index_frame_existence_vanishing_bounds M c n j * shifted_index_frame_existence_vanishing_bounds M c n j ≤ diagonal_sum_gaussian_theta_transformations_3 (quadratic_form_value_frame_existence_vanishing_bounds M c n) := by
    unfold diagonal_sum_gaussian_theta_transformations_3 quadratic_form_value_frame_existence_vanishing_bounds diagonal_index_gaussian_theta_transformations
    exact Finset.single_le_sum (f := fun i => shifted_index_frame_existence_vanishing_bounds M c n i * shifted_index_frame_existence_vanishing_bounds M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h2 := Int.le_self_sq |shifted_index_frame_existence_vanishing_bounds M c n j|
  rw [sq_abs, sq] at h2
  exact h2.trans h1

private theorem sublevel_set_finite_frame_existence_vanishing_bounds_3 (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (B : ℕ) :
    {n : Fin g → ℤ | diagonal_sum_gaussian_theta_transformations_3 (quadratic_form_value_frame_existence_vanishing_bounds M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : diagonal_sum_gaussian_theta_transformations_3 (quadratic_form_value_frame_existence_vanishing_bounds M c n) ≤ B := hn
  have hj : ∀ j, |shifted_index_frame_existence_vanishing_bounds M c n j| ≤ B := fun j => (shifted_index_bounded c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := abs_le.1 (hj j)
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    simp only [shifted_index_frame_existence_vanishing_bounds] at h
    rcases le_or_gt 0 (n j) with quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity
    · nlinarith [mul_le_mul_of_nonneg_right hM1 quadratic_form_real_part_nonnegativity]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 quadratic_form_real_part_nonnegativity.le]

private theorem theta_term_rewrite (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) (x : extended_domain_as_option g → ℂ) :
    theta_term_frame_existence_vanishing_bounds s M c n * theta_exponential_factor M 0 (quadratic_form_value_frame_existence_vanishing_bounds M c n) x =
      multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        theta_function_kernel (matrix_from_extended_function x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := shifted_index_complex_cast hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (quadratic_form_value_frame_existence_vanishing_bounds M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [quadratic_form_value_frame_existence_vanishing_bounds, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, shifted_index_frame_existence_vanishing_bounds M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [theta_term_frame_existence_vanishing_bounds, linear_term_sum, theta_exponential_factor, theta_function_kernel, matrix_from_extended_function, quadratic_form_symmetric_matrix, pow_zero, one_mul,
    Complex.exp_add, root_of_unity_exponential, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem theta_has_sum (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) (x : invertible_matrix_opens g) :
    HasSum (fun n => theta_term_frame_existence_vanishing_bounds s M c n * theta_exponential_factor M 0 (quadratic_form_value_frame_existence_vanishing_bounds M c n) x.1) ((matrix_function_in_ring s M c).1 x) ∧
      Summable fun n => ‖theta_term_frame_existence_vanishing_bounds s M c n * theta_exponential_factor M 0 (quadratic_form_value_frame_existence_vanishing_bounds M c n) x.1‖ := by
  have hs := summable_product_norm_unit_shift s (τ := matrix_from_extended_function x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [theta_term_rewrite hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem fiber_decomposition_frame_existence_vanishing_bounds (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    (m : upper_triangle_indices g → ℤ) : ∃ S : Finset (Fin g → ℤ), (∀ n ∈ S, quadratic_form_value_frame_existence_vanishing_bounds M c n = m) ∧
      fourier_transform_linear_map M 0 m (matrix_function_in_ring s M c) = ∑ n ∈ S, theta_term_frame_existence_vanishing_bounds s M c n := by
  classical
  have hfin : ∀ D B : ℕ,
      {n : Fin g → ℤ | (fun _ => 0) n ≤ D ∧ diagonal_sum_gaussian_theta_transformations_3 (quadratic_form_value_frame_existence_vanishing_bounds M c n) ≤ B}.Finite := fun D B => by
    simp only [zero_le, true_and]
    exact sublevel_set_finite_frame_existence_vanishing_bounds_3 hM c B
  rw [fourier_coefficient_extraction hM (d := fun _ => 0) (quadratic_form_positive_frame_existence_vanishing_bounds M c) hfin
    (theta_has_sum hM s c) 0 m]
  refine ⟨(sublevel_set_finite_frame_existence_vanishing_bounds_3 hM c (diagonal_sum_gaussian_theta_transformations_3 m).toNat).toFinset.filter fun n => quadratic_form_value_frame_existence_vanishing_bounds M c n = m,
    fun n hn => (Finset.mem_filter.1 hn).2, ?_⟩
  rw [tsum_eq_sum (s := (sublevel_set_finite_frame_existence_vanishing_bounds_3 hM c (diagonal_sum_gaussian_theta_transformations_3 m).toNat).toFinset) fun n hn => ?_,
    Finset.sum_filter]
  · simp
  · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
    split_ifs with h
    · rw [h.2] at hn
      exact absurd (Int.self_le_toNat _) hn
    · rfl

private theorem multiset_product_cons (j : Fin g) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) :
    multiset_product_shifted (j ::ₘ s) M c n = shifted_index_frame_existence_vanishing_bounds M c n j * multiset_product_shifted s M c n := by
  simp [multiset_product_shifted]

private theorem multiset_product_power_identity (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M)
    (n : Fin g → ℤ) :
    (M : ℂ) ^ Multiset.card s * multiset_product_of_reals s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) = multiset_product_shifted s M c n := by
  induction s using Multiset.induction_on with
  | empty => simp [multiset_product_of_reals, multiset_product_shifted]
  | cons j s ih =>
    rw [gauss_sum_cons, Multiset.card_cons, pow_succ, multiset_product_cons, Int.cast_mul, ← ih, shifted_index_complex_cast hM]
    ring

private theorem product_bound_by_T_pow_card (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) (n : Fin g → ℤ) {T : ℕ}
    (hT : ∀ j, |shifted_index_frame_existence_vanishing_bounds M c n j| ≤ T) : |multiset_product_shifted s M c n| ≤ (T : ℤ) ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [multiset_product_shifted]
  | cons j s ih =>
    rw [multiset_product_cons, abs_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (hT j) ih (abs_nonneg _) (Int.natCast_nonneg T)

private theorem fiber_card_bounded_by_two_pow_g (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (m : upper_triangle_indices g → ℤ)
    (S : Finset (Fin g → ℤ)) (hS : ∀ n ∈ S, quadratic_form_value_frame_existence_vanishing_bounds M c n = m) : S.card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ shifted_index_frame_existence_vanishing_bounds M c n j))
    (s := S) (t := (Finset.univ : Finset (Fin g → Bool))) (fun _ _ => by simp) ?_
  · simpa using h
  · intro n hn n' hn' he
    funext j
    have h1 : shifted_index_frame_existence_vanishing_bounds M c n j * shifted_index_frame_existence_vanishing_bounds M c n j = shifted_index_frame_existence_vanishing_bounds M c n' j * shifted_index_frame_existence_vanishing_bounds M c n' j := by
      have := congrFun ((hS n hn).trans (hS n' hn').symm) (diagonal_index_gaussian_theta_transformations j)
      simpa [quadratic_form_value_frame_existence_vanishing_bounds, diagonal_index_gaussian_theta_transformations] using this
    have h2 := congrFun he j
    simp only [decide_eq_decide] at h2
    have h3 : shifted_index_frame_existence_vanishing_bounds M c n j = shifted_index_frame_existence_vanishing_bounds M c n' j := by
      rcases mul_self_eq_mul_self_iff.1 h1 with h | h
      · exact h
      · by_cases ha : 0 ≤ shifted_index_frame_existence_vanishing_bounds M c n j
        · have hb := h2.1 ha
          omega
        · have hb : ¬ 0 ≤ shifted_index_frame_existence_vanishing_bounds M c n' j := fun hb => ha (h2.2 hb)
          omega
    simp only [shifted_index_frame_existence_vanishing_bounds] at h3
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem root_of_unity_exponential_pow_8M2_eq_one (hM : 0 < M) : root_of_unity_exponential M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [root_of_unity_exponential, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  field_simp

private theorem power_periodicity_mod (hM : 0 < M) (e : ℤ) :
    root_of_unity_exponential M ^ e = root_of_unity_exponential M ^ (e % ((8 * M ^ 2 : ℕ) : ℤ)).toNat := by
  have h0 : root_of_unity_exponential M ≠ 0 := Complex.exp_ne_zero _
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  conv_lhs => rw [← Int.emod_add_mul_ediv e ((8 * M ^ 2 : ℕ) : ℤ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, root_of_unity_exponential_pow_8M2_eq_one hM, _root_.one_zpow, mul_one, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ hK.ne')]

private theorem multiset_product_is_integer_combination (hM : 0 < M) (s : Multiset (Fin g)) (c : derivation_rank_kernel_structure g M) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 (2 ^ g) (Multiset.card s) (((M : ℂ) ^ Multiset.card s) • matrix_function_in_ring s M c) := by
  classical
  refine ⟨(admissible_series_representability.mono le_top (config_satisfies_diophantine_approx hM s c)).smul (Subfield.mem_top _),
    ⟨fun τ => (M : ℂ) ^ Multiset.card s * rational_point_lattice_term s M τ 0 c, fun x => by rw [pow_zero, one_mul]; rfl⟩,
    fun m => ?_⟩
  obtain ⟨S, hS, hcoeff⟩ := fiber_decomposition_frame_existence_vanishing_bounds hM s c m
  have hK : (0 : ℤ) < ((8 * M ^ 2 : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 8 * M ^ 2)
  let k : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n =>
    ⟨(linear_term_sum M c n % ((8 * M ^ 2 : ℕ) : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (linear_term_sum M c n) hK
      have h2 := Int.emod_nonneg (linear_term_sum M c n) hK.ne'
      omega⟩
  refine ⟨fun j => ∑ n ∈ S, if k n = j then multiset_product_shifted s M c n else 0, ?_, ?_⟩
  · rw [map_smul, hcoeff, smul_eq_mul, Finset.mul_sum]
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [theta_term_frame_existence_vanishing_bounds, ← mul_assoc, multiset_product_power_identity hM, power_periodicity_mod hM]
  · have hT : ∀ n ∈ S, |multiset_product_shifted s M c n| ≤ (((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s :=
      fun n hn => product_bound_by_T_pow_card s c n fun j => (shifted_index_bounded c n j).trans (by
        rw [hS n hn]
        push_cast
        linarith [Int.self_le_toNat (diagonal_sum_gaussian_theta_transformations_3 m)])
    have hcard := fiber_card_bounded_by_two_pow_g hM c m S hS
    calc ∑ j, |∑ n ∈ S, if k n = j then multiset_product_shifted s M c n else 0|
        ≤ ∑ j, ∑ n ∈ S, |if k n = j then multiset_product_shifted s M c n else 0| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |multiset_product_shifted s M c n| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [apply_ite abs, abs_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ ≤ ∑ n ∈ S, (((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := Finset.sum_le_sum hT
      _ = (S.card : ℤ) * (((diagonal_sum_gaussian_theta_transformations_3 m).toNat + 1 : ℕ) : ℤ) ^ Multiset.card s := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ g : ℕ) : ℤ) * (((diagonal_sum_gaussian_theta_transformations_3 m).toNat : ℤ) + 1) ^ Multiset.card s := by
          push_cast
          gcongr
          exact_mod_cast hcard

private theorem upper_triangle_cardinality_formula (g : ℕ) : Fintype.card (upper_triangle_indices g) = triangular_number_frame_existence_vanishing_bounds g := by
  unfold triangular_number_frame_existence_vanishing_bounds
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private def extract_multiset_from_term : extended_domain_as_option g → Multiset (Fin g) := fun t => t.elim 0 fun p => p.1.1 ::ₘ p.1.2 ::ₘ 0

private def frame_matrix_entry (M : ℕ) (f : Frame g M) (s t : extended_domain_as_option g) : mv_polynomial_over_mv g :=
  ((M : ℂ) ^ Multiset.card (extract_multiset_from_term t)) • matrix_function_in_ring (extract_multiset_from_term t) M (f s)

private theorem dft_of_single_evaluates_to_scaled_product (hM : 0 < M) (c : derivation_rank_kernel_structure g M) (t : extended_domain_as_option g) :
    bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (scaled_matrix_function M c) =
      (t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • scalar_at_none g) *
        ((M : ℂ) ^ Multiset.card (extract_multiset_from_term t)) • matrix_function_in_ring (extract_multiset_from_term t) M c := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  rw [scaled_matrix_function, Derivation.leibniz, bilinear_form_delta]
  cases t with
  | none =>
    simp [bilinear_form_none_single_vanishes, extract_multiset_from_term]
  | some p =>
    have hc : Multiset.card (p.1.1 ::ₘ p.1.2 ::ₘ (0 : Multiset (Fin g))) = 2 := by simp
    simp only [bilinear_form_some_single_shift, extract_multiset_from_term, Option.elim_some, hc, reduceCtorEq, ↓reduceIte,
      smul_zero, add_zero]
    rw [smul_eq_mul, mul_smul_comm, smul_mul_smul_comm, div_mul_cancel₀ _ (pow_ne_zero 2 hM')]

private theorem frame_determinant_formula (hM : 0 < M) (f : Frame g M) :
    ((M : ℂ) ^ (2 * triangular_number_frame_existence_vanishing_bounds g)) • frame_polynomial_gaussian_theta_transformations M f = scalar_at_none g ^ exponent_factor_b g * (Matrix.of (frame_matrix_entry M f)).det := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hn := upper_triangle_cardinality_formula g
  have hk : exponent_factor_b g = triangular_number_frame_existence_vanishing_bounds g + (2 * g + 3) := by
    simp only [exponent_factor_b]
    ring
  have hA : (Matrix.of fun s t : extended_domain_as_option g =>
      bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (scaled_matrix_function M (f s))) =
      Matrix.of fun s t => (fun t : extended_domain_as_option g => t.elim 1 fun _ => (2 * Real.pi * I / (M : ℂ) ^ 2) • scalar_at_none g) t *
        Matrix.of (frame_matrix_entry M f) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, dft_of_single_evaluates_to_scaled_product hM]
    rfl
  have left_kernel_of_one_minus_eps : bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def (fun s => scaled_matrix_function M (f s)) =
      ((2 * Real.pi * I / (M : ℂ) ^ 2) • scalar_at_none g) ^ triangular_number_frame_existence_vanishing_bounds g * (Matrix.of (frame_matrix_entry M f)).det := by
    rw [bounded_height_framework.ring_localization_derivation.smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, hA, det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, hn]
  have hs : (M : ℂ) ^ (2 * triangular_number_frame_existence_vanishing_bounds g) * ((2 * Real.pi * I) ^ triangular_number_frame_existence_vanishing_bounds g)⁻¹ * (2 * Real.pi * I / (M : ℂ) ^ 2) ^ triangular_number_frame_existence_vanishing_bounds g
      = 1 := by
    rw [div_pow, ← pow_mul]
    field_simp [Complex.two_pi_I_ne_zero]
  have key : algebraMap ℂ (mv_polynomial_over_mv g) ((M : ℂ) ^ (2 * triangular_number_frame_existence_vanishing_bounds g)) *
      algebraMap ℂ (mv_polynomial_over_mv g) ((2 * Real.pi * I) ^ triangular_number_frame_existence_vanishing_bounds g)⁻¹ *
      algebraMap ℂ (mv_polynomial_over_mv g) (2 * Real.pi * I / (M : ℂ) ^ 2) ^ triangular_number_frame_existence_vanishing_bounds g = 1 := by
    rw [← map_pow, ← map_mul, ← map_mul, hs, map_one]
  rw [frame_polynomial_gaussian_theta_transformations, residue_integral_transform, left_kernel_of_one_minus_eps, hn, hk]
  simp only [Algebra.smul_def]
  linear_combination (scalar_at_none g ^ (triangular_number_frame_existence_vanishing_bounds g + (2 * g + 3)) * (Matrix.of (frame_matrix_entry M f)).det) * key

theorem scaled_frame_is_in_lattice (hM : 0 < M) (f : Frame g M) :
    bounded_coefficient_representation_frame_existence_vanishing_bounds M (exponent_factor_b g) (factorial_power_bound_b g) (exponent_factor_c g) (((M : ℂ) ^ (2 * triangular_number_frame_existence_vanishing_bounds g)) • frame_polynomial_gaussian_theta_transformations M f) := by
  classical
  rw [frame_determinant_formula hM f]
  have hn := upper_triangle_cardinality_formula g
  have hE : ∀ s t, bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 (2 ^ g) 2 (frame_matrix_entry M f s t) := fun s t =>
    (multiset_product_is_integer_combination hM (extract_multiset_from_term t) (f s)).mono le_rfl (by cases t <;> simp [extract_multiset_from_term])
  have hP : ∀ σ : Equiv.Perm (extended_domain_as_option g), bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 ((2 ^ triangular_number_frame_existence_vanishing_bounds g * 2 ^ g) ^ (triangular_number_frame_existence_vanishing_bounds g + 1))
      ((triangular_number_frame_existence_vanishing_bounds g + 1) * (2 + triangular_number_frame_existence_vanishing_bounds g)) (∏ i, Matrix.of (frame_matrix_entry M f) (σ i) i) := fun σ => by
    have h := bound_predicate_finset_prod hM Finset.univ (fun _ => 0) (fun _ => 2 ^ g) (fun _ => 2)
      (fun i => Matrix.of (frame_matrix_entry M f) (σ i) i) fun i _ => hE _ _
    convert h using 2 <;> simp [Finset.card_univ, Fintype.card_option, hn]
  have hD : bounded_coefficient_representation_frame_existence_vanishing_bounds M 0 ((triangular_number_frame_existence_vanishing_bounds g + 1).factorial * (2 ^ triangular_number_frame_existence_vanishing_bounds g * 2 ^ g) ^ (triangular_number_frame_existence_vanishing_bounds g + 1))
      ((triangular_number_frame_existence_vanishing_bounds g + 1) * (2 + triangular_number_frame_existence_vanishing_bounds g)) (Matrix.of (frame_matrix_entry M f)).det := by
    rw [Matrix.det_apply]
    have h := bound_predicate_finset_sum Finset.univ (fun _ => (2 ^ triangular_number_frame_existence_vanishing_bounds g * 2 ^ g) ^ (triangular_number_frame_existence_vanishing_bounds g + 1))
      (fun σ : Equiv.Perm (extended_domain_as_option g) => Equiv.Perm.sign σ • ∏ i, Matrix.of (frame_matrix_entry M f) (σ i) i)
      fun σ _ => by
        rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
        simpa [Int.units_natAbs] using (hP σ).bound_predicate_smul (Equiv.Perm.sign σ : ℤ)
    convert h using 2
    simp [Finset.card_univ, Fintype.card_perm, Fintype.card_option, hn]
  have h := ((bound_predicate_generator (g := g) hM).pow hM (exponent_factor_b g)).mul hM hD
  rw [hn, show 1 * exponent_factor_b g + 0 = exponent_factor_b g by ring] at h
  refine h.mono ?_ ?_
  · have h1 : 2 ^ triangular_number_frame_existence_vanishing_bounds g * (2 ^ triangular_number_frame_existence_vanishing_bounds g * 1) ^ exponent_factor_b g *
        ((triangular_number_frame_existence_vanishing_bounds g + 1).factorial * (2 ^ triangular_number_frame_existence_vanishing_bounds g * 2 ^ g) ^ (triangular_number_frame_existence_vanishing_bounds g + 1)) =
        (triangular_number_frame_existence_vanishing_bounds g + 1).factorial * 2 ^ (triangular_number_frame_existence_vanishing_bounds g + triangular_number_frame_existence_vanishing_bounds g * exponent_factor_b g + (triangular_number_frame_existence_vanishing_bounds g + g) * (triangular_number_frame_existence_vanishing_bounds g + 1)) := by
      ring
    rw [h1, factorial_power_bound_b]
    gcongr
    nlinarith [Nat.zero_le (triangular_number_frame_existence_vanishing_bounds g * exponent_factor_b g), Nat.zero_le (g * exponent_factor_b g), Nat.zero_le (triangular_number_frame_existence_vanishing_bounds g * g),
      Nat.zero_le (triangular_number_frame_existence_vanishing_bounds g * triangular_number_frame_existence_vanishing_bounds g)]
  · rw [exponent_factor_c]
    nlinarith [Nat.zero_le (triangular_number_frame_existence_vanishing_bounds g * exponent_factor_b g), Nat.zero_le (triangular_number_frame_existence_vanishing_bounds g * triangular_number_frame_existence_vanishing_bounds g)]

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
