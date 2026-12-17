module
public import Proofs.sl2_modular_approximation
public import Proofs.weighted_prime_exception

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace matrix_null_vector_bounds

open Classical in
def onePoint_from_matrix {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) : OnePoint K :=
  if (g 0 0 : K) = 0 then OnePoint.infty else ((-(g 0 1 : K) / (g 0 0 : K) : K) : OnePoint K)

theorem matrix_to_one_point_is_null_vector {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) ℤ) :
    matrix_linear_form_apply g (matrix_step_filtration_foundations.scaled_y0 (onePoint_from_matrix (K := K) g)) = 0 := by
  unfold onePoint_from_matrix
  split_ifs with h
  · simp [matrix_step_filtration_foundations.scaled_y0, matrix_linear_form_apply, h]
  · simp only [matrix_step_filtration_foundations.scaled_y0, matrix_linear_form_apply]
    simp only [OnePoint.elim_some]
    field_simp
    ring

theorem determinant_of_common_null_vector {K : Type} [Field K] {g h : Matrix (Fin 2) (Fin 2) ℤ} {x : K × K}
    (hx : x ≠ 0) (hg : matrix_linear_form_apply g x = 0) (hh : matrix_linear_form_apply h x = 0) :
    ((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : K) = 0 := by
  unfold matrix_linear_form_apply at hg hh
  push_cast
  have h1 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.1 = 0 := by
    linear_combination (h 0 1 : K) * hg - (g 0 1 : K) * hh
  have h2 : ((g 0 0 : K) * h 0 1 - g 0 1 * h 0 0) * x.2 = 0 := by
    linear_combination (g 0 0 : K) * hh - (h 0 0 : K) * hg
  by_contra kernel_nonzero
  apply hx
  ext
  · exact (mul_eq_zero.1 h1).resolve_left kernel_nonzero
  · exact (mul_eq_zero.1 h2).resolve_left kernel_nonzero

theorem onePoint_from_matrix_injective {k : ℕ} {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ}
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) :
    Function.Injective fun v => onePoint_from_matrix (K := ℚ) (parameterized_level_map v) := by
  intro v w hvw
  by_contra kernel_nonzero
  apply hap kernel_nonzero
  have hw : matrix_linear_form_apply (parameterized_level_map w) (matrix_step_filtration_foundations.scaled_y0 (onePoint_from_matrix (K := ℚ) (parameterized_level_map v))) = 0 := by
    rw [show onePoint_from_matrix (K := ℚ) (parameterized_level_map v) = onePoint_from_matrix (parameterized_level_map w) from hvw]
    exact matrix_to_one_point_is_null_vector (parameterized_level_map w)
  exact_mod_cast determinant_of_common_null_vector (matrix_step_filtration_foundations.one_point_coord_nonzero _) (matrix_to_one_point_is_null_vector (parameterized_level_map v)) hw

theorem rat_nat_ceil_bound {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {z : M.F} {R : ℕ} (h : step_function_periodic_bounded z 1 R) :
    matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R :=
  ⟨fun a => by simpa using h.1 a, h.2.1, h.2.2 _ (by linarith)⟩

theorem implies_nonneg_matrix_null_vector_bounds {L : Type*} [valued_complete_lattice L] (hm : lift_sum_formula L = 1) {z : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h : step_function_threshold_probabilistic_independence_bounds z R) :
    0 ≤ R := by
  by_contra hR
  push Not at hR
  have e : (⊥ : L) = ⊤ := (h.2 (-R) (by linarith)).symm.trans h.1
  have boolean_component_weight := hm
  rw [lift_sum_formula, ← e, valued_complete_lattice.val_bot] at boolean_component_weight
  norm_num at boolean_component_weight

theorem coprimality_eventually_sieve_approximation_bounds_2_3 (ω : prime_weight_structure) {N : ℤ} (hN : N ≠ 0) :
    ω.weight_exception_sum_bound (Real.log |N| / ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ N := by
  classical
  have hsum : ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log |N| := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hpos : ∀ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), ((P : ℕ) : ℝ) ≠ 0 :=
      fun P _ => by exact_mod_cast P.2.ne_zero
    rw [← Real.log_prod hpos]
    have hdvd : (∏ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N), (P : ℕ)) ∣ N.natAbs := by
      have h_zero_locus_prop := Finset.prod_image (s := ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ N))
        (f := fun p : ℕ => p) (g := fun P : Nat.Primes => (P : ℕ)) (fun P _ Q _ h => Subtype.ext h)
      simp only at h_zero_locus_prop
      rw [← h_zero_locus_prop]
      refine Finset.prod_primes_dvd _ (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hp
        exact P.2.prime
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hp
        exact Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hN) hdvd
    apply Real.log_le_log
    · exact Finset.prod_pos fun P _ => by exact_mod_cast P.2.pos
    · have habs : ((N.natAbs : ℕ) : ℝ) = |(N : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
      rw [← habs]
      exact_mod_cast hle
  have key := ω.from_weighted_log_bound (fun P => if ((P : ℕ) : ℤ) ∣ N then (1 : ℝ) else 0)
    (fun P => by split_ifs <;> norm_num) one_pos hsum
  refine prime_weight_structure.weight_exception_sum_bound.mono ω key (by rw [one_mul]) fun P _ h => ?_
  intro hd
  simp [hd] at h

theorem ratio_bound_X_over_Lambda {S δ Λ X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (hX : X ≤ 10 ^ 5 * S ^ 7) : X / Λ ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h1 : X / Λ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 :=
    calc X / Λ ≤ 10 ^ 5 * S ^ 7 / Λ := by gcongr
      _ ≤ 10 ^ 5 * S ^ 7 / S ^ 20 := by gcongr
  have h_iterate_bound_11 : (3 * 10 ^ 5 : ℝ) ≤ S ^ 12 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 12)
  have h2 : 10 ^ 5 * S ^ 7 / S ^ 20 ≤ 1 / S / 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h_iterate_bound_11 (le_of_lt (pow_pos hS0 8))
    calc 10 ^ 5 * S ^ 7 * (S * 3) = 3 * 10 ^ 5 * S ^ 8 := by ring
      _ ≤ S ^ 12 * S ^ 8 := this
      _ = 1 * S ^ 20 := by ring
  linarith [div_le_div_of_nonneg_right hδ (by norm_num : (0 : ℝ) ≤ 3)]

theorem matrix_entry_abs_bound {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : matrix_max_abs_entry t ≤ H) (i j : Fin 2) :
    |(t i j : ℝ)| ≤ H := by
  have h1 : (t i j).natAbs ≤ matrix_max_abs_entry t := by
    unfold matrix_max_abs_entry
    exact Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  have h2 : |(t i j : ℝ)| = ((t i j).natAbs : ℝ) := by simp [Nat.cast_natAbs, Int.cast_abs]
  rw [h2]
  exact_mod_cast h1.trans h

theorem matrix_entry_log_bound {t : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (h : matrix_max_abs_entry t ≤ H) {i j : Fin 2}
    (kernel_nonzero : t i j ≠ 0) : Real.log |(t i j : ℝ)| ≤ Real.log H :=
  Real.log_le_log (abs_pos.2 (by exact_mod_cast kernel_nonzero)) (matrix_entry_abs_bound h i j)

theorem determinant_log_bound_matrix_null_vector_bounds {g h : Matrix (Fin 2) (Fin 2) ℤ} {H : ℕ} (hH : 1 ≤ H) (hg : matrix_max_abs_entry g ≤ H)
    (hh : matrix_max_abs_entry h ≤ H) (kernel_nonzero : g 0 0 * h 0 1 - g 0 1 * h 0 0 ≠ 0) :
    Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 1 + 2 * Real.log H := by
  have h_alg_indep_apply : (0 : ℝ) < H := by exact_mod_cast hH
  have hb : |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ 2 * (H : ℝ) ^ 2 := by
    push_cast
    have e1 := matrix_entry_abs_bound hg 0 0
    have e2 := matrix_entry_abs_bound hh 0 1
    have g_inverse_lipschitz := matrix_entry_abs_bound hg 0 1
    have eventually_property_c_at_top := matrix_entry_abs_bound hh 0 0
    calc |(g 0 0 : ℝ) * h 0 1 - g 0 1 * h 0 0| ≤ |(g 0 0 : ℝ) * h 0 1| + |(g 0 1 : ℝ) * h 0 0| :=
          abs_sub _ _
      _ = |(g 0 0 : ℝ)| * |(h 0 1 : ℝ)| + |(g 0 1 : ℝ)| * |(h 0 0 : ℝ)| := by rw [abs_mul, abs_mul]
      _ ≤ H * H + H * H := by gcongr
      _ = 2 * (H : ℝ) ^ 2 := by ring
  calc Real.log |((g 0 0 * h 0 1 - g 0 1 * h 0 0 : ℤ) : ℝ)| ≤ Real.log (2 * (H : ℝ) ^ 2) :=
        Real.log_le_log (abs_pos.2 (by exact_mod_cast kernel_nonzero)) hb
    _ = Real.log 2 + 2 * Real.log H := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ 1 + 2 * Real.log H := by linarith [Real.log_two_lt_d9]

theorem scaled_ratio_bound {S δ Λ k R X : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < k * R) (ha : k * R ≤ S) (hX : X ≤ 5000 * S ^ 3) :
    2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e : 2 * k * R * X / (δ ^ 2 / (4 * k * R) * Λ) = 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) / Λ := by
    field_simp
  rw [e]
  apply ratio_bound_X_over_Lambda hS hδ hΛ
  have h_basic_open : 1 ≤ S * δ := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have hc0 : 0 ≤ 4 * (k * R) / δ ^ 2 := by positivity
  have hc : 4 * (k * R) / δ ^ 2 ≤ 4 * S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ (S * δ) ^ 2 := one_le_pow₀ h_basic_open
    nlinarith
  have hb : 2 * (k * R) * X ≤ 10 ^ 4 * S ^ 4 := by
    have h1 : 2 * (k * R) * X ≤ 2 * (k * R) * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    have h2 : 2 * (k * R) * (5000 * S ^ 3) ≤ 2 * S * (5000 * S ^ 3) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  calc 2 * (k * R) * X * (4 * (k * R) / δ ^ 2) ≤ 10 ^ 4 * S ^ 4 * (4 * (k * R) / δ ^ 2) :=
        mul_le_mul_of_nonneg_right hb hc0
    _ ≤ 10 ^ 4 * S ^ 4 * (4 * S ^ 3) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 4 * 10 ^ 4 * S ^ 7 := by ring
    _ ≤ 10 ^ 5 * S ^ 7 := by nlinarith [pow_pos hS0 7]

end matrix_null_vector_bounds

end additive_combinatorics_sieve
