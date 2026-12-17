import Proofs.minkowski_height_bounds
import Proofs.log_height_subadditive
import Proofs.house_bound_embeddings

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
open NumberField Module bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)
open scoped nonZeroDivisors

namespace infinite_place_height_bounds
variable {F : Type} [Field F] [NumberField F]

theorem height_bound_from_infinite_places (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    log_house x ≤ Real.log B := by
  have hh : house (x : F) ≤ B := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  exact Real.log_le_log (by positivity) (max_le hB hh)

theorem infinite_place_bound_by_mahler_measure (w : InfinitePlace F) (x : 𝓞 F) : w (x : F) ≤ Real.exp (log_house x) := by
  rw [log_house, Real.exp_log (by positivity), ← InfinitePlace.norm_embedding_eq]
  exact (bounded_height_framework.F.house_function_and_height_multiplicativity.house_bound_by_sup_embeddings _ _).trans (le_max_right _ _)

theorem abs_norm_bound_from_infinite_places_infinite_place_height_bounds_3 (x : 𝓞 F) {B : ℝ} (h : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ B ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  have h1 : (((Algebra.norm ℤ x : ℤ) : ℚ)) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← h1, Rat.cast_abs, Rat.cast_intCast]
  rw [h3, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ =>
      pow_le_pow_left₀ (by positivity) (h w) _

theorem place_approximation_exp_bound (hB : number_field_ideal_element_bound) (hC : basic_bounds_conjunction) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
        (∀ w : InfinitePlace F, 1 ≤ w (u : F)) ∧
      log_house u ≤ minkowski_log_constant F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * minkowski_log_constant F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ approximation_constant F := (hC F).2.1
  have h_jacobian_bound : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_jacobian_bound
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_jacobian_bound
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_t_def_2
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have height_eq_one_when_in_ring : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_v_exists, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
          htd]; simp)
  obtain ⟨u, h_u, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_v_exists
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have bound_monotone_exponent : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * approximation_constant F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * approximation_constant F * t := by nlinarith
  have h_constants_bound : Real.log (3 * approximation_constant F * t) =
      minkowski_log_constant F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_t_def_2, Real.log_rpow hN, minkowski_log_constant]
    ring
  have homogeneous_submodule_as_span : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_u
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 homogeneous_submodule_as_span
  have select_local_pick_structure : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact select_local_pick_structure (by rw [hm, Ideal.mul_bot])
  have mem_adjoin_inverse_eval : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, hw1, h_constants_bound ▸ height_bound_from_infinite_places u hB1 bound_monotone_exponent, mem_adjoin_inverse_eval, ?_⟩
  have hnorm := abs_norm_bound_from_infinite_places_infinite_place_height_bounds_3 u bound_monotone_exponent
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * approximation_constant F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * approximation_constant F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 mem_adjoin_inverse_eval) hm'
    _ = finrank ℚ F * minkowski_log_constant F := by rw [Real.log_pow, minkowski_log_constant]

omit [NumberField F] in
theorem product_of_units_infinite_place_bound {ι : Type} [Fintype ι] (w : InfinitePlace F) (u : ι → 𝓞 F) (k : ι → ℕ)
    (h : ∀ j, 1 ≤ w (u j : F)) : 1 ≤ w ((∏ j, u j ^ k j : 𝓞 F) : F) := by
  push_cast
  rw [map_prod]
  exact Finset.one_le_prod₀ fun j _ => by rw [map_pow]; exact one_le_pow₀ (h j)

end infinite_place_height_bounds

open infinite_place_height_bounds in
theorem main_theorem_implication_diophantine_approximation_minkowski : number_field_ideal_element_bound → bounded_height_framework.F.ideal_factorization_bound_algebraic_height_and_house_bound → basic_bounds_conjunction → height_log_norm_formula →
    infinite_place_height_bounds := by
  intro hB hS hC hL F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hℓ : 0 ≤ minkowski_log_constant F := Real.log_nonneg (by linarith [(hC F).2.1])
  have hyb : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  obtain ⟨U, hdvd, hineq⟩ := hS F r hr _ hyb
  have hex : ∀ j, 1 ≤ ex r j := fun j => (entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds.ex_bounds_prime_factorization_radical_bounds_2 (by omega) j).1
  have hU : ∀ j, U j ≠ ⊥ := by
    intro j hj
    apply hyb
    have h : U j ^ ex r j ∣ Ideal.span {y} :=
      (Finset.dvd_prod_of_mem (fun i => U i ^ ex r i) (Finset.mem_univ j)).trans hdvd
    rw [hj, ← Ideal.zero_eq_bot, zero_pow (by have := hex j; omega), zero_dvd_iff] at h
    rw [h, Ideal.zero_eq_bot]
  have u_pos_at_places : ∀ j, 0 < Ideal.absNorm (U j) := fun j =>
    Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hU j)
  have h_measure_bound_4 : ∀ j, 0 ≤ Real.log (Ideal.absNorm (U j) : ℝ) := fun j =>
    Real.log_nonneg (Nat.one_le_cast.2 (u_pos_at_places j))
  choose u m hu0 hum hw1 hlh hm0 h_half_dim using fun j => place_approximation_exp_bound hB hC (U j) (hU j)
  have ih_result_2 : Real.log (Ideal.absNorm (Ideal.span {y}) : ℝ) = finrank ℚ F * normalized_norm y := by
    rw [← bounded_height_framework.F.log_abs_norm_equals_log_span_norm]
    exact (hL F y y hy hy).2.2.2.2
  have is_integral_y : ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ) ≤ finrank ℚ F * normalized_norm y := by
    have hpos : 0 < Ideal.absNorm (Ideal.span {y}) :=
      Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
    have hle : Ideal.absNorm (∏ j, U j ^ ex r j) ≤ Ideal.absNorm (Ideal.span {y}) :=
      Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hdvd)
    have hc : (Ideal.absNorm (∏ j, U j ^ ex r j) : ℝ) = ∏ j,
        (Ideal.absNorm (U j) : ℝ) ^ ex r j := by
      rw [map_prod]; simp only [map_pow]; push_cast; rfl
    have hp : (0 : ℝ) < ∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j :=
      Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.2 (u_pos_at_places j)) _
    rw [← ih_result_2]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)
        = Real.log (∏ j, (Ideal.absNorm (U j) : ℝ) ^ ex r j) := by
          rw [Real.log_prod (fun j _ => (pow_pos (Nat.cast_pos.2 (u_pos_at_places j)) _).ne')]
          simp only [Real.log_pow]
      _ ≤ _ := Real.log_le_log hp (by rw [← hc]; exact_mod_cast hle)
  have hsum : ((∑ j, ex r j : ℕ) : ℝ) ≤ (r : ℝ) ^ 4 := by exact_mod_cast bounded_height_framework.F.ex_sum_bounded_by_r_pow_four hr
  set m' : Ideal (𝓞 F) := ∏ j, m j ^ ex r j with ideal_def
  have h_abs_norm_pos : 0 < Ideal.absNorm m' := by
    rw [ideal_def, map_prod]
    exact Finset.prod_pos fun j _ => by rw [map_pow]; exact pow_pos (hm0 j) _
  have h_ne_bot : m' ≠ ⊥ := by rw [ne_eq, ← Ideal.absNorm_eq_zero_iff]; omega
  have h_log_absnorm_bound : Real.log (Ideal.absNorm m' : ℝ) ≤ (r : ℝ) ^ 4 * (finrank ℚ F * minkowski_log_constant F) := by
    have nonvanishing_log_representation : Real.log (Ideal.absNorm m' : ℝ) = ∑ j,
        (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ) := by
      rw [ideal_def, map_prod]
      push_cast
      rw [Real.log_prod (fun j _ => by rw [map_pow]; exact_mod_cast (pow_pos (hm0 j) _).ne')]
      simp only [map_pow, Nat.cast_pow, Real.log_pow]
    rw [nonvanishing_log_representation]
    calc ∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (m j) : ℝ)
        ≤ ∑ j, (ex r j : ℝ) * (finrank ℚ F * minkowski_log_constant F) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h_half_dim j) (Nat.cast_nonneg _)
      _ = ((∑ j, ex r j : ℕ) : ℝ) * (finrank ℚ F * minkowski_log_constant F) := by push_cast; rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg hd.le hℓ)
  obtain ⟨n₀, mm, quadratic_form_real_part_nonnegativity, nonzero_mul_height_bound, -, h_height_bound_2, -, -⟩ := place_approximation_exp_bound hB hC m' h_ne_bot
  have log_house_bound_4 : log_house n₀ ≤ ((r : ℝ) ^ 4 + 1) * minkowski_log_constant F := by
    have : Real.log (Ideal.absNorm m' : ℝ) / finrank ℚ F ≤ (r : ℝ) ^ 4 * minkowski_log_constant F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  have h_deformation : Ideal.span {∏ j, u j ^ ex r j} = (∏ j, U j ^ ex r j) * m' := by
    rw [← Ideal.prod_span_singleton, ideal_def, ← Finset.prod_mul_distrib]
    simp only [← Ideal.span_singleton_pow, hum, mul_pow]
  have h_extra_22 : (∏ j, u j ^ ex r j) ∣ n₀ * y := by
    rw [← Ideal.span_singleton_dvd_span_singleton_iff_dvd, h_deformation,
        ← Ideal.span_singleton_mul_span_singleton,
      mul_comm (Ideal.span {n₀})]
    exact mul_dvd_mul hdvd (by rw [nonzero_mul_height_bound]; exact dvd_mul_right _ _)
  obtain ⟨y', hy'⟩ := h_extra_22
  have hwy' : ∀ w : InfinitePlace F, w (y' : F) ≤ Real.exp (log_house n₀) * Real.exp (log_house y) := by
    intro w
    have hP := product_of_units_infinite_place_bound w u (fun j => ex r j) fun j => hw1 j w
    have he : w (n₀ : F) * w (y : F) = w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := by
      calc w (n₀ : F) * w (y : F) = w ((n₀ * y : 𝓞 F) : F) := by rw [← map_mul w]; rfl
        _ = w (((∏ j, u j ^ ex r j) * y' : 𝓞 F) : F) := by rw [hy']
        _ = _ := by rw [← map_mul w]; rfl
    have hy0 : 0 ≤ w (y' : F) := apply_nonneg w _
    calc w (y' : F) ≤ w ((∏ j, u j ^ ex r j : 𝓞 F) : F) * w (y' : F) := le_mul_of_one_le_left hy0 hP
      _ = w (n₀ : F) * w (y : F) := he.symm
      _ ≤ _ := mul_le_mul (infinite_place_bound_by_mahler_measure w n₀) (infinite_place_bound_by_mahler_measure w y) (apply_nonneg w _)
          (Real.exp_pos _).le
  have log_house_bound_3 : log_house y' ≤ log_house n₀ + log_house y := by
    have h := height_bound_from_infinite_places y' (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp (bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 F n₀ 0).2.2.2.1)
          (Real.one_le_exp (bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 F y 0).2.2.2.1)) hwy'
    rwa [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  have hUy : ∀ j, Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F ≤ normalized_norm y := by
    intro j
    rw [div_le_iff₀ hd, mul_comm]
    refine le_trans ?_ is_integral_y
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (h_measure_bound_4 i))
        (Finset.mem_univ j))
    exact le_mul_of_one_le_left (h_measure_bound_4 j) (Nat.one_le_cast.2 (hex j))
  have psi_zero_eq : (∏ j, u j ^ (ex r j - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hu0 j)
  refine ⟨u, n₀, y', quadratic_form_real_part_nonnegativity, hu0, hy', log_house_bound_4, ?_, fun j => (hlh j).trans (by linarith [hUy j]), ?_, ?_,
      fun w j => hw1 j w⟩
  · linarith [(bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 F y 0).2.2.2.1]
  · refine (bounded_height_framework.F.log_height_product_subadditive bounded_height_framework.F.height_axioms_prop_algebraic_height_and_house_bound_2 Finset.univ u (fun j => ex r j - 1)).trans ?_
    have hj : ∀ j, ((ex r j - 1 : ℕ) : ℝ) * log_house (u j) ≤
        (ex r j : ℝ) * minkowski_log_constant F + (ex r j : ℝ) * Real.log
            (Ideal.absNorm (U j) : ℝ) / finrank ℚ F := by
      intro j
      have hb : 0 ≤ minkowski_log_constant F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F :=
        add_nonneg hℓ (div_nonneg (h_measure_bound_4 j) hd.le)
      have hk : ((ex r j - 1 : ℕ) : ℝ) ≤ ex r j := by exact_mod_cast Nat.sub_le _ _
      calc ((ex r j - 1 : ℕ) : ℝ) * log_house (u j)
          ≤ ((ex r j - 1 : ℕ) : ℝ) * (minkowski_log_constant F + Real.log
              (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_left (hlh j) (Nat.cast_nonneg _)
        _ ≤ (ex r j : ℝ) * (minkowski_log_constant F + Real.log (Ideal.absNorm (U j) : ℝ) / finrank ℚ F) :=
            mul_le_mul_of_nonneg_right hk hb
        _ = _ := by ring
    refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    have h1 : (∑ j, (ex r j : ℝ)) * minkowski_log_constant F ≤ (r : ℝ) ^ 4 * minkowski_log_constant F :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) hℓ
    have h2 : (∑ j, (ex r j : ℝ) * Real.log (Ideal.absNorm (U j) : ℝ)) / finrank ℚ F ≤
        normalized_norm y := by
      rw [div_le_iff₀ hd, mul_comm]; exact is_integral_y
    linarith
  · have hF : bounded_height_framework.F.normalized_norm (∏ j, u j ^ (ex r j - 1)) =
        finrank ℚ F * normalized_norm (∏ j, u j ^ (ex r j - 1)) :=
      (hL F _ _ psi_zero_eq psi_zero_eq).2.2.2.2
    have hG : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) ≤
        bounded_height_framework.F.normalized_norm (∏ j, u j ^ (ex r j - 1)) := by
      rw [bounded_height_framework.F.log_ideal_norm_product u (fun j => ex r j - 1) hu0]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_sub (hex j), Nat.cast_one]
      have hm1 : 0 ≤ Real.log (Ideal.absNorm (m j) : ℝ) :=
          Real.log_nonneg (Nat.one_le_cast.2 (hm0 j))
      have he1 : (1 : ℝ) ≤ ex r j := Nat.one_le_cast.2 (hex j)
      have hlu : Real.log (Ideal.absNorm (U j) : ℝ) ≤ bounded_height_framework.F.normalized_norm (u j) := by
        rw [bounded_height_framework.F.log_abs_norm_equals_log_span_norm, hum j, map_mul, Nat.cast_mul,
          Real.log_mul (Nat.cast_pos.2 (u_pos_at_places j)).ne' (Nat.cast_pos.2 (hm0 j)).ne']
        linarith
      exact mul_le_mul_of_nonneg_left hlu (by linarith)
    have key := hineq.trans (hG.trans hF.le)
    rw [ih_result_2] at key
    have e : (1 - 2 / (r : ℝ)) * normalized_norm y - bounded_height_framework.F.ideal_log_norm_sum (Ideal.span {y}) / finrank ℚ F =
        ((1 - 2 / (r : ℝ)) * (finrank ℚ F * normalized_norm y) - bounded_height_framework.F.ideal_log_norm_sum (Ideal.span {y})) / finrank
            ℚ F := by
      field_simp
    rw [e, div_le_iff₀ hd]
    linarith

end bounded_height_framework.algebraic_number_theory_minkowski.witt_vector_height_bounds.matrix_step_function_data_structure
