import Proofs.algebraic_height_house_bound_3
import Proofs.monomial_degree_bound

noncomputable section
namespace bounded_height_framework.F
open NumberField Module bounded_height_framework.height_bound_monomial_system

namespace house_function_and_height_multiplicativity
variable {F : Type} [Field F] [NumberField F]

theorem house_bound_by_sup_embeddings (x : F) (φ : F →+* ℂ) : ‖φ x‖ ≤ house x :=
  norm_le_pi_norm (canonicalEmbedding F x) φ

theorem house_le_of_uniform_bound (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem card_embeddings_eq_finrank : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F := AlgHom.card ℚ F ℂ

theorem norm_ge_one_for_nonzero_integer (x : 𝓞 F) (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  exact_mod_cast Int.one_le_abs h

theorem product_embeddings_norm_eq_norm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod]

theorem house_mul_le_add_house_function_and_height_multiplicativity (x y : 𝓞 F) : log_house (x * y) ≤ log_house x + log_house y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    refine house_le_of_uniform_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x * y : 𝓞 F) : F) = φ x * φ y := map_mul φ (x : F) y
    rw [this, norm_mul]
    exact mul_le_mul (house_bound_by_sup_embeddings _ φ) (house_bound_by_sup_embeddings _ φ) (norm_nonneg _) (norm_nonneg _)
  unfold log_house
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

theorem house_add_le_max_add_one (x y : 𝓞 F) : log_house (x + y) ≤ max (log_house x) (log_house y) + 1 := by
  have h : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
    refine house_le_of_uniform_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun φ => ?_
    have : φ ((x + y : 𝓞 F) : F) = φ x + φ y := map_add φ (x : F) y
    rw [this]
    exact (norm_add_le _ _).trans (add_le_add (house_bound_by_sup_embeddings _ φ) (house_bound_by_sup_embeddings _ φ))
  have hm : max 1 (house ((x + y : 𝓞 F) : F)) ≤
      2 * max (max 1 (house (x : F))) (max 1 (house (y : F))) := by
    have h1 := le_max_right (1:ℝ) (house (x : F))
    have h2 := le_max_right (1:ℝ) (house (y : F))
    have h0 := le_max_left (1:ℝ) (house (x : F))
    have h3 := le_max_left (max 1 (house (x : F))) (max 1 (house (y : F)))
    have h4 := le_max_right (max 1 (house (x : F))) (max 1 (house (y : F)))
    refine max_le ?_ ?_ <;> linarith
  have hpos : 0 < max (max 1 (house (x : F))) (max 1 (house (y : F))) := by positivity
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlm : Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) ≤ max (log_house x) (log_house y) := by
    rcases le_total (max 1 (house (x : F))) (max 1 (house (y : F))) with h' | h'
    · rw [max_eq_right h']; exact le_max_right _ _
    · rw [max_eq_left h']; exact le_max_left _ _
  calc log_house (x + y) ≤ Real.log (2 * max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_le_log (by positivity) hm
    _ = Real.log 2 + Real.log (max (max 1 (house (x : F))) (max 1 (house (y : F)))) :=
        Real.log_mul (by norm_num) hpos.ne'
    _ ≤ max (log_house x) (log_house y) + 1 := by linarith

theorem height_neg_eq_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : log_house (-x) = log_house x := by
  have : house ((-x : 𝓞 F) : F) = house (x : F) := by
    show ‖canonicalEmbedding F (-(x : F))‖ = ‖canonicalEmbedding F (x : F)‖
    rw [map_neg, norm_neg]
  unfold log_house
  rw [this]

theorem house_division_inequality (x y : 𝓞 F) (hy : y ≠ 0) :
    log_house x ≤ log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y := by
  classical
  have one_le_max_house : (1:ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  have hN := product_embeddings_norm_eq_norm y
  have hN1 := norm_ge_one_for_nonzero_integer y hy
  have hxy : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := rfl
  have key : ∀ φ : F →+* ℂ, ‖φ (x : F)‖ ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    intro φ
    let σ : F →ₐ[ℚ] ℂ := φ.toRatAlgHom
    have hs := Finset.mul_prod_erase (Finset.univ : Finset (F →ₐ[ℚ] ℂ)) (fun τ => ‖τ (y : F)‖)
      (Finset.mem_univ σ)
    have h_prod_bound : ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ ≤
        max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
      calc ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖
          ≤ ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, max 1 (house (y : F)) :=
            by gcongr with τ; exact (house_bound_by_sup_embeddings (y : F) τ.toRingHom).trans (le_max_right _ _)
        _ = max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ,
              card_embeddings_eq_finrank]
    have hP : 1 ≤ ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := by rw [hN]; exact hN1
    have hxy' : ‖σ (x : F)‖ * ‖σ (y : F)‖ ≤ max 1 (house ((x * y : 𝓞 F) : F)) := by
      rw [← norm_mul, ← map_mul, ← hxy]
      exact (house_bound_by_sup_embeddings _ σ.toRingHom).trans (le_max_right _ _)
    calc ‖φ (x : F)‖ = ‖σ (x : F)‖ := rfl
      _ ≤ ‖σ (x : F)‖ * ∏ τ : F →ₐ[ℚ] ℂ, ‖τ (y : F)‖ := le_mul_of_one_le_right (norm_nonneg _) hP
      _ = ‖σ (x : F)‖ * ‖σ (y : F)‖ * ∏ τ ∈ (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).erase σ, ‖τ (y : F)‖ := by
          rw [mul_assoc, hs]
      _ ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
          mul_le_mul hxy' h_prod_bound (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hB : 0 ≤ max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) := by
    positivity
  have hx : max 1 (house (x : F)) ≤
      max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1) :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ one_le_max_house)) (house_le_of_uniform_bound _ hB key)
  have moller_column_decomposition : 1 ≤ finrank ℚ F := Module.finrank_pos
  calc log_house x ≤ Real.log (max 1 (house ((x * y : 𝓞 F) : F)) * max 1 (house (y : F)) ^ (finrank ℚ F - 1)) :=
        Real.log_le_log (by positivity) hx
    _ = log_house (x * y) + ((finrank ℚ F : ℝ) - 1) * log_house y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_sub moller_column_decomposition, Nat.cast_one]
        rfl

theorem height_bounded_by_degree_and_log (x : 𝓞 F) (hx : x ≠ 0) : 0 ≤ log_abs_norm_algebraic_height_and_house_bound x ∧ log_abs_norm_algebraic_height_and_house_bound x ≤ finrank ℚ F * log_house x := by
  have h1 := norm_ge_one_for_nonzero_integer x hx
  refine ⟨Real.log_nonneg h1, le_trans ?_ (norm_le_finrank_mul_height x)⟩
  unfold log_abs_norm_algebraic_height_and_house_bound negation_vector
  exact Real.log_le_log (lt_of_lt_of_le one_pos h1) (le_max_right _ _)

theorem height_multiplicative_house_function_and_height_multiplicativity (x y : 𝓞 F) (hx : x ≠ 0) (hy : y ≠ 0) : log_abs_norm_algebraic_height_and_house_bound (x * y) = log_abs_norm_algebraic_height_and_house_bound x + log_abs_norm_algebraic_height_and_house_bound y := by
  have h1 := norm_ge_one_for_nonzero_integer x hx
  have h2 := norm_ge_one_for_nonzero_integer y hy
  unfold log_abs_norm_algebraic_height_and_house_bound
  rw [map_mul, Int.cast_mul, abs_mul,
    Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos h1)) (ne_of_gt (lt_of_lt_of_le one_pos h2))]

theorem height_int_eq_abs (n : ℤ) : log_house (n : 𝓞 F) = negation_vector n := by
  have hφ : ∀ φ : F →+* ℂ, φ (((n : 𝓞 F)) : F) = (n : ℂ) := fun φ => by simp
  have hle' : house (((n : 𝓞 F)) : F) ≤ |(n : ℝ)| :=
    house_le_of_uniform_bound _ (abs_nonneg _) fun φ => by rw [hφ, Complex.norm_intCast]
  have kernel_nonzero : Nonempty (F →ₐ[ℚ] ℂ) := by
    rw [← Fintype.card_pos_iff, card_embeddings_eq_finrank]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := kernel_nonzero
  have independent_on_Z : |(n : ℝ)| ≤ house (((n : 𝓞 F)) : F) := by
    have := house_bound_by_sup_embeddings (((n : 𝓞 F)) : F) σ.toRingHom
    rwa [hφ, Complex.norm_intCast] at this
  unfold log_house negation_vector
  rw [le_antisymm hle' independent_on_Z]

theorem height_of_integer_house_function_and_height_multiplicativity (n : ℤ) : log_abs_norm_algebraic_height_and_house_bound (n : 𝓞 F) = finrank ℚ F * Real.log |(n : ℝ)| := by
  unfold log_abs_norm_algebraic_height_and_house_bound
  rw [← eq_intCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap, RingOfIntegers.rank,
    Int.cast_pow, abs_pow, Real.log_pow]

end house_function_and_height_multiplicativity

theorem integral_element_height_axioms_hold : height_axiom_system_algebraic_height_and_house_bound := by
  intro F _ _ x y
  exact ⟨house_function_and_height_multiplicativity.house_mul_le_add_house_function_and_height_multiplicativity x y, house_function_and_height_multiplicativity.house_add_le_max_add_one x y, house_function_and_height_multiplicativity.height_neg_eq_height_bounds_and_polynomial_evaluation x, height_nonneg_height_bounds_and_polynomial_evaluation x,
    fun hy => house_function_and_height_multiplicativity.house_division_inequality x y hy, fun hx => house_function_and_height_multiplicativity.height_bounded_by_degree_and_log x hx,
    fun hx hy => house_function_and_height_multiplicativity.height_multiplicative_house_function_and_height_multiplicativity x y hx hy,
    fun n => ⟨house_function_and_height_multiplicativity.height_int_eq_abs n, house_function_and_height_multiplicativity.height_of_integer_house_function_and_height_multiplicativity n⟩⟩

end bounded_height_framework.F
