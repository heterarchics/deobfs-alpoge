module
public import Proofs.diophantine_approx_bound_3

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.height_bound_specialization.rational_function_pair_instance
open NumberField Height Polynomial Module

variable {F : Type} [Field F] [NumberField F]

theorem integral_element_bounded_at_finite_place {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

theorem log_height_bound_by_degree_rational_function_pair_instance {z : F} (hz : IsIntegral ℤ z) {B : ℝ} (hB : 1 ≤ B)
    (fatou_component : ∀ v : InfinitePlace F, v z ≤ B) : logHeight₁ z ≤ finrank ℚ F * Real.log B := by
  have house_one_le_one_house_function_and_theta_polynomials : ∀ w : FinitePlace F, max (w z) 1 = 1 := fun w => max_eq_right (integral_element_bounded_at_finite_place hz w)
  have hfin : (∏ᶠ w : FinitePlace F, max (w z) 1) = 1 := by simp only [house_one_le_one_house_function_and_theta_polynomials, finprod_one]
  have gauss_theta_result : (∏ v : InfinitePlace F, max (v z) 1 ^ v.mult) ≤ B ^ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    gcongr with v
    exact max_le (fatou_component v) hB
  have hpos : 0 < ∏ v : InfinitePlace F, max (v z) 1 ^ v.mult :=
    Finset.prod_pos (fun v _ => pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _)
  show Real.log (mulHeight₁ z) ≤ _
  rw [NumberField.mulHeight₁_eq, hfin, mul_one, ← Real.log_pow]
  exact Real.log_le_log hpos gauss_theta_result

theorem height_bound_for_roots_of_polynomial {h : ℚ[X]} (hh : h ≠ 0) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : F), aeval x h = 0 → diophantine_approximation_height_bounds.ht x ≤ B := by
  classical
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) h with min_fac_def
  have hp : p ≠ 0 := by
    rw [min_fac_def, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hh
  set a : ℤ := p.leadingCoeff with a_norm_sq
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp
  set q : ℤ[X] := p.integralNormalization with h_def_q
  have hq : q.Monic := monic_integralNormalization hp
  set k_sq_plus_k_hilbert_nullstellensatz_core : ℂ[X] := q.map (algebraMap ℤ ℂ) with k_poly_def
  have h_smooth_bound : k_sq_plus_k_hilbert_nullstellensatz_core ≠ 0 := (hq.map _).ne_zero
  refine ⟨Real.log (max |(a : ℝ)| 1) + Real.log (max (k_sq_plus_k_hilbert_nullstellensatz_core.cauchyBound : ℝ) 1), ?_⟩
  intro F _ _ x hx
  have hxp : aeval x p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ h hx
  set y : F := algebraMap ℤ F a * x with h_y_def_5
  have fr_implies_property : aeval y q = 0 :=
    integralNormalization_aeval_eq_zero hxp (fun n hn => by simpa using hn)
  have h_decomp_2 : IsIntegral ℤ y := ⟨q, hq, by rwa [← aeval_def]⟩
  have hy : ∀ v : InfinitePlace F, v y ≤ max (k_sq_plus_k_hilbert_nullstellensatz_core.cauchyBound : ℝ) 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    have he : eval (v.embedding y) k_sq_plus_k_hilbert_nullstellensatz_core = v.embedding (aeval y q) := by
      rw [k_poly_def, eval_map, aeval_def, hom_eval₂,
        RingHom.ext_int (v.embedding.comp (algebraMap ℤ F)) (algebraMap ℤ ℂ)]
    have bounded_integral_power_and_root : k_sq_plus_k_hilbert_nullstellensatz_core.IsRoot (v.embedding y) := by
      show eval _ k_sq_plus_k_hilbert_nullstellensatz_core = 0
      rw [he, fr_implies_property, map_zero]
    have hlt := Polynomial.IsRoot.norm_lt_cauchyBound h_smooth_bound bounded_integral_power_and_root
    have hlt' : ‖v.embedding y‖ < (k_sq_plus_k_hilbert_nullstellensatz_core.cauchyBound : ℝ) := by exact_mod_cast hlt
    exact hlt'.le.trans (le_max_left _ _)
  have h_is_integral_23 : IsIntegral ℤ (algebraMap ℤ F a) := isIntegral_algebraMap
  have hav : ∀ v : InfinitePlace F, v (algebraMap ℤ F a) ≤ max |(a : ℝ)| 1 := by
    intro v
    rw [← InfinitePlace.norm_embedding_eq]
    simp
  have ha' : algebraMap ℤ F a ≠ 0 := by simpa using ha
  have h_x_eq_inv_mul_y : x = (algebraMap ℤ F a)⁻¹ * y := by
    rw [h_y_def_5, inv_mul_cancel_left₀ ha']
  have h1 := log_height_bound_by_degree_rational_function_pair_instance h_decomp_2 (le_max_right _ _) hy
  have h2 := log_height_bound_by_degree_rational_function_pair_instance h_is_integral_23 (le_max_right _ _) hav
  have h3 : logHeight₁ x ≤ logHeight₁ (algebraMap ℤ F a)⁻¹ + logHeight₁ y := by
    rw [h_x_eq_inv_mul_y]
    exact logHeight₁_mul_le _ _
  rw [logHeight₁_inv] at h3
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold diophantine_approximation_height_bounds.ht
  rw [div_le_iff₀ hd]
  calc logHeight₁ x ≤ _ := h3
    _ ≤ finrank ℚ F * Real.log (max |(a : ℝ)| 1) + finrank ℚ F * Real.log (max (k_sq_plus_k_hilbert_nullstellensatz_core.cauchyBound : ℝ) 1) :=
        add_le_add h2 h1
    _ = _ := by ring

end bounded_height_framework.V.height_bound_specialization.rational_function_pair_instance
