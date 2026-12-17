import Mathlib
import Proofs.ten_var_poly_valuation
import Proofs.place_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.adic_absolute_value_bounds

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

noncomputable section

lemma adic_absolute_value_bounded_by_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : w.valuation F x ≤ 1) : Core.adic_abv_on_spectrum w x ≤ 1 := by
  have h1 : Core.adic_abv_on_spectrum w x = (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w)
      (w.valuation F x) : ℝ) := rfl
  have h2 : (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x)) ≤ 1 := by
    have := (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal w)).monotone h
    simpa using this
  rw [h1]; exact_mod_cast h2

lemma core_map_mul {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.adic_abv_on_spectrum w (a * b) = Core.adic_abv_on_spectrum w a * Core.adic_abv_on_spectrum w b := AbsoluteValue.map_mul _ _ _

lemma core_map_pow {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.adic_abv_on_spectrum w (a ^ n) = Core.adic_abv_on_spectrum w a ^ n := AbsoluteValue.map_pow _ _ _

lemma adic_abs_polynomial_evaluation_bound {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
    (ξ : Fin 10 → F) (hξ : ∀ i, Core.adic_abv_on_spectrum w (ξ i) ≤ 1) (P : sc_extended_class) : Core.adic_abv_on_spectrum w (aeval ξ P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact HeightOneSpectrum.adicAbv_intCast_le_one F w a
  | add p q hp hq =>
    rw [map_add]
    exact (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, core_map_mul]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp (hξ i) (by positivity) zero_le_one
      _ = 1 := one_mul 1

lemma adic_abs_finite_sum_bound {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) {ι : Type}
    (s : Finset ι) (g : ι → F) (B : ℝ) (hB : 0 ≤ B) (hg : ∀ i ∈ s, Core.adic_abv_on_spectrum w (g i) ≤ B) :
    Core.adic_abv_on_spectrum w (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hg a (by simp)) ?_)
    exact ih (fun i hi => hg i (by simp [hi]))

lemma sum_log_valuations_bound {F : Type} [Field F] [NumberField F] (S' : Finset (FinitePlace F)) (n0 : ℤ)
    (quadratic_form_real_part_nonnegativity : n0 ≠ 0) :
    ∑ v ∈ S', Real.log (v (n0 : F))⁻¹ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := by
  classical
  have h_nonneg_cast : (n0 : F) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have hpos : ∀ v : FinitePlace F, 0 < v (n0 : F) := fun v => by
    have := v.pos_iff.mpr h_nonneg_cast; exact this
  have hle : ∀ v : FinitePlace F, 1 ≤ (v (n0 : F))⁻¹ := fun v =>
    (one_le_inv₀ (hpos v)).mpr (elliptic_torsion_conjecture.G.height_and_place_bounds.finite_place_int_le_one_height_and_place_bounds_3 v n0)
  set f : FinitePlace F → ℝ := fun v => if v ∈ S' then (v (n0 : F))⁻¹ else 1 with hf
  have bilinear_form_sub_left : Function.HasFiniteMulSupport (fun v : FinitePlace F => (v (n0 : F))⁻¹) :=
    (FinitePlace.hasFiniteMulSupport h_nonneg_cast).inv
  have h1 : ∏ᶠ v, f v ≤ ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ :=
    elliptic_torsion_conjecture.G.height_and_place_bounds.finsupp_prod_le_of_pointwise_le (fun v => by
      simp only [hf]; split_ifs
      · exact hle v
      · exact le_refl 1) (fun v => by
      simp only [hf]; split_ifs
      · exact le_refl _
      · exact hle v) bilinear_form_sub_left
  have h2 : ∏ᶠ v, f v = ∏ v ∈ S', (v (n0 : F))⁻¹ := by
    rw [finprod_eq_prod_of_mulSupport_subset f (s := S')]
    · exact Finset.prod_congr rfl (fun v boolean_component_weight => by simp [hf, boolean_component_weight])
    · intro v boolean_component_weight
      by_contra h
      rw [Finset.mem_coe] at h
      exact boolean_component_weight (by simp [hf, h])
  have h3 : ∏ᶠ v : FinitePlace F, (v (n0 : F))⁻¹ = |(n0 : ℝ)| ^ Module.finrank ℚ F := by
    rw [finprod_inv_distrib, elliptic_torsion_conjecture.G.height_and_place_bounds.product_finite_places_int n0 quadratic_form_real_part_nonnegativity, inv_inv]
  rw [← Real.log_prod (fun v _ => (inv_pos.mpr (hpos v)).ne'), ← Real.log_pow]
  apply Real.log_le_log (Finset.prod_pos (fun v _ => inv_pos.mpr (hpos v)))
  rw [← h2, ← h3]; exact h1

end

end elliptic_torsion_conjecture.X.adic_absolute_value_bounds

namespace elliptic_torsion_conjecture.X

open MvPolynomial NumberField IsDedekindDomain elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

theorem main_valuation_sum_bound : valuation_sum_bound_valuation_height_main := by
  intro F _ _ S ξ t N n0 quadratic_form_real_part_nonnegativity valuation_bound_submodule_2 hS
  classical
  have h_nonneg_cast : (n0 : F) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
  have key : ∀ w ∈ S, Core.adic_abv_on_spectrum w (n0 : F) ≤ Core.adic_abv_on_spectrum w t := by
    intro w hw
    obtain ⟨hξ, main_hypothesis_bundle_instance, aeval_cone_gen_resultant⟩ := hS w hw
    have neg_varpi_le_xi : ∀ i, Core.adic_abv_on_spectrum w (ξ i) ≤ 1 := fun i => adic_absolute_value_bounds.adic_absolute_value_bounded_by_one w _ (hξ i)
    have total_coeff_degree : (N.map (ev ξ)).natDegree < N.natDegree + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_map_le)
    rw [Polynomial.eval_eq_sum_range' total_coeff_degree, Finset.sum_range_succ'] at aeval_cone_gen_resultant
    set R := ∑ i ∈ Finset.range N.natDegree, (N.map (ev ξ)).coeff (i + 1) * t ^ (i + 1) with hR
    have hc0 : (N.map (ev ξ)).coeff 0 * t ^ 0 = (n0 : F) := by
      rw [Polynomial.coeff_map, valuation_bound_submodule_2, pow_zero, mul_one]
      simp [ev]
    rw [hc0] at aeval_cone_gen_resultant
    have h_eventually_bound : Core.adic_abv_on_spectrum w R ≤ Core.adic_abv_on_spectrum w t := by
      apply adic_absolute_value_bounds.adic_abs_finite_sum_bound w _ _ _ (by positivity)
      intro i _
      rw [adic_absolute_value_bounds.core_map_mul, adic_absolute_value_bounds.core_map_pow, Polynomial.coeff_map]
      have ha : Core.adic_abv_on_spectrum w (ev ξ (N.coeff (i + 1))) ≤ 1 := adic_absolute_value_bounds.adic_abs_polynomial_evaluation_bound w ξ neg_varpi_le_xi _
      have htp : Core.adic_abv_on_spectrum w t ^ (i + 1) ≤ Core.adic_abv_on_spectrum w t := by
        calc Core.adic_abv_on_spectrum w t ^ (i + 1) ≤ Core.adic_abv_on_spectrum w t ^ 1 :=
              pow_le_pow_of_le_one (by positivity) main_hypothesis_bundle_instance.le (by omega)
          _ = _ := pow_one _
      calc _ ≤ 1 * Core.adic_abv_on_spectrum w t := mul_le_mul ha htp (by positivity) zero_le_one
        _ = _ := one_mul _
    have he : (n0 : F) = (R + n0) + (-R) := by ring
    rw [he]
    refine (HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le aeval_cone_gen_resultant ?_)
    rw [AbsoluteValue.map_neg]; exact h_eventually_bound
  have step : ∀ w ∈ S, Real.log (Core.adic_abv_on_spectrum w t)⁻¹ ≤ Real.log (Core.adic_abv_on_spectrum w (n0 : F))⁻¹ := by
    intro w hw
    have hp : 0 < Core.adic_abv_on_spectrum w (n0 : F) := AbsoluteValue.pos _ h_nonneg_cast
    have := key w hw
    exact Real.log_le_log (inv_pos.mpr (hp.trans_le this)) (inv_anti₀ hp this)
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [← Finset.sum_div, div_le_iff₀ hd]
  calc ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w t)⁻¹ ≤ ∑ w ∈ S, Real.log (Core.adic_abv_on_spectrum w (n0 : F))⁻¹ :=
        Finset.sum_le_sum step
    _ = ∑ v ∈ S.map ⟨FinitePlace.mk, fun a b h => FinitePlace.mk_eq_iff.mp h⟩,
          Real.log (v (n0 : F))⁻¹ := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        show _ = Real.log ((FinitePlace.mk w) (n0 : F))⁻¹
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    _ ≤ (Module.finrank ℚ F : ℝ) * Real.log |(n0 : ℝ)| := adic_absolute_value_bounds.sum_log_valuations_bound _ n0 quadratic_form_real_part_nonnegativity
    _ = _ := mul_comm _ _

end elliptic_torsion_conjecture.X
