import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem opaque_prop_chain_2_theorem : weight_set_to_generic_point_implication := by
  intro hO hS L Ω K _ _ _ _ _ t x ht hx B hB P h_closed_ball_prop hfP
  have := hx.closed
  obtain ⟨⟨o, -⟩, -⟩ := hO 1
  let e := Pi.basisFun K (Fin 1)
  let G : Finset (Fin 1 → K) := Finset.univ.biUnion fun i => (1 : Finset K).image (· • e i)
  have hch : chain_of_boxes L Ω o G e (fun _ => norm_of_finset K (1 : Finset K)) :=
    basis_construction_alg_closed (L := L) (Ω := Ω) o e (fun _ => 1) (fun _ => finset_one_satisfies_predicate)
  have hs1 : equivalent_characters L Ω (norm_of_finset K (1 : Finset K)) 0 := fun V _ => by rw [valuation_of_integral_closure_trivial, divisor_valuation_zero]
  have h1 : ∀ E, B (norm_of_finset K (1 : Finset K)) E = 0 := fun E => by
    rw [hB.symm, linear_constraints.right hB hs1.valuation_eventually_max E, map_zero]
  set N := norm_of_finset K (1 : Finset K) + P with hN
  have hfN : B (ef K t) N = B (ef K t) P := by
    rw [hN, map_add, hB.symm (ef K t), h1, zero_add]
  have hNN : B N N = B P P := by
    rw [hN, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h1, hB.symm P, h1]; ring
  have hmono : ∀ m : ℕ, mono (fun _ : Fin 1 => N) (Finsupp.single 0 m) = (m : ℚ) • N := fun m => by
    simp [mono]
  obtain ⟨C, hC⟩ := hS L Ω K t x ht hx B hB (Fin 1 → K) (Fin 1) o G e _ hch ⟨0⟩ P
  obtain ⟨m, hm⟩ := exists_nat_gt (|C| / B (ef K t) P + 2 * |C| / B P P + 1)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 ≤ |C| / B (ef K t) P := div_nonneg (abs_nonneg _) hfP.le
    have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_closed_ball_prop.le
    linarith
  have monomial_in_a : |C| < m * B (ef K t) P := by
    have : |C| / B (ef K t) P < m := by
      have : 0 ≤ 2 * |C| / B P P := div_nonneg (by positivity) h_closed_ball_prop.le
      linarith
    rwa [div_lt_iff₀ hfP] at this
  have h_abs_m_bound : 2 * |C| < m * B P P := by
    have : 2 * |C| / B P P < m := by
      have : 0 ≤ |C| / B (ef K t) P := div_nonneg (abs_nonneg _) hfP.le
      linarith
    rwa [div_lt_iff₀ h_closed_ball_prop] at this
  have ideal_restriction_norm_bound : genus_bound_with_ratios o m {Finsupp.single (0 : Fin 1) m} := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    refine ⟨by simp, fun β hβ _ => ?_⟩
    rw [Finset.mem_singleton]
    refine Finsupp.ext fun i => ?_
    rw [Fin.fin_one_eq_zero i]
    simpa [Fin.sum_univ_one] using hβ
  have hmo : ∀ α ∈ ({Finsupp.single (0 : Fin 1) m} : Finset (Fin 1 →₀ ℕ)),
      mono (fun i => norm_of_finset K (1 : Finset K) + P) α = (m : ℚ) • N := by
    intro α hα
    rw [Finset.mem_singleton] at hα
    subst hα
    exact hmono m
  obtain ⟨φ, hφ, hsym⟩ := hC m _ ideal_restriction_norm_bound (fun α hα => by
      rw [hmo α hα, map_smul, Rat.smul_def, hfN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C]) (by
      rw [Finset.sum_congr rfl fun α hα => by rw [hmo α hα], Finset.sum_singleton, Finset.card_singleton]
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def, hNN]
      have := le_abs_self C
      push_cast
      nlinarith [abs_nonneg C])
  have hG : (G : Set (Fin 1 → K)) = {e 0} := by
    ext w
    simp [G]
  have h_set_eq_singleton : (valuation_eventually_max e '' (G : Set (Fin 1 → K))) ^ m = {X 0 ^ m} := by
    rw [hG, Set.image_singleton, Set.singleton_pow]
    simp [valuation_eventually_max, e]
  have homogeneous_submodule_as_span := basis_image_in_span (hsym ⊤ over_top_valuation_subring)
  rw [h_set_eq_singleton, Submodule.mem_span_singleton] at homogeneous_submodule_as_span
  obtain ⟨a, ha⟩ := homogeneous_submodule_as_span
  have ha0 : a ≠ 0 := by rintro rfl; exact hφ (by rw [← ha, zero_smul])
  have co_intertwining : φ.coeff (Finsupp.single 0 m) = a := by
    rw [← ha, coeff_smul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
  have hE : algebraic_independence_bounding L Ω ((m : ℚ) • P) := by
    refine bounded_iff_exists_valuation_bound.mpr ⟨a, ha0, fun V hV => ?_⟩
    have h2 := mem_sub_map (lcoeff K (Finsupp.single (0 : Fin 1) m)) (hsym V hV)
    rw [h_set_eq_singleton, Set.image_singleton] at h2
    have h3 : lcoeff K (Finsupp.single (0 : Fin 1) m) (X 0 ^ m) = 1 := by
      rw [lcoeff_apply, X_pow_eq_monomial, coeff_monomial, if_pos rfl]
    rw [h3] at h2
    have h4 := valuation_coefficient_bound_valuation_module_main_theorems (S := {1}) (γ' := 1) (fun s hs => by rw [Set.mem_singleton_iff.mp hs, map_one]) h2
    rwa [lcoeff_apply, co_intertwining, mul_one] at h4
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this.ne'
  have := bounded_nsmul_valuation_module_main_theorems (q := 1 / (m : ℚ)) (by positivity) hE
  rwa [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul] at this

end bounded_height_framework.scheme_height_bounds.integral_element_structure
