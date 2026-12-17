import Mathlib
import Proofs.hecke_zero_set_factorization
import Proofs.discriminant_cusp_form
import Proofs.weierstrass_j_invariant_lattice
import Proofs.modular_form_representation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.C

open Polynomial UpperHalfPlane

noncomputable section

namespace adic_approximation_ratios

theorem special_linear_group_2Z_countable : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Function.Injective.countable
    (f := fun (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) => (γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    (fun _a _b h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

theorem joint_fiber_countability (h_j_fund_dom : abc_analytic_foundation.P.j_invariant_fundamental_domain) (N : ℕ) (x : ℂ) :
    {y | j_related_by_hecke N x y}.Countable := by
  have := special_linear_group_2Z_countable
  by_cases h : ∃ h_intro_68 : ℍ, j_invariant_abc_analytic_foundation h_intro_68 = x
  · obtain ⟨h_intro_68, g_nonzero_tau⟩ := h
    have hsub : {y | j_related_by_hecke N x y} ⊆
        Set.range (fun γ : Matrix.SpecialLinearGroup (Fin 2) ℤ => upper_half_part ((N : ℂ) * ((γ • h_intro_68 : ℍ) : ℂ))) := by
      rintro y ⟨τ, τ', hτ', hx, hy⟩
      obtain ⟨γ, hγ⟩ := h_j_fund_dom h_intro_68 τ (g_nonzero_tau.trans hx)
      refine ⟨γ, ?_⟩
      show upper_half_part ((N : ℂ) * ((γ • h_intro_68 : ℍ) : ℂ)) = y
      rw [← hγ, ← hτ', j_invariant_coeq, hy]
    exact (Set.countable_range _).mono hsub
  · have he : {y | j_related_by_hecke N x y} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨τ, τ', -, hx, -⟩
      exact h ⟨τ, hx.symm⟩
    rw [he]
    exact Set.countable_empty

theorem fiber_of_relation_finite (h_j_fund_dom : abc_analytic_foundation.P.j_invariant_fundamental_domain) (h_class_poly_exists : abc_analytic_foundation.J.class_polynomial_exists) (N : ℕ) (hN : 1 ≤ N) (x : ℂ) :
    {y | j_related_by_hecke N x y}.Finite := by
  obtain ⟨Φ, -, hΦ⟩ := h_class_poly_exists N hN
  have h_set_eq_singleton : {y | j_related_by_hecke N x y} = {y | (Φ.map (evalRingHom x)).IsRoot y} := by
    ext y
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot.def, map_evalRingHom_eval, hΦ]
  have kernel_nonzero : Φ.map (evalRingHom x) ≠ 0 := by
    intro h0
    apply not_countable_complex
    have : (Set.univ : Set ℂ) = {y | j_related_by_hecke N x y} := by
      rw [h_set_eq_singleton]
      ext y
      simp [h0]
    rw [this]
    exact joint_fiber_countability h_j_fund_dom N x
  rw [h_set_eq_singleton]
  exact Polynomial.finite_setOfPred_isRoot kernel_nonzero

end adic_approximation_ratios

theorem equivariance_implies_algebraicity
    (h_refinement_split : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → j_related_by_hecke N (σ x) (σ y))
    (spectrum_map_comp_4 : zero_sum_existence) : zero_set_implies_algebraic_abc_hecke_algebraicity_3 := by
  intro N x y hxy hx
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    exact absurd hxy (no_hecke_zero _ _)
  have hfin := adic_approximation_ratios.fiber_of_relation_finite abc_analytic_foundation.J.j_invariant_fundamental_domain_alt abc_analytic_foundation.J.j_invariant_class_polynomial_property_alt N hN x
  have y_hyp : IsAlgebraic (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra pred_trace
    have hinf : (Set.range (fun m : ℤ => y + (m : ℂ))).Infinite :=
      Set.infinite_range_of_injective (fun a b h => by simpa using h)
    apply hinf
    apply hfin.subset
    rintro _ ⟨m, rfl⟩
    obtain ⟨σ, hσ⟩ := spectrum_map_comp_4 (IntermediateField.adjoin ℚ ({x} : Set ℂ)) y pred_trace m
    have h_val_ge_one : σ x = x :=
      σ.commutes (⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ :
        IntermediateField.adjoin ℚ ({x} : Set ℂ))
    have h2 : j_related_by_hecke N (σ x) (σ y) := h_refinement_split (σ : ℂ →+* ℂ) N x y hxy
    rw [h_val_ge_one, hσ] at h2
    exact h2
  have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ ({x} : Set ℂ)) :=
    IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  exact y_hyp.restrictScalars ℚ

end

end abc_analytic_foundation.C


namespace abc_analytic_foundation.C

open Polynomial

noncomputable section

theorem iterated_height_bound_main : iterated_height_bound_statement := by
  intro k _ _ Φ
  classical
  let cs : Finset ℂ :=
    Φ.support.biUnion (fun i => (Φ.coeff i).support.image (fun l => (Φ.coeff i).coeff l))
  let W : Submodule k ℂ := Submodule.span k (cs : Set ℂ)
  have hmem : ∀ i l, (Φ.coeff i).coeff l ∈ W := by
    intro i l
    by_cases h : (Φ.coeff i).coeff l = 0
    · rw [h]
      exact W.zero_mem
    · apply Submodule.subset_span
      have hi : i ∈ Φ.support := by
        rw [mem_support_iff]
        intro h'
        apply h
        rw [h', coeff_zero]
      have hl : l ∈ (Φ.coeff i).support := mem_support_iff.2 h
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  have hfd : FiniteDimensional k W := FiniteDimensional.span_finset k cs
  let coefficient_sum_norm := Module.finBasis k W
  let f : ℕ → ℕ → Fin (Module.finrank k W) → k := fun i l j => coefficient_sum_norm.repr ⟨_, hmem i l⟩ j
  have rational_in_zmultiples_implies_zero : ∀ i l j, (Φ.coeff i).coeff l = 0 → f i l j = 0 := by
    intro i l j h
    have h0 : (⟨_, hmem i l⟩ : W) = 0 := Subtype.ext h
    simp only [f, h0, map_zero, Finsupp.zero_apply]
  let Ψ : Fin (Module.finrank k W) → Polynomial (Polynomial k) := fun j =>
    ∑ i ∈ Φ.support, monomial i (∑ l ∈ (Φ.coeff i).support, monomial l (f i l j))
  have hΨ : ∀ j i l, ((Ψ j).coeff i).coeff l = f i l j := by
    intro j i l
    have h1 : (Ψ j).coeff i = if i ∈ Φ.support then
        ∑ l ∈ (Φ.coeff i).support, monomial l (f i l j) else 0 := by
      simp only [Ψ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
    rw [h1]
    split_ifs with hi
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hl
      · rfl
      · exact (rational_in_zmultiples_implies_zero i l j (notMem_support_iff.1 hl)).symm
    · rw [coeff_zero]
      refine (rational_in_zmultiples_implies_zero i l j ?_).symm
      rw [notMem_support_iff.1 hi, coeff_zero]
  refine ⟨Module.finrank k W, fun j => (coefficient_sum_norm j : ℂ), Ψ, ?_, ?_⟩
  · exact coefficient_sum_norm.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · ext i l
    have key : (Φ.coeff i).coeff l = ∑ j, f i l j • (coefficient_sum_norm j : ℂ) := by
      calc (Φ.coeff i).coeff l = ((⟨_, hmem i l⟩ : W) : ℂ) := rfl
        _ = ((∑ j, coefficient_sum_norm.repr ⟨_, hmem i l⟩ j • coefficient_sum_norm j : W) : ℂ) := by rw [coefficient_sum_norm.sum_repr]
        _ = ∑ j, f i l j • (coefficient_sum_norm j : ℂ) := by
          rw [Submodule.coe_sum]
          rfl
    rw [key]
    simp only [finsetSum_coeff, coeff_C_mul, double_polynomial_map, coe_mapRingHom, coeff_map, hΨ,
      Algebra.smul_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end

end abc_analytic_foundation.C


namespace abc_analytic_foundation.C

open Polynomial UpperHalfPlane

noncomputable section

namespace adic_approximation_ratios

theorem eval_two_variable_polynomial_continuous (p : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => evalEval z.1 z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalEval_add]
    exact hp.add hq
  | monomial n a =>
    have h : (fun z : ℂ × ℂ => evalEval z.1 z.2 (monomial n a)) = fun z => a.eval z.1 * z.2 ^ n := by
      funext z
      simp [evalEval, eval_monomial]
    rw [h]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow n)

theorem algebraic_closure_dense_in_complex (z : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : ℂ, w ∈ algebraicClosure ℚ ℂ ∧ dist w z < ε := by
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re + ε / 2 by linarith)
  obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im + ε / 2 by linarith)
  refine ⟨(p : ℂ) + (q : ℂ) * Complex.I, ?_, ?_⟩
  · have hI : Complex.I ∈ algebraicClosure ℚ ℂ := by
      refine mem_algebraicClosure_iff.2 ⟨X ^ 2 + C 1, (monic_X_pow_add_C 1 two_ne_zero).ne_zero, ?_⟩
      simp
    exact add_mem (SubfieldClass.ratCast_mem _ p) (mul_mem (SubfieldClass.ratCast_mem _ q) hI)
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |((p : ℂ) + (q : ℂ) * Complex.I - z).re| < ε / 2 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    have h2 : |((p : ℂ) + (q : ℂ) * Complex.I - z).im| < ε / 2 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re,
        Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_lt]
      constructor <;> linarith
    linarith

theorem upper_half_plane_is_open_analytic_sections : IsOpen upper_half_plane_abc_analytic_foundation := isOpen_lt continuous_const Complex.continuous_im

theorem upper_half_plane_is_convex : Convex ℝ upper_half_plane_abc_analytic_foundation := by
  intro u hu v ratio_le_sum_cross a b ha hb hab
  show 0 < (a • u + b • v).im
  have hu' : 0 < u.im := hu
  have hv' : 0 < v.im := ratio_le_sum_cross
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rcases ha.lt_or_eq with ha' | ha'
  · nlinarith
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hv'

theorem j_invariant_image_of_open_is_open : ∀ s ⊆ upper_half_plane_abc_analytic_foundation, IsOpen s → IsOpen (upper_half_part '' s) := by
  have han : AnalyticOnNhd ℂ upper_half_part upper_half_plane_abc_analytic_foundation := (abc_analytic_foundation.J.bad_event_condition_holds.1.1).analyticOnNhd upper_half_plane_is_open_analytic_sections
  rcases han.is_constant_or_isOpen upper_half_plane_is_convex.isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 (w + 1)
    have := hw (τ : ℂ) τ.im_pos
    rw [j_invariant_coeq, hτ] at this
    simp at this
  · exact h

end adic_approximation_ratios

theorem zero_set_factorization_from_algebraicity (hG : zero_set_implies_algebraic_abc_hecke_algebraicity_3) : zero_set_factorization := by
  intro N hN Φ hΦ q b Ψ hb h_frobenius_defect_eq
  subst h_frobenius_defect_eq
  intro x y
  constructor
  · rintro ⟨τ, τ', hτ', rfl, rfl⟩ j
    let g : ℂ → ℂ := fun u => evalEval (upper_half_part u) (upper_half_part ((N : ℂ) * u)) (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j))
    have hjc : ContinuousOn upper_half_part upper_half_plane_abc_analytic_foundation := (abc_analytic_foundation.J.bad_event_condition_holds.1.1).continuousOn
    have hmul : Set.MapsTo (fun u : ℂ => (N : ℂ) * u) upper_half_plane_abc_analytic_foundation upper_half_plane_abc_analytic_foundation := by
      intro u hu
      show 0 < ((N : ℂ) * u).im
      have hu' : 0 < u.im := hu
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hN' hu'
    have hcont : ContinuousOn g upper_half_plane_abc_analytic_foundation :=
      (adic_approximation_ratios.eval_two_variable_polynomial_continuous (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j))).comp_continuousOn
        (hjc.prodMk (hjc.comp (continuousOn_const.mul continuousOn_id) hmul))
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ u ∈ upper_half_plane_abc_analytic_foundation, g u = 0 := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      obtain ⟨u0, hu0, hg0⟩ := kernel_nonzero
      set s : Set ℂ := upper_half_plane_abc_analytic_foundation ∩ g ⁻¹' {0}ᶜ with h_s_def
      have hs : IsOpen s := hcont.isOpen_inter_preimage adic_approximation_ratios.upper_half_plane_is_open_analytic_sections isOpen_compl_singleton
      have hopen := adic_approximation_ratios.j_invariant_image_of_open_is_open s Set.inter_subset_left hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (upper_half_part u0) ⟨u0, ⟨hu0, hg0⟩, rfl⟩
      obtain ⟨w, h_basis_bound, h_wd_eq⟩ := adic_approximation_ratios.algebraic_closure_dense_in_complex (upper_half_part u0) ε hε
      obtain ⟨u1, ⟨hu1, hg1⟩, hw⟩ := hball h_wd_eq
      have unit_factorization_cond : 0 < u1.im := hu1
      have im_n_u1_pos : 0 < ((N : ℂ) * u1).im := hmul hu1
      have hrel : j_related_by_hecke N (upper_half_part u1) (upper_half_part ((N : ℂ) * u1)) := by
        refine ⟨UpperHalfPlane.mk u1 unit_factorization_cond, UpperHalfPlane.mk _ im_n_u1_pos, ?_, ?_, ?_⟩
        · simp only
        · rw [← j_invariant_coeq, UpperHalfPlane.coe_mk]
        · rw [← j_invariant_coeq, UpperHalfPlane.coe_mk]
      have hx1 : upper_half_part u1 ∈ algebraicClosure ℚ ℂ := hw ▸ h_basis_bound
      have hy1 : upper_half_part ((N : ℂ) * u1) ∈ algebraicClosure ℚ ℂ := algebraic_closure_preservation hG N _ _ hrel hx1
      have prop_17 := (hΦ _ _).2 hrel
      have cubic_diophantine_bound_for_helper_fn := (linear_independent_evalEval_vanishing algebraic_closure_Q_galois_stabilizer_arithmetic b Ψ hb ⟨_, hx1⟩ ⟨_, hy1⟩).1 prop_17 j
      apply hg1
      show evalEval (upper_half_part u1) (upper_half_part ((N : ℂ) * u1)) (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)) = 0
      have he := evalEval_commutes_with_algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic ⟨_, hx1⟩ ⟨_, hy1⟩ (Ψ j)
      rw [cubic_diophantine_bound_for_helper_fn, map_zero] at he
      exact he
    have h0 := house_zero_eq_zero_house_function_and_theta_polynomials (τ : ℂ) τ.im_pos
    have h_in_image : upper_half_part ((N : ℂ) * (τ : ℂ)) = j_invariant_abc_analytic_foundation τ' := by rw [← hτ', j_invariant_coeq]
    show evalEval (j_invariant_abc_analytic_foundation τ) (j_invariant_abc_analytic_foundation τ') (double_polynomial_map algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)) = 0
    rw [← h_in_image, ← j_invariant_coeq]
    exact h0
  · intro h
    rw [← hΦ, evalEval_finsetSum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [evalEval_mul, h j, mul_zero]

theorem ring_hom_preserves_relation_abc_hecke_algebraicity
    (h_refinement_split : ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), j_related_by_hecke N x y → j_related_by_hecke N (σ x) (σ y))
    (spectrum_map_comp_4 : zero_sum_existence) : ring_hom_commutes :=
  main_implication_step_abc_hecke_algebraicity abc_analytic_foundation.J.j_invariant_class_polynomial_property_alt iterated_height_bound_main (zero_set_factorization_from_algebraicity (equivariance_implies_algebraicity h_refinement_split spectrum_map_comp_4))

end

end abc_analytic_foundation.C

