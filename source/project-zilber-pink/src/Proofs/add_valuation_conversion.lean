import Mathlib
import Proofs.sl3_derivation_taylor_series
import Proofs.valuation_residue_map
import Proofs.derivation_extension_norms
import Proofs.valuation_integral_closure_3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Polynomial IntermediateField

theorem transcendental_via_nonzero_derivation {entropy_bound_function K : Type*} [Field entropy_bound_function] [CharZero entropy_bound_function] [Field K] [Algebra entropy_bound_function K]
    (indicator_vec : Derivation entropy_bound_function K K) {x : K} (hx : indicator_vec x ≠ 0) : Transcendental entropy_bound_function x := by
  intro halg
  have hint : IsIntegral entropy_bound_function x := halg.isIntegral
  have hsep : (minpoly entropy_bound_function x).Separable := (minpoly.irreducible hint).separable
  have h := indicator_vec.map_aeval (minpoly entropy_bound_function x) x
  rw [minpoly.aeval, map_zero] at h
  exact hx ((smul_eq_zero.1 h.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval entropy_bound_function x)))

theorem transcendental_finite_dim_transfer {entropy_bound_function K : Type} [Field entropy_bound_function] [Field K] [Algebra entropy_bound_function K] {s x : K}
    (hs : Transcendental entropy_bound_function s) (hK : FiniteDimensional entropy_bound_function⟮s⟯ K) (hx : Transcendental entropy_bound_function x) :
    FiniteDimensional entropy_bound_function⟮x⟯ K := by
  have hbs : IsTranscendenceBasis entropy_bound_function (fun _ : Unit => s) := by
    rw [(algebraicIndependent_unique_type_iff.2 hs).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans (R := Algebra.adjoin entropy_bound_function {s}) (S := entropy_bound_function⟮s⟯) (A := K)
  have hbx : IsTranscendenceBasis entropy_bound_function (fun _ : Unit => x) :=
    (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← hbs.cardinalMk_eq_trdeg])
  have halg := hbx.isAlgebraic_field
  rw [Set.range_const] at halg
  have h_sym_in_implies : IsIntegral entropy_bound_function⟮x⟯ s := (halg.isAlgebraic s).isIntegral
  set E := IntermediateField.adjoin entropy_bound_function⟮x⟯ {s}
  have h1 : FiniteDimensional entropy_bound_function⟮x⟯ E := IntermediateField.adjoin.finiteDimensional h_sym_in_implies
  have hle : entropy_bound_function⟮s⟯ ≤ E.restrictScalars entropy_bound_function :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self _ s)
  let _ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower entropy_bound_function⟮s⟯ (E.restrictScalars entropy_bound_function) K := .of_algebraMap_eq' rfl
  have h2 : FiniteDimensional (E.restrictScalars entropy_bound_function) K :=
    Module.Finite.of_restrictScalars_finite entropy_bound_function⟮s⟯ _ K
  have h3 : FiniteDimensional E K := h2
  exact Module.Finite.trans E K

theorem mv_poly_vanishes_near_point {entropy_bound_function K : Type*} [Field entropy_bound_function] [Field K] [Algebra entropy_bound_function K] {l : K}
    (hl : Transcendental entropy_bound_function l) (h_last_bound_4 : l ≠ 0) {n : ℕ} (hn : 0 < n) (p q : entropy_bound_function[X])
    (h : l ^ n * aeval l p = aeval l⁻¹ q) : p = 0 := by
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero h_last_bound_4)
  set d := q.natDegree
  have hr := eval₂_reflect_mul_pow (algebraMap entropy_bound_function K) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have key : aeval l (X ^ (n + d) * p) = aeval l (q.reflect d) := by
    have hr' : eval₂ (algebraMap entropy_bound_function K) l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
      rw [aeval_def, ← hr, inv_pow]; field_simp
    rw [map_mul, map_pow, aeval_X, aeval_def (R := entropy_bound_function) l (q.reflect d), hr', ← h]
    ring
  have hinj := (transcendental_iff_injective.1 hl) key
  by_contra hp
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul (n + d) hp] at h1
  have h2 : (q.reflect d).natDegree ≤ d := by
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Polynomial IntermediateField

section Conv

variable {K : Type*} [Field K]

noncomputable def valuation_to_add_valuation (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : WithTop ℤ :=
  if w z = 0 then ⊤ else ((-(WithZero.log (w z)) : ℤ) : WithTop ℤ)

theorem add_valuation_anti_monotone (w : Valuation K (WithZero (Multiplicative ℤ))) {a b : K} (h : w a ≤ w b) : valuation_to_add_valuation w b ≤ valuation_to_add_valuation w a := by
  unfold valuation_to_add_valuation
  by_cases ha : w a = 0
  · simp [ha]
  · have hb : w b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
    simp only [ha, hb, if_false, WithTop.coe_le_coe, neg_le_neg_iff]
    exact (WithZero.log_le_log ha hb).2 h

noncomputable def of_multiplicative_to_add_valuation (w : Valuation K (WithZero (Multiplicative ℤ))) : AddValuation K (WithTop ℤ) :=
  AddValuation.of (valuation_to_add_valuation w) (by simp [valuation_to_add_valuation]) (by simp [valuation_to_add_valuation])
    (fun x y => by
      rcases le_total (w x) (w y) with h | h
      · exact le_trans (min_le_right _ _)
          (add_valuation_anti_monotone w (le_trans (w.map_add x y) (max_le h le_rfl)))
      · exact le_trans (min_le_left _ _)
          (add_valuation_anti_monotone w (le_trans (w.map_add x y) (max_le le_rfl h))))
    (fun x y => by
      unfold valuation_to_add_valuation
      by_cases hx : w x = 0
      · simp [hx]
      by_cases hy : w y = 0
      · simp [hy]
      simp only [map_mul, mul_eq_zero, hx, hy, or_self, if_false]
      rw [WithZero.log_mul hx hy, neg_add, WithTop.coe_add])

theorem add_valuation_coercion_eq (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : of_multiplicative_to_add_valuation w z = valuation_to_add_valuation w z := rfl

theorem add_valuation_nonneg_iff_le_one (w : Valuation K (WithZero (Multiplicative ℤ))) (z : K) : 0 ≤ of_multiplicative_to_add_valuation w z ↔ w z ≤ 1 := by
  rw [add_valuation_coercion_eq]; unfold valuation_to_add_valuation
  by_cases hz : w z = 0
  · simp [hz]
  · rw [if_neg hz, WithTop.coe_nonneg, ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp hz]
    omega

end Conv

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem norm_is_polynomial_in_transcendental {entropy_bound_function K : Type} [Field entropy_bound_function] [CharZero entropy_bound_function] [Field K] [Algebra entropy_bound_function K] {s : K}
    (hK : FiniteDimensional entropy_bound_function⟮s⟯ K) {y : K}
    (hy : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) s v π →
      0 ≤ v y) :
    ∃ p : entropy_bound_function[X], ((Algebra.norm entropy_bound_function⟮s⟯ y : entropy_bound_function⟮s⟯) : K) = aeval s p := by
  classical
  let A := Algebra.adjoin entropy_bound_function {s}
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton entropy_bound_function s⟩ : A) : entropy_bound_function[X] →ₐ[entropy_bound_function] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin entropy_bound_function {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have h_trivial : True := by
    trivial
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap entropy_bound_function K).injective
  haveI : IsDedekindDomain (integralClosure A K) := integralClosure.isDedekindDomain A entropy_bound_function⟮s⟯ K
  haveI : IsFractionRing (integralClosure A K) K :=
    integralClosure.isFractionRing_of_finite_extension entropy_bound_function⟮s⟯ K
  have h_single_le_sum : ∀ (P : HeightOneSpectrum (integralClosure A K)) (a : A),
      P.valuation K (a : K) ≤ 1 := fun P a =>
    P.valuation_le_one (K := K) (⟨(a : K), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A K)
  have hmem : y ∈ (algebraMap (integralClosure A K) K).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := integralClosure A K) K y fun P => ?_
    obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer K
    rw [← add_valuation_nonneg_iff_le_one]
    refine hy (of_multiplicative_to_add_valuation (P.valuation K)) π ⟨fun c hc => ?_, ?_, ?_⟩
    · have h1 := h_single_le_sum P (algebraMap entropy_bound_function A c)
      have h2 := h_single_le_sum P (algebraMap entropy_bound_function A c⁻¹)
      simp only [Subalgebra.coe_algebraMap] at h1 h2
      have hm : P.valuation K (algebraMap entropy_bound_function K c) * P.valuation K (algebraMap entropy_bound_function K c⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
      have : P.valuation K (algebraMap entropy_bound_function K c) = 1 :=
        le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
      rw [add_valuation_coercion_eq, valuation_to_add_valuation, this]; simp
    · rw [add_valuation_nonneg_iff_le_one]
      exact h_single_le_sum P ⟨s, Algebra.self_mem_adjoin_singleton entropy_bound_function s⟩
    · rw [add_valuation_coercion_eq, valuation_to_add_valuation, hπ]; simp
  obtain ⟨r, hr⟩ := hmem
  have hint : IsIntegral A y := hr ▸ r.2
  have hn := Algebra.isIntegral_norm entropy_bound_function⟮s⟯ hint
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have h_adjoin_mem : (a : K) ∈ Algebra.adjoin entropy_bound_function {s} := a.2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h_adjoin_mem
  obtain ⟨p, hp⟩ := h_adjoin_mem
  exact ⟨p, by rw [← ha]; exact hp.symm⟩

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Polynomial IntermediateField

theorem add_valuation_div_nonneg {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)} {a b : K}
    (ha : v a ≤ 0) (h : 0 ≤ v (a * b)) : 0 ≤ v b :=
  le_trans h (by rw [AddValuation.map_mul]; exact add_le_of_nonpos_left ha)

theorem round_function_valuation_nonpos {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) (x : K) :
    v (indicator_nnreal_module_map_teichmuller v x 0) ≤ 0 := by
  unfold indicator_nnreal_module_map_teichmuller; split_ifs with h
  · exact h.le
  · simp

theorem conditional_main_result_2x2_matrix (hG : elliptic_torsion_conjecture.G.derivation_valuation_ratio_property) : elliptic_torsion_conjecture.M.int_2x2_matrix := by
  intro entropy_bound_function K _ _ _ _ s indicator_vec l l' h_set_eq_singleton generator_difference h_entropy_bound_8 Ψ hΨ
  obtain ⟨hs, hfin, hdl, h_last_bound_4, l_ne_one⟩ := h_set_eq_singleton
  have h_frobenius : FiniteDimensional entropy_bound_function⟮s⟯ K := hfin
  have main_result_with_hypotheses_padic_matrix_lie_algebra : Transcendental entropy_bound_function l := transcendental_via_nonzero_derivation indicator_vec hdl
  have h_gen_diff_nonzero : indicator_vec l⁻¹ ≠ 0 := by
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (inv_ne_zero h_last_bound_4))) hdl
  have transcendental_derivation := transcendental_via_nonzero_derivation indicator_vec h_gen_diff_nonzero
  have h_eval_factor : FiniteDimensional entropy_bound_function⟮l⟯ K := transcendental_finite_dim_transfer hs h_frobenius main_result_with_hypotheses_padic_matrix_lie_algebra
  have h_finite_dim_3 : FiniteDimensional entropy_bound_function⟮l⁻¹⟯ K := transcendental_finite_dim_transfer hs h_frobenius transcendental_derivation
  have loc : ∀ t : K, Transcendental entropy_bound_function t → FiniteDimensional entropy_bound_function⟮t⟯ K →
      ∀ (v : AddValuation K (WithTop ℤ)) (π : K), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) t v π →
        0 ≤ v (indicator_nnreal_module_map_teichmuller v l' 0 * Ψ 0 2 * (indicator_nnreal_module_map_teichmuller v l 2)⁻¹) := by
    intro t ht weighted_sum_bound_sieve_approximation_implications v π boolean_component_weight
    obtain ⟨h1, h2⟩ := hG entropy_bound_function K t ht weighted_sum_bound_sieve_approximation_implications v π boolean_component_weight (indicator_vec.restrictScalars ℤ)
      (fun c => by simp [Derivation.coe_restrictScalars])
      (fun h => hdl (by simpa [Derivation.coe_restrictScalars] using DFunLike.congr_fun h l))
    simp only [Derivation.coe_restrictScalars] at h1 h2
    refine valuation_nonneg_of_sylvester_entry ((π / indicator_vec π) • indicator_vec) (v := v) (π := π) ?_ boolean_component_weight.2.2 ?_ ?_ h_last_bound_4 l_ne_one generator_difference h_entropy_bound_8
      Ψ ?_
    · simpa using h1
    · intro g hg; simpa using h2 g hg
    · intro n hn
      have := boolean_component_weight.1 (n : entropy_bound_function) (Nat.cast_ne_zero.2 hn)
      simpa using this
    · ext i j
      have := congrFun (congrFun hΨ i) j
      simp only [Matrix.map_apply, Derivation.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.smul_apply] at this ⊢
      rw [this]; ring
  have hA : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) l v π →
      0 ≤ v (Ψ 0 2) := by
    intro v π boolean_component_weight
    have h := loc l main_result_with_hypotheses_padic_matrix_lie_algebra h_eval_factor v π boolean_component_weight
    have hl : ¬ v l < 0 := not_lt.2 boolean_component_weight.2.1
    have e : indicator_nnreal_module_map_teichmuller v l 2 = 1 := by simp [indicator_nnreal_module_map_teichmuller, hl]
    rw [e, inv_one, mul_one] at h
    exact add_valuation_div_nonneg (round_function_valuation_nonpos v l') h
  have hB : ∀ (v : AddValuation K (WithTop ℤ)) (π : K), elliptic_torsion_conjecture.G.valuation_admissibility_height_bounds_and_derivations (κ := entropy_bound_function) l⁻¹ v π →
      0 ≤ v (l * Ψ 0 2) := by
    intro v π boolean_component_weight
    have h := loc l⁻¹ transcendental_derivation h_finite_dim_3 v π boolean_component_weight
    by_cases hl : v l < 0
    · have e : indicator_nnreal_module_map_teichmuller v l 2 = l⁻¹ := by simp [indicator_nnreal_module_map_teichmuller, hl]
      rw [e, inv_inv, show indicator_nnreal_module_map_teichmuller v l' 0 * Ψ 0 2 * l = indicator_nnreal_module_map_teichmuller v l' 0 * (l * Ψ 0 2) by ring] at h
      exact add_valuation_div_nonneg (round_function_valuation_nonpos              v l') h
    · have e : indicator_nnreal_module_map_teichmuller v l 2 = 1 := by simp [indicator_nnreal_module_map_teichmuller, hl]
      rw [e, inv_one, mul_one] at h
      rw [AddValuation.map_mul]
      exact add_nonneg (not_lt.1 hl)    (add_valuation_div_nonneg (round_function_valuation_nonpos v l') h)
  obtain ⟨p, hp⟩ := norm_is_polynomial_in_transcendental h_eval_factor hA
  obtain ⟨q, hq⟩ := norm_is_polynomial_in_transcendental h_finite_dim_3 hB
  have entropy_inv_eq : entropy_bound_function⟮l⁻¹⟯ = entropy_bound_function⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self entropy_bound_function l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self entropy_bound_function l⁻¹)))
  have h_weighted_summable_3 : ∀ (solve_linear_system zmod_two : IntermediateField entropy_bound_function K), solve_linear_system = zmod_two → ∀ z : K,
      ((Algebra.norm solve_linear_system z : solve_linear_system) : K) = ((Algebra.norm zmod_two z : zmod_two) : K) := by
    rintro solve_linear_system zmod_two rfl z; rfl
  rw [h_weighted_summable_3 _ _ entropy_inv_eq] at hq
  have hmul : ((Algebra.norm entropy_bound_function⟮l⟯ (l * Ψ 0 2) : entropy_bound_function⟮l⟯) : K) =
      l ^ Module.finrank entropy_bound_function⟮l⟯ K * aeval l p := by
    rw [show l * Ψ 0 2 = algebraMap entropy_bound_function⟮l⟯ K (AdjoinSimple.gen entropy_bound_function l) * Ψ 0 2 from rfl, map_mul,
      Algebra.norm_algebraMap, IntermediateField.coe_mul, IntermediateField.coe_pow,
      AdjoinSimple.coe_gen, hp]
  rw [hmul] at hq
  have hp0 := mv_poly_vanishes_near_point main_result_with_hypotheses_padic_matrix_lie_algebra h_last_bound_4 Module.finrank_pos p q hq
  rw [hp0, map_zero] at hp
  have quadratic_form_real_part_nonnegativity : Algebra.norm entropy_bound_function⟮l⟯ (Ψ 0 2) = 0 := by exact_mod_cast hp
  exact Algebra.norm_eq_zero_iff.1 quadratic_form_real_part_nonnegativity

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M

theorem main_result_unconditional_matrix_derivation_solution : elliptic_torsion_conjecture.M.int_2x2_matrix := valuation_subring_residue.conditional_main_result_2x2_matrix elliptic_torsion_conjecture.G.derivation_valuation_ratio_property_instance

end elliptic_torsion_conjecture.M
