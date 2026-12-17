import Proofs.valuation_derivation_counterexample

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.quadratic_extension_algebra_presentation
open smooth_proper_integral_curve hiding X
open Polynomial KaehlerDifferential
open scoped TensorProduct

structure quadratic_extension_data {R B : Type} [CommRing R] [CommRing B] [Algebra R B] (h f : R[X]) (x v : B) : Prop where
  rep : ∀ b, ∃ p q : R[X], b = aeval x p + aeval x q * v
  uniq : ∀ {p q : R[X]}, aeval x p + aeval x q * v = 0 → p = 0 ∧ q = 0
  eq : v ^ 2 + aeval x h * v = aeval x f

theorem quadratic_extension_data.witt_span_set {k B : Type} [Field k] [CommRing B] [Algebra k B] {h f : k[X]} {x v : B} (H : quadratic_extension_data h f x v)
    (h0 : h ^ 2 + 4 * f ≠ 0) : IsReduced B := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := H.rep z
  obtain ⟨h1, h2⟩ := H.uniq (p := P ^ 2 + Q ^ 2 * f) (q := Q * (2 * P - Q * h)) (by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat]
    linear_combination hz - aeval x Q ^ 2 * H.eq)
  have hQ : Q = 0 := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · have : Q ^ 2 * (h ^ 2 + 4 * f) = 0 := by linear_combination 4 * h1 - (2 * P + Q * h) * h3
      exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right h0)
  subst hQ
  have hP : P = 0 := by simpa using h1
  simp [hP]

abbrev quadratic_char_poly {k : Type} [Field k] (h f : k[X]) : k[X][X] := X ^ 2 + C h * X - C f

theorem adjoin_root_satisfies_quadratic_data {k : Type} [Field k] (h f : k[X]) :
    quadratic_extension_data h f (AdjoinRoot.of (quadratic_char_poly h f) X) (AdjoinRoot.root (quadratic_char_poly h f)) := by
  have hm : (quadratic_char_poly h f).Monic := by unfold quadratic_char_poly; monicity!
  have hd : (quadratic_char_poly h f).degree = 2 := by unfold quadratic_char_poly; compute_degree!
  have ev : ∀ p : k[X], aeval (AdjoinRoot.of (quadratic_char_poly h f) X) p = AdjoinRoot.of (quadratic_char_poly h f) p := fun p => by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, aeval_X_left_apply]
  refine ⟨fun z => ?_, fun {P Q} e => ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
    have h1 : (g %ₘ quadratic_char_poly h f).degree ≤ 1 := Order.le_of_lt_succ (hd ▸ degree_modByMonic_lt g hm :)
    refine ⟨(g %ₘ quadratic_char_poly h f).coeff 0, (g %ₘ quadratic_char_poly h f).coeff 1, ?_⟩
    have e1 : AdjoinRoot.mk (quadratic_char_poly h f) g = AdjoinRoot.mk (quadratic_char_poly h f) (g %ₘ quadratic_char_poly h f) := by
      conv_lhs => rw [← modByMonic_add_div g (quadratic_char_poly h f)]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    rw [e1, ev, ev]
    conv_lhs => rw [eq_X_add_C_of_degree_le_one h1]
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    ring
  · rw [ev, ev] at e
    have e' : AdjoinRoot.mk (quadratic_char_poly h f) (C P + C Q * X) = 0 := by
      simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using e
    rw [AdjoinRoot.mk_eq_zero] at e'
    have h0 : C P + C Q * X = 0 := by
      refine eq_zero_of_dvd_of_degree_lt e' ?_
      rw [hd, add_comm]; exact degree_linear_lt
    exact ⟨by simpa using congrArg (coeff · 0) h0, by simpa using congrArg (coeff · 1) h0⟩
  · have := AdjoinRoot.mk_self (f := quadratic_char_poly h f)
    rwa [map_sub, map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, sub_eq_zero, ← ev h,
      ← ev f] at this

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {h f : R[X]} {x v : B}

def rel (h f : R[X]) : MvPolynomial (Fin 2) R :=
  .X 0 ^ 2 + aeval (MvPolynomial.X 1) h * .X 0 - aeval (MvPolynomial.X 1) f

theorem eval_second_var_gives_x (x v : B) (p : R[X]) :
    MvPolynomial.aeval ![v, x] (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) p) = aeval x p := by
  rw [← Polynomial.aeval_algHom_apply]; simp

theorem relation_vanishes_at_solution (e : v ^ 2 + aeval x h * v = aeval x f) : MvPolynomial.aeval ![v, x] (rel h f) = 0 := by
  simp only [rel, map_sub, map_add, map_mul, map_pow, eval_second_var_gives_x]
  simp [e]

theorem quadratic_extension_data.mv_aeval_surjective (H : quadratic_extension_data h f x v) : Function.Surjective (MvPolynomial.aeval (R := R) ![v, x]) := by
  intro b
  obtain ⟨p, q, rfl⟩ := H.rep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, eval_second_var_gives_x]
  simp

theorem reduce (h f : R[X]) (g : MvPolynomial (Fin 2) R) : ∃ p q : R[X],
    g - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈ Ideal.span {rel h f} := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X g n hf =>
    obtain ⟨p, q, e⟩ := hf
    fin_cases n
    · refine ⟨q * f, p - q * h, ?_⟩
      have hr : rel h f ∈ Ideal.span {rel h f} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ e)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul, map_sub]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ e using 1
      simp only [map_mul]; simp; ring

theorem quadratic_extension_data.psi_bot_comap (H : quadratic_extension_data h f x v) :
    RingHom.ker (MvPolynomial.aeval (R := R) ![v, x]) = Ideal.span {rel h f} := by
  have hk : Ideal.span {rel h f} ≤ RingHom.ker (MvPolynomial.aeval (R := R) ![v, x]) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact relation_vanishes_at_solution H.eq
  refine le_antisymm (fun g hg => ?_) hk
  obtain ⟨p, q, e⟩ := reduce h f g
  have h0 := hk e
  rw [RingHom.mem_ker] at hg h0
  rw [map_sub, hg, zero_sub, neg_eq_zero] at h0
  simp only [map_add, map_mul, eval_second_var_gives_x] at h0
  obtain ⟨rfl, rfl⟩ := H.uniq (by simpa using h0)
  simpa using e

def quadratic_extension_data.algebra_presentation_from_quadratic (H : quadratic_extension_data h f x v) : Algebra.Presentation R B (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective ![v, x] H.mv_aeval_surjective
  relation := fun _ => rel h f
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact H.psi_bot_comap.symm

theorem quadratic_extension_data.lift (H : quadratic_extension_data h f x v) {T : Type} [CommRing T] [Algebra R T] {x' v' : T}
    (e : v' ^ 2 + aeval x' h * v' = aeval x' f) : ∃ ψ : B →ₐ[R] T, ψ x = x' ∧ ψ v = v' := by
  let ψ : B →ₐ[R] T := (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := R) ![v, x]))
    (MvPolynomial.aeval ![v', x']) (fun q hq => by
      rw [H.psi_bot_comap, Ideal.mem_span_singleton] at hq
      obtain ⟨c, rfl⟩ := hq
      rw [map_mul, relation_vanishes_at_solution e, zero_mul])).comp (Ideal.quotientKerAlgEquivOfSurjective H.mv_aeval_surjective).symm.toAlgHom
  have k : ∀ q, ψ (MvPolynomial.aeval ![v, x] q) = MvPolynomial.aeval ![v', x'] q := fun q => by
    have e : MvPolynomial.aeval ![v, x] q =
      Ideal.quotientKerAlgEquivOfSurjective H.mv_aeval_surjective (Ideal.Quotient.mk _ q) := rfl
    simp only [ψ, AlgHom.comp_apply, e]
    erw [AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨ψ, by simpa using k (.X 1), by simpa using k (.X 0)⟩

theorem quadratic_extension_data.subgroup_map (H : quadratic_extension_data h f x v) (hm : (h ^ 2 + 4 * f).Monic) (k : Type) [Field k] [Algebra R k] :
    IsReduced (k ⊗[R] B) := by
  have H' := adjoin_root_satisfies_quadratic_data (h.map (algebraMap R k)) (f.map (algebraMap R k))
  have := H'.witt_span_set (by simpa using (hm.map (algebraMap R k)).ne_zero)
  have e := H'.eq
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at e
  obtain ⟨ψ, h1, h2⟩ := H.lift e
  obtain ⟨χ, h3, h4⟩ := H'.lift (T := k ⊗[R] B) (x' := Algebra.TensorProduct.includeRight (R := R) x)
    (v' := Algebra.TensorProduct.includeRight (R := R) v) (by
      rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_algHom_apply, aeval_algHom_apply, ← H.eq]
      simp only [map_add, map_mul, map_pow])
  let Ψ : k ⊗[R] B →ₐ[k] _ := Algebra.TensorProduct.lift (Algebra.ofId k _) ψ (fun _ _ => Commute.all _ _)
  have e' : χ.comp Ψ = AlgHom.id k _ := by
    refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun b => ?_)
    obtain ⟨p, q, rfl⟩ := H.rep b
    simp only [map_add, map_mul, ← aeval_algHom_apply]
    simp [Ψ, h1, h2, h3, h4]
  refine isReduced_of_injective Ψ fun s t e => ?_
  have := congrArg χ e
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e'] at this

def separable_quadratic_condition (h f : R[X]) : Prop := ∀ (k : Type) [CommRing k] [IsDomain k] [Algebra R k] (x v : k),
  v ^ 2 + aeval x h * v = aeval x f → 2 * v + aeval x h = 0 → aeval x h.derivative * v = aeval x f.derivative →
    aeval x h.derivative ^ 2 - 2 * (aeval x h.derivative.derivative * v - aeval x f.derivative.derivative) ≠ 0

theorem formally_unramified_quotient_subalgebra (hH : separable_quadratic_condition h f) (rep : ∀ b, ∃ p q : R[X], b = aeval x p + aeval x q * v)
    (e1 : v ^ 2 + aeval x h * v = aeval x f) (e2 : 2 * v + aeval x h = 0)
    (eval_one_neg_three_sum_twelve : aeval x h.derivative * v = aeval x f.derivative) : Algebra.FormallyUnramified R B := by
  have u : IsUnit (aeval x h.derivative ^ 2 - 2 * (aeval x h.derivative.derivative * v -
      aeval x f.derivative.derivative)) := by
    by_contra hu
    obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits hu
    let π := Ideal.Quotient.mkₐ R M
    refine hH (B ⧸ M) (π x) (π v) ?_ ?_ ?_ ?_ <;> simp only [aeval_algHom_apply]
    · simpa only [map_add, map_mul, map_pow] using congrArg π e1
    · simpa only [map_add, map_mul, map_ofNat, map_zero] using congrArg π e2
    · simpa only [map_mul] using congrArg π eval_one_neg_three_sum_twelve
    · have : π _ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hm
      simpa only [map_sub, map_mul, map_pow, map_ofNat] using this
  have d2 := congrArg (D R B) e2
  have d3 := congrArg (D R B) eval_one_neg_three_sum_twelve
  rw [two_mul, map_add, map_add, map_zero, Derivation.map_aeval] at d2
  rw [Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval] at d3
  have formal_derivative_of_bivariate_poly : D R B x = 0 := u.smul_eq_zero.1 (by
    linear_combination (norm := module) aeval x h.derivative • d2 - (2 : B) • d3)
  have monomial_weight : D R B v = 0 := u.smul_eq_zero.1 (by
    linear_combination (norm := module) aeval x h.derivative • d3 -
      (aeval x h.derivative.derivative * v - aeval x f.derivative.derivative) • d2)
  refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_⟩
  have : Submodule.span B (Set.range (D R B)) ≤ ⊥ := Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨p, q, rfl⟩ := rep b
    simp [Derivation.map_aeval, formal_derivative_of_bivariate_poly, monomial_weight])
  exact this (span_range_derivation R B ▸ Submodule.mem_top)

theorem quadratic_extension_data.shift_deriv (left_kernel_of_one_minus_eps : derivation_interpolation_data.every_presentation_admits_compatible_derivation) (H : quadratic_extension_data h f x v) (hH : separable_quadratic_condition h f) :
    ∃ δ : Derivation R B B, δ x = -(2 * v + aeval x h) ∧ derivation_is_jacobian δ ∧ derivation_formally_unramified δ := by
  obtain ⟨δ, hδ⟩ := left_kernel_of_one_minus_eps R B 1 H.algebra_presentation_from_quadratic
  have h_delta_prime_bound : ∀ p, δ (MvPolynomial.aeval ![v, x] p) =
      MvPolynomial.aeval ![v, x] (jacobian_determinant_field_extension_valuation (fun _ : Fin 1 => rel h f) p) := hδ
  have jac : ∀ p, jacobian_determinant_field_extension_valuation (fun _ : Fin 1 => rel h f) p = MvPolynomial.pderiv 0 p *
      (aeval (MvPolynomial.X 1) h.derivative * .X 0 - aeval (MvPolynomial.X 1) f.derivative) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0 + aeval (MvPolynomial.X 1) h) := fun p => by
    unfold jacobian_determinant_field_extension_valuation
    rw [Matrix.det_fin_two]
    simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X, mul_comm]
  have formal_derivative_of_bivariate_poly := h_delta_prime_bound (.X 1)
  have monomial_weight := h_delta_prime_bound (.X 0)
  simp only [jac, map_sub, map_mul, map_add, ← aeval_algHom_apply, map_ofNat] at formal_derivative_of_bivariate_poly monomial_weight
  replace formal_derivative_of_bivariate_poly : δ x = -(2 * v + aeval x h) := by simpa [MvPolynomial.pderiv_X] using formal_derivative_of_bivariate_poly
  replace monomial_weight : δ v = aeval x h.derivative * v - aeval x f.derivative := by simpa [MvPolynomial.pderiv_X] using monomial_weight
  refine ⟨δ, formal_derivative_of_bivariate_poly, ⟨1, _, hδ⟩, ?_⟩
  let π := Ideal.Quotient.mkₐ R (Ideal.span (Set.range δ))
  have z : ∀ b, π (δ b) = 0 := fun b => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨b, rfl⟩)
  refine formally_unramified_quotient_subalgebra (x := π x) (v := π v) hH (fun b => ?_) ?_ ?_ ?_ <;> simp only [aeval_algHom_apply]
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective R _ b
    obtain ⟨p, q, rfl⟩ := H.rep b
    exact ⟨p, q, by rw [map_add, map_mul]⟩
  · simpa only [map_add, map_mul, map_pow] using congrArg π H.eq
  · simpa only [formal_derivative_of_bivariate_poly, map_add, map_mul, map_ofNat, map_neg, neg_eq_zero] using z x
  · simpa only [monomial_weight, map_sub, map_mul, sub_eq_zero] using z v

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties.quadratic_extension_algebra_presentation
