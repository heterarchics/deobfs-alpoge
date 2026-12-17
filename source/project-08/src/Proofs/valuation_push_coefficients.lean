module
public import Proofs.valuation_heights_kahler

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Polynomial IntermediateField bounded_height_framework.V

namespace valuation_adjoin_simple

section Values
variable {K L : Type} [Field K] [Field L]

theorem val_agrees_with_phi_valuation_filtration_derivatives (z : valuation_data_diophantine_approximation_framework_2 K L) {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [valuation_data_diophantine_approximation_framework_2.val, hx]

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K L) : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem _)]
  exact map_zero z.φ

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K L) : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (one_mem _)]
  exact map_one z.φ

def push {F : Type} [Field F] (L : Type) [Field L] [Algebra F L] (z : valuation_data_diophantine_approximation_framework_2 K F) : valuation_data_diophantine_approximation_framework_2 K L :=
  ⟨z.A, (algebraMap F L).comp z.φ⟩

theorem push_valuation_eval {F : Type} [Field F] [Algebra F L] (z : valuation_data_diophantine_approximation_framework_2 K F) (x : K) :
    (push L z).val x = algebraMap F L (z.val x) := by
  by_cases h : x ∈ z.A
  · simp [valuation_data_diophantine_approximation_framework_2.val, push, h]; rfl
  · simp [valuation_data_diophantine_approximation_framework_2.val, push, h]
end Values

section Spec
variable {k F : Type} [Field k] [Field F]

theorem map_poly_coeff_valuation_adjoin_simple (z : valuation_data_diophantine_approximation_framework_2 k F) (B : k[X]) (j : ℕ) : (lift_polynomial_heights_valuations_kahler z B).coeff j = z.val (B.coeff j) := by
  rw [lift_polynomial_heights_valuations_kahler, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

theorem spec_coeff (z : valuation_data_diophantine_approximation_framework_2 k F) (G : k[X][X]) (i : ℕ) : (spec z G).coeff i = lift_polynomial_heights_valuations_kahler z (G.coeff i) := by
  rw [spec, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h]
    ext j
    rw [map_poly_coeff_valuation_adjoin_simple, coeff_zero, coeff_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]

variable {L : Type} [Field L] [Algebra F L]

theorem map_poly_commutes_with_push (z : valuation_data_diophantine_approximation_framework_2 k F) (B : k[X]) : lift_polynomial_heights_valuations_kahler (push L z) B = (lift_polynomial_heights_valuations_kahler z B).map (algebraMap F L) := by
  ext j
  rw [map_poly_coeff_valuation_adjoin_simple, coeff_map, map_poly_coeff_valuation_adjoin_simple, push_valuation_eval]

theorem spec_commutes_with_push (z : valuation_data_diophantine_approximation_framework_2 k F) (G : k[X][X]) :
    spec (push L z) G = (spec z G).map (mapRingHom (algebraMap F L)) := by
  ext1 i
  rw [spec_coeff, coeff_map, spec_coeff, map_poly_commutes_with_push]
  rfl

theorem evalEval_map_eq_eval2 (P : F[X][X]) (a b : L) :
    (P.map (mapRingHom (algebraMap F L))).evalEval a b = P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b := by
  rw [evalEval, eval_map, ← coe_evalRingHom, hom_eval₂]
  congr 1
  · refine ringHom_ext (fun c => ?_) ?_ <;> simp
  · simp

theorem spec_evalEval_expand (z : valuation_data_diophantine_approximation_framework_2 k L) (P : k[X][X]) (a b : L) :
    (spec z P).evalEval a b = ∑ i ∈ P.support, (lift_polynomial_heights_valuations_kahler z (P.coeff i)).eval a * b ^ i := by
  simp [spec, evalEval, eval_finsetSum, eval_monomial]
end Spec


section Eval
variable {k E L : Type} [Field k] [Field E] [Algebra k E] [Field L]

theorem val_aeval_on_A {z : valuation_data_diophantine_approximation_framework_2 E L} {z₀ : valuation_data_diophantine_approximation_framework_2 k L} (hO : Over z z₀) (B : k[X]) (hB : ∀ j, B.coeff j ∈ z₀.A)
    {u : E} (hu : u ∈ z.A) : aeval u B ∈ z.A ∧ z.val (aeval u B) = (lift_polynomial_heights_valuations_kahler z₀ B).eval (z.val u) := by
  let s : z.A := ∑ j ∈ B.support, ⟨algebraMap k E (B.coeff j), (hO _ (hB j)).1⟩ * ⟨u, hu⟩ ^ j
  have hs : (s : E) = aeval u B := by
    simp only [s, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (hs ▸ s.2)]
  have : (⟨aeval u B, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, lift_polynomial_heights_valuations_kahler, eval_finsetSum]
  simp only [s, map_sum, map_mul, map_pow, eval_monomial]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← val_agrees_with_phi_valuation_filtration_derivatives, ← val_agrees_with_phi_valuation_filtration_derivatives, (hO _ (hB j)).2]

theorem evalEval_mem_valuation_ring {z : valuation_data_diophantine_approximation_framework_2 E L} {z₀ : valuation_data_diophantine_approximation_framework_2 k L} (hO : Over z z₀) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ z₀.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧
      z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) = (spec z₀ P).evalEval (z.val t) (z.val y) := by
  have hc := fun i => val_aeval_on_A hO (P.coeff i) (hP i) ht
  let s : z.A := ∑ i ∈ P.support, ⟨aeval t (P.coeff i), (hc i).1⟩ * ⟨y, hy⟩ ^ i
  have hs : (s : E) = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
    simp only [s, eval₂_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨hs ▸ s.2, ?_⟩
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (hs ▸ s.2)]
  have : (⟨_, hs ▸ s.2⟩ : z.A) = s := Subtype.ext hs.symm
  rw [this, spec_evalEval_expand]
  simp only [s, map_sum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← val_agrees_with_phi_valuation_filtration_derivatives, ← val_agrees_with_phi_valuation_filtration_derivatives, (hc i).2]
end Eval

section Ring
variable {K L : Type} [Field K] [Field L]

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations (z : valuation_data_diophantine_approximation_framework_2 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z ha, val_agrees_with_phi_valuation_filtration_derivatives z hb, val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem ha hb), ← map_mul]
  rfl

theorem val_ne_zero_2 (z : valuation_data_diophantine_approximation_framework_2 K L) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hx'
  rw [mul_inv_cancel₀ h0, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h, zero_mul] at this
  exact one_ne_zero this

theorem valuation_map_div (z : valuation_data_diophantine_approximation_framework_2 K L) {x p q : K} (hx : x ∈ z.A) (hq : q ∈ z.A) (hq' : q⁻¹ ∈ z.A) (h0 : q ≠ 0)
    (h : x = p / q) : z.val x = z.val (p) / z.val q := by
  have hp : p = x * q := by rw [h, div_mul_cancel₀ _ h0]
  rw [hp, valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hx hq, mul_div_cancel_right₀ _ (val_ne_zero_2 z hq hq' h0)]
end Ring

section Adjoin
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem adjoin_two_elements_is_evalEval {t y x : E} (hx : x ∈ Algebra.adjoin k {t, y}) :
    ∃ P : k[X][X], x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
  | algebraMap c => exact ⟨C (C c), by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P + Q, by rw [eval₂_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    exact ⟨P * Q, by rw [eval₂_mul]⟩

theorem element_in_adjoin_simple_is_rational_function {t y x : E} (hx : x ∈ k⟮t, y⟯) : ∃ P Q : k[X][X],
    Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ≠ 0 ∧
      x = P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y / Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y := by
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.mp hx
  obtain ⟨P, rfl⟩ := adjoin_two_elements_is_evalEval hr
  obtain ⟨Q, rfl⟩ := adjoin_two_elements_is_evalEval hs
  by_cases h : Q.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [h, div_zero, eval₂_zero, zero_div]
  · exact ⟨P, Q, h, rfl⟩

open Classical in
def coefficients_of_bivariate_polynomial (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).support.image (P.coeff i).coeff

theorem coefficients_in_subring {S : Subring k} (P : k[X][X]) (h : ∀ c ∈ coefficients_of_bivariate_polynomial P, c ∈ S) (i j : ℕ) :
    (P.coeff i).coeff j ∈ S := by
  classical
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · refine h _ ?_
      simp only [coefficients_of_bivariate_polynomial, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨i, hi, j, hj, rfl⟩
    · rw [notMem_support_iff.mp hj]
      exact zero_mem S
  · rw [notMem_support_iff.mp hi, coeff_zero]
    exact zero_mem S
end Adjoin

section Derivative
variable {k F : Type} [Field k] [Field F]

theorem map_poly_zero (z : valuation_data_diophantine_approximation_framework_2 k F) : lift_polynomial_heights_valuations_kahler z 0 = 0 := by
  simp [lift_polynomial_heights_valuations_kahler]

theorem spec_commutes_with_derivative (z : valuation_data_diophantine_approximation_framework_2 k F) (P : k[X][X]) (hP : ∀ i j, (P.coeff i).coeff j ∈ z.A) :
    spec z (derivative P) = derivative (spec z P) := by
  ext i j
  have hn : ∀ (R : Type) [CommRing R] (q : R[X]), (q * ((i : R[X]) + 1)).coeff j = q.coeff j * ((i : R) + 1) :=
    fun R _ q => by rw [show ((i : R[X]) + 1) = C ((i : R) + 1) by simp, coeff_mul_C]
  rw [spec_coeff, coeff_derivative, coeff_derivative, spec_coeff, map_poly_coeff_valuation_adjoin_simple, hn, hn, map_poly_coeff_valuation_adjoin_simple]
  have hc := hP (i + 1) j
  have hi : ((i : k) + 1) ∈ z.A := add_mem (natCast_mem _ i) (one_mem _)
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hc hi, val_agrees_with_phi_valuation_filtration_derivatives z hi]
  congr 1
  have : (⟨(i : k) + 1, hi⟩ : z.A) = (i : z.A) + 1 := Subtype.ext (by push_cast; rfl)
  rw [this, map_add, map_natCast, map_one]
end Derivative

section Hom
variable {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

theorem phi_commutes_with_aeval (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (p : F[X]) (a : K) :
    σ (aeval a p) = aeval (σ a) p := by
  rw [aeval_def, hom_eval₂, aeval_def]
  congr 1
  exact RingHom.ext hσ

theorem map_eval₂ (σ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c) (P : F[X][X]) (a b : K) :
    σ (P.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b) = P.eval₂ (aeval (σ a) : F[X] →ₐ[F] L).toRingHom (σ b) := by
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => phi_commutes_with_aeval σ hσ p a

theorem ring_hom_agree_on_adjoin_simple (σ τ : K →+* L) (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F L c)
    (hτ : ∀ c : F, τ (algebraMap F K c) = algebraMap F L c) {s : K} (hs : σ s = τ s) {x : K} (hx : x ∈ F⟮s⟯) :
    σ x = τ x := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff F x).mp hx
  rw [map_div₀, map_div₀, phi_commutes_with_aeval σ hσ, phi_commutes_with_aeval σ hσ, phi_commutes_with_aeval τ hτ, phi_commutes_with_aeval τ hτ, hs]
end Hom

section Algebraic
variable {F L : Type} [Field F] [Field L] [Algebra F L]

theorem eval₂_mem {S : IntermediateField F L} {a b : L} (ha : a ∈ S) (hb : b ∈ S) (P : F[X][X]) :
    P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b ∈ S := by
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun i _ => mul_mem ?_ (pow_mem hb _)
  change aeval a (P.coeff i) ∈ S
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => smul_mem _ (pow_mem ha _)

theorem algebraic_from_bivariate_relation {a b : L} (ha : IsAlgebraic F a) (P : F[X][X])
    (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0) (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0) :
    IsAlgebraic F b := by
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  let f : F[X] →+* algebraicClosure F L := (aeval (⟨a, haS⟩ : algebraicClosure F L)).toRingHom
  have hf : (algebraMap (algebraicClosure F L) L).comp f = (aeval a : F[X] →ₐ[F] L).toRingHom :=
    ringHom_ext (fun c => by simp [f]) (by simp [f])
  refine IsAlgebraic.restrictScalars F (S := algebraicClosure F L) ⟨P.map f, fun h => hP ?_, ?_⟩
  · rw [← hf, ← Polynomial.map_map, h, Polynomial.map_zero]
  · rw [aeval_def, eval₂_map, hf]
    exact hb

theorem transcendental_from_bivariate_relation {a b : L} (P Q R : F[X][X]) (hP : P.map (aeval a : F[X] →ₐ[F] L).toRingHom ≠ 0)
    (hb : P.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b = 0)
    (hx : Transcendental F (Q.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b /
      R.eval₂ (aeval a : F[X] →ₐ[F] L).toRingHom b)) : Transcendental F a := by
  intro ha
  have haS : a ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr ha
  have h_lin_indep_4 : b ∈ algebraicClosure F L := mem_algebraicClosure_iff.mpr (algebraic_from_bivariate_relation ha P hP hb)
  exact hx (mem_algebraicClosure_iff.mp (div_mem (eval₂_mem haS h_lin_indep_4 Q) (eval₂_mem haS h_lin_indep_4 R)))
end Algebraic

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def adjoin_simple_eval_ring_hom_valuation_adjoin_simple (s : K) : F[X] →+* F⟮s⟯ := (aeval (AdjoinSimple.gen F s)).toRingHom

theorem adjoin_simple_eval_coeq_valuation_adjoin_simple (s : K) (g : F[X]) : ((adjoin_simple_eval_ring_hom_valuation_adjoin_simple s g : F⟮s⟯) : K) = aeval s g := by
  simp [adjoin_simple_eval_ring_hom_valuation_adjoin_simple]

theorem adjoin_simple_eval_injective_valuation_adjoin_simple {s : K} (hs : Transcendental F s) : Function.Injective (adjoin_simple_eval_ring_hom_valuation_adjoin_simple (F := F) s) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra kernel_nonzero
  have hg' : aeval s g = 0 := by rw [← adjoin_simple_eval_coeq_valuation_adjoin_simple, hg]; rfl
  exact hs ⟨g, kernel_nonzero, hg'⟩

def alg_equiv_of_transcendentals {L : Type} [Field L] [Algebra F L] {s : K} {s' : L} (hs : Transcendental F s)
    (hs' : Transcendental F s') : F⟮s⟯ ≃ₐ[F] F⟮s'⟯ :=
  (RatFunc.algEquivOfTranscendental s hs).symm.trans (RatFunc.algEquivOfTranscendental s' hs')

theorem alg_equiv_sends_gen_to_gen {L : Type} [Field L] [Algebra F L] {s : K} {s' : L}
    (hs : Transcendental F s) (hs' : Transcendental F s') (g : F[X]) :
    alg_equiv_of_transcendentals hs hs' (adjoin_simple_eval_ring_hom_valuation_adjoin_simple s g) = adjoin_simple_eval_ring_hom_valuation_adjoin_simple s' g := by
  simp [alg_equiv_of_transcendentals, adjoin_simple_eval_ring_hom_valuation_adjoin_simple, RatFunc.algEquivOfTranscendental_symm_aeval,
    RatFunc.algEquivOfTranscendental_algebraMap]

theorem aeval_map_eq_eval_valuation_adjoin_simple (P : F[X][X]) (s w : K) :
    aeval w (P.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple s)) = P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext fun g => adjoin_simple_eval_coeq_valuation_adjoin_simple s g

theorem adjoin_two_eq_top_implies_adjoin_adjoin_eq_top {s w : K} (h : F⟮s, w⟯ = ⊤) : (↥F⟮s⟯)⟮w⟯ = ⊤ := by
  apply restrictScalars_injective F
  rw [adjoin_simple_adjoin_simple, restrictScalars_top]
  exact h

theorem isIntegral_of_eval_eq_zero {P : F[X][X]} {s w : K} (hP : P.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : IsIntegral F⟮s⟯ w :=
  IsAlgebraic.isIntegral ⟨_, hP, by rw [aeval_map_eq_eval_valuation_adjoin_simple, hw]⟩

theorem finrank_eq_minpoly_degree {s w : K} (h : F⟮s, w⟯ = ⊤) (hw : IsIntegral F⟮s⟯ w) :
    Module.finrank F⟮s⟯ K = (minpoly F⟮s⟯ w).natDegree := by
  rw [← adjoin.finrank hw, adjoin_two_eq_top_implies_adjoin_adjoin_eq_top h, finrank_top']

theorem minpoly_degree_bound_bounded_complexity_framework_3 {P : F[X][X]} {s w : K} (hP : P.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple s) ≠ 0)
    (hw : P.eval₂ (aeval s : F[X] →ₐ[F] K).toRingHom w = 0) : (minpoly F⟮s⟯ w).natDegree ≤ P.natDegree :=
  (natDegree_le_of_dvd (minpoly.dvd _ _ (by rw [aeval_map_eq_eval_valuation_adjoin_simple, hw])) hP).trans natDegree_map_le

variable {G : F[X][X]} {t y : K}

theorem finite_dimensional_extension_adjoin_eval_coefficients (h : entropy_axioms_full G t y) : FiniteDimensional F⟮t⟯ K :=
  Module.finite_of_finrank_pos (h.natDegree_eq ▸ h.natDegree_pos)

theorem isIntegral_of_primitive (h : entropy_axioms_full G t y) : IsIntegral F⟮t⟯ y := by
  have := finite_dimensional_extension_adjoin_eval_coefficients h
  exact IsIntegral.of_finite _ _

theorem map_preserves_natDegree_valuation_adjoin_simple_2 (h : entropy_axioms_full G t y) : (G.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple t)).natDegree = G.natDegree := by
  refine natDegree_map_of_leadingCoeff_ne_zero _ ?_
  rw [map_ne_zero_iff _ (adjoin_simple_eval_injective_valuation_adjoin_simple h.transcendental)]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h.natDegree_pos)

theorem minpoly_divides_G (h : entropy_axioms_full G t y) :
    ∃ c : F⟮t⟯, c ≠ 0 ∧ G.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple t) = minpoly F⟮t⟯ y * C c := by
  obtain ⟨Q, hQ⟩ := minpoly.dvd F⟮t⟯ y (by rw [aeval_map_eq_eval_valuation_adjoin_simple]; exact h.root)
  have hP : G.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple t) ≠ 0 := by
    intro h0
    have hd := map_preserves_natDegree_valuation_adjoin_simple_2 h
    rw [h0, natDegree_zero] at hd
    have := h.natDegree_pos
    omega
  have h_log_height_nonneg : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hP hQ
  have total_coeff_degree : Q.natDegree = 0 := by
    have hd := congrArg natDegree hQ
    have hm : (minpoly F⟮t⟯ y).natDegree = G.natDegree := by
      rw [h.natDegree_eq, ← finrank_eq_minpoly_degree h.adjoin_eq (isIntegral_of_primitive h)]
    rw [natDegree_mul (minpoly.ne_zero (isIntegral_of_primitive h)) h_log_height_nonneg, map_preserves_natDegree_valuation_adjoin_simple_2 h, hm] at hd
    omega
  refine ⟨Q.coeff 0, fun h0 => h_log_height_nonneg ?_, ?_⟩
  · rw [eq_C_of_natDegree_eq_zero total_coeff_degree, h0, C_0]
  · rw [hQ, ← eq_C_of_natDegree_eq_zero total_coeff_degree]

theorem derivative_nonzero_charZero [CharZero F] (h : entropy_axioms_full G t y) :
    (derivative G).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ≠ 0 := by
  obtain ⟨c, hc, hG⟩ := minpoly_divides_G h
  have hsep : (minpoly F⟮t⟯ y).Separable := (minpoly.irreducible (isIntegral_of_primitive h)).separable
  have hd := hsep.aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ y)
  rw [← aeval_map_eq_eval_valuation_adjoin_simple, ← Polynomial.derivative_map, hG, derivative_mul, derivative_C, mul_zero,
    add_zero, map_mul, aeval_C]
  exact mul_ne_zero hd ((_root_.map_ne_zero _).mpr hc)

theorem minpoly_root_factors_through_G (h : entropy_axioms_full G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (G.map (adjoin_simple_eval_ring_hom_valuation_adjoin_simple t)).eval₂ φ x = 0) : (minpoly F⟮t⟯ y).eval₂ φ x = 0 := by
  obtain ⟨c, hc, hG⟩ := minpoly_divides_G h
  rw [hG, eval₂_mul, eval₂_C] at hx
  exact (mul_eq_zero.mp hx).resolve_right ((_root_.map_ne_zero φ).mpr hc)

def algEquiv_adjoinRoot (h : entropy_axioms_full G t y) : K ≃ₐ[F⟮t⟯] AdjoinRoot (minpoly F⟮t⟯ y) :=
  (topEquiv.symm.trans (equivOfEq (adjoin_two_eq_top_implies_adjoin_adjoin_eq_top h.adjoin_eq).symm)).trans
    (adjoinRootEquivAdjoin F⟮t⟯ (isIntegral_of_primitive h)).symm

theorem algEquiv_adjoinRoot_sends_y_to_root (h : entropy_axioms_full G t y) : algEquiv_adjoinRoot h y = AdjoinRoot.root (minpoly F⟮t⟯ y) := by
  have hy : equivOfEq (adjoin_two_eq_top_implies_adjoin_adjoin_eq_top h.adjoin_eq).symm (topEquiv.symm y) = AdjoinSimple.gen F⟮t⟯ y := rfl
  simp only [algEquiv_adjoinRoot, AlgEquiv.trans_apply, hy, adjoinRootEquivAdjoin_symm_apply_gen]

def lift_ringHom (h : entropy_axioms_full G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L) (x : L)
    (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : K →+* L :=
  (AdjoinRoot.lift φ x hx).comp (algEquiv_adjoinRoot h : K →+* AdjoinRoot (minpoly F⟮t⟯ y))

theorem lift_extends_phi (h : entropy_axioms_full G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) (a : F⟮t⟯) :
    lift_ringHom h φ x hx (algebraMap F⟮t⟯ K a) = φ a := by
  have hc : (algEquiv_adjoinRoot h : K →+* AdjoinRoot (minpoly F⟮t⟯ y)) (algebraMap F⟮t⟯ K a) =
      AdjoinRoot.of _ a :=
    (algEquiv_adjoinRoot h).commutes a
  simp only [lift_ringHom, RingHom.coe_comp, Function.comp_apply, hc, AdjoinRoot.lift_of]

theorem lift_sends_y_to_x (h : entropy_axioms_full G t y) {L : Type} [Field L] (φ : F⟮t⟯ →+* L)
    (x : L) (hx : (minpoly F⟮t⟯ y).eval₂ φ x = 0) : lift_ringHom h φ x hx y = x := by
  simp [lift_ringHom, algEquiv_adjoinRoot_sends_y_to_root]
end Model

section Push
variable {k E F L : Type} [Field k] [Field E] [Algebra k E] [Field F] [Field L] [Algebra F L]

theorem aeval_coeff_mem_and_val_commute {z : valuation_data_diophantine_approximation_framework_2 E L} {canonical_lift_to_function : valuation_data_diophantine_approximation_framework_2 k F} (hO : Over z (push L canonical_lift_to_function)) (B : k[X])
    (hB : ∀ j, B.coeff j ∈ canonical_lift_to_function.A) {u : E} (hu : u ∈ z.A) :
    aeval u B ∈ z.A ∧ z.val (aeval u B) = aeval (z.val u) (lift_polynomial_heights_valuations_kahler canonical_lift_to_function B) := by
  obtain ⟨h1, h2⟩ := val_aeval_on_A hO B hB hu
  rw [map_poly_commutes_with_push, eval_map, ← aeval_def] at h2
  exact ⟨h1, h2⟩

theorem bivariate_eval2_mem_and_val_commute {z : valuation_data_diophantine_approximation_framework_2 E L} {canonical_lift_to_function : valuation_data_diophantine_approximation_framework_2 k F} (hO : Over z (push L canonical_lift_to_function)) (P : k[X][X])
    (hP : ∀ i j, (P.coeff i).coeff j ∈ canonical_lift_to_function.A) {t y : E} (ht : t ∈ z.A) (hy : y ∈ z.A) :
    P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y ∈ z.A ∧ z.val (P.eval₂ (aeval t : k[X] →ₐ[k] E).toRingHom y) =
      (spec canonical_lift_to_function P).eval₂ (aeval (z.val t) : F[X] →ₐ[F] L).toRingHom (z.val y) := by
  obtain ⟨h1, h2⟩ := evalEval_mem_valuation_ring hO P hP ht hy
  rw [spec_commutes_with_push, evalEval_map_eq_eval2] at h2
  exact ⟨h1, h2⟩
end Push

section Degree
variable {k F L : Type} [Field k] [Field F] [Field L]

theorem map_poly_ne_zero (z : valuation_data_diophantine_approximation_framework_2 k F) {B : k[X]} (hB : B.Monic) : lift_polynomial_heights_valuations_kahler z B ≠ 0 := by
  intro h
  have := map_poly_coeff_valuation_adjoin_simple z B B.natDegree
  rw [h, coeff_zero, hB.coeff_natDegree, valuation_maps_one_to_one_valuation_ring_hom_and_derivations] at this
  exact zero_ne_one this

theorem map_iterated_poly_natDegree (z : valuation_data_diophantine_approximation_framework_2 k F) {G : k[X][X]} (h : lift_polynomial_heights_valuations_kahler z G.leadingCoeff ≠ 0) :
    (spec z G).natDegree = G.natDegree := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · rw [spec_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_poly_zero]
  · rwa [spec_coeff]

theorem map_leading_coeff_nonzero_implies_map_ne_zero (z : valuation_data_diophantine_approximation_framework_2 k F) {G : k[X][X]} (f : F[X] →+* L) (h : f (lift_polynomial_heights_valuations_kahler z G.leadingCoeff) ≠ 0) :
    (spec z G).map f ≠ 0 := by
  intro h0
  apply h
  rw [leadingCoeff, ← spec_coeff, ← coeff_map, h0, coeff_zero]

theorem aeval_t_nonzero [Algebra F L] {x : L} (hx : Transcendental F x) {p : F[X]} (hp : p ≠ 0) : aeval x p ≠ 0 :=
  fun h => hx ⟨p, hp, h⟩
end Degree

theorem root_degree_bound_via_derivative {Ω : Type} [Field Ω] [IsAlgClosed Ω] {g μ : Polynomial Ω} (hg : g ≠ 0) (hμ : μ ≠ 0)
    (h : ∀ x, g.IsRoot x → (derivative g).eval x ≠ 0 ∧ μ.IsRoot x) : g.natDegree ≤ μ.natDegree := by
  classical
  have hnd : g.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [count_roots]
    by_cases hr : g.IsRoot x
    · exact not_lt.mp fun hlt => (h x hr).1 ((one_lt_rootMultiplicity_iff_isRoot hg).mp hlt).2
    · rw [rootMultiplicity_eq_zero hr]
      exact zero_le_one
  calc g.natDegree = g.roots.card := IsAlgClosed.card_roots_eq_natDegree.symm
    _ = g.roots.toFinset.card := (Multiset.toFinset_card_of_nodup hnd).symm
    _ ≤ μ.roots.toFinset.card := Finset.card_le_card fun x hx => by
        rw [Multiset.mem_toFinset, mem_roots hg] at hx
        rw [Multiset.mem_toFinset, mem_roots hμ]
        exact (h x hx).2
    _ ≤ μ.roots.card := Multiset.toFinset_card_le _
    _ ≤ μ.natDegree := card_roots' _

end valuation_adjoin_simple
end valuation_height_bounds_4.heights_valuations_kahler
