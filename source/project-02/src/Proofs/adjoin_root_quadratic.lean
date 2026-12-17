import Proofs.valuation_derivation_counterexample

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.full_equivalence_data

open smooth_proper_integral_curve AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace adjoin_root_quadratic_presentation

section Adjoin
variable {k : Type} [Field k] (A : k[X])

abbrev quadratic_char_poly : k[X][X] := Polynomial.X ^ 2 - C A

lemma quadratic_poly_monic_adjoin_root_quadratic_presentation : (quadratic_char_poly A).Monic := monic_X_pow_sub_C A (by norm_num)

lemma quadratic_poly_nat_degree_adjoin_root_quadratic_presentation : (quadratic_char_poly A).natDegree = 2 := natDegree_X_pow_sub_C

lemma adjoin_root_decomposition (z : AdjoinRoot (quadratic_char_poly A)) :
    ∃ P Q : k[X], z = AdjoinRoot.of _ P + AdjoinRoot.of _ Q * AdjoinRoot.root _ := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective z
  have hd : (h %ₘ quadratic_char_poly A).degree ≤ 1 := by
    have := degree_modByMonic_lt h (quadratic_poly_monic_adjoin_root_quadratic_presentation A)
    rw [degree_eq_natDegree (quadratic_poly_monic_adjoin_root_quadratic_presentation A).ne_zero, quadratic_poly_nat_degree_adjoin_root_quadratic_presentation] at this
    exact Order.le_of_lt_succ this
  refine ⟨(h %ₘ quadratic_char_poly A).coeff 0, (h %ₘ quadratic_char_poly A).coeff 1, ?_⟩
  have e1 : AdjoinRoot.mk (quadratic_char_poly A) h = AdjoinRoot.mk (quadratic_char_poly A) (h %ₘ quadratic_char_poly A) := by
    conv_lhs => rw [← modByMonic_add_div h (quadratic_char_poly A)]
    simp [AdjoinRoot.mk_self]
  rw [e1]
  conv_lhs => rw [eq_X_add_C_of_degree_le_one hd]
  simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  ring

lemma adjoin_root_linear_independence {P Q : k[X]}
    (h : AdjoinRoot.of (quadratic_char_poly A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _ = 0) : P = 0 ∧ Q = 0 := by
  have e : AdjoinRoot.mk (quadratic_char_poly A) (C P + C Q * Polynomial.X) = 0 := by
    simpa only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X] using h
  rw [AdjoinRoot.mk_eq_zero] at e
  have h0 : C P + C Q * Polynomial.X = 0 := by
    refine eq_zero_of_dvd_of_degree_lt e ?_
    rw [degree_eq_natDegree (quadratic_poly_monic_adjoin_root_quadratic_presentation A).ne_zero, quadratic_poly_nat_degree_adjoin_root_quadratic_presentation]
    rw [add_comm]; exact degree_linear_lt
  constructor
  · simpa using congrArg (coeff · 0) h0
  · simpa using congrArg (coeff · 1) h0

lemma root_squared_eq_A : AdjoinRoot.root (quadratic_char_poly A) ^ 2 = AdjoinRoot.of _ A := by
  have := AdjoinRoot.mk_self (f := quadratic_char_poly A)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at this
  exact this

lemma adjoin_root_is_reduced (hA : A ≠ 0) (h2 : (2 : k) ≠ 0) : IsReduced (AdjoinRoot (quadratic_char_poly A)) := by
  rw [isReduced_iff_pow_one_lt 2 (by norm_num)]
  intro z hz
  obtain ⟨P, Q, rfl⟩ := adjoin_root_decomposition A z
  have e : (AdjoinRoot.of (quadratic_char_poly A) P + AdjoinRoot.of _ Q * AdjoinRoot.root _) ^ 2 =
      AdjoinRoot.of (quadratic_char_poly A) (P ^ 2 + Q ^ 2 * A) +
        AdjoinRoot.of _ (2 * P * Q) * AdjoinRoot.root _ := by
    have := root_squared_eq_A A
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (AdjoinRoot.of (quadratic_char_poly A) Q) ^ 2 * this
  rw [e] at hz
  obtain ⟨h1, h2'⟩ := adjoin_root_linear_independence A hz
  have two_pow_k_bound : (2 : k[X]) ≠ 0 := by
    intro h; apply h2; simpa using congrArg (coeff · 0) h
  have hPQ : P = 0 ∨ Q = 0 := by
    rcases mul_eq_zero.mp h2' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h two_pow_k_bound
      · exact Or.inl h
    · exact Or.inr h
  rcases hPQ with rfl | rfl
  · have : Q ^ 2 * A = 0 := by simpa using h1
    rcases mul_eq_zero.mp this with h | h
    · simp [pow_eq_zero_iff two_ne_zero |>.mp h]
    · exact absurd h hA
  · have : P ^ 2 = 0 := by simpa using h1
    simp [pow_eq_zero_iff two_ne_zero |>.mp this]

end Adjoin

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section Basic
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

lemma aeval_map_subtype_eq_adjoin_root_quadratic_presentation (p : O[X]) : aeval x (p.map O.subtype) = aeval x p :=
  aeval_map_algebraMap F x p

lemma aeval_mem_adjoin_simple_adjoin_root_quadratic_presentation (p : O[X]) : aeval x p ∈ F⟮x⟯ := by
  rw [← aeval_map_subtype_eq_adjoin_root_quadratic_presentation]
  exact algebra_adjoin_le_adjoin F _ (aeval_mem_adjoin_singleton F _)

lemma aeval_injective_on_F (hx : Transcendental F x) {p : O[X]} (h : aeval x p = 0) : p = 0 := by
  have h0 : p.map O.subtype = 0 := by
    by_contra kernel_nonzero
    exact hx ⟨_, kernel_nonzero, by rw [aeval_map_subtype_eq_adjoin_root_quadratic_presentation]; exact h⟩
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h0)

lemma floor_div_unique (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval x p + aeval x q * y = 0) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (aeval_injective_on_F hx h0)
    apply hy
    have : y = -(aeval x p) / aeval x q := by
      field_simp
      linear_combination h
    rw [this]
    exact div_mem (neg_mem (aeval_mem_adjoin_simple_adjoin_root_quadratic_presentation p)) (aeval_mem_adjoin_simple_adjoin_root_quadratic_presentation q)
  subst hq
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨aeval_injective_on_F hx h, rfl⟩

end Basic

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section reduction_problem_data
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}

def embed_x (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    convex_closure O x := ⟨x, (hrep x).2 ⟨Polynomial.X, 0, by simp⟩⟩

def embed_y_adjoin_root_quadratic_presentation (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y) :
    convex_closure O x := ⟨y, (hrep y).2 ⟨0, 1, by simp⟩⟩

variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma aeval_coe_eq (p : O[X]) : ((aeval (embed_x hrep) p : convex_closure O x) : K) = aeval x p :=
  aeval_subalgebra_coe p _ _

lemma rep (b : convex_closure O x) :
    ∃ p q : O[X], b = aeval (embed_x hrep) p + aeval (embed_x hrep) q * embed_y_adjoin_root_quadratic_presentation hrep := by
  obtain ⟨p, q, h⟩ := (hrep b).1 b.2
  exact ⟨p, q, Subtype.ext (by simp [aeval_coe_eq, h, embed_y_adjoin_root_quadratic_presentation])⟩

lemma embedded_linear_independence (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) {p q : O[X]}
    (h : aeval (embed_x hrep) p + aeval (embed_x hrep) q * embed_y_adjoin_root_quadratic_presentation hrep = 0) : p = 0 ∧ q = 0 := by
  refine floor_div_unique hx hy ?_
  have := congrArg Subtype.val h
  simpa [aeval_coe_eq, embed_y_adjoin_root_quadratic_presentation] using this

lemma y_squared_relation {a : O[X]} (h : y ^ 2 = aeval x (a.map O.subtype)) : embed_y_adjoin_root_quadratic_presentation hrep ^ 2 = aeval (embed_x hrep) a := by
  apply Subtype.ext
  simp [aeval_coe_eq, embed_y_adjoin_root_quadratic_presentation, h, aeval_map_subtype_eq_adjoin_root_quadratic_presentation]

def val : Fin 2 → convex_closure O x := ![embed_y_adjoin_root_quadratic_presentation hrep, embed_x hrep]

def rel (a : O[X]) : MvPolynomial (Fin 2) O := MvPolynomial.X 0 ^ 2 - aeval (MvPolynomial.X 1) a

lemma mv_aeval_x1_compat (p : O[X]) :
    MvPolynomial.aeval (val hrep) (aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) O) p) =
      aeval (embed_x hrep) p := by
  rw [← Polynomial.aeval_algHom_apply]; simp [val]

lemma mv_aeval_surjective : Function.Surjective (MvPolynomial.aeval (R := O) (val hrep)) := by
  intro b
  obtain ⟨p, q, rfl⟩ := rep hrep b
  refine ⟨aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0, ?_⟩
  simp only [map_add, map_mul, mv_aeval_x1_compat]
  simp [val]

lemma reduce (a : O[X]) (f : MvPolynomial (Fin 2) O) : ∃ p q : O[X],
    f - (aeval (MvPolynomial.X 1) p + aeval (MvPolynomial.X 1) q * MvPolynomial.X 0) ∈
      Ideal.span {rel a} := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    refine ⟨p + p', q + q', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]; ring
  | mul_X f n hf =>
    obtain ⟨p, q, h⟩ := hf
    fin_cases n
    · refine ⟨q * a, p, ?_⟩
      have hr : rel a ∈ Ideal.span {rel a} := Ideal.subset_span rfl
      convert add_mem (Ideal.mul_mem_right (MvPolynomial.X 0) _ h)
        (Ideal.mul_mem_left _ (aeval (MvPolynomial.X 1) q) hr) using 1
      simp only [rel, map_mul]; simp; ring
    · refine ⟨p * Polynomial.X, q * Polynomial.X, ?_⟩
      convert Ideal.mul_mem_right (MvPolynomial.X 1) _ h using 1
      simp only [map_mul]; simp; ring

end reduction_problem_data

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section valuation_matrix_data
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)

lemma ideal_kernel_characterization (hx : Transcendental F x) (hy : y ∉ F⟮x⟯)
    (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) = Ideal.span {rel a} := by
  have hrel : MvPolynomial.aeval (val hrep) (rel a) = 0 := by
    simp only [rel, map_sub, map_pow, mv_aeval_x1_compat]
    simp [val, y_squared_relation hrep h2]
  apply le_antisymm
  · intro f hf
    obtain ⟨p, q, h⟩ := reduce a f
    have hk : Ideal.span {rel a} ≤ RingHom.ker (MvPolynomial.aeval (R := O) (val hrep)) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel
    have h0 := hk h
    rw [RingHom.mem_ker] at hf h0
    rw [map_sub, hf, zero_sub, neg_eq_zero] at h0
    simp only [map_add, map_mul, mv_aeval_x1_compat] at h0
    obtain ⟨rfl, rfl⟩ := embedded_linear_independence hrep hx hy (by simpa [val] using h0)
    simpa using h
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hrel

def algebra_presentation_from_quadratic (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype)) :
    Algebra.Presentation O (convex_closure O x) (Fin 2) (Fin 1) where
  toGenerators := Algebra.Generators.ofSurjective (val hrep) (mv_aeval_surjective hrep)
  relation := fun _ => rel a
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val, Set.range_const]
    exact (ideal_kernel_characterization hrep hx hy h2).symm

lemma derivative_product (p : MvPolynomial (Fin 2) O) :
    bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation (fun _ : Fin 1 => rel a) p =
      -(MvPolynomial.pderiv 0 p * aeval (MvPolynomial.X 1) (derivative a)) -
        MvPolynomial.pderiv 1 p * (2 * MvPolynomial.X 0) := by
  unfold bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation
  rw [Matrix.det_fin_two]
  simp [rel, Derivation.map_aeval, MvPolynomial.pderiv_X]

end valuation_matrix_data

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section derivation_full_space_bound
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable {δ : Derivation O (convex_closure O x) (convex_closure O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation (fun _ : Fin 1 => rel a) p))
include hδ

lemma delta_eq_adjoin_root_quadratic_presentation_2 : δ (embed_y_adjoin_root_quadratic_presentation hrep) = -aeval (embed_x hrep) (derivative a) := by
  have := hδ (MvPolynomial.X 0)
  rw [derivative_product, map_sub, map_neg, map_mul, mv_aeval_x1_compat] at this
  simpa [val, MvPolynomial.pderiv_X] using this

lemma delta_eq_adjoin_root_quadratic_presentation_3 : δ (embed_x hrep) = -(2 * embed_y_adjoin_root_quadratic_presentation hrep) := by
  have := hδ (MvPolynomial.X 1)
  rw [derivative_product] at this
  simpa [val, mv_aeval_x1_compat, MvPolynomial.pderiv_X] using this

lemma delta_maps_into_span (b : convex_closure O x) : δ b ∈ Ideal.span {embed_y_adjoin_root_quadratic_presentation hrep, aeval (embed_x hrep) (derivative a)} := by
  obtain ⟨q, rfl⟩ := mv_aeval_surjective hrep b
  rw [hδ, derivative_product, Ideal.mem_span_pair]
  refine ⟨-(2 * MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 1 q)),
    -MvPolynomial.aeval (val hrep) (MvPolynomial.pderiv 0 q), ?_⟩
  simp only [map_sub, map_neg, map_mul, mv_aeval_x1_compat, map_ofNat]
  simp only [val, Matrix.cons_val_zero, MvPolynomial.aeval_X]
  ring

lemma span_range_delta_eq_ideal (h2 : IsUnit (2 : O)) :
    Ideal.span (Set.range δ) = Ideal.span {embed_y_adjoin_root_quadratic_presentation hrep, aeval (embed_x hrep) (derivative a)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, rfl⟩
    exact delta_maps_into_span hrep hδ b
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    obtain ⟨u, hu⟩ := h2
    constructor
    · have e : embed_y_adjoin_root_quadratic_presentation hrep = -(algebraMap O (convex_closure O x) (u⁻¹ : Oˣ)) * δ (embed_x hrep) := by
        rw [delta_eq_adjoin_root_quadratic_presentation_3 hrep hδ]
        have : algebraMap O (convex_closure O x) (u⁻¹ : Oˣ) * 2 = 1 := by
          rw [← map_ofNat (algebraMap O (convex_closure O x)) 2, ← map_mul, ← hu, Units.inv_mul,
            map_one]
        linear_combination (-(embed_y_adjoin_root_quadratic_presentation hrep)) * this
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
    · have e : aeval (embed_x hrep) (derivative a) = -δ (embed_y_adjoin_root_quadratic_presentation hrep) := by rw [delta_eq_adjoin_root_quadratic_presentation_2 hrep hδ, neg_neg]
      rw [e]
      exact neg_mem (Ideal.subset_span ⟨_, rfl⟩)

end derivation_full_space_bound

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section derivation_extension_lattice_reduction
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
include hrep

lemma fin : Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) := by
  let pointwise_triple_operation : integralClosure (Algebra.adjoin O {x}) K := ⟨y, (embed_y_adjoin_root_quadratic_presentation hrep).2⟩
  classical
  refine ⟨⟨{1, pointwise_triple_operation}, ?_⟩⟩
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, q, hz⟩ := (hrep z).1 z.2
  rw [Finset.coe_insert, Finset.coe_singleton, Submodule.mem_span_pair]
  refine ⟨⟨aeval x p, aeval_mem_adjoin_singleton O x⟩,
    ⟨aeval x q, aeval_mem_adjoin_singleton O x⟩, ?_⟩
  apply Subtype.ext
  simp [Algebra.smul_def, hz, pointwise_triple_operation]

lemma fraction_ring_representation (hd : adjoin F {x, y} = ⊤) : IsFractionRing (convex_closure O x) K := by
  have key : ∀ z : K, z ∈ Subfield.closure (convex_closure O x : Set K) := by
    have hF : ∀ f : F, algebraMap F K f ∈ Subfield.closure (convex_closure O x : Set K) := by
      intro f
      rcases O.mem_or_inv_mem f with h | h
      · apply Subfield.subset_closure
        exact (convex_closure O x).algebraMap_mem (⟨f, h⟩ : O)
      · have : algebraMap F K f = (algebraMap F K f⁻¹)⁻¹ := by simp
        rw [this]
        apply inv_mem
        apply Subfield.subset_closure
        exact (convex_closure O x).algebraMap_mem (⟨f⁻¹, h⟩ : O)
    let S := (Subfield.closure (convex_closure O x : Set K)).toIntermediateField hF
    have hle : adjoin F {x, y} ≤ S := by
      rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Subfield.subset_closure (embed_x hrep).2, Subfield.subset_closure (embed_y_adjoin_root_quadratic_presentation hrep).2⟩
    intro z
    have : z ∈ S := hle (hd ▸ IntermediateField.mem_top)
    exact this
  apply IsFractionRing.of_field
  intro z
  obtain ⟨b, hb, c, hc, e⟩ := Subfield.mem_closure_iff.1 (key z)
  have hB : ∀ w ∈ Subring.closure (convex_closure O x : Set K), w ∈ convex_closure O x := by
    intro w hw
    exact (Subring.closure_le (t := (convex_closure O x).toSubring)).2 (fun _ h => h) hw
  exact ⟨⟨b, hB b hb⟩, ⟨c, hB c hc⟩, e.symm⟩

end derivation_extension_lattice_reduction

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section Lift
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

def lift_to_quotient_alg_hom {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) : convex_closure O x →ₐ[O] T :=
  (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := O) (val hrep))) φ (by
    intro q hq
    rw [ideal_kernel_characterization hrep hx hy h2] at hq
    have : Ideal.span {rel a} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hφ
    exact this hq)).comp (Ideal.quotientKerAlgEquivOfSurjective (mv_aeval_surjective hrep)).symm.toAlgHom

lemma lift_agrees_on_aeval {T : Type} [CommRing T] [Algebra O T] (φ : MvPolynomial (Fin 2) O →ₐ[O] T)
    (hφ : φ (rel a) = 0) (q : MvPolynomial (Fin 2) O) :
    lift_to_quotient_alg_hom hrep hx hy h2 φ hφ (MvPolynomial.aeval (val hrep) q) = φ q := by
  have e : MvPolynomial.aeval (val hrep) q =
      Ideal.quotientKerAlgEquivOfSurjective (mv_aeval_surjective hrep) (Ideal.Quotient.mk _ q) := rfl
  simp only [lift_to_quotient_alg_hom, AlgHom.comp_apply, e]
  erw [AlgEquiv.symm_apply_apply]
  rfl

omit hx hy h2 in
lemma alg_hom_unique_on_generators {T : Type} [CommRing T] [Algebra O T] (f g : convex_closure O x →ₐ[O] T)
    (h0 : f (embed_y_adjoin_root_quadratic_presentation hrep) = g (embed_y_adjoin_root_quadratic_presentation hrep)) (h1 : f (embed_x hrep) = g (embed_x hrep)) : f = g := by
  have e : f.comp (MvPolynomial.aeval (val hrep)) = g.comp (MvPolynomial.aeval (val hrep)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [val, h0, h1]
  ext b
  obtain ⟨q, rfl⟩ := mv_aeval_surjective hrep b
  exact AlgHom.congr_fun e q

omit hx hy h2 in
lemma eq_X0_aeval : embed_y_adjoin_root_quadratic_presentation hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 0) := by simp [val]

omit hx hy h2 in
lemma eq_X1_aeval : embed_x hrep = MvPolynomial.aeval (R := O) (val hrep) (MvPolynomial.X 1) := by simp [val]

end Lift

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section Final
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hx hy h2 in
lemma existence_of_separating_derivation (hU : Algebra.FormallyUnramified O (O[X] ⧸ Ideal.span {a, derivative a})) :
    Algebra.FormallyUnramified O
      (convex_closure O x ⧸ Ideal.span {embed_y_adjoin_root_quadratic_presentation hrep, aeval (embed_x hrep) (derivative a)}) := by
  set J := Ideal.span {embed_y_adjoin_root_quadratic_presentation hrep, aeval (embed_x hrep) (derivative a)} with left_kernel_of_one_minus_eps
  let φ : O[X] →ₐ[O] convex_closure O x ⧸ J := (Ideal.Quotient.mkₐ O J).comp (aeval (embed_x hrep))
  have h_alg_map_mem_2 : embed_y_adjoin_root_quadratic_presentation hrep ∈ J := Ideal.subset_span (by simp)
  have nonneg_product_2 : aeval (embed_x hrep) (derivative a) ∈ J := Ideal.subset_span (by simp)
  have hs : Function.Surjective φ := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, q, rfl⟩ := rep hrep b
    refine ⟨p, ?_⟩
    have hy0 : Ideal.Quotient.mk J (embed_y_adjoin_root_quadratic_presentation hrep) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h_alg_map_mem_2
    simp [φ, hy0]
  have hk : RingHom.ker φ = Ideal.span {a, derivative a} := by
    apply le_antisymm
    · intro p hp
      rw [RingHom.mem_ker] at hp
      have hm : aeval (embed_x hrep) p ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 hp
      obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hm
      obtain ⟨c1, c2, rfl⟩ := rep hrep c
      obtain ⟨d1, d2, rfl⟩ := rep hrep d
      have hsq := y_squared_relation hrep h2
      obtain ⟨h0, -⟩ := embedded_linear_independence hrep hx hy (p := p - c2 * a - d1 * derivative a)
        (q := -(c1 + d2 * derivative a)) (by
          simp only [map_sub, map_mul, map_add, map_neg]
          linear_combination (-1 : convex_closure O x) * hcd + aeval (embed_x hrep) c2 * hsq)
      rw [Ideal.mem_span_pair]
      exact ⟨c2, d1, by linear_combination -h0⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · show φ a = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [← y_squared_relation hrep h2]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_of_mem J h_alg_map_mem_2 2 (by norm_num))
      · show φ (derivative a) = 0
        simp only [φ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        exact Ideal.Quotient.eq_zero_iff_mem.2 nonneg_product_2
  exact Algebra.FormallyUnramified.of_equiv
    ((Ideal.quotientEquivAlgOfEq O hk.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hs))

variable {δ : Derivation O (convex_closure O x) (convex_closure O x)}
variable (hδ : ∀ p, δ (MvPolynomial.aeval (val hrep) p) =
  MvPolynomial.aeval (val hrep) (bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation (fun _ : Fin 1 => rel a) p))

include hδ in
lemma delta_vanishing_implies_X0_zero (h2u : IsUnit (2 : O)) {k : Type} [Field k] [Algebra O k] (p : convex_closure O x →ₐ[O] k)
    (hp : ∀ b, p (δ b) = 0) : p (embed_y_adjoin_root_quadratic_presentation hrep) = 0 := by
  have := hp (embed_x hrep)
  rw [delta_eq_adjoin_root_quadratic_presentation_3 hrep hδ, map_neg, map_mul, map_ofNat, neg_eq_zero] at this
  have two_pow_k_bound : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  exact (mul_eq_zero.1 this).resolve_left two_pow_k_bound

include hx hy h2 hδ in
lemma upper_range_set (h2u : IsUnit (2 : O)) (k : Type) [Field k] [Algebra O k] :
    Nonempty ({p : convex_closure O x →ₐ[O] k // ∀ b, p (δ b) = 0} ≃
      {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0}) := by
  have hc : ∀ c : {c : k // aeval c a = 0 ∧ aeval c a.derivative = 0},
      (MvPolynomial.aeval ![0, c.1] : MvPolynomial (Fin 2) O →ₐ[O] k) (rel a) = 0 := by
    intro c
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [c.2.1]
  have hcx : ∀ c, lift_to_quotient_alg_hom hrep hx hy h2 _ (hc c) (embed_x hrep) = c.1 := by
    intro c; rw [eq_X1_aeval hrep, lift_agrees_on_aeval]; simp
  have h_smul_eq_2 : ∀ c, lift_to_quotient_alg_hom hrep hx hy h2 _ (hc c) (embed_y_adjoin_root_quadratic_presentation hrep) = 0 := by
    intro c; rw [eq_X0_aeval hrep, lift_agrees_on_aeval]; simp
  refine ⟨{
    toFun := fun p => ⟨p.1 (embed_x hrep), ?_, ?_⟩
    invFun := fun c => ⟨lift_to_quotient_alg_hom hrep hx hy h2 _ (hc c), ?_⟩
    left_inv := ?_
    right_inv := ?_ }⟩
  · rw [Polynomial.aeval_algHom_apply, ← y_squared_relation hrep h2, map_pow, delta_vanishing_implies_X0_zero hrep hδ h2u p.1 p.2,
      zero_pow two_ne_zero]
  · rw [Polynomial.aeval_algHom_apply]
    have := p.2 (embed_y_adjoin_root_quadratic_presentation hrep)
    rwa [delta_eq_adjoin_root_quadratic_presentation_2 hrep hδ, map_neg, neg_eq_zero] at this
  · have hle : Ideal.span {embed_y_adjoin_root_quadratic_presentation hrep, aeval (embed_x hrep) (derivative a)} ≤
        RingHom.ker (lift_to_quotient_alg_hom hrep hx hy h2 _ (hc c)) := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨h_smul_eq_2 c, ?_⟩
      show _ = _
      rw [← Polynomial.aeval_algHom_apply, hcx c]
      exact c.2.2
    exact fun b => hle (delta_maps_into_span hrep hδ b)
  · intro p
    apply Subtype.ext
    apply alg_hom_unique_on_generators hrep
    · rw [h_smul_eq_2, delta_vanishing_implies_X0_zero hrep hδ h2u p.1 p.2]
    · rw [hcx]
  · intro c
    apply Subtype.ext
    exact hcx c

end Final

end adjoin_root_quadratic_presentation

namespace adjoin_root_quadratic_presentation

section Red
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {x y : K}
  {a : O[X]}
variable (hrep : ∀ z : K, z ∈ convex_closure O x ↔ ∃ p q : O[X], z = aeval x p + aeval x q * y)
variable (hx : Transcendental F x) (hy : y ∉ F⟮x⟯) (h2 : y ^ 2 = aeval x (a.map O.subtype))

include hrep hx hy h2 in
lemma subgroup_map (h2u : IsUnit (2 : O)) (hn : ∃ n, IsUnit (a.coeff n)) (k : Type) [Field k]
    [Algebra O k] :
    _root_.IsReduced (k ⊗[O] convex_closure O x) := by
  set A : k[X] := a.map (algebraMap O k) with ha_def_2
  have hA : A ≠ 0 := by
    obtain ⟨n, hn⟩ := hn
    intro h
    have := congrArg (coeff · n) h
    simp only [ha_def_2, coeff_map, coeff_zero] at this
    exact (hn.map (algebraMap O k)).ne_zero this
  have two_pow_k_bound : (2 : k) ≠ 0 := by
    have := h2u.map (algebraMap O k)
    rw [map_ofNat] at this
    exact this.ne_zero
  have := adjoin_root_is_reduced A hA two_pow_k_bound
  have h_analytic_2 : ∀ {T : Type} [CommRing T] [Algebra O T] [Algebra k T] [IsScalarTower O k T] (t : T),
      aeval t A = aeval t a := fun t => aeval_map_algebraMap k t a
  have h_succ_le_pow_two : aeval (AdjoinRoot.of (quadratic_char_poly A) Polynomial.X) a = AdjoinRoot.of (quadratic_char_poly A) A := by
    rw [← AdjoinRoot.algebraMap_eq, Polynomial.aeval_algebraMap_apply, ← h_analytic_2,
      aeval_X_left_apply]
  have hψ : (MvPolynomial.aeval ![AdjoinRoot.root (quadratic_char_poly A), AdjoinRoot.of (quadratic_char_poly A) Polynomial.X] :
      MvPolynomial (Fin 2) O →ₐ[O] AdjoinRoot (quadratic_char_poly A)) (rel a) = 0 := by
    rw [rel, map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp [h_succ_le_pow_two, root_squared_eq_A]
  let h_height_bound_30 := lift_to_quotient_alg_hom hrep hx hy h2 _ hψ
  let Ψ : k ⊗[O] convex_closure O x →ₐ[k] AdjoinRoot (quadratic_char_poly A) :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) h_height_bound_30 (fun _ _ => Commute.all _ _)
  have injectivity_proof : (quadratic_char_poly A).eval₂
      (aeval ((1 : k) ⊗ₜ[O] embed_x hrep) : k[X] →ₐ[k] k ⊗[O] convex_closure O x)
      ((1 : k) ⊗ₜ[O] embed_y_adjoin_root_quadratic_presentation hrep) = 0 := by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    simp only [AlgHom.coe_toRingHom]
    rw [h_analytic_2,
      show ((1 : k) ⊗ₜ[O] embed_x hrep) = Algebra.TensorProduct.includeRight (embed_x hrep) from rfl,
      Polynomial.aeval_algHom_apply, ← y_squared_relation hrep h2, map_pow]
    rfl
  let ker_cod_restrict : AdjoinRoot (quadratic_char_poly A) →ₐ[k] k ⊗[O] convex_closure O x :=
    AdjoinRoot.liftAlgHom (quadratic_char_poly A) (aeval ((1 : k) ⊗ₜ[O] embed_x hrep)) ((1 : k) ⊗ₜ[O] embed_y_adjoin_root_quadratic_presentation hrep)
      injectivity_proof
  have e : ker_cod_restrict.comp Ψ = AlgHom.id k _ := by
    apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    apply alg_hom_unique_on_generators hrep
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] embed_y_adjoin_root_quadratic_presentation hrep) = h_height_bound_30 (embed_y_adjoin_root_quadratic_presentation hrep) by simp [Ψ]]
      rw [show h_height_bound_30 (embed_y_adjoin_root_quadratic_presentation hrep) = AdjoinRoot.root (quadratic_char_poly A) by
        simp only [h_height_bound_30]; rw [eq_X0_aeval hrep, lift_agrees_on_aeval]; simp]
      simp [ker_cod_restrict]
    · simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
      rw [show Ψ ((1 : k) ⊗ₜ[O] embed_x hrep) = h_height_bound_30 (embed_x hrep) by simp [Ψ]]
      rw [show h_height_bound_30 (embed_x hrep) = AdjoinRoot.of (quadratic_char_poly A) Polynomial.X by
        simp only [h_height_bound_30]; rw [eq_X1_aeval hrep, lift_agrees_on_aeval]; simp]
      simp [ker_cod_restrict]
  refine isReduced_of_injective Ψ (fun s t h => ?_)
  have := congrArg ker_cod_restrict h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, e] at this

end Red

end adjoin_root_quadratic_presentation

theorem adjoin_root_quadratic_presentation : main_implication_chain_main_implication_chain_3 := by
  intro left_kernel_of_one_minus_eps coproduct_pair_prop F K _ _ _ O _ x y a h2u hd hsq hn hU
  have hrep := fun z => coproduct_pair_prop F K O x y a h2u hd hsq z
  obtain ⟨hx, hadj, hy2, hy⟩ := hd
  obtain ⟨δ, hδ⟩ := left_kernel_of_one_minus_eps O (convex_closure O x) 1 (adjoin_root_quadratic_presentation.algebra_presentation_from_quadratic hrep hx hy hy2)
  have h_delta_prime_bound : ∀ p, δ (MvPolynomial.aeval (adjoin_root_quadratic_presentation.val hrep) p) =
      MvPolynomial.aeval (adjoin_root_quadratic_presentation.val hrep)
        (bounded_height_framework.smooth_proper_integral_curve.jacobian_determinant_field_extension_valuation (fun _ : Fin 1 => adjoin_root_quadratic_presentation.rel a) p) := hδ
  refine ⟨adjoin_root_quadratic_presentation.fin hrep, adjoin_root_quadratic_presentation.fraction_ring_representation hrep hadj,
    fun k _ _ => adjoin_root_quadratic_presentation.subgroup_map hrep hx hy hy2 h2u hn k, δ, ?_, ⟨1, _, hδ⟩, ?_,
    fun k _ _ => adjoin_root_quadratic_presentation.upper_range_set hrep hx hy hy2 h_delta_prime_bound h2u k⟩
  · intro h
    obtain ⟨u, hu⟩ := h2u
    have h0 : (2 : convex_closure O x) * adjoin_root_quadratic_presentation.embed_y_adjoin_root_quadratic_presentation hrep = 0 := by
      have := adjoin_root_quadratic_presentation.delta_eq_adjoin_root_quadratic_presentation_3 hrep h_delta_prime_bound
      rw [h, Derivation.zero_apply] at this
      simpa using this.symm
    have hinv : algebraMap O (convex_closure O x) (u⁻¹ : Oˣ) * 2 = 1 := by
      rw [← map_ofNat (algebraMap O (convex_closure O x)) 2, ← map_mul, ← hu, Units.inv_mul, map_one]
    have hz : adjoin_root_quadratic_presentation.embed_y_adjoin_root_quadratic_presentation hrep = 0 := by
      calc adjoin_root_quadratic_presentation.embed_y_adjoin_root_quadratic_presentation hrep
          = (algebraMap O (convex_closure O x) (u⁻¹ : Oˣ) * 2) * adjoin_root_quadratic_presentation.embed_y_adjoin_root_quadratic_presentation hrep := by
            rw [hinv, one_mul]
        _ = algebraMap O (convex_closure O x) (u⁻¹ : Oˣ) * (2 * adjoin_root_quadratic_presentation.embed_y_adjoin_root_quadratic_presentation hrep) := by ring
        _ = 0 := by rw [h0, mul_zero]
    apply hy
    have : y = 0 := congrArg Subtype.val hz
    rw [this]
    exact zero_mem _
  · unfold bounded_height_framework.smooth_proper_integral_curve.derivation_formally_unramified
    rw [adjoin_root_quadratic_presentation.span_range_delta_eq_ideal hrep h_delta_prime_bound h2u]
    exact adjoin_root_quadratic_presentation.existence_of_separating_derivation hrep hx hy hy2 hU

end bounded_height_framework.scheme_height_bounds.full_equivalence_data
