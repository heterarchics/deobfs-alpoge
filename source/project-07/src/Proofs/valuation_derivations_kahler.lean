module
public import Proofs.power_series_hom_ext

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

private lemma val_equals_phi_on_A {L F : Type} [Field L] [Field F] (z : valuation_data_diophantine_approximation_framework_2 L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold valuation_data_diophantine_approximation_framework_2.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma aeval_map_eq_eval2_comp {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : valuation_data_diophantine_approximation_framework_2 L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (one_point_to_dual z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [one_point_to_dual, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [val_equals_phi_on_A z]
  rfl

private lemma map_commutes_with_derivative_heights_valuations_kahler {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma sum_derivations_eval {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : witt_polynomial_data F K}
  {y : K} {H : ℝ} {q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K} {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ Empty)}
  {z : valuation_data_diophantine_approximation_framework_2 P.L F}

private lemma s_b_in_q_j_component {j : 𝓑.witt_polynomial_data_index_type} (hq : witt_vector_construction 𝓑 y H (q j)) (b : 𝓑.witt_polynomial_data_index_type) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma stays_in_A (hq : ∀ j, witt_vector_construction 𝓑 y H (q j)) (hn : separating_valuations_heights_valuations_kahler 𝓑 q)
    (hz : derivation_valuation_ring P z (Sum.elim q Empty.elim)) (a : 𝓑.witt_polynomial_data_index_type) {f : P.L} (hf : f ∈ z.A) :
    derived_automorphism P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = valuation_apply_x (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (s_b_in_q_j_component (hq j) b)
  let canonical_measure_existence_and_properties : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => one_point_coords P (.inl j) b) = z.A.subtype.mapMatrix canonical_measure_existence_and_properties := by
    ext j b
    rfl
  have det_bound_divisibility : (Matrix.of fun j b => one_point_coords P (.inl j) b).det = (canonical_measure_existence_and_properties.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have complex_sign_to_zmod2 : z.val (canonical_measure_existence_and_properties.det : P.L) ≠ 0 := by
    rw [val_equals_phi_on_A, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, canonical_measure_existence_and_properties]
    rw [← val_equals_phi_on_A z]
    exact (hmem j b).2
  have hinv : ((canonical_measure_existence_and_properties.det : P.L))⁻¹ ∈ z.A := hz.inv _ canonical_measure_existence_and_properties.det.2 complex_sign_to_zmod2
  have hentry : ∀ a' j, (Matrix.of fun j b => one_point_coords P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, det_bound_divisibility, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (canonical_measure_existence_and_properties.adjugate a' j).2
  rw [derived_automorphism, sum_derivations_eval]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.upper_range_set_is_closed _ f hf)

private abbrev mapped_subring_range (z : valuation_data_diophantine_approximation_framework_2 P.L F) : Subring (MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) :=
  (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) z.A.subtype).range

omit [NumberField F] in
private lemma coeff_in_valuation_ring_heights_valuations_kahler {p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L} (hp : p ∈ mapped_subring_range z)
    (β : 𝓑.witt_polynomial_data_index_type →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma constant_poly_in_set {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) ∈ mapped_subring_range z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma preserves_mv_poly_range (hq : ∀ j, witt_vector_construction 𝓑 y H (q j)) (hn : separating_valuations_heights_valuations_kahler 𝓑 q)
    (hz : derivation_valuation_ring P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.witt_polynomial_data_index_type P.L}
    (hp : p ∈ mapped_subring_range z) : mv_polynomial_derivation_lift P p ∈ mapped_subring_range z := by
  rw [mv_polynomial_derivation_lift]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := stays_in_A hq hn hz a (coeff_in_valuation_ring_heights_valuations_kahler hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma coeff_poly_in_set (hq : ∀ j, witt_vector_construction 𝓑 y H (q j)) (hn : separating_valuations_heights_valuations_kahler 𝓑 q)
    (hz : derivation_valuation_ring P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    partial_derivative_coeff_test_matrix_bilinear_expansion P f m ∈ mapped_subring_range z := by
  have tower_growth_result : ∀ n, (mv_polynomial_derivation_lift P)^[n] (MvPolynomial.C f) ∈ mapped_subring_range z := by
    intro n
    induction n with
    | zero => exact constant_poly_in_set hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact preserves_mv_poly_range hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [partial_derivative_coeff_test_matrix_bilinear_expansion, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (constant_poly_in_set hfac) (tower_growth_result m)

private lemma lift_ring_hom_to_subring (hq : ∀ j, witt_vector_construction 𝓑 y H (q j)) (hn : separating_valuations_heights_valuations_kahler 𝓑 q)
    (hz : derivation_valuation_ring P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.witt_polynomial_data_index_type P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = partial_derivative_coeff_test_matrix_bilinear_expansion P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.witt_polynomial_data_index_type z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.witt_polynomial_data_index_type z.A) →+* PowerSeries (MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, partial_derivative_coeff_test_matrix_bilinear_expansion P f m ∈ mapped_subring_range z := coeff_poly_in_set hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem power_series_ring_hom_existence_result : power_series_ring_hom_existence := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, h_continuous_2, h_poly_ideal⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := lift_ring_hom_to_subring hq hn hz T h_continuous_2
  set ev : MvPolynomial 𝓑.witt_polynomial_data_index_type z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← h_continuous_2, ← hT', PowerSeries.coeff_map,
      aeval_map_eq_eval2_comp]
    rfl
  · have hfl : ∀ a, derived_automorphism P a (f : P.L) ∈ z.A := fun a => stays_in_A hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have derivative_eq : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.witt_polynomial_data_index_type P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (derived_automorphism P a g) := h_poly_ideal
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.witt_polynomial_data_index_type) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.witt_polynomial_data_index_type z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [map_commutes_with_derivative_heights_valuations_kahler, hT', derivative_eq, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← map_commutes_with_derivative_heights_valuations_kahler, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end valuation_height_bounds_4.heights_valuations_kahler
