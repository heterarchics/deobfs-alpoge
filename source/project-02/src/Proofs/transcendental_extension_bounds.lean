import Proofs.monomial_valuation_span

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal TensorProduct

structure extended_structure_prop_extended_scheme_height_properties : Prop extends main_prop_structure where
  height_equivalence_2 : height_equivalence
  height_degree_bound : height_degree_bound_extended_scheme_height_properties
  module_height_optimality_2 : module_height_optimality
  transcendental_char : transcendental_module_characterization
  lattice : padic_integrality
  index : index_type_resolution_approximation_system
  wedge : lattice_determinant_property
  gauge : subadditive_monotone_functional
  hermitian_invariants : hermitian_invariant_properties
  points : irreducibility_height_bounds
  rank_formula_2 : rank_formula
  cone_property_2_good_section_axioms : good_section_axioms

namespace transcendental_extension_counting
section
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] {C : smooth_proper_integral_curve E}
  {C' : smooth_proper_integral_curve L} {p : C'.X ⟶ C.X} {d : Derivation E C.field C.field} {t : C.field}

theorem existence_bounded_section (k : main_prop_structure) (hp : scheme_pullback_condition p) (ht : Transcendental E t) (hd : ∀ u, D E _ u = d u • D E _ t) :
    ∃ (_ : Algebra C.field C'.field) (_ : Algebra E C'.field) (_ : IsScalarTower E C.field C'.field)
      (_ : IsScalarTower E L C'.field) (d' : Derivation L C'.field C'.field),
      IntermediateField.adjoin L (Set.range (algebraMap C.field C'.field)) = ⊤ ∧
      (∀ a, d' (algebraMap C.field C'.field a) = algebraMap C.field C'.field (d a)) ∧
      (∀ u, D L _ u = d' u • D L _ (algebraMap C.field C'.field t)) ∧ d' (algebraMap C.field C'.field t) = 1 ∧
        Transcendental L (algebraMap C.field C'.field t) := by
  obtain ⟨i, hi1, norm_inv_two_i_complex_le_one, -⟩ := k.field_morphism_lift E L C C' p hp
  let a1 : Algebra C.field C'.field := i.toAlgebra
  let a2 : Algebra E C'.field := ((algebraMap L C'.field).comp (algebraMap E L)).toAlgebra
  have a3 : IsScalarTower E C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have a_le_t_minus_invR_times_J_with_Q : IsScalarTower E L C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have h := ((k.pushout_preserves E C.field L C'.field (k.feasible_set_def E C).1 inferInstance norm_inv_two_i_complex_le_one).2.2 t ht).1
  obtain ⟨d', h1, h2, -⟩ := Scheme.differential_form_properties k.toscheme_data_bundle L C' _ h
  refine ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, d', norm_inv_two_i_complex_le_one, fun a => ?_, h2, h1, h⟩
  let δ : Derivation E C.field C'.field := (d'.restrictScalars E).compAlgebraMap C.field
  have key : δ a = d a • δ t := by
    rw [← Derivation.liftKaehlerDifferential_comp_D, hd a, LinearMap.map_smul,
      Derivation.liftKaehlerDifferential_comp_D]
  exact key.trans (by rw [show δ t = 1 from h1, Algebra.smul_def, mul_one])

theorem val_tendsto_inf (k : extended_structure_prop_extended_scheme_height_properties) (hp : scheme_pullback_condition p) {m : ℕ} (hm : 0 < m) {h : ℝ} (hV : mordell_weil_height_bound C' m (finrank E L * h)) :
    mordell_weil_height_bound C m h := by
  obtain ⟨t, ht, -⟩ := (k.feasible_set_def E C).1.1
  obtain ⟨d, d1, d2, -⟩ := Scheme.differential_form_properties k.toscheme_data_bundle E C t ht
  obtain ⟨_, _, _, _, d', e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := existence_bounded_section k.tomain_prop_structure hp ht d2
  exact (k.height_equivalence_2 E C d t m h ht d1 d2 hm).2 (k.height_degree_bound E _ (k.feasible_set_def E C).1 d t m ht d1 d2 hm L _ d' e1 e2 eval_one_neg_three_sum_twelve h
    ((k.height_equivalence_2 L C' d' _ m _ eval_zero_neg_poly_eq_t_minus_three_sq eval_one_plus_three_sum_twelve eval_one_neg_three_sum_twelve hm).1 hV))

end

section
variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve E} {C'' : smooth_proper_integral_curve L}

theorem spec_comp : spec (algebraMap E L) ≫ spec (algebraMap F E) = spec (algebraMap F L) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

theorem comp {p : C'.X ⟶ C.X} {q : C''.X ⟶ C'.X} (hp : scheme_pullback_condition p) (hq : scheme_pullback_condition q) : 
    scheme_pullback_condition (q ≫ p) := by
  have h := IsPullback.paste_horiz hq hp
  rwa [spec_comp] at h

theorem ring_hom_lifting {p : C'.X ⟶ C.X} {r : C''.X ⟶ C.X} (hp : scheme_pullback_condition p) (hr : scheme_pullback_condition r) :
    ∃ q : C''.X ⟶ C'.X, scheme_pullback_condition q :=
  ⟨_, IsPullback.of_right' (h₂₁ := spec (algebraMap E L)) (by rwa [spec_comp]) hp⟩

end

theorem derivation_common_divisor (F E L : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] : ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra E M) (_ : Algebra L M)
      (_ : Algebra F M), IsScalarTower F E M ∧ IsScalarTower F L M := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (E ⊗[F] L)
  let _ := Ideal.Quotient.field I
  let a : Algebra L (E ⊗[F] L ⧸ I) :=
    ((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).toRingHom.toAlgebra
  have : Module.Finite E (E ⊗[F] L ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ E I).toLinearMap (Ideal.Quotient.mkₐ_surjective E I)
  exact ⟨E ⊗[F] L ⧸ I, inferInstance, NumberField.of_module_finite E _, inferInstance, a, inferInstance, inferInstance,
    .of_algebraMap_eq fun x => (((Ideal.Quotient.mkₐ F I).comp Algebra.TensorProduct.includeRight).commutes x).symm⟩

theorem punctured_nhdb_image_power (E : Type) [Field E] [NumberField E] : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra E L)
    (i : L), i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure E) two_pos
  have : FiniteDimensional E (IntermediateField.adjoin E {i}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral i)
  exact ⟨IntermediateField.adjoin E {i}, inferInstance, NumberField.of_module_finite E _, inferInstance,
    IntermediateField.AdjoinSimple.gen E i, Subtype.ext hi⟩

theorem frame_degree_eq_nm (k : extended_structure_prop_extended_scheme_height_properties) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {C : smooth_proper_integral_curve F} {C' : smooth_proper_integral_curve E} {p : C'.X ⟶ C.X} (hp : scheme_pullback_condition p)
    {d : Derivation E C'.field C'.field} {t : C'.field} {m n : ℕ} {M : Submodule (𝓞 E) C'.field} {s : Fin n → C'.field}
    (ht : Transcendental E t) (d1 : d t = 1) (d2 : ∀ u, D E _ u = d u • D E _ t) (hm : 0 < m) (hA : existence_of_covering_family_extended_scheme_height_properties d)
    (hM : (M : Set C'.field) = kahler_span d m) (hs : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s) (hs' : ∀ j, s j ∈ M) :
    frame_degree C m = log_index_minus_sum M m s t / finrank F E := by
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  refine IsLeast.csInf_eq ⟨fun L _ _ _ group_action_orbit_separation graph_subalgebra hL => ?_, fun h hh => ?_⟩
  · obtain ⟨N, _, _, _, _, _, _, _⟩ := derivation_common_divisor F E L
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.base_change_compatibility_condition_holds E N C'
    obtain ⟨r, hr⟩ := ring_hom_lifting hL (comp hp hq)
    obtain ⟨_, _, _, _, d', e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := existence_bounded_section k.tomain_prop_structure hq ht d2
    refine val_tendsto_inf k hr hm ((k.height_equivalence_2 N C'' d' _ m _ eval_zero_neg_poly_eq_t_minus_three_sq eval_one_plus_three_sum_twelve eval_one_neg_three_sum_twelve hm).2 ?_)
    convert (k.module_height_optimality_2 E _ (k.feasible_set_def E C').1 d t m ht d1 d2 hm N _ d' e1 e2 eval_one_neg_three_sum_twelve hA M n s hM hs hs').1 using 1
    have h1 : (finrank F L : ℝ) * finrank L N = finrank F E * finrank E N := by
      exact_mod_cast (finrank_mul_finrank F L N).trans (finrank_mul_finrank F E N).symm
    rw [← mul_assoc, mul_comm (finrank L N : ℝ), h1]
    field_simp
  · obtain ⟨N, _, _, _, hi⟩ := punctured_nhdb_image_power E
    let _ : Algebra F N := ((algebraMap E N).comp (algebraMap F E)).toAlgebra
    have : IsScalarTower F E N := .of_algebraMap_eq fun _ => rfl
    obtain ⟨⟨C'', q, hq⟩, -⟩ := k.base_change_compatibility_condition_holds E N C'
    obtain ⟨_, _, _, _, d', e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := existence_bounded_section k.tomain_prop_structure hq ht d2
    have h1 := (k.module_height_optimality_2 E _ (k.feasible_set_def E C').1 d t m ht d1 d2 hm N _ d' e1 e2 eval_one_neg_three_sum_twelve hA M n s hM hs hs').2 hi _
      ((k.height_equivalence_2 N C'' d' _ m _ eval_zero_neg_poly_eq_t_minus_three_sq eval_one_plus_three_sum_twelve eval_one_neg_three_sum_twelve hm).1 (hh N C'' _ (comp hp hq)))
    rw [← finrank_mul_finrank F E N, Nat.cast_mul, mul_comm (finrank F E : ℝ), mul_assoc] at h1
    exact (div_le_iff₀' pos).2 (le_of_mul_le_mul_left h1 (Nat.cast_pos.2 finrank_pos))

variable {E : Type} [Field E] [NumberField E] {C : smooth_proper_integral_curve E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {m : ℕ}

theorem existence_derivation_and_module_isomorphism (k : extended_structure_prop_extended_scheme_height_properties) (hf : full_reduction_structure_axioms C f i) (hm : 0 < m) {t : C.field} (ht : Transcendental E t) :
    ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field) (e : M ≃ₗ[𝓞 E] differential_submodule C f i m), d t = 1 ∧
      (∀ u, D E _ u = d u • D E _ t) ∧ existence_of_covering_family_extended_scheme_height_properties d ∧ (M : Set C.field) = kahler_span d m ∧ M.FG ∧
      (∀ φ, is_wth_power_form d m φ ↔ φ ∈ Submodule.span E (M : Set C.field)) ∧ ∀ φ, (e φ).1 = φ.1 • omega_tprod E m (D E _ t) := by
  obtain ⟨d, d1, d2, -⟩ := Scheme.differential_form_properties k.toscheme_data_bundle E C t ht
  obtain ⟨hA, hH⟩ := k.transcendental_char E C 𝒳 f i m hf hm d t ht d1 d2
  obtain ⟨M, m1, double_poly_map, implication_chain_7⟩ := k.lattice E _ (k.feasible_set_def E C).1 d t m ht d1 d2 hm hA
  let g : C.field ≃ₗ[𝓞 E] ⨂[C.field]^m Ω[C.field⁄E] := (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton C.field _ (omega_tprod E m (D E _ t))) (trivial_eq.bijective_scalar_multiplication C k.tomain_prop_structure ht m)).restrictScalars _
  refine ⟨d, M, g.ofSubmodules M _ ?_, d1, d2, hA, m1, double_poly_map, implication_chain_7, fun _ => rfl⟩
  ext ω
  obtain ⟨φ, rfl⟩ := g.surjective ω
  rw [Submodule.mem_map_equiv, g.symm_apply_apply, ← SetLike.mem_coe, m1]
  exact (hH φ).symm

theorem unique_interval_index_strict_mono {R V N : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
    {M : Submodule R V} (e : M ≃ₗ[R] N) {n : ℕ} (s : Fin n → M) :
    index M (fun j => (s j).1) = Nat.card (N ⧸ Submodule.span R (.range fun j => e (s j))) := by
  have h : (Submodule.span R (.range fun j => (s j).1)).submoduleOf M = Submodule.span R (.range s) := by
    rw [Submodule.submoduleOf, show (fun j => (s j).1) = M.subtype ∘ s from rfl, Set.range_comp, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective M.injective_subtype]
  refine Eq.trans (b := Nat.card (M ⧸ (Submodule.span R (.range fun j => (s j).1)).submoduleOf M)) rfl ?_
  rw [h]
  exact Nat.card_congr (Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_span, ← Set.range_comp]; rfl)).toEquiv

theorem build_frame (k : extended_structure_prop_extended_scheme_height_properties) (hf : full_reduction_structure_axioms C f i) (hm : 0 < m) {n : ℕ} {ξ : Fin n → differential_submodule C f i m} {s : Fin n → C.field}
    {t : C.field} (h : base_change_fiber_data C f i m ξ s t) : ∃ (d : Derivation E C.field C.field) (M : Submodule (𝓞 E) C.field),
      d t = 1 ∧ (∀ u, D E _ u = d u • D E _ t) ∧ existence_of_covering_family_extended_scheme_height_properties d ∧ (M : Set C.field) = kahler_span d m ∧ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s ∧
      (∀ j, s j ∈ M) ∧ index M s ≠ 0 ∧ exterior_power_cokernel_card (𝓞 E) ξ = index M s ∧
        index M s = Nat.card (differential_submodule C f i m ⧸ Submodule.span (𝓞 E) (.range ξ)) := by
  obtain ⟨d, M, e, d1, d2, hA, m1, double_poly_map, implication_chain_7, he⟩ := existence_derivation_and_module_isomorphism k hf hm h.coordinate
  obtain ⟨r, rfl⟩ : ∃ r : Fin n → M, ξ = fun j => e (r j) := ⟨fun j => e.symm (ξ j), by simp⟩
  obtain rfl : s = fun j => (r j).1 := funext fun j =>
    (trivial_eq.bijective_scalar_multiplication C k.tomain_prop_structure h.coordinate m).1 ((h.eq j).symm.trans (he _))
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 double_poly_map
  have : Module.Finite (𝓞 E) (differential_submodule C f i m) := .equiv e
  have : IsTorsionFree (𝓞 E) (differential_submodule C f i m) := e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)
  have r1 : LinearIndependent (𝓞 E) r := LinearIndependent.of_comp e.toLinearMap h.independent
  have r2 : LinearIndependent E fun j => (r j).1 :=
    (LinearIndependent.iff_fractionRing (𝓞 E) E).1 (r1.map' M.subtype M.ker_subtype)
  have real_inequality_convexity : (M : Set C.field) ⊆ Submodule.span E (.range fun j => (r j).1) := fun φ hφ => by_contra fun hn => by
    have h1 := (LinearIndependent.iff_fractionRing (𝓞 E) E).2 (linearIndependent_finCons.2 ⟨r2, hn⟩)
    have h2 : LinearIndependent (𝓞 E) (Fin.cons ⟨φ, hφ⟩ r : Fin (n + 1) → M) :=
      .of_comp M.subtype (by rwa [Fin.comp_cons])
    simpa [e.finrank_eq, h.rank] using h2.fintype_card_le_finrank
  refine ⟨d, M, d1, d2, hA, m1, ⟨r2, fun φ => (implication_chain_7 φ).trans ⟨fun hφ => Submodule.span_le.2 real_inequality_convexity hφ,
    fun hφ => Submodule.span_mono ?_ hφ⟩⟩, fun j => (r j).2, (k.index E _ M n _ double_poly_map r2 (fun j => (r j).2) real_inequality_convexity).1,
    (k.wedge E _ n _ h.rank h.independent).trans (unique_interval_index_strict_mono e r).symm, unique_interval_index_strict_mono e r⟩
  rintro _ ⟨j, rfl⟩
  exact (r j).2

theorem norm_eq_determinant (k : extended_structure_prop_extended_scheme_height_properties) (hm : 0 < m) {n : ℕ} {s : Fin n → C.field} {t : C.field} (ht : Transcendental E t)
    (σ : E →+* ℂ) (hg : norm_structure_extended_scheme_height_properties m (character_integral_power_mean σ m s t)) {a : ℝ≥0} (ha : 0 < a) :
    adelic_infimum_product C a σ m s t = a ^ (n * m / 2 : ℝ) * hermite_minimum_norm m (character_integral_power_mean σ m s t) := by
  rw [← (k.hermitian_invariants m n _ hm hg).2.2.1 a ha]
  simp only [adelic_infimum_product, hermite_minimum_norm, k.points E C a σ m n s t _ ht]

end transcendental_extension_counting
open transcendental_extension_counting

theorem transcendental_extension_counting (k : extended_structure_prop_extended_scheme_height_properties) : height_inequality_with_log_term := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf m n ξ s t a hm h ha
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', -, hw, -⟩ := build_frame k hf hm h
  have hg := fun σ => (k.gauge E _ (k.feasible_set_def E C').1 d t m h.coordinate d1 d2 hm σ n s).2.2 hs
  have h1 : ∀ σ, Real.log (adelic_infimum_product C' a σ m s t).toReal =
      n * m / 2 * Real.log a + Real.log (hermite_minimum_norm m (character_integral_power_mean σ m s t)).toReal := fun σ => by
    have h2 := k.hermitian_invariants m n _ hm (hg σ)
    have h3 : (0 : ℝ) < a := ha
    rw [norm_eq_determinant k hm h.coordinate σ (hg σ) ha, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
      Real.log_mul (Real.rpow_pos_of_pos h3 _).ne' (ENNReal.toReal_pos h2.1.ne' h2.2.1.ne).ne', Real.log_rpow h3]
  have pos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 finrank_pos
  rw [frame_degree_eq_nm k hp h.coordinate d1 d2 hm hA hM hs hs', arithmetic_log_ratio, log_index_minus_sum, hw]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
  rw [← finrank_mul_finrank ℚ F E, Nat.cast_mul]
  field_simp
  ring

theorem corollary_or_secondary_result (k : extended_structure_prop_extended_scheme_height_properties) : height_comparison_axioms := by
  intro E _ _ C 𝒳 f i m hf hm
  refine ⟨fun t ht => ?_, fun n ξ s t a h ha => ?_⟩
  · obtain ⟨d, M, e, -, -, -, -, double_poly_map, -, he⟩ := existence_derivation_and_module_isomorphism k hf hm ht
    have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.2 double_poly_map
    obtain ⟨r, hr⟩ := exists_linearIndependent_of_le_finrank (R := 𝓞 E) (M := M) le_rfl
    exact ⟨_, fun j => e (r j), fun j => r j, e.finrank_eq.symm, hr.map' e.toLinearMap e.ker, ht, fun j => he _⟩
  obtain ⟨d, M, d1, d2, hA, hM, hs, hs', h0, hw, hc⟩ := build_frame k hf hm h
  have hg := fun σ => k.gauge E _ (k.feasible_set_def E C).1 d t m h.coordinate d1 d2 hm σ n s
  have a0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
  refine ⟨hw ▸ h0, hw.trans hc, fun σ => ?_, fun σ c => ?_, fun index_map_2 s' t' h' => ?_⟩
  · have h1 := (hg σ).2.2 hs
    have h2 := k.hermitian_invariants m n _ hm h1
    rw [norm_eq_determinant k hm h.coordinate σ h1 ha]
    refine ⟨ENNReal.mul_pos (ENNReal.rpow_pos (pos_iff_ne_zero.2 a0) ENNReal.coe_ne_top).ne' h2.1.ne',
      ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top) h2.2.1, fun c hc => ?_⟩
    rw [k.points E C a σ m n s t _ h.coordinate]
    exact ⟨ENNReal.mul_pos a0 (h1.pos c hc).ne', ENNReal.mul_lt_top ENNReal.coe_lt_top (h1.finite c)⟩
  · rw [k.points E C a σ m n s t _ h.coordinate, (hg σ).1, k.lindelof_match]
  · have hp : scheme_pullback_condition (𝟙 C.X) := by
      simpa [smooth_proper_integral_curve.scheme_pullback_condition] using IsPullback.id_horiz C.hom
    simpa using (transcendental_extension_counting k E E C C _ 𝒳 f i hp hf m n index_map_2 s' t' 1 hm h' one_pos).symm.trans
      (transcendental_extension_counting k E E C C _ 𝒳 f i hp hf m n ξ s t a hm h ha)

theorem genus_rank_formula_from_extended_structure (k : extended_structure_prop_extended_scheme_height_properties) : genus_rank_formula := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp hf hg
  rw [← ((k.base_change_compatibility_condition_holds F E C).2 C' p hp).1] at hg ⊢
  have h : ∀ m, 0 < m → finrank (𝓞 E) (differential_submodule C' f i m) = finrank E (C'.submodule_infimum_outside_set ∅ m) := fun m hm => by
    obtain ⟨t, ht, -⟩ := (k.feasible_set_def E C').1.1
    obtain ⟨n, ξ, s, h⟩ := (corollary_or_secondary_result k E C' 𝒳 f i m hf hm).1 t ht
    obtain ⟨d, M, d1, -, -, -, hs, -⟩ := build_frame k hf hm h
    rw [h.rank, ← (trivial_eq.span_range_smul_eq_iff C' k.tomain_prop_structure ht d1 m s).2 hs.2, finrank_span_eq_card, Fintype.card_fin]
    exact hs.1.map' ((LinearMap.toSpanSingleton C'.field _ (omega_tprod E m (D E _ t))).restrictScalars E)
      (LinearMap.ker_eq_bot.2 (trivial_eq.bijective_scalar_multiplication C' k.tomain_prop_structure ht m).1)
  exact ⟨(h 1 one_pos).trans (k.rank_formula_2 E C' hg).1, fun m hm => (h m (by omega)).trans ((k.rank_formula_2 E C' hg).2 m hm)⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
