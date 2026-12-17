module
public import Proofs.reduction_submodule_setup
public import Proofs.unit_ball_submodule
public import Proofs.bounded_place_transfer
public import Proofs.conductor_discriminant_bound
public import Proofs.transcendental_valuation_extension

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField IsDedekindDomain diophantine_approximation_height_bounds Module

theorem reduction_data_structure_linear_recurrence_and_polynomial_bounds.scalar_mul_preserves_reduction_set {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : reduction_data_structure_linear_recurrence_and_polynomial_bounds K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.closure_system_sublattice x n) : c • h ∈ r.closure_system_sublattice x n := by
  have hh' : r.reduction.section_membership_condition F x r.coord n h := hh
  show r.reduction.section_membership_condition F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem basis_span_submodule {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem reduction_set_eq_span {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : reduction_data_structure_linear_recurrence_and_polynomial_bounds K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = degree_submodule F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.section_membership_condition F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    integral_span_submodule l u = r.closure_system_sublattice x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.section_membership_condition F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem transcendental_element_existence_linear_recurrence_and_polynomial_bounds {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [valuation_derivation_degree.V.transcendental_extension_class_valuation_derivation_degree (AlgebraicClosure F) L]
    (hgen : valuation_derivation_degree.V.genus_2 (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, exists_good_base_change K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, reduction_data_structure_linear_recurrence_and_polynomial_bounds K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (quadratic_in_m_t g d) → K),
      (geometric_setup_linear_recurrence_and_polynomial_bounds.mk F K L hd hgen x hx S r).generating_condition_with_local J e := by
  classical
  obtain ⟨x, hx⟩ := exists_transcendental_element F K (AlgebraicClosure F) L
  have hg' : 2 ≤ valuation_derivation_degree.V.genus_2 (AlgebraicClosure F) L := hgen ▸ hg
  have := power_submodule_finite_dimensional (AlgebraicClosure F) L hx 4
  have hr : finrank F (degree_submodule F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [power_submodule_rank_formula (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have span_eq_3 : Submodule.span F (Set.range b') = degree_submodule F (AlgebraicClosure F) L x 4 := basis_span_submodule b
  have h_linear_indep_5 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (degree_submodule F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have moller_column_decomposition : char_p_frobenius_coefficients.dual_derivation F x x = 1 := (algebraMap K L).injective (by
    rw [commutes_with_algebra_map_linear_recurrence_and_polynomial_bounds (AlgebraicClosure F) L hx,
      char_p_frobenius_coefficients.differential_at_tangent_vector_of_unit (transcendental_implies_valuation_condition (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := transcendental_valuation_extension_linear_recurrence_and_polynomial_bounds (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => h_linear_indep_5
  have key : ∀ l (hl : l ∉ S), ∃ (r : reduction_data_structure_linear_recurrence_and_polynomial_bounds K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = degree_submodule F (AlgebraicClosure F) L x 4 ∧
      integral_span_submodule l u = r.closure_system_sublattice x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases h_u_exists : l ∈ T
    · obtain ⟨index_degree, sum_type_with_bool_pair, _, _, _, _, _, R, h_lies_over_3, cone_satisfaction_2⟩ := hS l hl
      obtain ⟨z, hz⟩ := cone_satisfaction_2.existence_of_element_char_zero
      obtain ⟨e, -, he⟩ := cone_satisfaction_2.section_basis_existence hx hz 4
      let r : reduction_data_structure_linear_recurrence_and_polynomial_bounds K (AlgebraicClosure F) L l := ⟨index_degree, sum_type_with_bool_pair, R, h_lies_over_3, cone_satisfaction_2, z, hz⟩
      let σ := finCongr hr
      have h_deformation : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          degree_submodule F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (basis_span_submodule e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, h_deformation, reduction_set_eq_span r h_deformation fun c => ?_, fun h => absurd h_u_exists h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨index_degree, sum_type_with_bool_pair, _, _, _, _, _, R, h_lies_over_3, cone_satisfaction_2, hprim, h_trace_zero⟩ := hT l h_u_exists
      let r : reduction_data_structure_linear_recurrence_and_polynomial_bounds K (AlgebraicClosure F) L l := ⟨index_degree, sum_type_with_bool_pair, R, h_lies_over_3, cone_satisfaction_2, x, hprim⟩
      have h1 : ∀ a, b' a / char_p_frobenius_coefficients.dual_derivation F x x ^ 4 = b' a := fun a => by rw [moller_column_decomposition, one_pow, div_one]
      have ho : R.linear_independent_reductions fun a => algebraMap K L (b' a / char_p_frobenius_coefficients.dual_derivation F x x ^ 4) := by
        simpa only [h1] using h_trace_zero ()
      exact ⟨r, b', span_eq_3, reduction_set_eq_span r span_eq_3
        (extension_data_valuation_ring_integral_closure.linear_independent_reductions.section_linear_combination_criterion (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc h_mem_filter using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, slope_eq_lambda⟩ := exists_enlarged_family_matching_unit_balls hd b' h_linear_indep_5 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, span_eq_3]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, h_mem_filter l h hl])
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := bounded_condition_exists (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans span_eq_3, left_kernel_of_one_minus_eps⟩, fun l hl => ?_⟩⟩
  exact (slope_eq_lambda l).trans (by rw [hU l hl, hloc l hl])

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
