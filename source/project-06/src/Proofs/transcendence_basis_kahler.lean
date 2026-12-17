module
public import Proofs.kahler_height_bound_scheme
public import Proofs.derivation_basis_conjecture
public import Proofs.alg_indep_adjoin_basis
public import Proofs.separable_derivation_basis

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding V_structure

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : main_estimates_and_descent g P) : main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mv_polynomial_exists_decomposition {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, main_estimates_and_descent g P :=
  ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs,
    ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩⟩

private def intermediate_field_of_ratios {τ K : Type} [Field K] [CharZero K] (w : τ → K) :
    IntermediateField ℚ K where
  carrier := {x | ∃ a b : MvPolynomial τ ℤ, aeval w b ≠ 0 ∧ aeval w b * x = aeval w a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * b' + a' * b, b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' := by
    intro q
    refine ⟨C q.num, C (q.den : ℤ), ?_, ?_⟩
    · simp
    · have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp only [map_natCast, eq_ratCast, Rat.cast_def, eq_intCast, map_intCast]
      field_simp
  inv_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    by_cases h0 : x = 0
    · subst h0
      exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← hx]
        exact mul_ne_zero hb h0
      · rw [← hx]
        field_simp

theorem element_in_ratio_field_when_adjoin_full {τ K : Type} [Field K] [CharZero K] {w : τ → K}
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) : ∃ g, bounded_rational_expression g w x := by
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ intermediate_field_of_ratios w := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  obtain ⟨a, b, hb, hab⟩ : x ∈ intermediate_field_of_ratios w := hle (hw ▸ IntermediateField.mem_top)
  obtain ⟨ga, hga⟩ := mv_polynomial_exists_decomposition a
  obtain ⟨gb, hgb⟩ := mv_polynomial_exists_decomposition b
  exact ⟨max ga gb, a, b, integrality_degree_monotone_polynomial_homogenization_lift (le_max_left _ _) hga,
    integrality_degree_monotone_polynomial_homogenization_lift (le_max_right _ _) hgb, hb, hab⟩

theorem coordinate_ratio_formula {k : Type} [Field k] [NumberField k] (V : V_structure k)
    (θ : 𝓞 k) (i : Fin (V.M + 1)) : V.normalized_coordinate_vector θ (double_index_embedding i) = V.coord i / V.coord 0 := by
  have h2 : (2 * (i : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 _
  have h3 : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = i := Fin.ext (by simp)
  simp only [V_structure.normalized_coordinate_vector, interleave_theta_powers, double_index_embedding, h2, pow_zero, mul_one]
  rw [h3]


private theorem transcendence_basis_bijective_reindex {ι ι' F E : Type} [Field F] [Field E]
    [Algebra F E] {x : ι → E} {y : ι' → E} (hx : IsTranscendenceBasis F x)
    (e : ι' → ι) (he : Function.Bijective e) (hy : y = x ∘ e) : IsTranscendenceBasis F y := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  have hr : Set.range y = Set.range x := by rw [hy, he.surjective.range_comp]
  refine ⟨hy ▸ hx.1.comp e he.injective, ?_⟩
  rw [hr]
  exact hx.isAlgebraic

theorem existence_of_algebraically_independent_kahler_basis (hK : kaehler_dim_equals_module_dim_kahler_differential_scheme_theory_2) {k : Type} [Field k]
    [NumberField k] (V : V_structure k) (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ)) = ⊤) :
    ∃ T : Fin V.dim → Fin (V.M + 1),
      AlgebraicIndependent ℚ (fun l => V.normalized_coordinate_vector θ (double_index_embedding (T l))) ∧
      (∀ b, ∃ g, bounded_dependence_with_constant g (fun l => V.normalized_coordinate_vector θ (double_index_embedding (T l))) (V.normalized_coordinate_vector θ b)) ∧
      Submodule.span V.K (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) = ⊤ := by
  set S : Set V.K := Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord 0
  have hgen : IntermediateField.adjoin k S = ⊤ := by
    have hle : IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ)) ≤
        (IntermediateField.adjoin k S).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      change V.normalized_coordinate_vector θ j ∈ IntermediateField.adjoin k S
      exact mul_mem (IntermediateField.subset_adjoin k S ⟨_, rfl⟩)
        (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    rw [eq_top_iff]
    intro x _
    exact hle (hθ ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k S := hgen ▸ IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k S))
  obtain ⟨t, htS, product_valuation_bound_relation_valuation_construction⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have htf : t.Finite := (Set.finite_range _).subset htS
  have := htf.fintype
  set g := Fintype.card t
  let e : t ≃ Fin g := Fintype.equivFin t
  let x : Fin g → V.K := fun j => (e.symm j : V.K)
  have hxb : IsTranscendenceBasis k x :=
    transcendence_basis_bijective_reindex product_valuation_bound_relation_valuation_construction e.symm e.symm.bijective rfl
  have hsep : bounded_height_framework.gaussian_theta_transformations.separable_transcendence_basis k x := by
    refine ⟨hxb, ?_⟩
    have := hxb.isAlgebraic_field
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, homogeneous_submodule_as_span⟩ := bounded_height_framework.gaussian_theta_transformations.derivation_basis_conjecture_package_gaussian_theta_transformations_2 bounded_height_framework.gaussian_theta_transformations.main_result_wrapper_gaussian_theta_transformations
    bounded_height_framework.gaussian_theta_transformations.derivation_basis_preserved_under_separable_extension_instance k V.K g x hsep
  have hg : g = V.dim := by
    have h1 := rank_eq_card_basis (Basis.mk hli homogeneous_submodule_as_span.ge)
    rw [hK k V, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  choose valuation_subring_integral valuation_subring_integral_2 using fun j => htS (e.symm j).2
  have hy : (fun l => V.normalized_coordinate_vector θ (double_index_embedding (valuation_subring_integral (Fin.cast hg.symm l)))) =
      x ∘ Fin.cast hg.symm := by
    funext l
    rw [coordinate_ratio_formula]
    exact valuation_subring_integral_2 _
  have hyb : IsTranscendenceBasis k
      (fun l => V.normalized_coordinate_vector θ (double_index_embedding (valuation_subring_integral (Fin.cast hg.symm l)))) :=
    transcendence_basis_bijective_reindex hxb _ (finCongr hg.symm).bijective hy
  have ih_witness := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hyb
  refine ⟨fun l => valuation_subring_integral (Fin.cast hg.symm l), ih_witness.1, ?_, ?_⟩
  · intro b
    have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin V.dim) => o.elim (V.normalized_coordinate_vector θ b)
        (fun l => V.normalized_coordinate_vector θ (double_index_embedding (valuation_subring_integral (Fin.cast hg.symm l))))) := by
      intro h
      have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
      exact (AlgebraicIndependent.option_iff.1 (h.extendScalars ℚ)).2
        (ih_witness.isAlgebraic.isAlgebraic _)
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨H, h_alg_indep_apply, h_eval_bound_2⟩ := hnot
    obtain ⟨g', hg'⟩ := mv_polynomial_exists_decomposition H
    exact ⟨g', H, h_eval_bound_2, hg', h_alg_indep_apply⟩
  · have hr : (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (valuation_subring_integral (Fin.cast hg.symm l)) / V.coord 0)) =
        Set.range fun j => KaehlerDifferential.D k V.K (x j) := by
      rw [← ((finCongr hg.symm).bijective).surjective.range_comp
        (fun j => KaehlerDifferential.D k V.K (x j))]
      congr 1
      funext l
      exact congrArg _ (valuation_subring_integral_2 _)
    rw [hr]
    exact homogeneous_submodule_as_span

end bounded_height_framework.V.extended_scheme_height_properties
