import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_units_and_extensions
open IntermediateField Polynomial

theorem unit_in_valuation_subring_inv {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem inverse_in_subring_implies_unit {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem alg_closed_surjective_image {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p h_nat_degree_bound_3 hirr => ?_
  obtain ⟨q, hq, total_coeff_degree, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) h_nat_degree_bound_3
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [h_nat_degree_bound_3.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (total_coeff_degree ▸ hp1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hx0 : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hx; exact hx
  have hint : IsIntegral A x := ⟨q, hqm, hx0⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨τ y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  have : Polynomial.eval y q = 0 := by
    apply Subtype.val_injective
    have := Polynomial.eval₂_hom A.subtype y (p := q)
    simp only [ValuationSubring.coe_subtype] at this
    rw [← this]; simpa using hx0
  rw [this, map_zero]

theorem integral_polynomial_with_unit_coefficient {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have frame_derivative_formula : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 frame_derivative_formula)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem valuation_extension_to_field {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, (∀ f ∈ V, algebraMap K L f ∈ W) ∧
      ∀ f ∈ V, (algebraMap K L f)⁻¹ ∈ W → f⁻¹ ∈ V := by
  obtain ⟨W, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap K L) V.toLocalSubring)
  refine ⟨W, fun f hf => hle ⟨f, hf, rfl⟩, fun f hf hinv => ?_⟩
  by_cases h0 : f = 0
  · simp [h0]
  let y : (LocalSubring.map (algebraMap K L) V.toLocalSubring).toSubring :=
    ⟨algebraMap K L f, ⟨f, hf, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [y, h0]))
  have hy : IsUnit y := isUnit_of_map_unit _ _ hu
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨g, hg, h_cond⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, h_cond]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end valuation_subring_units_and_extensions

theorem main_result_prop_m_field_extension_valuation : prop_m_number_field_specialization_implication := by
  intro hE hFG hEF h_lt_two_pow_2 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen h_main_bound_4
  obtain ⟨V, κ, h_zero_smul, _, _, _, product_triple_homomorphism, φ, hV, h_delta_bound_3, hcon, h_c0, hφ, total_coeff_degree⟩ := h_main_bound_4
  have hfin : Finite κ := by
    let D : height_bound_conjectures_2.Field.extension_data_valuation_ring_integral_closure F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := h_zero_smul, ρ := product_triple_homomorphism,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, surjective_cover := h_delta_bound_3, constants := hcon,
        genus_2 := ⟨hgen, h_c0⟩, regular := ⟨hφ, total_coeff_degree⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have purely_transcendental_2 : purely_transcendental F K := (((hFG F K).1 g).1 hgen).1
  have transcendental_2 : purely_transcendental κ h_zero_smul := (((hFG κ h_zero_smul).1 g).1 h_c0).1
  have gal_embeddings_transitivity : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : product_triple_homomorphism φ ∈ ((algebraMap κ h_zero_smul).range : Set h_zero_smul) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have h_good_limit_3 := hgen.2 φ.1 gal_embeddings_transitivity
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨h_trace_eq_3, degree_bounded_result⟩ := (hEF F K k L purely_transcendental_2 inferInstance hadj).2.2 φ.1 h_good_limit_3.1
  obtain ⟨W, hWV, h_unique⟩ := valuation_subring_units_and_extensions.valuation_extension_to_field (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have h_result_15 : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have h_w_le_truncation : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have h_support_subset_6 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left h_support_subset_6
    exact h_support_subset_6 (by simpa using h_unique _ hinv (by simpa using h))
  have existence_of_differentiable_determinant_function : RingHom.ker product_triple_homomorphism ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v frame_derivative_formula
    rw [RingHom.mem_ker] at frame_derivative_formula ⊢
    rw [RingHom.comp_apply, h_result_15]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := valuation_subring_units_and_extensions.inverse_in_subring_implies_unit V v h0
      (h_unique v v.2 (valuation_subring_units_and_extensions.unit_in_valuation_subring_inv W (ι v) hu))
    exact (hvu.map product_triple_homomorphism).ne_zero frame_derivative_formula
  let ψ : h_zero_smul →+* IsLocalRing.ResidueField W := product_triple_homomorphism.liftOfSurjective h_delta_bound_3 ⟨_, existence_of_differentiable_determinant_function⟩
  have hψ : ∀ v, ψ (product_triple_homomorphism v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply product_triple_homomorphism h_delta_bound_3 ⟨_, existence_of_differentiable_determinant_function⟩ v
  letI : Algebra h_zero_smul (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ h_zero_smul)).toAlgebra
  have : IsScalarTower κ h_zero_smul (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let growth_condition_siegel_parabolic_covering := W.comap (algebraMap k L)
  let r : growth_condition_siegel_parabolic_covering →+* W := (algebraMap k L).restrict growth_condition_siegel_parabolic_covering W fun _ h => h
  let θ : growth_condition_siegel_parabolic_covering →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have c_in_theta_range : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ h_zero_smul c ∈ product_triple_homomorphism '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, frame_derivative_formula⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ h_zero_smul c)
      rw [← frame_derivative_formula, hψ]; congr 1; exact Subtype.ext hka
  have h_inv_mem_range : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((h_result_15 _).2 hn)
    have hinv := valuation_subring_units_and_extensions.unit_in_valuation_subring_inv W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let residue_subalg : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := c_in_theta_range }
  let residue_field_def : IntermediateField κ (IsLocalRing.ResidueField W) := residue_subalg.toIntermediateField h_inv_mem_range
  let τ : growth_condition_siegel_parabolic_covering →+* residue_field_def := θ.codRestrict residue_field_def fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed residue_field_def := valuation_subring_units_and_extensions.alg_closed_surjective_image growth_condition_siegel_parabolic_covering τ hτ
  let O := V.comap (algebraMap F K)
  let j_invariant_abc_analytic_foundation : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have h_sigma_exists_2 : ∀ o : O, product_triple_homomorphism (j_invariant_abc_analytic_foundation o) ∈ (algebraMap κ h_zero_smul).range := fun o => by
    have : product_triple_homomorphism (j_invariant_abc_analytic_foundation o) ∈ ((algebraMap κ h_zero_smul).range : Set h_zero_smul) := by
      rw [← hcon]; exact ⟨j_invariant_abc_analytic_foundation o, ⟨o, rfl⟩, rfl⟩
    exact this
  let matrix_property : κ ≃+* (algebraMap κ h_zero_smul).range := RingEquiv.ofBijective (algebraMap κ h_zero_smul).rangeRestrict
    ⟨fun x y h => (algebraMap κ h_zero_smul).injective (congrArg Subtype.val h),
      (algebraMap κ h_zero_smul).rangeRestrict_surjective⟩
  let σ : O →+* κ := matrix_property.symm.toRingHom.comp ((product_triple_homomorphism.comp j_invariant_abc_analytic_foundation).codRestrict _ h_sigma_exists_2)
  have hσ : ∀ o, algebraMap κ h_zero_smul (σ o) = product_triple_homomorphism (j_invariant_abc_analytic_foundation o) := fun o =>
    congrArg Subtype.val (matrix_property.apply_symm_apply ⟨product_triple_homomorphism (j_invariant_abc_analytic_foundation o), h_sigma_exists_2 o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have algebra_map_comp_eq : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ h_zero_smul (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : growth_condition_siegel_parabolic_covering, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := valuation_subring_units_and_extensions.integral_polynomial_with_unit_coefficient W _ ha
    have w_pow_in_ring : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((h_w_le_truncation _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, w_pow_in_ring j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have complex_sign_to_zmod2 : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hsub : W.subtype.comp γ = (algebraMap F L).comp O.subtype := rfl
      rw [hsub, ← Polynomial.eval₂_map, hP]
      show Polynomial.eval₂ (algebraMap F L) (algebraMap k L a) p = 0
      rw [← Polynomial.aeval_def]; exact hp
    refine ⟨P.map σ, fun h0 => ?_, ?_⟩
    · have hc : σ (P.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      have hu : IsUnit (γ (P.coeff i)) := by
        rw [ValuationSubring.valuation_eq_one_iff]
        show W.valuation (algebraMap F L (P.coeff i : F)) = 1
        rw [hPc]; exact hi
      have := congrArg (algebraMap κ (IsLocalRing.ResidueField W)) hc
      rw [map_zero, ← RingHom.comp_apply, algebra_map_comp_eq, RingHom.comp_apply, h_result_15] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, algebra_map_comp_eq]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact complex_sign_to_zmod2
      rw [h0, map_zero]
  have h_is_algebraic_5 : Algebra.IsAlgebraic κ residue_field_def := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField residue_field_def (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin residue_field_def (Set.range ψ)
  have h_mem_adjoin_3 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra h_zero_smul K' := (ψ.codRestrict K' h_mem_adjoin_3).toAlgebra
  have : IsScalarTower κ h_zero_smul K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ residue_field_def K' := inferInstance
  have adjoin_is_top : IntermediateField.adjoin residue_field_def (Set.range (algebraMap h_zero_smul K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have h_sqrt_nonneg_2 : Transcendental κ (product_triple_homomorphism φ) := (h_c0.2 (product_triple_homomorphism φ) hφ).1
  obtain ⟨h_triple_hom, ef_second_component⟩ := (hEF κ h_zero_smul residue_field_def K' transcendental_2 h_is_algebraic_5 adjoin_is_top).2.2 (product_triple_homomorphism φ) h_sqrt_nonneg_2
  have trace_inequality : Transcendental residue_field_def (ψ (product_triple_homomorphism φ)) :=
    (transcendental_algebraMap_iff (R := residue_field_def) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 h_triple_hom
  have hxy : IsLocalRing.residue W (ι φ) = ψ (product_triple_homomorphism φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap residue_field_def (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have h_finite_dim_adjoin : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := h_good_limit_3.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [degree_bounded_result]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨h_bounded_height_struct, residue_field_result⟩ := (hDL k L residue_field_def (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ trace_inequality)).2 h_finite_dim_adjoin
  rw [hxy] at h_bounded_height_struct residue_field_result
  let y' : K' := algebraMap h_zero_smul K' (product_triple_homomorphism φ)
  have adjoin_le_k_prime : IntermediateField.adjoin residue_field_def {ψ (product_triple_homomorphism φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (h_mem_adjoin_3 _)
  have hrel : (IntermediateField.adjoin residue_field_def {ψ (product_triple_homomorphism φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin residue_field_def {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin residue_field_def {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple residue_field_def K' y').symm
    · exact (IntermediateField.lift_top residue_field_def K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top adjoin_le_k_prime
  rw [hrel, ef_second_component, total_coeff_degree] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := h_good_limit_3.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin residue_field_def {ψ (product_triple_homomorphism φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have h_card_sum_2 : Module.finrank (IntermediateField.adjoin residue_field_def {ψ (product_triple_homomorphism φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    residue_field_result.trans_eq degree_bounded_result
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have h_k_eq_top : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have h_growth_condition_2 : transcendental_growth_condition residue_field_def (IsLocalRing.ResidueField W) g :=
    h_lt_two_pow_2 κ h_zero_smul residue_field_def (IsLocalRing.ResidueField W) transcendental_2 h_is_algebraic_5 h_k_eq_top g h_c0
  have h_adjugate_bound : IntermediateField.adjoin residue_field_def
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← h_k_eq_top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := h_delta_bound_3 z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨residue_field_def, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, h_w_le_truncation, h_growth_condition_2, ⟨φ.1, rfl⟩, hxy ▸ trace_inequality, ?_, h_adjugate_bound⟩
  rw [hxy, ← hmul]
  exact degree_bounded_result.symm

end bounded_height_framework.smooth_proper_integral_curve
