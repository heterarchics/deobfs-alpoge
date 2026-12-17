module
public import Proofs.weber_function_lattice
public import Proofs.sl2z_valuation_bounds
public import Proofs.sl2z_valuation_bounds_2
public import Proofs.j_invariant_stabilizer
public import Proofs.qexp_padic_approximation
public import Proofs.sl2_no_eigenvector
public import Proofs.valuation_from_embedding
public import Proofs.lattice_equiv_j_invariant
public import Proofs.sl2_integrality_bound
public import Proofs.modular_form_product

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

open Classical in
theorem isogeny_height_bound_main_valuation_height_bounds_5_3 (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, period_pair_matches_invariants ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (incl_mem : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    (preservation : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_j_invariant_ratio τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (s g : Fin 2) (hsg : s ≠ g) (hjs : j_invariant_variant (W s) = 0 ∨ j_invariant_variant (W s) = 1728)
    (τ₀ : Fin 2 → ℍ) (h_tendsto_5 : τ₀ s = τ s) (A₀ : Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : A₀.det = l)
    (h_perm_preserves_agr : perm_preserves_agreement_sets A₀ (τ₀ g) (τ₀ g)) (j₀ : M) (sieve_bound : ιM j₀ = modular_j_invariant_ratio (τ₀ g))
    (h_indexed_bound : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v (τ₀ g) ∧
      w'.valuation M (algebraMap L M (weber_function_value k p (W g) (e g v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_x_nonneg : perm_preserves_agreement_sets X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_lattice_approx_conclusion : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀))
    (h_val_j0_eq_one : w'.valuation M j₀ = 1 ∧ w'.valuation M (j₀ - 1728) = 1) :
    ∃ (Q : Polynomial (Polynomial M)) (eval_zero_iff : M), Q.Monic ∧
      (∀ i k, w'.valuation M ((Q.coeff i).coeff k) ≤ 1) ∧ w'.valuation M eval_zero_iff = 1 ∧
      (Q.map (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (j_invariant_variant (W g)))))).eval
        (algebraMap L M ρ * eval_zero_iff) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z : ℍ) (ε : ℝ), ε < δ → dist z (τ₀ g) ≤ ε →
        ‖((Q.coeff i).map ιM).eval (modular_j_invariant_ratio z)‖ ≤ C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  have h_nonneg : 7 ≤ p := by omega
  have h_not_in_ideal := six_p_not_in_valuation_ideal (Fact.out : p.Prime) hl h_norm_bound_5 ring_equiv_mul_div_identity q hq w hw w' hw'
  obtain ⟨⟨h_prim, hprim⟩, A, root_in_integral_closure, bounded_dep_implies_mem, h_mem_set_5⟩ := cyclotomic_integrality_criterion ιM w' p hζ
  obtain ⟨H, finite_set_matrices, hH⟩ := finite_set_of_matrices_mod_p ψ h_x_nonneg K₀ h_lattice_approx_conclusion
  set μ₀ := N * K₀ with hμ₀
  set red : SL(2, ℤ) →* SL(2, ZMod p) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) with sl_map
  have h_main_bound : ∀ γ : SL(2, ℤ),
      ((red γ : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have alg_hom_result : ∀ (h : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → h.1.mulVec v ≠ 0 := by
    intro h v boolean_component_weight e
    apply boolean_component_weight
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel h,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
  have hgs : ∀ i : Fin 2, i ≠ s → i = g := by
    intro i hi
    have h1 : i.val ≠ s.val := fun e => hi (Fin.ext e)
    have h2 : s.val ≠ g.val := fun e => hsg (Fin.ext e)
    have := i.isLt
    have := s.isLt
    have := g.isLt
    exact Fin.ext (by omega)
  have j_not_in_k : ∀ i, modular_j_invariant_ratio (τ i) = ιM (algebraMap L M (algebraMap K L (j_invariant_variant (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, lattice_bound, -⟩ := hτ i
    rw [j_invariant_equality_for_weierstrass_curve hT.j_invariant_ratio _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) lattice_bound,
      ← RingHom.comp_apply ιM, incl_mem, j_invariant_variant, j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  obtain ⟨c, hc, hjc⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ j_invariant_variant (W s) = c := by
    rcases hjs with h | h
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
    · exact ⟨1728, Or.inr rfl, by rw [h]; norm_num⟩
  have h_j_eq_s : modular_j_invariant_ratio (τ s) = c := by rw [j_not_in_k, hjc, map_natCast, map_natCast, map_natCast]
  obtain ⟨g₀, hg₀⟩ := j_invariant_sl2_orbit hT.fiber_cardinality_bound_weierstrass_curve_lattice_embedding hc h_j_eq_s
  set k' := index_select_by_c c with hk'
  set bilinear_form_nondegeneracy : Finset SL(2, ZMod p) :=
    Finset.univ.filter fun h => ∀ U : SL(2, ℤ), U • τ s = τ s → red U ≠ h with h_s_exists
  have h_height_bound_18 : ∀ h ∈ bilinear_form_nondegeneracy, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • τ s = τ s →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro h hh
    rw [h_s_exists, Finset.mem_filter] at hh
    rw [hg₀]
    exact stabilizer_avoids_reduction h_nonneg c g₀ h fun U hU e =>
      hh.2 U (by rw [hg₀]; exact hU) (Subtype.ext e)
  set type_e : Finset SL(2, ZMod p) := Finset.univ.filter fun h => h ≠ 1 ∧ h ≠ -1 with pure_shimura_hypothesis
  have nonzero_exists : ∀ h ∈ type_e, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (h⁻¹).1.mulVec a ≠ a ∧
      (h⁻¹).1.mulVec a ≠ -a := by
    intro h hh
    rw [pure_shimura_hypothesis, Finset.mem_filter] at hh
    refine sl2_no_eigenvector h⁻¹ (inv_ne_one.2 hh.2.1) fun e => hh.2.2 ?_
    rw [← inv_inv h, e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! as map_4 using h_height_bound_18
  choose! component_2 h_sum_le_tower using nonzero_exists
  obtain ⟨h_exists_map, linear_map_prop⟩ : ∃ h_dense_subspace : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_dense_subspace v) = power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p v (τ₀ g) := by
    choose! f hf using (preservation (τ₀ g) A₀ hA₀ h_perm_preserves_agr).2 0
    exact ⟨f, hf⟩
  set finite_place_set : (Fin 2 → ZMod p) → M := fun v => algebraMap L M (weber_function_value k' p (W s) (e s v)) with def_weber_map
  have h_m_eq_scaled : ∀ v, v ≠ 0 → ιM (finite_place_set v) = power_of_twelve_p k' p * scaled_weierstrass_triple k' p v (τ s) := by
    intro v boolean_component_weight
    change (ιM.comp (algebraMap L M)) _ = _
    rw [incl_mem]
    exact weber_function_analytic_identity ι p (W s) (e s) (he s) (τ s) (hτ s) (hΔ s) k' v boolean_component_weight
  set ceil_t_pow : Fin 2 → Fin 3 := fun i => if i = s then k' else 0 with degree_le_x
  set triple_interaction_limit : Fin 2 → Finset SL(2, ZMod p) := fun i => if i = s then bilinear_form_nondegeneracy else type_e with main_implication_5
  set twisted_section : Fin 2 → SL(2, ZMod p) → Fin 2 → ZMod p := fun i => if i = s then as else component_2 with h_idempotent_4
  set integer_matrix_to_complex : Fin 2 → SL(2, ZMod p) → M := fun i h =>
    if i = s then finite_place_set ((h⁻¹).1.mulVec (as h)) else h_exists_map ((h⁻¹).1.mulVec (component_2 h)) with hcM
  have h_sequence_prop : ∀ i, ∀ h ∈ triple_interaction_limit i, twisted_section i h ≠ 0 ∧ (h⁻¹).1.mulVec (twisted_section i h) ≠ 0 ∧
      ιM (integer_matrix_to_complex i h) = power_of_twelve_p (ceil_t_pow i) p * scaled_weierstrass_triple (ceil_t_pow i) p ((h⁻¹).1.mulVec (twisted_section i h)) (τ₀ i) ∧
      w'.valuation M (integer_matrix_to_complex i h) ≤ 1 := by
    intro i h hh
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [main_implication_5, h_idempotent_4, hcM, degree_le_x, ite_true] at hh ⊢
      have ha0 := (map_4 h hh).1
      have corollary_Q := alg_hom_result h⁻¹ _ ha0
      have hC : IsIntegral ℤ (ιM.toIntAlgHom (finite_place_set ((h⁻¹).1.mulVec (as h)))) := by
        rw [RingHom.toIntAlgHom_apply, h_m_eq_scaled _ corollary_Q]
        refine integrality_of_special_value hT k' p ?_ corollary_Q
        rw [h_j_eq_s]
        simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (c : ℤ))
      refine ⟨ha0, corollary_Q, by rw [h_m_eq_scaled _ corollary_Q, h_tendsto_5], ?_⟩
      exact w'.valuation_le_one (K := M) (⟨_, (isIntegral_algHom_iff _ ιM.injective).1 hC⟩ : 𝓞 M)
    · rw [hgs i hi] at hh ⊢
      simp only [main_implication_5, h_idempotent_4, hcM, degree_le_x, hsg.symm, ite_false] at hh ⊢
      have ha0 := (h_sum_le_tower h hh).1
      have corollary_Q := alg_hom_result h⁻¹ _ ha0
      exact ⟨ha0, corollary_Q, linear_map_prop _ corollary_Q, height_one_valuation_bound_valuation_height_bounds_5 hT ιM p w' hl (τ₀ g) A₀ hA₀ h_perm_preserves_agr 0
        _ corollary_Q _ (linear_map_prop _ corollary_Q)⟩
  have coord_projection_conv : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → red γ ∈ triple_interaction_limit i := by
    intro i γ hγ
    by_cases hi : i = s
    · rw [hi, h_tendsto_5] at hγ
      rw [hi]
      simp only [main_implication_5, ite_true]
      rw [h_s_exists, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun U hU h_open_immersion => hγ (γ * U⁻¹) ?_ ?_⟩
      · rw [← h_main_bound, map_mul, map_inv, h_open_immersion, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      · rw [mul_smul, inv_smul_eq_iff.2 hU.symm]
    · rw [hgs i hi] at hγ ⊢
      simp only [main_implication_5, hsg.symm, ite_false]
      rw [pure_shimura_hypothesis, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun e => hγ γ ?_ rfl, fun e => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_main_bound, e]
        rfl
      · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.map_neg _ (fun a => Int.cast_neg a), ← h_main_bound,
          e, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, neg_neg]
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ h ∈ triple_interaction_limit i,
    ((power_of_twelve_p (ceil_t_pow i) p : ℂ) * scaled_weierstrass_triple (ceil_t_pow i) p (twisted_section i h) z - ιM (integer_matrix_to_complex i h)) ^ μ₀ with hT'
  have h_pos_zero_two : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
      rw [← h_main_bound, map_inv, show red γ = 1 from Subtype.ext hγ, inv_one,
        Matrix.SpecialLinearGroup.coe_one]
    have e := product_transform_under_sl2z hT.theta_covariance (ceil_t_pow i) p (triple_interaction_limit i) (twisted_section i) (fun h => ιM (integer_matrix_to_complex i h)) μ₀ γ z
    simp only [h1, Matrix.one_mulVec] at e
    exact e
  have exp_nilpotent_intertiner : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), qparam_expansion_property p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ ιM.fieldRange, valuation_via_embedding ιM w' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := padic_approx_product_factors hT.beta_seq_height_bound_5 (ceil_t_pow i) A root_in_integral_closure
      (triple_interaction_limit i) (fun h => (red γ⁻¹).1.mulVec (twisted_section i h)) (fun h hh => alg_hom_result _ _ (h_sequence_prop i h hh).1)
      (fun h => ιM (integer_matrix_to_complex i h)) (fun h hh => bounded_dep_implies_mem _ (h_sequence_prop i h hh).2.2.2) μ₀
    refine ⟨B, φ, ?_, fun k => h_mem_set_5 _ (hφ k)⟩
    convert hE using 2 with z
    exact product_transform_under_sl2z hT.theta_covariance (ceil_t_pow i) p (triple_interaction_limit i) (twisted_section i) (fun h => ιM (integer_matrix_to_complex i h)) μ₀ γ z
  have h_j_bound_2 : ∀ i (γ : SL(2, ℤ)), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
      δ • τ₀ i ≠ γ • τ₀ i) → ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ →
        dist z (γ • τ₀ i) ≤ ε → ‖T i z‖ ≤ C * ε ^ (N * H.card) := by
    intro i γ hγ
    have hh := coord_projection_conv i γ hγ
    obtain ⟨-, -, h_s_c_ne_zero, -⟩ := h_sequence_prop i _ hh
    have analyticity_hyp := hT.theta_covariance (ceil_t_pow i) p γ (((red γ)⁻¹).1.mulVec (twisted_section i (red γ))) (τ₀ i)
    rw [← h_main_bound, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at analyticity_hyp
    rw [finite_set_matrices]
    exact product_vanishing_bound hT.beta_seq_height_bound_5 (ceil_t_pow i) (triple_interaction_limit i) (twisted_section i)
      (fun h hh' => (h_sequence_prop i h hh').1) (fun h => ιM (integer_matrix_to_complex i h)) μ₀ hh (γ • τ₀ i) (by rw [h_s_c_ne_zero, analyticity_hyp])
  obtain ⟨Q₂, h_witness_exists, h_val_le_one, h_vanishing_5, h_polynomial_case⟩ := existence_of_vanishing_multivariate_polynomial_valuation_height_bounds_5 hT.q_expansion_valuation_bounds hprim hR ψ hψ
    ιM.fieldRange ιM.mem_fieldRange_self (valuation_via_embedding ιM w') (valuation_is_admissible ιM w') H hH
    (h_pos_zero_two 0) (h_pos_zero_two 1) (exp_nilpotent_intertiner 0) (exp_nilpotent_intertiner 1) (h_j_bound_2 0) (h_j_bound_2 1)
  set tt : Fin 2 → M := fun i => ∏ h ∈ triple_interaction_limit i,
    (algebraMap L M (weber_function_value (ceil_t_pow i) p (W i) (e i (twisted_section i h))) - integer_matrix_to_complex i h) ^ μ₀ with h_norm_sq_nonneg
  have iota_algebra_map : ∀ i, ιM (tt i) = T i (τ i) := by
    intro i
    simp only [h_norm_sq_nonneg, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun h hh => ?_
    rw [← RingHom.comp_apply ιM, incl_mem,
      weber_function_analytic_identity ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) (ceil_t_pow i) (twisted_section i h) (h_sequence_prop i h hh).1]
  have htu : ∀ i, w'.valuation M (tt i) = 1 := by
    intro i
    simp only [h_norm_sq_nonneg, map_prod, map_pow]
    refine Finset.prod_eq_one fun h hh => ?_
    by_cases hi : i = s
    · rw [hi] at hh ⊢
      simp only [main_implication_5, h_idempotent_4, hcM, degree_le_x, ite_true] at hh ⊢
      obtain ⟨ha0, hab⟩ := map_4 h hh
      rw [valuation_of_difference_is_one hT ιM p h_nonneg w' h_not_in_ideal c g₀ finite_place_set
        (fun v boolean_component_weight => by rw [h_m_eq_scaled v boolean_component_weight, hg₀]) (as h) _ ha0 (alg_hom_result h⁻¹ _ ha0)
        (fun U hU e => hab U (by rw [hg₀]; exact hU) e), one_pow]
    · rw [hgs i hi] at hh ⊢
      simp only [main_implication_5, h_idempotent_4, hcM, degree_le_x, hsg.symm, ite_false] at hh ⊢
      obtain ⟨ha0, kernel_nonzero, hne'⟩ := h_sum_le_tower h hh
      obtain ⟨x, hx, hxv⟩ := h_indexed_bound 0 (component_2 h) ha0
      have hxe : x = h_exists_map (component_2 h) := ιM.injective (by rw [hx, linear_map_prop _ ha0])
      have hsep := valuation_of_difference_of_j_invariants hT ιM p h_nonneg w' h_not_in_ideal (τ₀ g) j₀ sieve_bound h_val_j0_eq_one.1 h_val_j0_eq_one.2 h_exists_map linear_map_prop
        (component_2 h) _ ha0 (alg_hom_result h⁻¹ _ ha0) (Ne.symm kernel_nonzero) (fun e => hne' (neg_eq_iff_eq_neg.2 e).symm)
      rw [hxe] at hxv
      have hd : algebraMap L M (weber_function_value 0 p (W g) (e g (component_2 h))) - h_exists_map ((h⁻¹).1.mulVec (component_2 h)) =
          (h_exists_map (component_2 h) - h_exists_map ((h⁻¹).1.mulVec (component_2 h))) -
            (h_exists_map (component_2 h) - algebraMap L M (weber_function_value 0 p (W g) (e g (component_2 h)))) := by
        ring
      rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv),
        hsep, one_pow]
  set inverse_complexity_factor := ιM.rangeRestrictFieldEquiv with heR
  have inverse_complexity_symm : ∀ k : ιM.fieldRange, ιM (inverse_complexity_factor.symm k) = k := fun k =>
    congrArg Subtype.val (inverse_complexity_factor.apply_symm_apply k)
  set case_bound : M := algebraMap L M (algebraMap K L (j_invariant_variant (W s))) with w_case_bound
  have h_val_bound_5 : w'.valuation M case_bound ≤ 1 := by
    have h := w'.valuation_le_one (K := M) (c : 𝓞 M)
    rw [w_case_bound, hjc, map_natCast, map_natCast]
    simpa using h
  set X' : Fin 2 → Polynomial M := fun i => if i = s then Polynomial.C case_bound else Polynomial.X with hX'
  set σ' : MvPolynomial (Fin 2) ιM.fieldRange →+* Polynomial M :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (inverse_complexity_factor.symm : ιM.fieldRange →+* M)) X' with hσ'
  have total_coeff_degree : (Q₂.map σ').natDegree = Q₂.natDegree := h_witness_exists.natDegree_map σ'
  refine ⟨Q₂.map σ', tt 0 * tt 1, h_witness_exists.map σ', fun i k => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  ·
    set O := (w'.valuation M).integer
    have h_lifts : ∀ j, X' j ∈ Polynomial.lifts O.subtype := by
      intro j
      by_cases hj : j = s
      · simp only [hX', hj, ite_true]
        exact Polynomial.C_mem_lifts O.subtype ⟨case_bound, h_val_bound_5⟩
      · simp only [hX', hj, ite_false]
        exact Polynomial.X_mem_lifts O.subtype
    have hmem : σ' (Q₂.coeff i) ∈ Polynomial.lifts O.subtype := by
      rw [(Q₂.coeff i).as_sum, map_sum]
      refine Subsemiring.sum_mem _ fun e _ => ?_
      rw [hσ', MvPolynomial.eval₂Hom_monomial]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.prod_mem _ fun j _ => Subsemiring.pow_mem _ (h_lifts j) _)
      have boolean_component_weight : w'.valuation M (inverse_complexity_factor.symm ((Q₂.coeff i).coeff e)) ≤ 1 :=
        (WithZeroMulInt.toNNReal_le_one_iff one_lt_two).1 (h_val_le_one i e)
      exact Polynomial.C_mem_lifts O.subtype ⟨_, boolean_component_weight⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem k
    rw [Polynomial.coeff_map, ← hy]
    exact y.2
  ·
    have h₁ : ∀ i, modular_j_invariant_ratio (τ i) ∈ ιM.fieldRange := fun i => by
      rw [j_not_in_k i]
      exact ιM.mem_fieldRange_self _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ ιM.fieldRange := by
      rw [← iota_algebra_map 0, ← iota_algebra_map 1, ← hρ, ← incl_mem, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact ιM.mem_fieldRange_self _
    have hyv : algebraMap L M ρ * (tt 0 * tt 1) = (inverse_complexity_factor.symm : ιM.fieldRange →+* M) ⟨_, hy⟩ := by
      apply ιM.injective
      rw [RingEquiv.coe_toRingHom, inverse_complexity_symm]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, iota_algebra_map 0, iota_algebra_map 1, ← RingHom.comp_apply ιM, incl_mem, hρ, mul_assoc]
    set Φ : MvPolynomial (Fin 2) ιM.fieldRange →+* M := MvPolynomial.eval₂Hom
      (inverse_complexity_factor.symm : ιM.fieldRange →+* M) fun i => algebraMap L M (algebraMap K L (j_invariant_variant (W i))) with hΦ
    have prop_2 : (Polynomial.evalRingHom (algebraMap L M (algebraMap K L (j_invariant_variant (W g))))).comp σ' = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', hΦ]) fun j => ?_
      by_cases hj : j = s
      · rw [hj]
        simp [hσ', hΦ, hX', w_case_bound]
      · rw [hgs j hj]
        simp [hσ', hΦ, hX', hsg.symm]
    have field_element_property : (inverse_complexity_factor.symm : ιM.fieldRange →+* M).comp (MvPolynomial.eval ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩]) = Φ := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hΦ]) fun j => ?_
      apply ιM.injective
      fin_cases j <;> simp [hΦ, inverse_complexity_symm, j_not_in_k]
    rw [Polynomial.map_map, prop_2, ← field_element_property, ← Polynomial.map_map, Polynomial.eval_map, hyv,
      Polynomial.eval₂_at_apply, h_polynomial_case (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  ·
    obtain ⟨C, r₀, hr₀, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h_vanishing_5 i
    refine ⟨C, r₀, hr₀, fun z ε hε hz => ?_⟩
    have hε0 : 0 ≤ ε := dist_nonneg.trans hz
    set off_diagonal_block : Fin 2 → ℍ := fun j => if j = s then τ₀ s else z with z_decomposition
    have hd : ∀ j, dist (off_diagonal_block j) (τ₀ j) ≤ ε := by
      intro j
      by_cases hj : j = s
      · simp only [z_decomposition, hj, ite_true, dist_self]
        exact hε0
      · simp only [z_decomposition, hj, ite_false]
        rw [hgs j hj]
        exact hz
    have discrete_gaussian_lattice : ∀ j, (![modular_j_invariant_ratio (off_diagonal_block 0), modular_j_invariant_ratio (off_diagonal_block 1)] : Fin 2 → ℂ) j = modular_j_invariant_ratio (off_diagonal_block j) := by
      intro j
      fin_cases j <;> rfl
    have hhom : (Polynomial.evalRingHom (modular_j_invariant_ratio z)).comp ((Polynomial.mapRingHom ιM).comp σ') =
        (MvPolynomial.eval ![modular_j_invariant_ratio (off_diagonal_block 0), modular_j_invariant_ratio (off_diagonal_block 1)]).comp (MvPolynomial.map ιM.fieldRange.subtype) := by
      refine MvPolynomial.ringHom_ext (fun a => by simp [hσ', inverse_complexity_symm]) fun j => ?_
      simp only [RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X, discrete_gaussian_lattice]
      by_cases hj : j = s
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_true, z_decomposition, Polynomial.coe_mapRingHom,
          Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C, w_case_bound, ← j_not_in_k, h_tendsto_5]
      · simp only [hσ', MvPolynomial.eval₂Hom_X', hX', hj, ite_false, z_decomposition, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    have complex_sign_to_zmod2 : (((Q₂.map σ').coeff i).map ιM).eval (modular_j_invariant_ratio z) =
        MvPolynomial.eval ![modular_j_invariant_ratio (off_diagonal_block 0), modular_j_invariant_ratio (off_diagonal_block 1)] (MvPolynomial.map ιM.fieldRange.subtype (Q₂.coeff i)) := by
      rw [Polynomial.coeff_map]
      exact congrArg (fun φ => φ (Q₂.coeff i)) hhom
    rw [complex_sign_to_zmod2, total_coeff_degree]
    have h := homogeneous_poly_eval_bound_galois_valuation_analytic_structure (off_diagonal_block 0) (off_diagonal_block 1) ε hε (hd 0) (hd 1)
    rwa [finite_set_matrices] at h

end valuation_height_bounds_4
