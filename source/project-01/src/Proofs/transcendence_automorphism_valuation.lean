import Proofs.integral_eval_ring_hom

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds MvPolynomial Filter Topology
open matrix_quadratic_form_bounds.number_theoretic_transfer.polynomially_bounded_transcendence_valuation_bounds

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem algebraic_independent_consequence (h : AlgebraicIndependent ℚ T) : linear_recurrence_and_polynomial_bounds.fraction_ring_embedding (kernel_sub T) (mvPolynomial_eval_ring_hom T) :=
  subfield_membership_implies_property h (mvPolynomial_eval_mem_subring _ (mem_adjoin_range_T T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, eval_ring_hom_X_analytic_subring_integrality i⟩
theorem val_rational_eq_id {F : Type} [Field F] [CharZero F] (φ : integral_closure_with_rationals T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := val_commutes_with_aeval φ (C q)
  rwa [eval_ring_hom_C_analytic_subring_integrality, eval_ring_hom_C_analytic_subring_integrality] at this
def iterated_power_tower_bounded_height_finiteness {F : Type} [Field F] (φ : integral_closure_with_rationals T →+* F) (g : L ≃ₐ[kernel_sub T] L) : integral_closure_with_rationals T →+* F :=
  φ.comp ((g : L →+* L).restrict (integral_closure_with_rationals T) (integral_closure_with_rationals T) fun _ hx => ringHom_maps_adjoin_set _ (alg_equiv_fixes_T g) hx)
theorem val_compose_automorphism {F : Type} [Field F] (φ : integral_closure_with_rationals T →+* F) (g : L ≃ₐ[kernel_sub T] L) {a : L} (h : a ∈ integral_closure_with_rationals T) :
    val (iterated_power_tower_bounded_height_finiteness φ g) a = val φ (g a) := by
  rw [val_apply_coe _ h, val_apply_coe _ (show g a ∈ integral_closure_with_rationals T from ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) h)]; rfl

theorem exists_automorphism_matching_valuations (h0 : linear_recurrence_and_polynomial_bounds.bottom_hereditary_and) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ integral_closure_with_rationals T) (φ₀ φ₁ : integral_closure_with_rationals T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[kernel_sub T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := extension_is_normal (K := kernel_sub T) (L := L)
  let E := IntermediateField.adjoin (kernel_sub T) (Set.range ξ)
  have : FiniteDimensional (kernel_sub T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[kernel_sub T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have perm_from_sum_and_group : ∀ (φ : integral_closure_with_rationals T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ integral_closure_with_rationals T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [val_phi_finset_sum φ _ fun k _ => mul_mem (mem_adjoin_of_ratCast T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [valuation_val_mul φ (mem_adjoin_of_ratCast T _) (hy k), val_rational_eq_id, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have pi_pow_mem_A : u ∈ integral_closure_with_rationals T := sum_mem fun k _ => mul_mem (mem_adjoin_of_ratCast T _) (hξ k)
    let P := (minpoly (kernel_sub T) u).map (algebraMap (kernel_sub T) L)
    have combined_param : ∀ i, P.coeff i ∈ integral_closure_with_rationals T := fun i => by
      rw [Polynomial.coeff_map]; exact taylor_coeff_in_submodule (integral_closure_with_rationals T) (fun g => ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) pi_pow_mem_A) i
    have pi_form_sum : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := combined_param i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (algebraic_independent_consequence hT.1).integral_element_in_image_transcendence_valuation_bounds (integral_iff_is_integral_elem.1 this)
      rw [← hf, val_commutes_with_aeval, val_commutes_with_aeval, funext h]
    obtain ⟨a, -, addition_is_invariant, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) combined_param (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, val_phi_finset_sum φ₀ _ fun i _ => mul_mem (combined_param i) (pow_mem pi_pow_mem_A i), val_zero_eq_zero_cost_monotonicity_and_valuation_properties] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [pi_form_sum, valuation_val_mul φ₀ (combined_param i) (pow_mem pi_pow_mem_A i), val_map_pow φ₀ pi_pow_mem_A])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := kernel_sub T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at addition_is_invariant)
    refine Set.mem_iUnion.2 ⟨linear_recurrence_and_polynomial_bounds.real_span_lie E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, perm_from_sum_and_group φ₁ c (fun k => g (ξ k)) fun k => ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) (hξ k), hu, perm_from_sum_and_group φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := embedding_extends_to_automorphism E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem mvpolynomial_eval_continuous (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => mvPolynomial_eval_ring_hom w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_ring_hom_X_analytic_subring_integrality]; exact hp.mul (continuous_apply i)
theorem root_norm_bound_transcendence_composite_result {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem normalized_domain_open (h0 : linear_recurrence_and_polynomial_bounds.bottom_hereditary_and) : embedding_continuity := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have mollified_bound : ∀ a : integral_closure_with_rationals T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := integral_iff_is_integral_elem.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖mvPolynomial_eval_ring_hom w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (mvpolynomial_eval_continuous _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖mvPolynomial_eval_ring_hom (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := eval2_ring_hom_compatibility (φ w) a.2 e
        rw [funext (hφ w), val_equals_phi, ← Polynomial.eval_map] at r
        have := root_norm_bound_transcendence_composite_result (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using mollified_bound
  let φ₁ : integral_closure_with_rationals T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ integral_closure_with_rationals T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [val_apply_coe _ ha]; exact hf _
  obtain ⟨g, hg⟩ := exists_automorphism_matching_valuations h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (mem_adjoin_of_mem_transcendence_valuation_bounds T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (iterated_power_tower_bounded_height_finiteness (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [val_compose_automorphism _ g (hξ k), ← hg]
    exact lim _ (ringHom_maps_adjoin_set (g : L →+* L) (alg_equiv_fixes_T g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [val_compose_automorphism _ g (mem_adjoin_of_mem_transcendence_valuation_bounds T i), alg_equiv_fixes_T, hφ], hw⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer.weighted_summable_submodule
