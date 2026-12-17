import Proofs.derivations_tau_algebraicity

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace derivation_approximation_framework.valuation_subring_algebra_extension_invariance
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set MvPowerSeries
variable {k K σ σ' ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ι]
  {z : σ → K} {D : σ → Derivation k K K} {z' : σ' → K} {D' : σ' → Derivation k K K} {m : ℕ} {g : K}

theorem eq_unit : g ∈ cubic_rational_function_identity D m ↔ ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → cone_small_valuation D O m g 1 := pred_intersection_iff
theorem derivation_composition_invariance (D : σ → Derivation k K K) (e : σ' ≃ σ) (u : σ → K) : wronskian_det_derivation_valuation_bounds_6 (D ∘ e) (u ∘ e) = wronskian_det_derivation_valuation_bounds_6 D u :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))
theorem valuation_condition_equiv_invariance (D : σ → Derivation k K K) (e : σ' ≃ σ) {O : ValuationSubring K} {γ : O.ValueGroup} :
    cone_small_valuation (D ∘ e) O m g γ ↔ cone_small_valuation D O m g γ :=
  ⟨fun ⟨u, p, q⟩ => ⟨u ∘ e.symm, fun _ => p _, by
      have : (u ∘ e.symm) ∘ e = u := funext fun i => congrArg u (e.symm_apply_apply i)
      rwa [← derivation_composition_invariance D e, this]⟩,
    fun ⟨u, p, q⟩ => ⟨u ∘ e, fun _ => p _, by rwa [derivation_composition_invariance]⟩⟩
theorem reindex_preserves_structure_valuation_bound_lemmas (h : tangent_space_structure z D) (e : σ' ≃ σ) : tangent_space_structure (z ∘ e) (D ∘ e) :=
  ⟨h.fg, h.tb.comp_equiv e, fun a b => (h.dual (e a) (e b)).trans (by simp)⟩
theorem transcendence_basis_index_bijection {α β : Type} {x : α → K} {y : β → K} (a : IsTranscendenceBasis k x) (b : IsTranscendenceBasis k y) :
    Nonempty (α ≃ β) := Cardinal.eq.1 (a.cardinalMk_eq_trdeg.trans b.cardinalMk_eq_trdeg.symm)
theorem algebraic_extension_of_subfield_valuation_subring_algebra_extension_invariance {S T : IntermediateField k K} (h : S ≤ T) (a : Algebra.IsAlgebraic S K) : Algebra.IsAlgebraic T K := by
  let := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower S T K := .of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.tower_top (K := S) T
theorem inverse_valuation_membership_characterization {x : ι → K} : full_diophantine_data D m (fun O => (ht x O)⁻¹) g ↔ g ∈ cubic_rational_function_identity D m ∧ ∀ i, x i * g ∈ cubic_rational_function_identity D m := by
  simp only [eq_unit]
  refine ⟨fun h => ⟨fun O o => (h O o).mono (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _)), fun i O o => (h O o).smul
    ((mul_inv_le_iff₀ (height_pos_derivation_approximation_framework _ _)).2 (by rw [one_mul]; exact valuation_le_height x O i))⟩, fun h O o => ?_⟩
  obtain ⟨β, hβ, index_three, e⟩ := height_attained x O
  have a : cone_small_valuation D O m (β * g) 1 := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [one_mul]; exact h.1 O o
    · exact h.2 i O o
  have := a.smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, e, mul_one])
  rwa [inv_mul_cancel_left₀ index_three] at this
theorem coeff_map_membership {F : Type} [Field F] [Algebra k F] [Algebra F K] (τ : F →ₐ[k] MvPowerSeries σ F) {U : Set K} (u : ι → K)
    (c : ι → F) (h : range u ⊆ U) : linear_combination_tau τ u c ∈ poly_degree_bound_structure τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, (range_comp_subset_range _ _).trans h,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem finite_product_in_power_filtered_set (τ : K →ₐ[k] MvPowerSeries σ K) (y : σ → K) (h : ∀ i, τ (y i) = C (y i) + X i) (g : K) :
    linear_combination_tau τ (fun p : σ → Bool => ∏ i, cond (p i) g (-(y i * g))) (fun p => ∏ i, cond (p i) (y i) 1) =
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g) := by
  have e : ∀ i, ∑ t : Bool, C (cond t g (-(y i * g))) * MvPowerSeries.map (algebraMap K K) (τ (cond t (y i) 1)) =
      monomial (Finsupp.single i 1) g := fun i => by
    have : (monomial (Finsupp.single i 1) g : MvPowerSeries σ K) = C g * X i := by
      rw [X_def, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    rw [this, Fintype.sum_bool, Bool.cond_true, Bool.cond_true, Bool.cond_false, Bool.cond_false, h, _root_.map_one, _root_.map_one,
      _root_.map_add, map_C, map_X, _root_.map_neg, _root_.map_mul]
    change C g * (C (y i) + X i) + _ = _
    ring
  rw [← prod_monomial, ← Finset.prod_congr rfl fun i _ => e i, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [linear_combination_tau, _root_.map_prod, Finset.prod_mul_distrib]
variable [CharZero k]
theorem bound_jacobian_scaling (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (h : tangent_space_structure z D) (h' : tangent_space_structure z' D') :
    ∃ c ≠ 0, ∀ (O : ValuationSubring K) m g γ, cone_small_valuation D O m g γ ↔ cone_small_valuation D' O m (c ^ m * g) γ := by
  obtain ⟨e⟩ := transcendence_basis_index_bijection h.tb h'.tb
  obtain ⟨c, c0, hc⟩ : ∃ c ≠ 0, ∀ u, wronskian_det_derivation_valuation_bounds_6 (D' ∘ e) u = c * wronskian_det_derivation_valuation_bounds_6 D u :=
    have := (lifted_char_poly_eval k K h.fg σ z h.tb).2 _ _ (reindex_preserves_structure_valuation_bound_lemmas h' e)
    ⟨_, this.1, this.2 D h⟩
  refine ⟨c, c0, fun O m g γ => ?_⟩
  rw [← valuation_condition_equiv_invariance D' e]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  rw [hc u, _root_.map_mul, _root_.map_mul, _root_.map_pow, mul_pow, mul_left_comm]
  exact (mul_le_mul_iff_right₀ (pow_pos (O.valuation.pos_iff.2 c0) m)).symm
theorem ideal_membership_via_transcendence_basis (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (f : tangent_space_structure z D) : growth_parameters k K m ↔
    ∃ y : σ → K, IsTranscendenceBasis k y ∧ ∃ g ≠ 0, g ∈ cubic_rational_function_identity D m ∧ ∀ i, y i * g ∈ cubic_rational_function_identity D m := by
  constructor
  · rintro ⟨σ', _, _, z', D', f', g, degree_bound_s, h⟩
    obtain ⟨c, c0, hc⟩ := bound_jacobian_scaling lifted_char_poly_eval f' f
    obtain ⟨e⟩ := transcendence_basis_index_bijection f.tb f'.tb
    have := inverse_valuation_membership_characterization.1 (show full_diophantine_data D m (fun O => (ht z' O)⁻¹) (c ^ m * g) from fun O o => (hc O m g _).1 (h O o))
    exact ⟨z' ∘ e, f'.tb.comp_equiv e, c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) degree_bound_s, this.1, fun i => this.2 _⟩
  · rintro ⟨y, tb, g, degree_bound_s, h⟩
    obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k K f.fg σ y tb).1
    obtain ⟨c, c0, hc⟩ := bound_jacobian_scaling lifted_char_poly_eval f f'
    exact ⟨σ, _, _, y, D', f', c ^ m * g, mul_ne_zero (pow_ne_zero _ c0) degree_bound_s, fun O o => (hc O m g _).1 (inverse_valuation_membership_characterization.2 h O o)⟩

theorem main_result_assembly_valuation_subring_algebra_extension_invariance (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (fin : derivation_approximation_framework.inductive_step_over_Q) (sigma_tendsto_at_top : derivation_approximation_framework.height_reduction_statement) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) : derivation_approximation_framework.limit_system_def := by
  intro k K _ _ _ _ fg σ _ _ z D f m
  refine ⟨?_, fun m' => mul_le.2 fun a ha b hb => eq_unit.2 fun O o => ?_, fun σ' _ _ z' D' f' => ?_, ⟨fun h => ?_, fun ⟨h, al⟩ => ?_⟩,
    fun h => ⟨fun j ring_int_embedding => ?_, ?_⟩, fun gt => ?_⟩
  · obtain ⟨δ, d0, c, n, μ, h⟩ := fin k K fg σ z D f σ z
    have w : (span k {(δ ^ (m + 0 + 1))⁻¹} * (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * span_of_images k μ)).FG :=
      (fg_span_singleton _).mul (((fg_span ((finite_range z).insert 1)).pow _).mul (finite_index_family_fg μ))
    have := (fg_iff_finiteDimensional _).1 w
    refine (fg_iff_finiteDimensional _).2 (finiteDimensional_of_le (S₂ := span k {(δ ^ (m + 0 + 1))⁻¹} *
      (span k (insert 1 (range z)) ^ (c * (m + 0 + 1)) * span_of_images k μ)) fun g hg => ?_)
    have := Submodule.mul_mem_mul (mem_span_singleton_self (R := k) (δ ^ (m + 0 + 1))⁻¹)
      (h m 0 g fun O o => (eq_unit.1 hg O o).mono (pow_zero _).ge)
    rwa [inv_mul_cancel_left₀ (pow_ne_zero _ d0)] at this
  · exact ((eq_unit.1 ha O o).mul (eq_unit.1 hb O o)).mono (mul_one _).le
  · obtain ⟨c, c0, hc⟩ := bound_jacobian_scaling lifted_char_poly_eval f f'
    exact ⟨c, c0, fun m g => by simp only [eq_unit, hc]⟩
  · obtain ⟨y, tb, g, degree_bound_s, h1, h2⟩ := (ideal_membership_via_transcendence_basis lifted_char_poly_eval f).1 h
    refine ⟨(Submodule.ne_bot_iff _).2 ⟨g, h1, degree_bound_s⟩, algebraic_extension_of_subfield_valuation_subring_algebra_extension_invariance (adjoin.mono k _ _ ?_) tb.isAlgebraic_field⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, h2 i, g, h1, (mul_div_cancel_right₀ _ degree_bound_s).symm⟩
  · obtain ⟨g, h1, degree_bound_s⟩ := (Submodule.ne_bot_iff _).1 h
    have q : ∀ a ∈ cubic_rational_function_identity D m, a / g ∈ adjoin k {a | a * g ∈ cubic_rational_function_identity D m} := fun a ha =>
      subset_adjoin k _ (show a / g * g ∈ cubic_rational_function_identity D m by rwa [div_mul_cancel₀ _ degree_bound_s])
    have a2 : Algebra.IsAlgebraic (adjoin k {a | a * g ∈ cubic_rational_function_identity D m}) K := algebraic_extension_of_subfield_valuation_subring_algebra_extension_invariance (adjoin_le_iff.2 (by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← div_div_div_cancel_right₀ degree_bound_s]
      exact div_mem (q a ha) (q b hb))) al
    have := isAlgebraic_adjoin_iff_top.1 a2
    obtain ⟨t, t1, t2⟩ := exists_isTranscendenceBasis_subset (R := k) {a | a * g ∈ cubic_rational_function_identity D m}
    obtain ⟨e⟩ := transcendence_basis_index_bijection f.tb t2
    exact (ideal_membership_via_transcendence_basis lifted_char_poly_eval f).2 ⟨_, t2.comp_equiv e, g, degree_bound_s, h1, fun i => t1 (e i).2⟩
  · obtain ⟨σ', _, _, z', D', f', g, degree_bound_s, h⟩ := h
    exact ⟨σ', _, _, z', D', f', g ^ j, pow_ne_zero _ degree_bound_s, fun O o => ((h O o).pow j).mono
      (pow_le_of_le_one zero_le (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _)) ring_int_embedding.ne')⟩
  · obtain ⟨y, tb, g, degree_bound_s, h1, h2⟩ := (ideal_membership_via_transcendence_basis lifted_char_poly_eval f).1 h
    obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k K f.fg σ y tb).1
    obtain ⟨⟨τ, T⟩, hτ⟩ := binomial_matrix_filtration_bounds_and_binomial_weights.1 k K fg σ y D' f'
    refine ⟨σ, inferInstance, inferInstance, y, D', τ, fun _ => 1, ∑ i, Finsupp.single i 1, T, fun i => ⟨one_pos, ?_⟩,
      monomial (∑ i, Finsupp.single i 1) (∏ _i : σ, g), ?_, ?_, fun γ' n1 shift_two => (shift_two (coeff_monomial_ne n1 _)).elim⟩
    · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
    · rw [← finite_product_in_power_filtered_set τ y (hτ τ T) g]
      refine coeff_map_membership τ _ _ ?_
      rintro _ ⟨p, rfl⟩
      refine eq_unit.2 fun O o => ?_
      have := pred_finset_prod (D := D) (O := O) Finset.univ (m := fun _ : σ => m) (g := fun i => cond (p i) g (-(y i * g)))
        (γ := fun _ => 1) fun i _ => by
          cases p i
          · exact eq_unit.1 (neg_mem (h2 i)) O o
          · exact eq_unit.1 h1 O o
      rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.prod_const_one] at this
    · rw [coeff_monomial_same]
      exact Finset.prod_ne_zero_iff.2 fun _ _ => degree_bound_s
  · obtain ⟨S, hS⟩ := f.fg
    obtain ⟨m, m0, g, degree_bound_s, h⟩ := (sigma_tendsto_at_top k K fg σ z D f S Subtype.val).1 gt
    obtain ⟨h1, h2⟩ := inverse_valuation_membership_characterization.1 h
    refine ⟨m, m0, (Submodule.ne_bot_iff _).2 ⟨g, h1, degree_bound_s⟩, top_le_iff.1 (hS.ge.trans (adjoin.mono k _ _ fun a ha => ?_))⟩
    exact ⟨_, h2 ⟨a, ha⟩, g, h1, (mul_div_cancel_right₀ _ degree_bound_s).symm⟩

end derivation_approximation_framework.valuation_subring_algebra_extension_invariance
