module

public import Proofs.automorphic_relation_preservation
public import Proofs.smoothing_operator_variance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open normed_smul_metric_space katet_metric_space

section Prod
variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def rel_prod_x (x : (product_finite_type → Γ) → W.M.F) (y : (product_finite_type → Δ) → W.M.F) (e : product_finite_type → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem pair_map_indep_components {e : product_finite_type → Γ × Δ} (he : proper_analytic_action_data e) :
    proper_analytic_action_data (Prod.fst ∘ e) ∧ proper_analytic_action_data (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := indep_pair_iff_probabilistic_independence_bounds_2.1 he

variable [W.IsDense]
theorem pair_map_preserves_independence {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) {e : product_finite_type → Γ}
    {e' : product_finite_type → Δ} (he : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) : is_nonpositive_on_special_set (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 he
  (norm_and_null_independent_shift i (hx.phi_satisfies_property e u) (hx.eqv.holds_operator_norm_indicator_properties u) (hy.eqv.holds_operator_norm_indicator_properties u')).2 (hy.phi_satisfies_property e' u')
omit [W.IsDense] in
theorem pair_map_preserves_equivalence {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : product_finite_type → Γ}
    {e' : product_finite_type → Δ} (he : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 he
  (config_range_nonempty_closed _).1.box _ ((hx.holds_operator_norm_indicator_properties u).mono (relation_left_projection e e')) _ ((hy.holds_operator_norm_indicator_properties u').mono (relation_right_projection e e'))

theorem pair_map_preserves_property {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) : eqv_and_measurable_structure (rel_prod_x x y) where
  eqv g e he := by
    rw [rel_prod_x, smul_add_2, hx.eqv g _ (pair_map_indep_components he).1, hy.eqv g _ (pair_map_indep_components he).2.1]; rfl
  phi_satisfies_property e he := pair_map_preserves_independence hx hy he
omit [W.IsDense] in
theorem equiv_smul_nonneg {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  phi_satisfies_property e he := (hx.phi_satisfies_property e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem pair_map_monotone {x x' : (product_finite_type → Γ) → W.M.F} {y y' : (product_finite_type → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hx' : eqv_and_measurable_structure x') (hy : Eqv y)
    (hy' : Eqv y') (h : Le x x') (h' : Le y y') : Le (rel_prod_x x y) (rel_prod_x x' y') := by
  have fin_sum_reindex_equiv : ∀ e e', proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e') → rel_prod_x x y e ⊞₂ rel_prod_x x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := pair_map_indep_components (he.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(pythagorean_independent_families i (hx.phi_satisfies_property _ (pair_map_indep_components u).1) (hx'.phi_satisfies_property _ (pair_map_indep_components u).2.1) (pair_map_preserves_independence hx hx' u)
      ((hx.eqv.holds_operator_norm_indicator_properties (pair_map_indep_components u).1).mono (relation_composition_right _ _)) ((hx'.eqv.holds_operator_norm_indicator_properties (pair_map_indep_components u).2.1).mono (relation_composition_right _ _))
      ((hy.holds_operator_norm_indicator_properties (pair_map_indep_components u').1).mono (relation_composition_right _ _))
      ((hy'.holds_operator_norm_indicator_properties (pair_map_indep_components u').2.1).mono (relation_composition_right _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 he
  have sh := Indep.shear_map u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, sum_problem_instance_parameters⟩ := fin_sum_reindex_equiv e e' he
  rw [e₂, (fin_sum_reindex_equiv (fun ω => e ω + e' ω) e' (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ sum_problem_instance_parameters]
  rfl

theorem martingale_pair_structure.rel_prod_x {θ : ℝ≥0} {M P : (product_finite_type → Γ) → W.M.F} {M' P' : (product_finite_type → Δ) → W.M.F} (h : martingale_pair_structure θ M P)
    (h' : martingale_pair_structure θ M' P') : martingale_pair_structure θ (rel_prod_x M M') (rel_prod_x P P') := by
  have top : ∀ e : product_finite_type → Γ × Δ, proper_analytic_action_data e → modular_pair_constructions.rel_prod_x (fun e => θ • algebraic_zeros_property W e) (fun e => θ • algebraic_zeros_property W e) e = θ • algebraic_zeros_property W e :=
    fun e he => by rw [modular_pair_constructions.rel_prod_x, ← smul_sup_2, ← (independent_gaussian_additivity (pair_map_indep_components he).2.2).1]; rfl
  refine ⟨pair_map_preserves_property h.valuation_of_prime_power_times_element h'.valuation_of_prime_power_times_element, pair_map_preserves_property h.prime_count_in_interval h'.prime_count_in_interval, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := pair_map_indep_components he
    rw [← top e he, modular_pair_constructions.rel_prod_x, modular_pair_constructions.rel_prod_x, modular_pair_constructions.rel_prod_x, ← h.sum _ u, ← h'.sum _ u']
    exact (pythagorean_independent_families i (h.prime_count_in_interval.phi_satisfies_property _ u) (h.valuation_of_prime_power_times_element.phi_satisfies_property _ u) (h.sum _ u ▸ (loc_implies_of_map u.1).smul θ) (h.prime_count_in_interval.eqv.holds_operator_norm_indicator_properties u)
      (h.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties u) (h'.prime_count_in_interval.eqv.holds_operator_norm_indicator_properties u') (h'.valuation_of_prime_power_times_element.eqv.holds_operator_norm_indicator_properties u')).2.2
  · beta_reduce
    rw [← top e' (pair_map_indep_components he).2.1]
    exact pair_map_monotone h.valuation_of_prime_power_times_element (equiv_smul_nonneg equiv_const_map θ) h'.valuation_of_prime_power_times_element.eqv (equiv_smul_nonneg equiv_const_map θ).eqv h.le h'.le e e' he
  · rw [modular_pair_constructions.rel_prod_x, modular_pair_constructions.rel_prod_x, ← h.neg _ (pair_map_indep_components he).1, ← h'.neg _ (pair_map_indep_components he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
def digit_extraction_map (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (digit_decomposition_bijective n)
def prime_subgroup (c c' : ZMod p) (L L' : product_finite_type → ZMod (p ^ n)) : product_finite_type → ZMod (p ^ n) := fun ω =>
  (digit_extraction_map p n).symm (c • digit_extraction_map p n (L ω) + c' • digit_extraction_map p n (L' ω))

theorem equiv_coeff_extract (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : zmod_digit_extraction p i ((digit_extraction_map p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digit_extraction_map p n).apply_symm_apply v) ⟨i, hi⟩
theorem linear_comb_coeff_linearity (c c' : ZMod p) (L L' : product_finite_type → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmod_digit_extraction p i ∘ prime_subgroup c c' L L' = fun ω => c * zmod_digit_extraction p i (L ω) + c' * zmod_digit_extraction p i (L' ω) :=
  funext fun _ => equiv_coeff_extract _ hi
theorem linear_comb_preserves_independence_modular_pair_constructions {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (prime_subgroup c c' L L') L') :=
  bijective_image_preserves_property h (f := fun x => ((digit_extraction_map p n).symm (c • digit_extraction_map p n x.1 + c' • digit_extraction_map p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (digit_extraction_map p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((digit_extraction_map p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem measurable_swap_pair {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : product_finite_type → Γ} {e' : product_finite_type → Δ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e' e) := bijective_image_preserves_property h Prod.swap_bijective
theorem independence_coeff_preserved {L L' : product_finite_type → ZMod (p ^ n)} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) {i : ℕ} (hi : i < n) :
    proper_analytic_action_data (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p i ∘ L) (zmod_digit_extraction p i ∘ L')) :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨u.comp (digit_map_injective hi), u'.comp (digit_map_injective hi), ind.mono (relation_composition_right _ _) (relation_composition_right _ _)⟩
theorem independence_pair_to_vector {Γ : Type} [Fintype Γ] {e e' : product_finite_type → Γ} (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) :
    proper_analytic_action_data fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : dense_data_structure W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : product_finite_type → ZMod (p ^ n)}
theorem convolution_linear_combination_invariance {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : product_finite_type → ZMod p} (he : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.convolution_identity_D γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.convolution_identity_D γ' e' = D.convolution_identity_D γ e ⊞₂ D.convolution_identity_D γ' e' := by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 he
  have sh := Indep.shear_map u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).approx_nsmul (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (indep_pair_iff_probabilistic_independence_bounds_2.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.mem_and_inv_mem_implies_reduction_nonzero hγ u hc] using this

theorem multi_convolution_product_expansion (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i)) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L' =
      box_finset_sum (Finset.range n) fun i => D.convolution_identity_D (γ i) (zmod_digit_extraction p i ∘ L) ⊞₂ D.convolution_identity_D (γ' i) (zmod_digit_extraction p i ∘ L') := by
  have u := h.comp (equiv_preserves_independence_probabilistic_independence_bounds (((digit_extraction_map p n).prodCongr (digit_extraction_map p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => zmod_digit_extraction p i ∘ L) fun i => zmod_digit_extraction p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact finsum_distrib flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem multi_convolution_linear_combination_invariance (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : digit_weighted_sum D n γ (prime_subgroup c c' L L') ⊞₂ digit_weighted_sum D n γ' L' = digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L' := by
  rw [multi_convolution_product_expansion D hγ hγ' h, multi_convolution_product_expansion D hγ hγ' (linear_comb_preserves_independence_modular_pair_constructions hc c' h)]
  refine finsum_congr_probabilistic_independence_bounds fun i hi => ?_
  rw [linear_comb_coeff_linearity c c' L L' (Finset.mem_range.1 hi)]
  exact convolution_linear_combination_invariance D (hγ i) (hγ' i) (hle i) (independence_coeff_preserved h (Finset.mem_range.1 hi)) hc c'

theorem multi_convolution_profile_equality (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : proper_analytic_action_data L) : digit_weighted_sum D n γ L = digit_weighted_sum D n γ' L := by
  refine finsum_congr_probabilistic_independence_bounds fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (digit_map_injective (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.measure_properties_quadratic_form_energy_orthogonality_2.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem dft_single_index_factorization {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : proper_analytic_action_data L) :
    digit_weighted_sum D n (fun i => if i = m then a else 0) L = D.convolution_identity_D a (zmod_digit_extraction p m ∘ L) := by
  rw [digit_weighted_sum, finsum_single_eq (Finset.mem_range.2 hm) fun i hi kernel_nonzero => by
    rw [ite_eq_right kernel_nonzero, D.zero_2 (hL.comp (digit_map_injective (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem multi_convolution_zero_profile (hL : proper_analytic_action_data L) : digit_weighted_sum D n 0 L = 0 :=
  finsum_zero_2 fun _ hi => D.zero_2 (hL.comp (digit_map_injective (Finset.mem_range.1 hi)))

theorem multi_convolution_constant_profile (θ : ℝ≥0) (hL : proper_analytic_action_data L) : digit_weighted_sum D n (fun _ _ => θ) L = θ • algebraic_zeros_property W L := by
  have one : ∀ _ : ℕ, measurable_bdd_above_condition p 1 := fun _ => measurable_bdd_above_condition.const 1
  rw [← weighted_measure_ones_equals_plain (D := D) hL, ← (weighted_measure_linearity one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem multi_convolution_additive_decomposition (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (hγ' : ∀ i, measurable_bdd_above_condition p (γ' i)) (hδ : ∀ i, measurable_bdd_above_condition p (δ i))
    (h_delta_prime_bound : ∀ i, measurable_bdd_above_condition p (δ' i)) (h : proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L L')) :
    digit_weighted_sum D n (γ + δ) L ⊞₂ digit_weighted_sum D n (γ' + δ') L' =
      (digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L') ⊞₂ (digit_weighted_sum D n δ L ⊞₂ digit_weighted_sum D n δ' L') ∧
    inner_product_def (digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L') (digit_weighted_sum D n δ L ⊞₂ digit_weighted_sum D n δ' L') =
      inner_product_def (digit_weighted_sum D n γ L) (digit_weighted_sum D n δ L) + inner_product_def (digit_weighted_sum D n γ' L') (digit_weighted_sum D n δ' L') := by
  obtain ⟨u, u', i⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 h
  have e := (weighted_measure_linearity (D := D) hγ hδ 1 u).1
  have := pythagorean_independent_families i ((weighted_measure_well_defined hγ).phi_satisfies_property L u) ((weighted_measure_well_defined hδ).phi_satisfies_property L u)
    (e ▸ (weighted_measure_well_defined (γ := γ + δ) fun i => (hγ i).add (hδ i)).phi_satisfies_property L u) ((weighted_measure_well_defined (D := D) hγ).eqv.holds_operator_norm_indicator_properties u)
    ((weighted_measure_well_defined (D := D) hδ).eqv.holds_operator_norm_indicator_properties u) ((weighted_measure_well_defined (D := D) hγ').eqv.holds_operator_norm_indicator_properties u') ((weighted_measure_well_defined (D := D) h_delta_prime_bound).eqv.holds_operator_norm_indicator_properties u')
  exact ⟨by rw [this.2.2, e, (weighted_measure_linearity hγ' h_delta_prime_bound 1 u').1], this.2.1⟩

def multi_convolution_from_vector (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0) (e : product_finite_type → Fin n → ZMod p) : W.M.F := digit_weighted_sum D n γ ((digit_extraction_map p n).symm ∘ e)

theorem multi_convolution_form_is_multilinear (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) : eqv_and_measurable_structure (multi_convolution_from_vector (n := n) D γ) :=
  ⟨(weighted_measure_well_defined hγ).eqv.comp (equiv_preserves_independence_probabilistic_independence_bounds _), fun _ he => (weighted_measure_well_defined hγ).phi_satisfies_property _ (he.comp (equiv_preserves_independence_probabilistic_independence_bounds _))⟩

theorem multi_convolution_form_decomposition (hγ : ∀ i, measurable_bdd_above_condition p (γ i)) (θ : ℝ≥0) :
    martingale_pair_structure θ (multi_convolution_from_vector (n := n) D (γ ⊓ fun _ _ => θ)) (multi_convolution_from_vector D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, measurable_bdd_above_condition p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, measurable_bdd_above_condition p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (measurable_bdd_above_condition.const θ).sub_2 (hγ i).1
  have top : ∀ e : product_finite_type → Fin n → ZMod p, proper_analytic_action_data e → digit_weighted_sum D n (fun _ _ => θ) ((digit_extraction_map p n).symm ∘ e) = θ • algebraic_zeros_property W e :=
    fun e he => by
      rw [multi_convolution_constant_profile D θ (he.comp (equiv_preserves_independence_probabilistic_independence_bounds _)),
        invariant_under_mutual_refinement (relation_composition_right e _) fun _ _ h => (digit_extraction_map p n).symm.injective h]
  refine ⟨multi_convolution_form_is_multilinear D hM, multi_convolution_form_is_multilinear D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [multi_convolution_from_vector, multi_convolution_from_vector, ← (weighted_measure_linearity hP hM 1 (he.comp (equiv_preserves_independence_probabilistic_independence_bounds _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := multi_convolution_linear_combination_invariance D (L := (digit_extraction_map p n).symm ∘ e) (L' := (digit_extraction_map p n).symm ∘ e') hM (fun _ => measurable_bdd_above_condition.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (equiv_preserves_independence_probabilistic_independence_bounds ((digit_extraction_map p n).symm.prodCongr (digit_extraction_map p n).symm))) one_ne_zero 1
    rwa [top e' (pair_map_indep_components he).2.1, show prime_subgroup 1 1 ((digit_extraction_map p n).symm ∘ e) ((digit_extraction_map p n).symm ∘ e') =
      (digit_extraction_map p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [prime_subgroup]] at this
  · refine finsum_congr_probabilistic_independence_bounds fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.mem_and_inv_mem_implies_reduction_nonzero (hM i) ((he.comp (equiv_preserves_independence_probabilistic_independence_bounds (digit_extraction_map p n).symm)).comp (digit_map_injective hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [equiv_coeff_extract _ hi]

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
