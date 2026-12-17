module

public import Proofs.equidistribution_independence

public import Proofs.p_adic_variance_bound

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.convex_hull_like_set
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.convex_hull_like_set (box_add_rearrangement)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.convex_hull_like_set
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (martingale_pair_structure finset_sum_distributes_over_binary_op finite_sum_congruence_scaled_grid_lattice_3 finprod_single finset_sum_zero measurable_function_is_renaming)
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions (array_satisfies_property_with_shift Z_satisfies_property_with_shift bijective_map_preserves_independent)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (digit_injective digit_bijective lift_equiv)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions

open normed_smul_metric_space katet_metric_space

section Prod

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def pair_map_from_product (x : (saturation_set → Γ) → W.M.F) (y : (saturation_set → Δ) → W.M.F) (e : saturation_set → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem pair_independence_from_joint {e : saturation_set → Γ × Δ} (he : proper_analytic_action_data e) :
    proper_analytic_action_data (Prod.fst ∘ e) ∧ proper_analytic_action_data (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 he

variable [W.IsDense]

theorem convolution_of_equidistributed_pair {x : (saturation_set → Γ) → W.M.F} {y : (saturation_set → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y)
    {e : saturation_set → Γ} {e' : saturation_set → Δ} (he : proper_analytic_action_data (pair_height_add e e')) : is_nonpositive_on_special_set (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 he
  (indep_box_projection_eq ind (hx.valid_implies_well_formed e u) (hx.eqv.span_implies u) (hy.eqv.span_implies u')).2 (hy.valid_implies_well_formed e' u')

omit [W.IsDense] in
theorem equivalence_preserved_under_convolution {x : (saturation_set → Γ) → W.M.F} {y : (saturation_set → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : saturation_set → Γ} {e' : saturation_set → Δ} (he : proper_analytic_action_data (pair_height_add e e')) :
    stabilizer_of_coloring (pair_height_add e e') (x e ⊞₂ y e') := fun g hg => by
  rw [smul_add_distributive, hx.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem convolution_preserves_equidistribution {x : (saturation_set → Γ) → W.M.F} {y : (saturation_set → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) :
    eqv_and_measurable_structure (pair_map_from_product x y) :=
  ⟨fun g E hE => by
    rw [pair_map_from_product, pair_map_from_product, smul_add_distributive, hx.eqv g _ (pair_independence_from_joint hE).1, hy.eqv g _ (pair_independence_from_joint hE).2.1]; rfl,
    fun E hE => convolution_of_equidistributed_pair hx hy hE⟩

omit [W.IsDense] in
theorem scalar_mult_preserves_equidistribution {x : (saturation_set → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.valid_implies_well_formed E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem sum_of_equidistributed_pair {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : saturation_set → Γ}
    (h : proper_analytic_action_data (pair_height_add E E')) : proper_analytic_action_data (pair_height_add (fun ω => E ω + E' ω) E') :=
  bijective_map_preserves_independent h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem convolution_monotone_in_le {x x' : (saturation_set → Γ) → W.M.F} {y y' : (saturation_set → Δ) → W.M.F} (hx : eqv_and_measurable_structure x)
    (hx' : eqv_and_measurable_structure x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (pair_map_from_product x y) (pair_map_from_product x' y') := by
  intro E E' hE
  have all : proper_analytic_action_data (pair_height_add (pair_height_add (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (pair_height_add (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (equiv_is_measurable (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 all
  have prod := fun {a : saturation_set → Γ} {c : saturation_set → Δ} (ha : proper_analytic_action_data (pair_height_add a (Prod.fst ∘ E')))
      (hc : proper_analytic_action_data (pair_height_add c (Prod.snd ∘ E'))) (fa : measurable_wrt a (pair_height_add (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (A_factorial_bound : measurable_wrt c (pair_height_add (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (pythagorean_indep_families ind (hx.valid_implies_well_formed _ (indep_pair_iff_probabilistic_independence_bounds_3.1 ha).1) (hx'.valid_implies_well_formed _ (indep_pair_iff_probabilistic_independence_bounds_3.1 u).2.1)
      (convolution_of_equidistributed_pair hx hx' ha) ((hx.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 ha).1).mono fa)
      ((hx'.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 u).2.1).mono (Z_satisfies_property_with_shift _ _))
      ((hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hc).1).mono A_factorial_bound)
      ((hy'.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 u').2.1).mono (Z_satisfies_property_with_shift _ _))).2.2
  have l := prod (sum_of_equidistributed_pair u) (sum_of_equidistributed_pair u')
    (measurable_function_is_renaming _ fun c : Γ × Γ => c.1 + c.2) (measurable_function_is_renaming _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (array_satisfies_property_with_shift _ _) (array_satisfies_property_with_shift _ _)
  simp only [pair_map_from_product] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem martingale_pair_structure.pair_map_from_product {θ : ℝ≥0} {M P : (saturation_set → Γ) → W.M.F} {M' P' : (saturation_set → Δ) → W.M.F}
    (h : martingale_pair_structure θ M P) (h' : martingale_pair_structure θ M' P') : martingale_pair_structure θ (pair_map_from_product M M') (pair_map_from_product P P') := by
  have frobenius_lift_degree_bound_result : ∀ e : saturation_set → Γ × Δ, proper_analytic_action_data e →
      modular_pair_constructions.pair_map_from_product (fun e => θ • gamma_condition W e) (fun e => θ • gamma_condition W e) e = θ • gamma_condition W e :=
    fun e he => by
    rw [modular_pair_constructions.pair_map_from_product, ← box_equivariant, ← (indep_pair_map_add_and_orthogonal (pair_independence_from_joint he).2.2).1]; rfl
  refine ⟨convolution_preserves_equidistribution h.valuation_of_prime_power_times_element h'.valuation_of_prime_power_times_element, convolution_preserves_equidistribution h.prime_count_in_interval h'.prime_count_in_interval, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := pair_independence_from_joint he
    rw [← frobenius_lift_degree_bound_result e he, modular_pair_constructions.pair_map_from_product, modular_pair_constructions.pair_map_from_product, modular_pair_constructions.pair_map_from_product, (pythagorean_indep_families ind (h.prime_count_in_interval.valid_implies_well_formed _ u)
      (h.valuation_of_prime_power_times_element.valid_implies_well_formed _ u) (h.sum _ u ▸ (loc_implies_of_construction u.1).smul θ) (h.prime_count_in_interval.eqv.span_implies u) (h.valuation_of_prime_power_times_element.eqv.span_implies u)
      (h'.prime_count_in_interval.eqv.span_implies u') (h'.valuation_of_prime_power_times_element.eqv.span_implies u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
    show _ ⊞₂ θ • gamma_condition W E' = _ ⊞₂ θ • gamma_condition W E'
    rw [← frobenius_lift_degree_bound_result _ u', convolution_monotone_in_le h.valuation_of_prime_power_times_element (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable θ) h'.valuation_of_prime_power_times_element.eqv (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable θ).eqv h.le h'.le
      E E' hE, frobenius_lift_degree_bound_result _ u']
  · simp only [modular_pair_constructions.pair_map_from_product]; rw [← h.neg _ (pair_independence_from_joint he).1, ← h'.neg _ (pair_independence_from_joint he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def zmod_pow_equiv_digit_decomposition (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (digit_bijective n)

def filter_add_step (c c' : ZMod p) (L L' : saturation_set → ZMod (p ^ n)) : saturation_set → ZMod (p ^ n) := fun ω =>
  (zmod_pow_equiv_digit_decomposition p n).symm (c • zmod_pow_equiv_digit_decomposition p n (L ω) + c' • zmod_pow_equiv_digit_decomposition p n (L' ω))

theorem zmod_pn_digit_extract (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    distribution_concentration_property p i ((zmod_pow_equiv_digit_decomposition p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((zmod_pow_equiv_digit_decomposition p n).apply_symm_apply v) ⟨i, hi⟩

theorem digit_of_linear_combination (c c' : ZMod p) (L L' : saturation_set → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    distribution_concentration_property p i ∘ filter_add_step c c' L L' = fun ω => c * distribution_concentration_property p i (L ω) + c' * distribution_concentration_property p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, filter_add_step, zmod_pn_digit_extract _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem linear_comb_independence {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : saturation_set → ZMod (p ^ n)}
    (h : proper_analytic_action_data (pair_height_add L L')) : proper_analytic_action_data (pair_height_add (filter_add_step c c' L L') L') := by
  refine bijective_map_preserves_independent (f := fun x => ((zmod_pow_equiv_digit_decomposition p n).symm (c • zmod_pow_equiv_digit_decomposition p n x.1 + c' • zmod_pow_equiv_digit_decomposition p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((zmod_pow_equiv_digit_decomposition p n).injective (smul_right_injective _ hc
    (add_right_cancel ((zmod_pow_equiv_digit_decomposition p n).symm.injective e)))) rfl

theorem pairwise_indep_symm {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : saturation_set → Γ} {e' : saturation_set → Δ}
    (h : proper_analytic_action_data (pair_height_add e e')) : proper_analytic_action_data (pair_height_add e' e) :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u', u, ind.symm⟩

theorem digit_preserves_equidistribution {L L' : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add L L')) {i : ℕ} (hi : i < n) :
    proper_analytic_action_data (pair_height_add (distribution_concentration_property p i ∘ L) (distribution_concentration_property p i ∘ L')) :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u.comp (digit_injective hi), u'.comp (digit_injective hi),
    ind.mono (measurable_function_is_renaming _ _) (measurable_function_is_renaming _ _)⟩

theorem pairwise_distinct_preserved_under_swap {Γ : Type} [Fintype Γ] {e e' : saturation_set → Γ} (h : proper_analytic_action_data (pair_height_add e e')) :
    proper_analytic_action_data fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ pair_height_add e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ bijective_map_preserves_independent h (Equiv.bijective _)

variable [W.IsDense] (D : dense_data_structure W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : saturation_set → ZMod (p ^ n)}

private theorem exists_compact_containing_distributions (D : dense_data_structure W) {L L' : saturation_set → ZMod (p ^ n)} (h : proper_analytic_action_data (pair_height_add L L')) :
    ∃ K : Set W.M.F, convex_hull_like_set K ∧ (∀ γ, measurable_bdd_above_on_Ico p γ → ∀ i < n,
      D.convolution_decomposition_under_partition γ (distribution_concentration_property p i ∘ L) ∈ K ∧ D.convolution_decomposition_under_partition γ (distribution_concentration_property p i ∘ L') ∈ K) ∧ ∀ x ∈ K, is_nonpositive_on_special_set x := by
  obtain ⟨K, flat, mem, valid_implies_well_formed, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => distribution_concentration_property p i (L ω)) (fun i : Fin n => distribution_concentration_property p i (L' ω)) α) (bijective_map_preserves_independent h
      (((zmod_pow_equiv_digit_decomposition p n).prodCongr (zmod_pow_equiv_digit_decomposition p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (valid_implies_well_formed x hx).1⟩

theorem distribution_invariance_under_linear_combination {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : saturation_set → ZMod p} (he : proper_analytic_action_data (pair_height_add e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.convolution_decomposition_under_partition γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.convolution_decomposition_under_partition γ' e' = D.convolution_decomposition_under_partition γ e ⊞₂ D.convolution_decomposition_under_partition γ' e' := by
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.convolution_decomposition_under_partition γ' e') (D.lift_mul_invariance hγ u hc)
  have := D.le hγ hγ' h _ _ (bijective_map_preserves_independent (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.lift_mul_invariance hγ' u' hc', D.lift_mul_invariance hγ u hc] at this

theorem product_distribution_expansion (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i))
    (h : proper_analytic_action_data (pair_height_add L L')) : digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L' = span_of_finset_pairwise (Finset.range n)
      fun i => D.convolution_decomposition_under_partition (γ i) (distribution_concentration_property p i ∘ L) ⊞₂ D.convolution_decomposition_under_partition (γ' i) (distribution_concentration_property p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := exists_compact_containing_distributions D h
  exact finset_sum_distributes_over_binary_op flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem product_distribution_invariance_linear_combination (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : proper_analytic_action_data (pair_height_add L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    digit_weighted_sum D n γ (filter_add_step c c' L L') ⊞₂ digit_weighted_sum D n γ' L' = digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L' := by
  rw [product_distribution_expansion D hγ hγ' (linear_comb_independence hc c' h), product_distribution_expansion D hγ hγ' h]
  refine finite_sum_congruence_scaled_grid_lattice_3 fun i hi => ?_
  rw [digit_of_linear_combination c c' L L' (Finset.mem_range.1 hi)]
  exact distribution_invariance_under_linear_combination D (hγ i) (hγ' i) (hle i) (digit_preserves_equidistribution h (Finset.mem_range.1 hi)) hc c'

theorem product_distribution_equal_weights (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : proper_analytic_action_data L) :
    digit_weighted_sum D n γ L = digit_weighted_sum D n γ' L :=
  finite_sum_congruence_scaled_grid_lattice_3 fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (digit_injective (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.measure_properties_quadratic_form_energy_orthogonality_3.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem product_distribution_single_index {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : proper_analytic_action_data L) :
    digit_weighted_sum D n (fun i => if i = m then a else 0) L = D.convolution_decomposition_under_partition a (distribution_concentration_property p m ∘ L) := by
  unfold digit_weighted_sum
  rw [finprod_single (Finset.mem_range.2 hm) fun i hi kernel_nonzero => ?_]
  · exact congrArg (D.convolution_decomposition_under_partition · _) (by simp)
  · simpa only [kernel_nonzero, ↓reduceIte] using D.integrable_zero_2 (hL.comp (digit_injective (Finset.mem_range.1 hi)))

theorem product_distribution_zero_weight (hL : proper_analytic_action_data L) : digit_weighted_sum D n 0 L = 0 :=
  finset_sum_zero fun i hi => D.integrable_zero_2 (hL.comp (digit_injective (Finset.mem_range.1 hi)))

theorem product_distribution_constant_weight (θ : ℝ≥0) (hL : proper_analytic_action_data L) : digit_weighted_sum D n (fun _ _ => θ) L = θ • gamma_condition W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (weight_family_linearity (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, unit_weight_recovers_W hL]

theorem product_distribution_additive_split (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i)) (hδ : ∀ i, measurable_bdd_above_on_Ico p (δ i))
    (h_delta_prime_bound : ∀ i, measurable_bdd_above_on_Ico p (δ' i)) (h : proper_analytic_action_data (pair_height_add L L')) :
    digit_weighted_sum D n (γ + δ) L ⊞₂ digit_weighted_sum D n (γ' + δ') L' =
      (digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L') ⊞₂ (digit_weighted_sum D n δ L ⊞₂ digit_weighted_sum D n δ' L') ∧
    fin_sum_inclusion (digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L') (digit_weighted_sum D n δ L ⊞₂ digit_weighted_sum D n δ' L') =
      fin_sum_inclusion (digit_weighted_sum D n γ L) (digit_weighted_sum D n δ L) + fin_sum_inclusion (digit_weighted_sum D n γ' L') (digit_weighted_sum D n δ' L') := by
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  obtain ⟨K, flat, mem, -⟩ := exists_compact_containing_distributions D h
  have cone : convex_cone_with_addition K := ⟨flat.zero, flat.smul, flat.box⟩
  have h_digit_weighted_in_k : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, measurable_bdd_above_on_Ico p (γ i)) → digit_weighted_sum D n γ L ∈ K ∧ digit_weighted_sum D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.span_of_finset_pairwise fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.span_of_finset_pairwise fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (h_digit_weighted_in_k γ hγ).1
  have hb := (h_digit_weighted_in_k δ hδ).1
  have hc := (h_digit_weighted_in_k γ' hγ').2
  have hd := (h_digit_weighted_in_k δ' h_delta_prime_bound).2
  rw [(weight_family_linearity hγ hδ 1 u).1, (weight_family_linearity hγ' h_delta_prime_bound 1 u').1]
  refine ⟨convex_hull_like_set.box_add_rearrangement flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), hermitian_trace_form_symmetric _ (digit_weighted_sum D n δ L),
    hermitian_trace_form_symmetric _ (digit_weighted_sum D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    inner_indep_families_zero ind ((weight_family_is_admissible hδ).valid_implies_well_formed _ u) ((weight_family_is_admissible hδ).eqv.span_implies u) ((weight_family_is_admissible hγ').eqv.span_implies u'),
    inner_indep_families_zero ind.symm ((weight_family_is_admissible h_delta_prime_bound).valid_implies_well_formed _ u') ((weight_family_is_admissible h_delta_prime_bound).eqv.span_implies u')
      ((weight_family_is_admissible hγ).eqv.span_implies u), hermitian_trace_form_symmetric (digit_weighted_sum D n δ L), hermitian_trace_form_symmetric (digit_weighted_sum D n δ' L')]
  ring

def product_distribution_via_fin (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0) (e : saturation_set → Fin n → ZMod p) : W.M.F :=
  digit_weighted_sum D n γ ((zmod_pow_equiv_digit_decomposition p n).symm ∘ e)

theorem product_distribution_is_valid (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) : eqv_and_measurable_structure (product_distribution_via_fin (n := n) D γ) :=
  ⟨(weight_family_is_admissible (D := D) hγ).eqv.comp (equiv_is_measurable (zmod_pow_equiv_digit_decomposition p n).symm),
    fun E hE => (weight_family_is_admissible (D := D) hγ).valid_implies_well_formed _ (hE.comp (equiv_is_measurable (zmod_pow_equiv_digit_decomposition p n).symm))⟩

theorem product_distribution_min_max_decomposition (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (θ : ℝ≥0) :
    martingale_pair_structure θ (product_distribution_via_fin (n := n) D (γ ⊓ fun _ _ => θ)) (product_distribution_via_fin D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, measurable_bdd_above_on_Ico p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, measurable_bdd_above_on_Ico p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (measurable_bdd_above_on_Ico.const θ).sub_2 (hγ i).1
  have frobenius_lift_degree_bound_result : ∀ e : saturation_set → Fin n → ZMod p, gamma_condition W e = gamma_condition W ((zmod_pow_equiv_digit_decomposition p n).symm ∘ e) := fun e =>
    W_eq_of_mutual_equiv (fun a b h => (zmod_pow_equiv_digit_decomposition p n).symm.injective h) (measurable_function_is_renaming _ _)
  have neg_units_bounded : ∀ {e : saturation_set → Fin n → ZMod p}, proper_analytic_action_data e → proper_analytic_action_data ((zmod_pow_equiv_digit_decomposition p n).symm ∘ e) := fun he =>
    bijective_map_preserves_independent he (zmod_pow_equiv_digit_decomposition p n).symm.bijective
  refine ⟨product_distribution_is_valid D hM, product_distribution_is_valid D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [product_distribution_via_fin, product_distribution_via_fin, ← (weight_family_linearity hP hM 1 (neg_units_bounded he)).1, frobenius_lift_degree_bound_result, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], product_distribution_constant_weight D θ (neg_units_bounded he)]
  · have hL : proper_analytic_action_data (pair_height_add ((zmod_pow_equiv_digit_decomposition p n).symm ∘ E) ((zmod_pow_equiv_digit_decomposition p n).symm ∘ E')) :=
      hE.comp (equiv_is_measurable ((zmod_pow_equiv_digit_decomposition p n).symm.prodCongr (zmod_pow_equiv_digit_decomposition p n).symm))
    simp only [product_distribution_via_fin]
    rw [show (zmod_pow_equiv_digit_decomposition p n).symm ∘ (fun ω => E ω + E' ω) =
        filter_add_step 1 1 ((zmod_pow_equiv_digit_decomposition p n).symm ∘ E) ((zmod_pow_equiv_digit_decomposition p n).symm ∘ E') from funext fun ω => by simp [filter_add_step],
      frobenius_lift_degree_bound_result, ← product_distribution_constant_weight D θ (indep_pair_iff_probabilistic_independence_bounds_3.1 hL).2.1]
    exact product_distribution_invariance_linear_combination D hM (fun _ => measurable_bdd_above_on_Ico.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine finite_sum_congruence_scaled_grid_lattice_3 fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show distribution_concentration_property p i ∘ (zmod_pow_equiv_digit_decomposition p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (distribution_concentration_property p i ∘ (zmod_pow_equiv_digit_decomposition p n).symm ∘ e) ω from funext fun ω => by
        simp [zmod_pn_digit_extract _ hi]]
    exact D.lift_mul_invariance (hM i) ((neg_units_bounded he).comp (digit_injective hi)) (neg_ne_zero.2 one_ne_zero)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
