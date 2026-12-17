module

public import Proofs.equidistribution_independence

public import Proofs.padic_function_variance

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions

open normed_smul_metric_space katet_metric_space

section Prod

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def equiv_prod (x : (product_finite_type → Γ) → W.M.F) (y : (product_finite_type → Δ) → W.M.F) (e : product_finite_type → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem pair_independence_from_joint {e : product_finite_type → Γ × Δ} (he : uniform_random_variable e) :
    uniform_random_variable (Prod.fst ∘ e) ∧ uniform_random_variable (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  indep_pair_iff_probabilistic_independence_bounds_3.1 he

variable [W.IsDense]

theorem convolution_of_equidistributed_pair {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y)
    {e : product_finite_type → Γ} {e' : product_finite_type → Δ} (he : uniform_random_variable (shifted_pair e e')) : is_nonpositive_on_special_set (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 he
  (indep_box_projection_eq ind (hx.apply_satisfies e u) (hx.eqv.span_implies u) (hy.eqv.span_implies u')).2 (hy.apply_satisfies e' u')

omit [W.IsDense] in
theorem binary_op_additivity {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : product_finite_type → Γ} {e' : product_finite_type → Δ} (he : uniform_random_variable (shifted_pair e e')) :
    stabilizer_of_coloring (shifted_pair e e') (x e ⊞₂ y e') := fun g hg => by
  rw [smul_add_distributive, hx.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem convolution_preserves_equidistribution {x : (product_finite_type → Γ) → W.M.F} {y : (product_finite_type → Δ) → W.M.F} (hx : eqv_and_measurable_structure x) (hy : eqv_and_measurable_structure y) :
    eqv_and_measurable_structure (equiv_prod x y) :=
  ⟨fun g E hE => by
    rw [equiv_prod, equiv_prod, smul_add_distributive, hx.eqv g _ (pair_independence_from_joint hE).1, hy.eqv g _ (pair_independence_from_joint hE).2.1]; rfl,
    fun E hE => convolution_of_equidistributed_pair hx hy hE⟩

omit [W.IsDense] in
theorem scalar_mult_preserves_equidistribution {x : (product_finite_type → Γ) → W.M.F} (hx : eqv_and_measurable_structure x) (c : ℝ≥0) : eqv_and_measurable_structure fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.apply_satisfies E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem sum_of_equidistributed_pair {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : product_finite_type → Γ}
    (h : uniform_random_variable (shifted_pair E E')) : uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') :=
  bijective_map_preserves_independent h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem convolution_monotone_in_le {x x' : (product_finite_type → Γ) → W.M.F} {y y' : (product_finite_type → Δ) → W.M.F} (hx : eqv_and_measurable_structure x)
    (hx' : eqv_and_measurable_structure x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (equiv_prod x y) (equiv_prod x' y') := by
  intro E E' hE
  have all : uniform_random_variable (shifted_pair (shifted_pair (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (shifted_pair (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (equiv_is_valid (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 all
  have prod := fun {a : product_finite_type → Γ} {c : product_finite_type → Δ} (ha : uniform_random_variable (shifted_pair a (Prod.fst ∘ E')))
      (hc : uniform_random_variable (shifted_pair c (Prod.snd ∘ E'))) (fa : measurable_wrt a (shifted_pair (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (lattice_relation_polynomial_family : measurable_wrt c (shifted_pair (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (pythagorean_indep_families ind (hx.apply_satisfies _ (indep_pair_iff_probabilistic_independence_bounds_3.1 ha).1) (hx'.apply_satisfies _ (indep_pair_iff_probabilistic_independence_bounds_3.1 u).2.1)
      (convolution_of_equidistributed_pair hx hx' ha) ((hx.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 ha).1).mono fa)
      ((hx'.eqv.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 u).2.1).mono (indep_right _ _))
      ((hy.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 hc).1).mono lattice_relation_polynomial_family)
      ((hy'.span_implies (indep_pair_iff_probabilistic_independence_bounds_3.1 u').2.1).mono (indep_right _ _))).2.2
  have l := prod (sum_of_equidistributed_pair u) (sum_of_equidistributed_pair u')
    (loc_composed_measurable _ fun c : Γ × Γ => c.1 + c.2) (loc_composed_measurable _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (indep_left _ _) (indep_left _ _)
  simp only [equiv_prod] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem martingale_pair_structure.equiv_prod {θ : ℝ≥0} {M P : (product_finite_type → Γ) → W.M.F} {M' P' : (product_finite_type → Δ) → W.M.F}
    (h : martingale_pair_structure θ M P) (h' : martingale_pair_structure θ M' P') : martingale_pair_structure θ (equiv_prod M M') (equiv_prod P P') := by
  have cubic_polynomial_log_height_main_inequality : ∀ e : product_finite_type → Γ × Δ, uniform_random_variable e →
      modular_pair_constructions.equiv_prod (fun e => θ • kernel_quotient_path_construction W e) (fun e => θ • kernel_quotient_path_construction W e) e = θ • kernel_quotient_path_construction W e :=
    fun e he => by
    rw [modular_pair_constructions.equiv_prod, ← smul_dist_add, ← (indep_pair_map_add_and_orthogonal (pair_independence_from_joint he).2.2).1]; rfl
  refine ⟨convolution_preserves_equidistribution h.valuation_of_prime_power_times_element h'.valuation_of_prime_power_times_element, convolution_preserves_equidistribution h.prime_count_in_interval h'.prime_count_in_interval, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := pair_independence_from_joint he
    rw [← cubic_polynomial_log_height_main_inequality e he, modular_pair_constructions.equiv_prod, modular_pair_constructions.equiv_prod, modular_pair_constructions.equiv_prod, (pythagorean_indep_families ind (h.prime_count_in_interval.apply_satisfies _ u)
      (h.valuation_of_prime_power_times_element.apply_satisfies _ u) (h.sum _ u ▸ (loc_implies_of_construction u.1).smul θ) (h.prime_count_in_interval.eqv.span_implies u) (h.valuation_of_prime_power_times_element.eqv.span_implies u)
      (h'.prime_count_in_interval.eqv.span_implies u') (h'.valuation_of_prime_power_times_element.eqv.span_implies u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1
    show _ ⊞₂ θ • kernel_quotient_path_construction W E' = _ ⊞₂ θ • kernel_quotient_path_construction W E'
    rw [← cubic_polynomial_log_height_main_inequality _ u', convolution_monotone_in_le h.valuation_of_prime_power_times_element (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable θ) h'.valuation_of_prime_power_times_element.eqv (scalar_mult_preserves_equidistribution constant_map_is_equimeasurable θ).eqv h.le h'.le
      E E' hE, cubic_polynomial_log_height_main_inequality _ u']
  · simp only [modular_pair_constructions.equiv_prod]; rw [← h.neg _ (pair_independence_from_joint he).1, ← h'.neg _ (pair_independence_from_joint he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def digit_extraction_family (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (digit_bijective n)

def linear_combination_zmod (c c' : ZMod p) (L L' : product_finite_type → ZMod (p ^ n)) : product_finite_type → ZMod (p ^ n) := fun ω =>
  (digit_extraction_family p n).symm (c • digit_extraction_family p n (L ω) + c' • digit_extraction_family p n (L' ω))

theorem zmod_pn_digit_extract (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    tensor_decomposition_constrained p i ((digit_extraction_family p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digit_extraction_family p n).apply_symm_apply v) ⟨i, hi⟩

theorem digit_of_linear_combination (c c' : ZMod p) (L L' : product_finite_type → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    tensor_decomposition_constrained p i ∘ linear_combination_zmod c c' L L' = fun ω => c * tensor_decomposition_constrained p i (L ω) + c' * tensor_decomposition_constrained p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, linear_combination_zmod, zmod_pn_digit_extract _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem linear_comb_independence {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : product_finite_type → ZMod (p ^ n)}
    (h : uniform_random_variable (shifted_pair L L')) : uniform_random_variable (shifted_pair (linear_combination_zmod c c' L L') L') := by
  refine bijective_map_preserves_independent (f := fun x => ((digit_extraction_family p n).symm (c • digit_extraction_family p n x.1 + c' • digit_extraction_family p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((digit_extraction_family p n).injective (smul_right_injective _ hc
    (add_right_cancel ((digit_extraction_family p n).symm.injective e)))) rfl

theorem pairwise_indep_symm {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : product_finite_type → Γ} {e' : product_finite_type → Δ}
    (h : uniform_random_variable (shifted_pair e e')) : uniform_random_variable (shifted_pair e' e) :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u', u, ind.symm⟩

theorem digit_map_measurable {L L' : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair L L')) {i : ℕ} (hi : i < n) :
    uniform_random_variable (shifted_pair (tensor_decomposition_constrained p i ∘ L) (tensor_decomposition_constrained p i ∘ L')) :=
  let ⟨u, u', ind⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h
  indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨u.comp (digit_injective hi), u'.comp (digit_injective hi),
    ind.mono (loc_composed_measurable _ _) (loc_composed_measurable _ _)⟩

theorem pairwise_distinct_preserved_under_swap {Γ : Type} [Fintype Γ] {e e' : product_finite_type → Γ} (h : uniform_random_variable (shifted_pair e e')) :
    uniform_random_variable fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ shifted_pair e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ bijective_map_preserves_independent h (Equiv.bijective _)

variable [W.IsDense] (D : dense_data_structure W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : product_finite_type → ZMod (p ^ n)}

private theorem exists_compact_containing_distributions (D : dense_data_structure W) {L L' : product_finite_type → ZMod (p ^ n)} (h : uniform_random_variable (shifted_pair L L')) :
    ∃ K : Set W.M.F, convex_hull_like_set K ∧ (∀ γ, measurable_bdd_above_on_Ico p γ → ∀ i < n,
      D.filter_set_def γ (tensor_decomposition_constrained p i ∘ L) ∈ K ∧ D.filter_set_def γ (tensor_decomposition_constrained p i ∘ L') ∈ K) ∧ ∀ x ∈ K, is_nonpositive_on_special_set x := by
  obtain ⟨K, flat, mem, apply_satisfies, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => tensor_decomposition_constrained p i (L ω)) (fun i : Fin n => tensor_decomposition_constrained p i (L' ω)) α) (bijective_map_preserves_independent h
      (((digit_extraction_family p n).prodCongr (digit_extraction_family p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (apply_satisfies x hx).1⟩

theorem distribution_invariance_under_linear_combination {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : product_finite_type → ZMod p} (he : uniform_random_variable (shifted_pair e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.filter_set_def γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.filter_set_def γ' e' = D.filter_set_def γ e ⊞₂ D.filter_set_def γ' e' := by
  obtain ⟨u, u', -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.filter_set_def γ' e') (D.stdBasis_x hγ u hc)
  have := D.le hγ hγ' h _ _ (bijective_map_preserves_independent (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.stdBasis_x hγ' u' hc', D.stdBasis_x hγ u hc] at this

theorem product_distribution_expansion (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i))
    (h : uniform_random_variable (shifted_pair L L')) : digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L' = span_of_finset_pairwise (Finset.range n)
      fun i => D.filter_set_def (γ i) (tensor_decomposition_constrained p i ∘ L) ⊞₂ D.filter_set_def (γ' i) (tensor_decomposition_constrained p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := exists_compact_containing_distributions D h
  exact finset_sum_distributes flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem product_distribution_invariance_linear_combination (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : uniform_random_variable (shifted_pair L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    digit_weighted_sum D n γ (linear_combination_zmod c c' L L') ⊞₂ digit_weighted_sum D n γ' L' = digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L' := by
  rw [product_distribution_expansion D hγ hγ' (linear_comb_independence hc c' h), product_distribution_expansion D hγ hγ' h]
  refine finset_sum_congr_modular_pair_constructions fun i hi => ?_
  rw [digit_of_linear_combination c c' L L' (Finset.mem_range.1 hi)]
  exact distribution_invariance_under_linear_combination D (hγ i) (hγ' i) (hle i) (digit_map_measurable h (Finset.mem_range.1 hi)) hc c'

theorem product_distribution_equal_weights (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : uniform_random_variable L) :
    digit_weighted_sum D n γ L = digit_weighted_sum D n γ' L :=
  finset_sum_congr_modular_pair_constructions fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (digit_injective (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.measure_properties_quadratic_form_energy_orthogonality_3.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem product_distribution_single_index {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : uniform_random_variable L) :
    digit_weighted_sum D n (fun i => if i = m then a else 0) L = D.filter_set_def a (tensor_decomposition_constrained p m ∘ L) := by
  unfold digit_weighted_sum
  rw [finprod_single (Finset.mem_range.2 hm) fun i hi kernel_nonzero_2 => ?_]
  · exact congrArg (D.filter_set_def · _) (by simp)
  · simpa only [kernel_nonzero_2, ↓reduceIte] using D.zero_2 (hL.comp (digit_injective (Finset.mem_range.1 hi)))

theorem product_distribution_zero_weight (hL : uniform_random_variable L) : digit_weighted_sum D n 0 L = 0 :=
  sum_zero_is_zero_group_action_rational_approximation fun i hi => D.zero_2 (hL.comp (digit_injective (Finset.mem_range.1 hi)))

theorem product_distribution_constant_weight (θ : ℝ≥0) (hL : uniform_random_variable L) : digit_weighted_sum D n (fun _ _ => θ) L = θ • kernel_quotient_path_construction W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (weight_family_linearity (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, unit_weight_recovers_W hL]

theorem product_distribution_additive_split (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (hγ' : ∀ i, measurable_bdd_above_on_Ico p (γ' i)) (hδ : ∀ i, measurable_bdd_above_on_Ico p (δ i))
    (h_delta_prime_bound : ∀ i, measurable_bdd_above_on_Ico p (δ' i)) (h : uniform_random_variable (shifted_pair L L')) :
    digit_weighted_sum D n (γ + δ) L ⊞₂ digit_weighted_sum D n (γ' + δ') L' =
      (digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L') ⊞₂ (digit_weighted_sum D n δ L ⊞₂ digit_weighted_sum D n δ' L') ∧
    inner_product_form (digit_weighted_sum D n γ L ⊞₂ digit_weighted_sum D n γ' L') (digit_weighted_sum D n δ L ⊞₂ digit_weighted_sum D n δ' L') =
      inner_product_form (digit_weighted_sum D n γ L) (digit_weighted_sum D n δ L) + inner_product_form (digit_weighted_sum D n γ' L') (digit_weighted_sum D n δ' L') := by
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
  refine ⟨convex_hull_like_set.commutative_pair_swap flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), inner_symm_normed_cone_structure _ (digit_weighted_sum D n δ L),
    inner_symm_normed_cone_structure _ (digit_weighted_sum D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    inner_indep_families_zero ind ((weight_family_is_admissible hδ).apply_satisfies _ u) ((weight_family_is_admissible hδ).eqv.span_implies u) ((weight_family_is_admissible hγ').eqv.span_implies u'),
    inner_indep_families_zero ind.symm ((weight_family_is_admissible h_delta_prime_bound).apply_satisfies _ u') ((weight_family_is_admissible h_delta_prime_bound).eqv.span_implies u')
      ((weight_family_is_admissible hγ).eqv.span_implies u), inner_symm_normed_cone_structure (digit_weighted_sum D n δ L), inner_symm_normed_cone_structure (digit_weighted_sum D n δ' L')]
  ring

def C_times_triple_nested_bound (D : dense_data_structure W) (γ : ℕ → ℝ → ℝ≥0) (e : product_finite_type → Fin n → ZMod p) : W.M.F :=
  digit_weighted_sum D n γ ((digit_extraction_family p n).symm ∘ e)

theorem product_distribution_is_valid (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) : eqv_and_measurable_structure (C_times_triple_nested_bound (n := n) D γ) :=
  ⟨(weight_family_is_admissible (D := D) hγ).eqv.comp (equiv_is_valid (digit_extraction_family p n).symm),
    fun E hE => (weight_family_is_admissible (D := D) hγ).apply_satisfies _ (hE.comp (equiv_is_valid (digit_extraction_family p n).symm))⟩

theorem product_distribution_min_max_decomposition (hγ : ∀ i, measurable_bdd_above_on_Ico p (γ i)) (θ : ℝ≥0) :
    martingale_pair_structure θ (C_times_triple_nested_bound (n := n) D (γ ⊓ fun _ _ => θ)) (C_times_triple_nested_bound D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, measurable_bdd_above_on_Ico p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, measurable_bdd_above_on_Ico p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (measurable_bdd_above_on_Ico.const θ).comp_2 (hγ i).1
  have cubic_polynomial_log_height_main_inequality : ∀ e : product_finite_type → Fin n → ZMod p, kernel_quotient_path_construction W e = kernel_quotient_path_construction W ((digit_extraction_family p n).symm ∘ e) := fun e =>
    W_eq_of_mutual_equiv (fun a b h => (digit_extraction_family p n).symm.injective h) (loc_composed_measurable _ _)
  have neg_units_bounded : ∀ {e : product_finite_type → Fin n → ZMod p}, uniform_random_variable e → uniform_random_variable ((digit_extraction_family p n).symm ∘ e) := fun he =>
    bijective_map_preserves_independent he (digit_extraction_family p n).symm.bijective
  refine ⟨product_distribution_is_valid D hM, product_distribution_is_valid D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [C_times_triple_nested_bound, C_times_triple_nested_bound, ← (weight_family_linearity hP hM 1 (neg_units_bounded he)).1, cubic_polynomial_log_height_main_inequality, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], product_distribution_constant_weight D θ (neg_units_bounded he)]
  · have hL : uniform_random_variable (shifted_pair ((digit_extraction_family p n).symm ∘ E) ((digit_extraction_family p n).symm ∘ E')) :=
      hE.comp (equiv_is_valid ((digit_extraction_family p n).symm.prodCongr (digit_extraction_family p n).symm))
    simp only [C_times_triple_nested_bound]
    rw [show (digit_extraction_family p n).symm ∘ (fun ω => E ω + E' ω) =
        linear_combination_zmod 1 1 ((digit_extraction_family p n).symm ∘ E) ((digit_extraction_family p n).symm ∘ E') from funext fun ω => by simp [linear_combination_zmod],
      cubic_polynomial_log_height_main_inequality, ← product_distribution_constant_weight D θ (indep_pair_iff_probabilistic_independence_bounds_3.1 hL).2.1]
    exact product_distribution_invariance_linear_combination D hM (fun _ => measurable_bdd_above_on_Ico.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine finset_sum_congr_modular_pair_constructions fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show tensor_decomposition_constrained p i ∘ (digit_extraction_family p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (tensor_decomposition_constrained p i ∘ (digit_extraction_family p n).symm ∘ e) ω from funext fun ω => by
        simp [zmod_pn_digit_extract _ hi]]
    exact D.stdBasis_x (hM i) ((neg_units_bounded he).comp (digit_injective hi)) (neg_ne_zero.2 one_ne_zero)

end entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions
