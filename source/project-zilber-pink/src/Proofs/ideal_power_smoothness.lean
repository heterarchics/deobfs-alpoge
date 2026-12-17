import Mathlib
import Proofs.approximation_growth_bounds
import Proofs.parametric_smooth_derivatives
import Proofs.weighted_test_functions
import Proofs.cardinality_vanishing_bound

set_option autoImplicit false

namespace approximation_growth_bounds.smooth_fiber_analysis

open bounded_height_finiteness.K bounded_height_finiteness.K.smoothness_algebra bounded_height_finiteness.K.cont_diff_preservation bounded_height_finiteness.K.bounded_function_algebra bounded_height_finiteness.K.approximation_transfer_2 bounded_height_finiteness.K.test_function_smoothness Set Module Function
open zero_count_main (bracket_structure W pull prime_span_is_prime theta_function_properties_trace_identities_and_valuation_bounds list_is_alpha_good chain_of_boxes)

variable {I κ : Type} {n d : ℕ} {L : List (bracket_structure I)}

theorem mem_map_iff_exists_pull {e : Fin n × I ↪ κ} {f : bracket_structure κ} : f ∈ distance_bound_for_approximants_probabilistic_independence_bounds e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [distance_bound_for_approximants_probabilistic_independence_bounds]

theorem mem_pow_implies_smooth (e : Fin n × I ↪ κ) (i : Fin n) {f : bracket_structure I} (h : f ∈ W L ^ d) :
    hermitian_complex_structure (def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  pullback_preserves_approximation (C := def_weighted_class L) (D := def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (mem_map_iff_exists_pull.2 ⟨i, _, u, rfl⟩)]) (power_membership_implies d f h)

theorem mem_pow_of_subset {L' : List (bracket_structure I)} (h : ∀ u ∈ L, u ∈ L') {f : bracket_structure I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  implies_power_membership (property_monotone_in_cover (C := def_weighted_class L) (C' := def_weighted_class L') subset_rfl (union_subset_union_right _ h) (power_membership_implies d f hf))

theorem ideal_pow_iff_smooth {f : complex_valued_function I} : re_im_in_power_of_W L d f ↔ weakly_constructible (def_weighted_class L) d f :=
  ⟨fun h => (complex_degree_iff_real_imag_parts d f).2 ⟨power_membership_implies d _ h.1, power_membership_implies d _ h.2⟩,
    fun h => ((complex_degree_iff_real_imag_parts d f).1 h).imp implies_power_membership implies_power_membership⟩

theorem ideal_pow_map_smooth (e : Fin n × I ↪ κ) (i : Fin n) {f : complex_valued_function I} (h : re_im_in_power_of_W L d f) :
    weakly_constructible (def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)) d fun x => f (x ∘ fun j => e (i, j)) := (complex_degree_iff_real_imag_parts d _).2 ⟨mem_pow_implies_smooth e i h.1, mem_pow_implies_smooth e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem linear_map_smooth_degree_one (L : List (bracket_structure κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : hermitian_complex_structure (def_weighted_class L) 1 l :=
  smooth_family_from_pointwise (C := def_weighted_class L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem all_smooth_implies {L : List (bracket_structure κ)} (h : ∀ f ∈ L, theta_function_properties_trace_identities_and_valuation_bounds f) : smooth_homogeneous (def_weighted_class L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem smooth_preserved_under_map (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, theta_function_properties_trace_identities_and_valuation_bounds f) : ∀ f ∈ distance_bound_for_approximants_probabilistic_independence_bounds e L, theta_function_properties_trace_identities_and_valuation_bounds f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := mem_map_iff_exists_pull.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem pullback_fderiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem linear_map_expand_basis_smooth_fiber_analysis {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem preserved_under_map_smooth_fiber_analysis (e : Fin n × I ↪ κ) (h : list_is_alpha_good d L) : list_is_alpha_good d (distance_bound_for_approximants_probabilistic_independence_bounds e L) := fun f hf =>
  ⟨smooth_preserved_under_map e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := mem_map_iff_exists_pull.1 hf
    exact implies_power_membership (.congr (fun x _ => (pullback_fderiv ((h g hg).1 1) _ x _).trans (linear_map_expand_basis_smooth_fiber_analysis _ _))
      (poly_eval_coeff_decomposition Finset.univ fun k => bounded_scalar_mult_bounded_function_algebra (mem_pow_implies_smooth e i ((h g hg).2 k)) _))⟩

theorem implies_smooth_degree_ge_two (h : list_is_alpha_good d L) (h2 : 2 ≤ d) : equidistribution_structure (def_weighted_class L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨all_smooth_implies fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => linear_map_expand_basis_smooth_fiber_analysis _ e) (poly_eval_coeff_decomposition Finset.univ fun k => bounded_scalar_mult_bounded_function_algebra (power_membership_implies d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (identity_satisfies_property_approximation_transfer_2 (Y := I → ℝ) h2).coannihilator_map_to_series
    obtain ⟨f, u, v⟩ := scalar_approx_composition (C := def_weighted_class L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, linear_map_smooth_degree_one L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem injective_fderiv_iff {L : List (bracket_structure κ)} (hL : smooth_homogeneous (def_weighted_class L)) {H : κ → bracket_structure κ} (h : ∀ i, hermitian_complex_structure (def_weighted_class L) d (H i)) (p : κ → ℝ) :
    zero_count_main.structure_morphism H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => bounded_implies_differentiable_at hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem complexity_bound_mapped_list {c b S : ℕ} (h : bounded_degree_property_approximation_growth_bounds L c b) (hL : ∀ f ∈ L, theta_function_properties_trace_identities_and_valuation_bounds f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    uniform_zero_bound (def_weighted_class (distance_bound_for_approximants_probabilistic_independence_bounds e L)) fun M => zero_count_main.iterated_power_tower_bounded_height_finiteness c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have submatrix_2 := all_smooth_implies (smooth_preserved_under_map (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine approx_pullback_diffeomorphism φ 1 M _ submatrix_2 (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z one_point_weighted_sum_probabilistic_independence_bounds => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := mem_map_iff_exists_pull.1 u
      exact ⟨_, .gen (Or.inr (mem_map_iff_exists_pull.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, linear_map_smooth_degree_one _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (one_point_weighted_sum_probabilistic_independence_bounds z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => implies_power_membership ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(one_point_weighted_sum_probabilistic_independence_bounds p hp).2.1, map_zero]; rfl, (injective_fderiv_iff submatrix_2 pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (one_point_weighted_sum_probabilistic_independence_bounds p hp).2.2.1

theorem iterated_bound_succ {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : zero_count_main.iterated_power_tower_bounded_height_finiteness a x ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness b y := (zero_count_main.A.number_field_extension_bound_main.2.2 a b x y).2.1 h h'
theorem map_additivity_witt_vector_filtration_construction (a b x : ℕ) : zero_count_main.iterated_power_tower_bounded_height_finiteness a (zero_count_main.iterated_power_tower_bounded_height_finiteness b x) = zero_count_main.iterated_power_tower_bounded_height_finiteness (a + b) x := (zero_count_main.A.number_field_extension_bound_main.2.2 a b x x).1
theorem pow_four_le_two_pow {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (zero_count_main.A.number_field_extension_bound_main.2.2 0 0 x x).2.2 h

theorem main_conjecture_holds_smooth_fiber_analysis : main_conjecture_approximation_growth_bounds := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := pow_four_le_two_pow (hb.trans h1)
  have c : ∀ T : List (Fin n), chain_of_boxes b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((zero_count_main.A.number_field_extension_bound_main.1 κ _ b 0).2.2.2.2.2.2.1
        (((zero_count_main.A.number_field_extension_bound_main.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (distance_bound_for_approximants_probabilistic_independence_bounds e L).length ≤ S * S := by simpa [distance_bound_for_approximants_probabilistic_independence_bounds] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (zero_count_main.transcendental_integrability.extend_nnreal_function.1 κ (2 ^ S) (distance_bound_for_approximants_probabilistic_independence_bounds e L) H P ⟨by omega, by omega, ((zero_count_main.A.number_field_extension_bound_main.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => power_monotonicity_test_function_smoothness _ (by omega) (hH i)) hP).trans_eq (map_additivity_witt_vector_filtration_construction 3 1 S)

theorem closure_membership_transfer_holds : list_extension_existence := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ distance_bound_for_approximants_probabilistic_independence_bounds e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [mem_map_iff_exists_pull]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (preserved_under_map_smooth_fiber_analysis e hL f ((he f).1 hf)).imp_right fun u j =>
    power_monotonicity_test_function_smoothness _ h1 (mem_pow_of_subset (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => mem_pow_of_subset (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, mem_map_iff_exists_pull]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem continuous_linear_map_commutes_deriv (l : ℂ →L[ℝ] ℝ) {f : complex_valued_function I} (h : smooth_complex_function f) (j : I) : prime_span_is_prime j (fun x => l (f x)) = fun x => l (partial_derivative_complex j f x) :=
  funext fun x => by
    rw [prime_span_is_prime, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem degree_bound_closure_properties_holds : degree_bound_closure_properties_approximation_growth_bounds := by
  intro I _ _ L D D' f f'
  have ring_hom_agreement_on_vanishing_elements : ∀ (d : ℕ) (z : ℂ), re_im_in_power_of_W L d fun _ => z := fun d z => ideal_pow_iff_smooth.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, re_im_in_power_of_W L d g → d ≤ d' → re_im_in_power_of_W L d' g := fun h u => h.imp (power_monotonicity_test_function_smoothness L u) (power_monotonicity_test_function_smoothness L u)
  have add : ∀ {d g g'}, re_im_in_power_of_W L d g → re_im_in_power_of_W L d g' → re_im_in_power_of_W L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, re_im_in_power_of_W L d g → re_im_in_power_of_W L d' g' → re_im_in_power_of_W L (d + d') (g * g') := fun h u =>
    ideal_pow_iff_smooth.2 ((threshold_at_least_one_lift_frame_transfer _ _).2.2.2.2.2.2 _ _ _ _ (ideal_pow_iff_smooth.1 h) (ideal_pow_iff_smooth.1 u))
  refine ⟨ring_hom_agreement_on_vanishing_elements D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (mem_pow_of_subset u) (mem_pow_of_subset u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((zero_count_main.A.number_field_extension_bound_main.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : smooth_complex_function f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨continuous_linear_map_commutes_deriv Complex.reCLM s j ▸ (a _ h.1).2 j, continuous_linear_map_commutes_deriv Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have nat_poly_bound_growth_bound_predicates : ∀ a k, re_im_in_power_of_W L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact ring_hom_agreement_on_vanishing_elements _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), re_im_in_power_of_W L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact ring_hom_agreement_on_vanishing_elements _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (nat_poly_bound_growth_bound_predicates a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (ring_hom_agreement_on_vanishing_elements _ 0) fun m hm => mono (mul (ring_hom_agreement_on_vanishing_elements 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (bracket_structure I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨implies_power_membership (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    implies_power_membership (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => mem_pow_of_subset sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (continuous_linear_map_commutes_deriv Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (continuous_linear_map_commutes_deriv Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end approximation_growth_bounds.smooth_fiber_analysis
