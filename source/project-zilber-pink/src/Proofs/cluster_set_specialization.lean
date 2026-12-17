import Proofs.specialization_degree_framework
import Proofs.ultrafilter_limit_nonvanishing

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace automorphic_transfer_framework
open MvPolynomial Filter matrix_quadratic_form_bounds.F
open theta_series_lie_algebra (composite_prop_bundle transcendence_rank_axioms_bundle rank_in_subset pair_action_identity algebraic_dependence_over_subfield_theta_series_lie_algebra limit_point_condition element_in_own_fiber fiber_is_in_equivalence_class trunc_sub_x uniform_eqicontinuity_widen_family ultrafilter_choice)
namespace diophantine_approximation_structure_automorphic_transfer_framework
variable {S S' : diophantine_approximation_structure_automorphic_transfer_framework} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev cluster_set_def (S : diophantine_approximation_structure_automorphic_transfer_framework) (K : Subfield ℂ) (p : S.A) : Set S.A := unit_avoidance_subset S.X S.θ K p
theorem coercion_difference (S : diophantine_approximation_structure_automorphic_transfer_framework) : homogeneous_span_condition S.θ algebraic_closure_Q_in_C S.X := (S.spec.sub _ S.spec.top).2
theorem structure_good_function.lift_zero_mem (h : S.structure_good_function K 𝒰 p q) {V : Set S.A} (hV : ring_like_structure_on_relation S.X (homogeneous_poly_eval_set_irreducible_component_dimension_3 S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem structure_good_function.cluster_set_def (h : S.structure_good_function K 𝒰 p q) (h' : S.structure_good_function K 𝒰 p q') : q' ∈ S.cluster_set_def K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem aeval_vanishing_iff_eventually {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : limit_point_condition K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (theta_series_lie_algebra.over_subfield_iff_liftable.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem pair_is_configuration {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : limit_point_condition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((aeval_vanishing_iff_eventually (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(aeval_vanishing_iff_eventually h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : composite_prop_bundle) (k : transcendence_rank_axioms_bundle)
include G
theorem bdd_above_implies (S : diophantine_approximation_structure_automorphic_transfer_framework) : filter_structure_irreducible_component_dimension_3 S.X (theta_specialization S.θ) := (G.f.dimension_equals_height _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.good_dim W ≤ S.good_dim W' := (G.f.height_bound_implies_2 _ _ _ (bdd_above_implies G S)).2.2.2.1 W W' h
theorem theta_is_specialization_of (h : x ∈ S.X) : ring_like_structure_on_relation S.X (homogeneous_poly_eval_set_irreducible_component_dimension_3 S.θ algebraic_closure_Q_in_C) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.valuation_bounds_3 _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem theta_in_specialization_locus [i : IsAlgClosed K] (h : x ∈ S.X) : is_irreducible_component_irreducible_component_dimension_3 S.X (theta_specialization S.θ) (S.cluster_set_def K x) :=
  ((G.f.lie_adjoint_bilinear_forms _ _ _ S.θ S.𝒯 S.model).2 S.coercion_difference K i x h).1
theorem sd_monotone_specialization (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem structure_good_function.ev (h : S.structure_good_function K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.cluster_set_def K q := by
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := theta_series_lie_algebra.finite_subset_vanishing (bdd_above_implies G S) (T := {f ∈ homogeneous_poly_eval_set_irreducible_component_dimension_3 S.θ K | f q = 0})
    fun f hf => theta_series_lie_algebra.equivalence_class_monotone_in_K _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => cancellation_mod_three _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem specialization_measure_eq_theta_val [i : IsAlgClosed K] (h : x ∈ S.X) : S.good_dim (S.cluster_set_def K x) = rank_in_subset K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.lie_adjoint_bilinear_forms _ _ _ S.θ S.𝒯 S.model).2 S.coercion_difference K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem sd_and_monotone_specialization (h : q ∈ S.X) (e : x ∈ S.cluster_set_def algebraic_closure_Q_in_C q) : S.sd x ≤ S.sd q ∧ S.height_of_evaluation x ≤ S.height_of_evaluation q :=
  ⟨sd_monotone_specialization G h e.1 (trunc_sub_x (theta_is_specialization_of G h) (S.spec.least q h).1.2 e), theta_series_lie_algebra.valuation_bound_on_relation k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem padic_matrix_limit_exists (R : S.projection_pair_data S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.structure_good_function algebraic_closure_Q_in_C 𝒰 p q ∧ S'.structure_good_function algebraic_closure_Q_in_C 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.height_of_evaluation (p m) ∧ S'.height_of_evaluation (p' m) = 0) → S'.height_of_evaluation q' + n ≤ S.height_of_evaluation q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := theta_series_lie_algebra.ultrafilter_coordinate_nonvanishing S.model 𝒰 hp
  obtain ⟨c_prime, T', hT', eval2_vanishing_specialized⟩ := theta_series_lie_algebra.ultrafilter_coordinate_nonvanishing S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.deg_preserving_emb _ algebraic_closure_Q_in_C 𝒰 (fun m => Sum.elim (proportional_entries_from S.θ c₀ (p m)) (proportional_entries_from S'.θ c_prime (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := theta_series_lie_algebra.limit_of_realization S.model S.coercion_difference le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := theta_series_lie_algebra.limit_of_realization S'.model S'.coercion_difference le_rfl hp' hT' eval2_vanishing_specialized (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (proportional_entries_from S.θ c₀ q) (proportional_entries_from S'.θ c_prime q') := by rw [a3, card_le_two_pow_T]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' bound_iterated _ _ (inv_ne_zero a2) (inv_ne_zero k_leq_R_bound)).1 fun f hf => by
    rw [← theta_series_lie_algebra.is_rat_int_smul, ← theta_series_lie_algebra.is_rat_int_smul]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, eval2_vanishing_specialized] with m u v v'
    rw [theta_series_lie_algebra.is_rat_int_smul, theta_series_lie_algebra.is_rat_int_smul]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨bound_iterated, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using theta_series_lie_algebra.homogeneous_eval_vanishing_limit (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => algebraic_closure_Q_in_C.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using theta_series_lie_algebra.homogeneous_eval_vanishing_limit (hξ.comp Sum.inr) k_leq_R_bound h1 h2 id (t := fun _ => 1) fun _ => algebraic_closure_Q_in_C.one_mem
  have n1 := S.model.ne q a1
  have shift_two := S'.model.ne q' bound_iterated
  obtain ⟨-, -, al, -, bounded_of_succ⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent algebraic_closure_Q_in_C fun i => proportional_entries_from S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ algebraic_closure_Q_in_C _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ algebraic_closure_Q_in_C _ _ shift_two shift_two).1 c_prime k_leq_R_bound _).1 le_rfl
  have inv_gamma_mul_eq_one := pair_is_configuration (x := fun m i => proportional_entries_from S.θ c₀ (p m) (j i)) (y := fun m i => proportional_entries_from S'.θ c_prime (p' m) (j' i))
    (ξ := fun i => proportional_entries_from S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (proportional_entries_from S.θ c₀ (p m)) (proportional_entries_from S'.θ c_prime (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (theta_series_lie_algebra.valuation_zero_iff_ratios_in_subfield k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => proportional_entries_from S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' c_prime) = z at inv_gamma_mul_eq_one
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have complex_norm_bound : ∀ o : Option _, IsAlgebraic (pair_action_identity algebraic_closure_Q_in_C (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := algebraic_closure_Q_in_C) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : pair_action_identity algebraic_closure_Q_in_C (S.θ q))
    · exact al _ _
  have l1 := theta_series_lie_algebra.valuation_inequality_under_relation k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (complex_norm_bound c').mul (complex_norm_bound c).inv
  have choice_q_H_pi_bound := ((k.hRK _ _ algebraic_closure_Q_in_C _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using inv_gamma_mul_eq_one.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, double_submodule_via_product, -⟩ := k.hRK _ _ algebraic_closure_Q_in_C _ _ n1 shift_two
  have triple_product_of_t_minus_one_is_zero := double_submodule_via_product.1 al
  unfold height_of_evaluation; omega
end diophantine_approximation_structure_automorphic_transfer_framework
open diophantine_approximation_structure_automorphic_transfer_framework

theorem index_type_constructor (G : composite_prop_bundle) (k : transcendence_rank_axioms_bundle) : reduction_and_galois_descent := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).structure_good_function algebraic_closure_Q_in_C 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).height_of_evaluation (p m) ≤ (S a).sd (p m) + (S a).height_of_evaluation q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have lie_adjoint_and_bilinear_forms := fun a => (G.f.lie_adjoint_bilinear_forms _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have gaussian_sum_period_domain := fun a => (G.f.gaussian_sum_period_domain_2 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, is_irreducible_component_irreducible_component_dimension_3 (S a).X (theta_specialization (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).cluster_set_def algebraic_closure_Q_in_C w ∧ (S a).good_dim W ≤ (S a).height_of_evaluation w :=
    fun a W w_of_EE_identity w_of_WEx_identity => (lie_adjoint_and_bilinear_forms a W algebraic_closure_Q_in_C w_of_EE_identity theta_series_lie_algebra.alg_closure_countable).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (specialization_measure_eq_theta_val G k (w_of_WEx_identity u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).structure_good_function algebraic_closure_Q_in_C 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).height_of_evaluation (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).height_of_evaluation (p m) ≤ (S a).sd (p m) + (S a).height_of_evaluation q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (fiber_is_in_equivalence_class _ _ _ q) (theta_in_specialization_locus G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).cluster_set_def algebraic_closure_Q_in_C q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).height_of_evaluation x.1 ∧ (S (b i.1)).height_of_evaluation x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).height_of_evaluation (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).good_dim ((S a).cluster_set_def algebraic_closure_Q_in_C q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3, weight_two_lt_one_implies_seven_and_six_seven⟩ := hR _ v u
        obtain ⟨w, x1, -, c0_prime_bound⟩ := gen a W w_of_EE_identity fun _ y => (W_cubed_zero y).1
        exact ⟨(i, _), ⟨trivial, mono G W_cubed_zero⟩, (w, p'), ⟨W_cubed_zero x1, W_Ex_zero_if_EE_eigen w x1, extended_weight_root_height_bounds_3, c0_prime_bound, h_val_eq_max⟩, W_Ex_zero_if_EE_eigen _ w_of_WEx_identity, weight_two_lt_one_implies_seven_and_six_seven⟩)
    obtain ⟨x, x1, c0_prime_bound⟩ := ultrafilter_choice hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, choice_q_H_pi_bound, r1, -⟩ := padic_matrix_limit_exists k (R i) 𝒰 hp hp' (c0_prime_bound.mono fun _ y => y.1)
    obtain ⟨ω, q'', m_divisible_by_three, choice_cp_log_q_bound, -, r2⟩ := padic_matrix_limit_exists k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have one_le_y_x := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := sd_and_monotone_specialization G k lim.1 (m_divisible_by_three.lift_zero_mem (fiber_is_in_equivalence_class _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have h_zero_set_cover := sd_and_monotone_specialization G k l1.1 (l1.cluster_set_def lim)
    have def_delta_weighted_term := sd_and_monotone_specialization G k choice_cp_log_q_bound.1 (choice_cp_log_q_bound.cluster_set_def choice_q_H_pi_bound)
    have h_self_of_nhds_2 := ((R i).mem _ _ r1).2.2.2.1
    have h_pred : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' choice_cp_log_q_bound, c0_prime_bound] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).height_of_evaluation (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).height_of_evaluation (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, hypothesis_structure_nonzero_weights, n, N, ⟨j₀, h₀⟩, left_kernel_of_one_minus_eps⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).structure_good_function algebraic_closure_Q_in_C 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).height_of_evaluation (p m) = 0 ∧ ∃ p', hypothesis_structure_nonzero_weights j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).height_of_evaluation q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (left_kernel_of_one_minus_eps j).1 (by omega)
  | succ t transitivity_chain =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, integer_matrix_one, g2⟩, eta2_over_eta3_cubed⟩ := left_kernel_of_one_minus_eps j
  obtain ⟨p', hp', e1⟩ := ultrafilter_choice (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => hypothesis_structure_nonzero_weights j (p m) x ∧ (S (b j)).height_of_evaluation x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((theta_series_lie_algebra.valuation_inequality_under_relation k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, choice_q_H_pi_bound, r1, r2⟩ := padic_matrix_limit_exists k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have one_le_y_x := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := sd_and_monotone_specialization G k l1.1 (l1.cluster_set_def lim)
  have h_zero_set_cover := sd_and_monotone_specialization G k lim.1 (lim.cluster_set_def l1)
  have h_self_of_nhds_2 := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).height_of_evaluation q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).height_of_evaluation q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := choice_q_H_pi_bound.ev G hp'
  rcases 𝒰.em fun m => level_relation (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).cluster_set_def algebraic_closure_Q_in_C q') (p' m) with ju | ju
  · obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := ultrafilter_choice (P := fun x => x ∈ (S (b j)).cluster_set_def algebraic_closure_Q_in_C q' ∧ 0 < (S (b j)).height_of_evaluation x)
      (Q := fun m x => p' m ∈ (S (b j)).cluster_set_def algebraic_closure_Q_in_C x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).height_of_evaluation x)
      (ju.mono fun m ⟨W, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen, h_val_eq_max⟩ => by
        obtain ⟨w, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := gen _ W w_of_EE_identity fun _ y => (W_cubed_zero y).1
        exact ⟨w, ⟨W_cubed_zero x1, lt_of_lt_of_le W_Ex_zero_if_EE_eigen n0_times_c0_cubed_bound⟩, c0_prime_bound w_of_WEx_identity, (h_val_eq_max w x1).trans (Nat.add_le_add_left n0_times_c0_cubed_bound _)⟩)
    refine fin ?_
    filter_upwards [w_of_WEx_identity, pos _ 𝒰 w q' (by omega) (fun m => (w_of_EE_identity m).1.1) ⟨choice_q_H_pi_bound.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (w_of_EE_identity m).1.2 f hf x, fun x => (choice_q_H_pi_bound.2 f hf).2 ((x.and w_of_WEx_identity).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (w_of_EE_identity m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, sum_bounded_by_next_growth⟩ := theta_series_lie_algebra.exists_finite_subset_vanishing (bdd_above_implies G (S a)) (fiber_is_in_equivalence_class _ _ algebraic_closure_Q_in_C q) algebraic_closure_Q_in_C.zero_mem
  obtain ⟨t₂, opaque_implication_3, implies_four_properties, implies_conjunction_of_properties⟩ := theta_series_lie_algebra.exists_finite_subset_vanishing (bdd_above_implies G (S (b j))) (fiber_is_in_equivalence_class _ _ algebraic_closure_Q_in_C q') algebraic_closure_Q_in_C.zero_mem
  obtain ⟨E, A_succ2_E1, E2, lie_adjugation_intertwining⟩ := theta_series_lie_algebra.finite_subset_in_finite_dim_subfield ((((t1.union opaque_implication_3).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (theta_series_lie_algebra.iff_is_algebraic.2 (S _).alg) (Set.insert_subset (theta_series_lie_algebra.iff_is_algebraic.2 (S a).alg)
      (Set.insert_subset (theta_series_lie_algebra.iff_is_algebraic.2 integer_matrix_one) (Set.union_subset t2 implies_four_properties))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound, value_preservation⟩ := E2
  have base_exp_two_b_pow_b := uniform_eqicontinuity_widen_family convexity_bound sum_bounded_by_next_growth
  have h_deriv_continuous_at := uniform_eqicontinuity_widen_family value_preservation implies_conjunction_of_properties
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ A_succ2_E1 h_deriv_continuous_at
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, filtered_module_data (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, bounded_field_degree E d ((S (b j)).θ x) → (S (b j)).bound_predicate ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.algebraic_finiteness _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (theta_series_lie_algebra.alg_closure_countable.mono lie_adjugation_intertwining).to_subtype total_scale _ h_deriv_continuous_at c e
    obtain ⟨Z, -, one_point_weighted_sum_probabilistic_independence_bounds⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T
      exact ⟨_, ⟨p' m, x1, fun c₀ i => theta_series_lie_algebra.alg_closure_elem_is_algebraic E ((theta_series_lie_algebra.valuation_zero_iff_ratios_in_subfield k.hRK ((S _).model.ne _ (hp' m))).1 c0_prime_bound.2 c₀ i), n0_times_c0_cubed_bound, rfl, delta_le_v0_times_two_pow_T⟩, rfl⟩)
    refine fin (one_point_weighted_sum_probabilistic_independence_bounds.mono fun m u => (sd_monotone_specialization G (hp' m) choice_q_H_pi_bound.1 (choice_q_H_pi_bound.lift_zero_mem (theta_is_specialization_of G (hp' m)) (one_point_weighted_sum_probabilistic_independence_bounds.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := eta2_over_eta3_cubed c
  obtain ⟨j', -, eval_snd_map⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).cluster_set_def algebraic_closure_Q_in_C q ∧ n j < n j' ∧ (S a).height_of_evaluation x = 0 ∧ ∃ x', hypothesis_structure_nonzero_weights j' x x') ∧ (S a).cluster_set_def E x = (S a).cluster_set_def E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 c0_prime_bound n0_times_c0_cubed_bound delta_le_v0_times_two_pow_T n_is_positive_choice_cardinality_bounds n_le_T_choice_cardinality_bounds_3
      simp only [not_forall] at delta_le_v0_times_two_pow_T
      obtain ⟨σ, hσ, y, c1, d, hd, implies_E⟩ := delta_le_v0_times_two_pow_T
      obtain ⟨complex_sum_bounded_by, derivation_six_is_zero⟩ := ((((gaussian_sum_period_domain _ σ (hσ _ total_scale)).2 _ _ c1).2 E hσ).2 _ h_deriv_continuous_at)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (complex_sum_bounded_by.1 x1) hd fun j => n0_times_c0_cubed_bound (derivation_six_is_zero j)).resolve_left implies_E
      obtain ⟨x, abs_le_one_cases, -⟩ := (S a).spec.p_adic_main_theorem σ (hσ _ power_p_minus_one_in_closure) _ (hp m)
      obtain ⟨x', main_result_step_three, -⟩ := (S a).spec.p_adic_main_theorem σ' (hσ' _ power_p_minus_one_in_closure) _ abs_le_one_cases.2.1
      obtain ⟨j', m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := hF _ _ (g2 σ' (hσ' _ four_vector_interleave) _ _ _ _ (g2 σ (hσ _ four_vector_interleave) _ _ _ _ c0_prime_bound.1 abs_le_one_cases c1) main_result_step_three c2) id
      obtain ⟨f1, f2⟩ := (gaussian_sum_period_domain _ σ (hσ _ power_p_minus_one_in_closure)).2 _ _ abs_le_one_cases
      obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := (gaussian_sum_period_domain _ σ' (hσ' _ power_p_minus_one_in_closure)).2 _ _ main_result_step_three
      exact ⟨j', m1, x', ⟨((bracket_mul_vec_commute_phi E hσ').2 _ base_exp_two_b_pow_b).1.1 (((f2 E hσ).2 _ base_exp_two_b_pow_b).1.1 n_le_T_choice_cardinality_bounds_3), double_poly_map,
        (theta_series_lie_algebra.valuation_zero_iff_ratios_in_subfield k.hRK ((S a).model.ne _ main_result_step_three.2.1)).2 (theta_series_lie_algebra.ratio_in_field_under_equivalence main_result_step_three (theta_series_lie_algebra.ratio_in_field_under_equivalence abs_le_one_cases
          ((theta_series_lie_algebra.valuation_zero_iff_ratios_in_subfield k.hRK ((S a).model.ne _ (hp m))).1 n_is_positive_choice_cardinality_bounds.1))), ad_J_is_idempotent_cubed⟩, (bracket_mul_vec_commute_phi E hσ').1.trans (f2 E hσ).1, l_fixes_vector_c.trans f1⟩)
  obtain ⟨x, x1, c0_prime_bound⟩ := ultrafilter_choice eval_snd_map
  choose x' hx' using fun m => (x1 m).2.2.2
  have H_satisfies_conditions := fun m => ((left_kernel_of_one_minus_eps j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, m_divisible_by_three, -⟩ := padic_matrix_limit_exists k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (H_satisfies_conditions m)).2.1) (Eventually.of_forall H_satisfies_conditions)
  have m1 := m_divisible_by_three.lift_zero_mem (fiber_is_in_equivalence_class _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have double_poly_map : q ∈ (S a).cluster_set_def E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (theta_series_lie_algebra.equivalence_class_monotone_in_K _ lie_adjugation_intertwining hf)).2 (by
    filter_upwards [(m_divisible_by_three.2 f (theta_series_lie_algebra.equivalence_class_monotone_in_K _ lie_adjugation_intertwining hf)).1 u, c0_prime_bound] with m v w
    exact (w.1.ge (element_in_own_fiber _ _ (hp m))).2 f hf v)⟩
  have exp_quadratic_approx : ∀ y ∈ (S a).X, (S a).height_of_evaluation y = rank_in_subset E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 algebraic_closure_Q_in_C lie_adjugation_intertwining).2 fun _ => theta_series_lie_algebra.alg_closure_elem_is_algebraic E
  have ad_J_is_idempotent_cubed := theta_series_lie_algebra.valuation_bound_on_relation k.hRK ((S a).model.ne q lim.1) double_poly_map
  rw [← exp_quadratic_approx _ lim.1, ← exp_quadratic_approx _ m_divisible_by_three.1] at ad_J_is_idempotent_cubed
  have galois_division_valuation : (S a).cluster_set_def algebraic_closure_Q_in_C q₂ = (S a).cluster_set_def algebraic_closure_Q_in_C q := by_contra fun ne => by
    have := ((G.f.height_bound_implies_2 _ _ _ (bdd_above_implies G (S a))).2.2.2.2 _ (theta_in_specialization_locus G m_divisible_by_three.1)).2 _ (theta_in_specialization_locus G lim.1)
      ((trunc_sub_x (fiber_is_in_equivalence_class _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((specialization_measure_eq_theta_val G k lim.1).le.trans ad_J_is_idempotent_cubed).trans (specialization_measure_eq_theta_val G k m_divisible_by_three.1).ge) (not_le.2 this)
  have h_pred := sd_and_monotone_specialization G k lim.1 m1
  have h_growth_bound_9 := sd_and_monotone_specialization G k m_divisible_by_three.1 (galois_division_valuation.ge (element_in_own_fiber _ _ lim.1))
  have y_le_y_pow8 := (x1 0).2.1
  filter_upwards [transitivity_chain j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) m_divisible_by_three
    (Eventually.of_forall fun m => (x1 m).2.2), c0_prime_bound] with m u v
  omega

theorem group_k_property_2 (G : composite_prop_bundle) (k : transcendence_rank_axioms_bundle) : main_transfer := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, cauchy_schwarz_conj_dot⟩ := ((G.f.valuation_bounds_3 _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span, bounded_isotropic_set_cardinality⟩ := theta_series_lie_algebra.alg_closed_countable_extension s
  have base_exp_two_b_pow_b : ring_like_structure_on_relation (S a).X (homogeneous_poly_eval_set_irreducible_component_dimension_3 (S a).θ K) V := uniform_eqicontinuity_widen_family (Subfield.closure_le.2 bounded_isotropic_set_cardinality) cauchy_schwarz_conj_dot
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := base_exp_two_b_pow_b; exact fun _ h => h.1
  have relation_monotone_zero_level := fun x u => ((G.f.gaussian_sum_period_domain_2 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K matrix_left_inverse x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).cluster_set_def K T → ((S a).sd T : ℤ) - rank_in_subset K ((S a).θ T) ≤ codimension_irreducible_component_dimension_3 _ _ (S a).is_toric_image_set (W m).1 →
      (W m).1 = (S a).cluster_set_def K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (theta_in_specialization_locus G (VX hT)) (h1.ssubset_of_ne ne) (trunc_sub_x base_exp_two_b_pow_b hT)
    rw [relation_monotone_zero_level T (VX hT) _ (element_in_own_fiber _ _ (VX hT)) subset_rfl] at this
    rw [← specialization_measure_eq_theta_val G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.lie_adjoint_bilinear_forms _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 unit_shift_lemma)
  have complex_coeq_id : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (complex_coeq_id m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - rank_in_subset K ((S a).θ (p m)) ≤ codimension_irreducible_component_dimension_3 _ _ (S a).is_toric_image_set (W m).1 := fun m => by
    have e2 : (S a).good_dim (W m).1 ≤ _ := (mono G (p2 m)).trans (specialization_measure_eq_theta_val G k (hp m)).le
    rw [relation_monotone_zero_level _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K matrix_right_inverse matrix_left_inverse pair_four_eq_neg_2 K_difference_in_span
  obtain ⟨q, lim, choice_q_H_pi_bound⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).cluster_set_def K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (choice_q_H_pi_bound i), lim.ev G hp] with m x y
    refine opt m q (lim.lift_zero_mem base_exp_two_b_pow_b (Eventually.of_forall complex_coeq_id)) ((p2 m).trans (trunc_sub_x (fiber_is_in_equivalence_class _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, one_le_y_x, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, h_zero_set_cover⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end automorphic_transfer_framework
