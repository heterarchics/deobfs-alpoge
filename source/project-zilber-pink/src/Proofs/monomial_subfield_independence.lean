import Proofs.dual_basis_symmetric_alg

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.C
open Matrix Complex matrix_quadratic_form_bounds Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

theorem monomial_over_subfield {σ : Type} (K : Subfield ℂ) (β : σ →₀ ℕ) : Over K (monomial β 1) :=
  over_subfield_iff_liftable.2 ⟨monomial β 1, by simp⟩
theorem subfield_inclusion_via_monomial_substitution {A κ ι : Type} (θ : A → κ → ℂ) {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) (K : Subfield ℂ) :
    F.homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun T => monomial_two_var α (θ T)) K ⊆ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K := by
  rintro _ ⟨k, P, a, b, rfl⟩
  exact ⟨_, bind₁ (fun i => monomial (α i) 1) P, a.aeval _ fun i => isHomogeneous_monomial _ (h i),
    over_bind1 b _ fun i => monomial_over_subfield K _, funext fun T => by simp only [eval_bind_eval, eval_monomial_symmetric_algebra_coefficients, one_mul]; rfl⟩
theorem ratio_of_monomial_evals_in_subfield {κ ι : Type} {α : ι → κ →₀ ℕ} {N : ℕ} (h : ∀ i, degree (α i) = N) {K : Subfield ℂ} {x : κ → ℂ}
    (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) : monomial_two_var α x i / monomial_two_var α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [proportional_ratios (weighted_degree_preservation h (x := fun k => x k / x c) ⟨x c, hc, funext fun k => (mul_div_cancel₀ _ hc).symm⟩)]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
theorem exists_uniform_degree (D : cell_lifting_data g r M 𝔲) : ∃ N, ∀ i, degree (D.α i) = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
open Classical in
theorem homogeneous_multivariate_integer_lift {H ι : Type} [Monoid H] (s : Finset ι) (a : ι → ℂ) (ψ : ι → H →* ℂ) (h : ∀ x, ∑ i ∈ s, a i * ψ i x = 0)
    (f) (hf : f ∈ s.image ψ) : ∑ i ∈ s with ψ i = f, a i = 0 :=
  linearIndependent_iff'.1 (linearIndependent_monoidHom H ℂ) _ (fun f => ∑ i ∈ s with ψ i = f, a i) (funext fun x => by
    rw [Finset.sum_apply, Pi.zero_apply, ← h x, ← Finset.sum_fiberwise_of_maps_to fun i => Finset.mem_image_of_mem ψ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]) f hf
def min_gap_nnreal (𝔲 : Sub r) (β : coefficient_sum_type g r M →₀ ℕ) : Multiplicative (extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲) →* ℂ where
  toFun S := ex (linear_map_from_multiset β S.toAdd.1)
  map_one' := (congrArg ex (map_zero _)).trans complex_exponential_at_zero_equals_one
  map_mul' _ _ := (congrArg ex (map_add _ _ _)).trans (exp_addition_formula _ _)
theorem equal_degree_and_hom_implies_equivalence {β β' : coefficient_sum_type g r M →₀ ℕ} (d : degree β = degree β') (h : min_gap_nnreal 𝔲 β = min_gap_nnreal 𝔲 β') : equivalent_quadratic_forms 𝔲 β β' :=
  equivalence_same_degree_and_eval.2 ⟨d, fun S m => by_contra fun n => by
    obtain ⟨k, hk⟩ := ex_eq_ad_exp (DFunLike.congr_fun h (.ofAdd ⟨_, Submodule.subset_span
      ⟨_, 𝔲.smul_mem (theta_power_homogeneous_poly β S - theta_power_homogeneous_poly β' S)⁻¹ m, rfl⟩⟩))
    simp only [toAdd_ofAdd, linear_map_rational_cast_identity, ← eval_finite_combination_eq_weighted_sum, map_smul, smul_eq_mul] at hk
    rw [← Rat.cast_sub, ← sub_div, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 n)] at hk
    have : (1 : ℚ) = 2 * k := by
      have : (1 / 2 : ℚ) = k := by exact_mod_cast hk
      linarith
    norm_cast at this
    omega⟩
theorem algebraic_independence_vanishing_polynomial {σ τ : Type} {K : Subfield ℂ} {b : σ → ℂ} (hb : AlgebraicIndependent K b) {R : MvPolynomial (τ ⊕ σ) ℂ}
    (o : Over K R) (h : ∀ t : τ → ℂ, (∀ i, t i ≠ 0) → eval (Sum.elim t b) R = 0) : R = 0 := by
  obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 o
  let Φ : MvPolynomial (τ ⊕ σ) K →+* MvPolynomial τ (MvPolynomial σ K) :=
    eval₂Hom (RingHom.comp C C) (Sum.elim X fun i => C (X i))
  have e1 : (eval₂Hom (rename (R := K) Sum.inr).toRingHom fun i => X (Sum.inl i)).comp Φ = RingHom.id _ :=
    ringHom_ext (fun a => by simp [Φ]) (by rintro (i | i) <;> simp [Φ])
  have e2 : ∀ t, ((eval t).comp (map (aeval b).toRingHom)).comp Φ = (eval (Sum.elim t b)).comp (map K.subtype) :=
    fun t => ringHom_ext (fun a => by simp [Φ]; rfl) (by rintro (i | i) <;> simp [Φ])
  have : Φ Q = 0 := map_injective (aeval b).toRingHom hb (by
    rw [map_zero]
    exact funext_set (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl) fun t ht =>
      (RingHom.congr_fun (e2 t) Q).trans ((h t fun i => ht i trivial).trans (map_zero _).symm))
  rw [show Q = 0 from (RingHom.congr_fun e1 Q).symm.trans (by rw [RingHom.comp_apply, this, map_zero]), map_zero]
theorem ratio_representation_via_option_indexing {κ ι : Type} [Fintype ι] (A B : ι → κ →₀ ℕ) (h : ∀ i, degree (A i) = degree (B i)) :
    ∃ (α : Option ι → κ →₀ ℕ) (N : ℕ), (∀ i, degree (α i) = N) ∧ ∀ x, (∀ i, monomial_to_poly x (B i) ≠ 0) →
      monomial_two_var α x none ≠ 0 ∧ ∀ i, monomial_two_var α x (some i) / monomial_two_var α x none = monomial_to_poly x (A i) / monomial_to_poly x (B i) := by
  classical
  refine ⟨fun o => o.elim (∑ i, B i) fun i => A i + ∑ j ∈ Finset.univ.erase i, B j, degree (∑ i, B i), ?_, fun x n =>
    ⟨(monomial_eval_finset_sum _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩⟩
  · rintro (_ | i)
    · rfl
    · change degree (_ + _) = _
      rw [map_add, h, ← map_add, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  · change monomial_to_poly x (_ + _) / monomial_to_poly x (∑ i, B i) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), S_multiplicative, S_multiplicative,
      mul_div_mul_right _ _ ((monomial_eval_finset_sum _ _ _).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => n i))]
theorem bounded_complexity_by_dimension (hR : vanishing_limit_property) (K : Subfield ℂ) {n : ℕ} {y : Option (Fin n) → ℂ} (h : y none = 1) : rank_in_subset K y ≤ n := by
  have c : y none ≠ 0 := h ▸ one_ne_zero
  have y0_in_domain_X : y ≠ 0 := fun e => c (congrFun e _)
  obtain ⟨j, hj⟩ := ((hR _ _ K y y y0_in_domain_X y0_in_domain_X).1 none c _).1 le_rfl
  simpa [Nat.lt_succ_iff] using Fintype.card_lt_of_injective_of_notMem j (fun a b e => hj.injective (by simp only [e]))
    (b := none) fun ⟨i, e⟩ => hj.transcendental i (by simpa only [e, div_self c] using isAlgebraic_one)

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (bound_iterated : germ_valuation_axioms)
include G bound_iterated in
theorem field_containment_from_closure_property {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) (b : main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (bounded_search_existence : refinement_existence)
    (D : cell_lifting_data g r M 𝔲) {W : Set (triplet_structure (g + r))} (h : ∀ T ∈ W, ∃ 𝔥, good_sequence_properties 𝔥 T ∧ shifted_set 𝔥 T ⊆ W) : F.homogeneous_span_condition D.θ F.algebraic_closure_Q_in_C W := by
  obtain ⟨N, hN⟩ := exists_uniform_degree D
  refine ratio_field_extension G.f.valuation_bounds_3 (fun i T a => (h T a).elim fun _ a => (analytic_at_evaluation bound_iterated a.1.1 _).continuousAt.continuousWithinAt)
    (fun T a => (h T a).elim fun _ a => D.spectrum_ncard a.1.1) fun T a => ?_
  obtain ⟨𝔥, a, s⟩ := h T a
  refine closure_mono (fun x m => ?_) (bounded_search_existence g r M c 𝒯 hg 𝔥 T a)
  exact ⟨s m.1, ratio_of_monomial_evals_in_subfield hN (complement_level_set_sup b m.1.1) m.2⟩

include G l k bound_iterated in
theorem main_result_from_hypotheses_symmetric_algebra_coefficients (graded_alg_hom_iterated : measurable_bounded_measurable_bounded_integrability) (bounded_search_existence : refinement_existence) : transcendence_rank_stratification_properties := by
  intro g r M c 𝒯 hg 𝔲 D
  classical
  have b := graded_alg_hom_iterated g r M c 𝒯 hg
  obtain ⟨N, hN⟩ := exists_uniform_degree D
  have d0 : F.homogeneous_span_condition D.θ F.algebraic_closure_Q_in_C (extended_siegel_domain g r) :=
    field_containment_from_closure_property G bound_iterated hg b bounded_search_existence D fun T h => ⟨_, ((l.orbit_stabilizer_axioms_2 g r).2.2 T h).1, fun _ a => a.1⟩
  have pu : ∀ T ∈ extended_siegel_domain g r, ∀ x ∈ shifted_set (pair_well_formed g 𝔲) T, valid_params_probabilistic_independence_bounds (D.θ T) (D.θ x) := fun T h x a =>
    (D.sep T h x a.1).2 (element_in_closure _ a)
  refine ⟨d0, fun K => ⟨subfield_inclusion_via_monomial_substitution _ hN K, fun W => ⟨?_, ?_⟩, fun T hT => ?_⟩, fun γ hγ => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    exact ⟨⟨𝒮, s.trans (subfield_inclusion_via_monomial_substitution _ hN K), rfl⟩, fun T h x a =>
      ⟨a.1, fun f m => (relation_at_zero (s m) (pu T h.1 x a)).2 (h.2 f m)⟩⟩
  · rintro ⟨⟨𝒮, s, e⟩, st⟩
    refine ⟨{f ∈ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 D.θ K | ∀ x ∈ W, f x = 0}, fun _ h => h.1, Set.Subset.antisymm
      (fun x h => ⟨(e.le h).1, fun f a => a.2 x h⟩) fun x h => e.ge ⟨h.1, fun f hf => ?_⟩⟩
    obtain ⟨m, P, hP, o, rfl⟩ := s hf
    have ev : ∀ y, eval y P = ∑ β ∈ P.support, P.coeff β * monomial_to_poly y β := fun y => eval_eq _ _
    have weight_condition_commute_frobenius : ∀ β ∈ P.support, degree β = m := fun β a => by_contra fun n => mem_support_iff.1 a (hP.coeff_eq_zero n)
    refine (ev _).trans ((Finset.sum_fiberwise_of_maps_to (fun i => Finset.mem_image_of_mem (min_gap_nnreal 𝔲)) _).symm.trans
      (Finset.sum_eq_zero fun f auxiliary_complex_matrix_G_result => ?_))
    obtain ⟨δ, n, n0, hj⟩ := D.gen x h.1 (P.support.filter fun β => min_gap_nnreal 𝔲 β = f) fun β a β' a' =>
      equal_degree_and_hom_implies_equivalence ((weight_condition_commute_frobenius _ (Finset.mem_filter.1 a).1).trans (weight_condition_commute_frobenius _ (Finset.mem_filter.1 a').1).symm)
        ((Finset.mem_filter.1 a).2.trans (Finset.mem_filter.1 a').2.symm)
    obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.spectrum_ncard h.1)
    have : Nonempty (Fin D.n) := ⟨i₀⟩
    choose! j hj using hj
    have e1 : ∀ y, eval (D.θ y) (∑ β ∈ P.support with min_gap_nnreal 𝔲 β = f, C (P.coeff β) * ∏ i, X (j β i)) =
        (∑ β ∈ P.support with min_gap_nnreal 𝔲 β = f, P.coeff β * monomial_to_poly (co M y) β) * monomial_to_poly (co M y) δ := fun y => by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β a => ?_
      rw [mul_assoc, ← S_multiplicative, hj β a, monomial_eval_finset_sum, map_mul, eval_C, map_prod]
      simp only [eval_X]; rfl
    refine (mul_eq_zero.1 ((e1 x).symm.trans (h.2 _ ⟨⟨n, _, IsHomogeneous.sum _ _ _ fun β _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ (fun i => X (j β i)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _) _,
      over_subfield_iff_liftable.2 ⟨∑ β ∈ P.support with min_gap_nnreal 𝔲 β = f, C ⟨P.coeff β, o β⟩ * ∏ i, X (j β i), by simp⟩, rfl⟩,
      fun y hy => (e1 y).trans (mul_eq_zero_of_left (homogeneous_multivariate_integer_lift _ _ _ (fun S => ?_) f auxiliary_complex_matrix_G_result) _)⟩))).resolve_right (monomial_eval_ne_zero_iff.2 n0)
    rw [← (e.le (st y hy ((orbit_under_symmetric_subspace l D.symm (e.le hy).1).ge ⟨_, S.toAdd.2, rfl⟩))).2 _ hf, ev]
    exact Finset.sum_congr rfl fun β _ => by
      rw [weight_function_shift_multiplicative l bound_iterated (e.le hy).1 (symm_from_span_membership D.symm S.toAdd.2), mul_assoc, mul_comm (monomial_to_poly _ _)]; rfl
  · have x0 := complement_level_set_sup b hT
    have t0 := D.spectrum_ncard hT
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 t0
    choose cc hcc using (b.off T hT).2
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := existence_of_intertwiner D.symm cc
    replace one_point_weighted_sum_probabilistic_independence_bounds := one_point_weighted_sum_probabilistic_independence_bounds T hT hcc
    have up : rank_in_subset K (co M T) ≤ rank_in_subset K (D.θ T) + Module.finrank ℚ 𝔲 := by
      let y : Option _ → ℂ := fun o => o.elim 1 fun i => monomial_to_poly (co M T) (Z.β i) / monomial_to_poly (co M T) (Z.β' i)
      have := (valuation_inequality_under_relation k.hRK (x := y) (fun e => one_ne_zero (congrFun e none)) x0 (zero_locus_membership_via_ideal D Z one_point_weighted_sum_probabilistic_independence_bounds le_sup_left
        fun i => (div_one (y (some i))).subst (motive := (· ∈ pair_action_identity (pair_action_identity K (D.θ T)) y)) (ratio_in_field_generated_symmetric_algebra_coefficients _ y none (some i)))).trans
          (bounded_complexity_by_dimension k.hRK (pair_action_identity K (D.θ T)) rfl)
      have := (k.hRK _ _ K _ _ t0 x0).2.1
      omega
    refine ⟨valuation_inequality_under_relation k.hRK x0 t0 fun i j => mem_subfield_is_algebraic (ratio_of_monomial_evals_in_subfield hN x0 (ratio_in_field_generated_symmetric_algebra_coefficients K _) i j), up, fun a =>
      eq_of_forall_le_iff fun n => ((((G.f.lie_adjoint_bilinear_forms _ _ _ _ _ D.model).2 d0 K a T hT).2 c₀ hc).2 n).trans
        ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc n).symm, fun s => up.antisymm ?_⟩
    obtain ⟨j, hj⟩ := ((k.hRK _ _ K _ _ t0 t0).1 c₀ hc _).1 le_rfl
    obtain ⟨α, n, hn, hα⟩ := ratio_representation_via_option_indexing (Sum.elim Z.β fun i => D.α (j i)) (Sum.elim Z.β' fun _ => D.α c₀) (by
      rintro (i | i)
      exacts [Z.deg i, (D.hom _ _).1])
    have a0 := (hα (co M T) (by rintro (i | i); exacts [(one_point_weighted_sum_probabilistic_independence_bounds.2 i).2, hc])).1
    have y0_in_domain_X : monomial_two_var α (co M T) ≠ 0 := fun e => a0 (congrFun e _)
    obtain ⟨S, h1, h2⟩ := complex_dual_basis_with_valuation_shift Z
    rw [add_comm]
    refine (((k.hRK _ _ K _ _ y0_in_domain_X y0_in_domain_X).1 none a0 _).2 ⟨fun i => some (finSumFinEquiv.symm i),
      AlgebraicIndependent.comp (x := fun i => monomial_two_var α (co M T) (some i) / monomial_two_var α (co M T) none)
        (alg_indep_iff_poly_vanishes.2 fun R o e => algebraic_independence_vanishing_polynomial hj o fun t ht => ?_) _ finSumFinEquiv.symm.injective⟩).trans
      (valuation_inequality_under_relation k.hRK x0 y0_in_domain_X fun i j => mem_subfield_is_algebraic (ratio_of_monomial_evals_in_subfield hn x0 (ratio_in_field_generated_symmetric_algebra_coefficients K _) i j))
    choose a ha using fun i => (⟨_, ex_log_div_2pi_i_eq_self (div_ne_zero (ht i) (div_ne_zero (one_point_weighted_sum_probabilistic_independence_bounds.2 i).1 (one_point_weighted_sum_probabilistic_independence_bounds.2 i).2))⟩ : ∃ a, ex a = _)
    have m := (h1 _).2 ⟨a, rfl⟩
    have map_ofReal_formula := weight_function_shift_multiplicative (M := M) l bound_iterated hT (symm_from_span_membership D.symm m)
    have w := (orbit_under_symmetric_subspace l D.symm hT).ge ⟨_, m, rfl⟩
    obtain ⟨a1, a2⟩ := hα (co M (T + corner_pair g (∑ j, a j • S j))) (by
      rintro (i | i) <;> rw [map_ofReal_formula]
      exacts [mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) (one_point_weighted_sum_probabilistic_independence_bounds.2 i).2, mul_ne_zero (complex_exp_ne_zero_torus_fourier_theta_series _) hc])
    rw [← algebraic_dependence_transfer_generalized (X := extended_siegel_domain g r) (θ := fun x => monomial_two_var α (co M x)) ⟨w.1, fun f h => (s w).2 f (subfield_inclusion_via_monomial_substitution _ hn K h)⟩
      a1 some o e]
    congr 2
    funext i
    refine .symm ((a2 i).trans ?_)
    rcases i with i | i
    · rw [Sum.elim_inl, Sum.elim_inl, map_ofReal_formula, map_ofReal_formula, h2, add_comm, exp_addition_formula, mul_assoc, mul_div_mul_left _ _ (complex_exp_ne_zero_torus_fourier_theta_series _),
        mul_div_assoc, ha]
      exact div_mul_cancel₀ _ (div_ne_zero (one_point_weighted_sum_probabilistic_independence_bounds.2 i).1 (one_point_weighted_sum_probabilistic_independence_bounds.2 i).2)
    · exact proportional_ratios (pu T hT _ w) _ _
  · have fwd : ∀ γ, fixes_low_vectors γ → ∀ f ∈ D.theta_specialization, ∃ f' ∈ D.theta_specialization, ∀ T ∈ extended_siegel_domain g r, f T = 0 ↔ f' (multiplicative_action_instance γ.1 T) = 0 := by
      rintro γ hγ _ ⟨m, P, hP, -, rfl⟩
      obtain ⟨e, e0, h⟩ := b.mono
      obtain ⟨π, ζ, h1, h2, h3⟩ := h γ hγ
      choose ι hι using D.perm (π none)
      refine ⟨_, ⟨_, bind₁ (fun i => C (monomial_to_poly ζ (D.α i))⁻¹ * X (ι i)) P, hP.aeval _ fun i => isHomogeneous_C_mul_X _ _,
        fun _ => trivial, rfl⟩, fun T hT => ?_⟩
      obtain ⟨s, -, hs⟩ := h3 T hT
      have s0 : s ≠ 0 := fun z => complement_level_set_sup b (group_action_preserves_subset G l hγ hT) (funext fun i => by
        simpa [z] using hs (i.1, (π i.1).symm i.2))
      have : (fun i => eval (D.θ (multiplicative_action_instance γ.1 T)) (C (monomial_to_poly ζ (D.α i))⁻¹ * X (ι i))) = s ^ N • D.θ T := funext fun i => by
        rw [map_mul, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (monomial_eval_ne_zero_iff.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
        change monomial_to_poly _ _ = _ * (_ * monomial_to_poly _ _)
        rw [hι, monomial_eval_map_domain, ← hN i, ← monomial_eval_smul, ← monomial_eval_mul_symmetric_algebra_coefficients]
        congr 1
        funext k
        rw [← h2 k.1]
        exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)
      simp only [eval_bind_eval, this, hom_preserves_smul hP]
      simp [s0]
    refine ⟨fun T T' h => ⟨h.1, h.2 ▸ group_action_preserves_subset G l hγ h.1⟩, fun T h => ⟨_, h, rfl⟩, fun T h =>
      ⟨_, group_action_preserves_subset G l (units_inv l hγ) h, by simpa using (action_inv_right G l (units_inv l hγ) h).symm⟩, fun f h =>
        (fwd γ hγ f h).imp fun f' a => ⟨a.1, fun T T' h => h.2 ▸ a.2 T h.1⟩, fun f h =>
        (fwd _ (units_inv l hγ) f h).imp fun f' a => ⟨a.1, fun T T' h => ?_⟩⟩
    rw [h.2, a.2 _ (group_action_preserves_subset G l hγ h.1), action_inv_right G l hγ h.1]

end theta_series_lie_algebra.C
