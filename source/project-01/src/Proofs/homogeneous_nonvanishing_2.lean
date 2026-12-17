import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E.weighted_summable_submodule
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer

theorem euler_relation_homogeneous {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : full_closure_structure) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, has_injective_code (V a)] [∀ a, has_injective_code (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem bounded_degree_evaluation_transfer (m : homogeneous_injective_system Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : flatness_data Δ j) : transcendence_period_bounds Δ fun z => G (σ z) (j z) :=
  (analytic_shift K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : adic_completion_fundamentals Γ V)
include t
theorem exists_measurable {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ z, V (σ z), flatness_data Δ i → formula_in_context Δ fun z => Φ (σ z) (i z)) : formula_in_context Γ fun a => ∃ i, Φ a i :=
  measurable_sigma_exists_fiber K t (P := fun z => Φ z.1 z.2) (h _ _ (left_projection_relation K Γ V) _ (snd_on_left_injection K Γ V))
theorem pointwise_sum_lift {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ i : ∀ z, V (σ z), flatness_data Δ i → bounded_degree_condition_witness_weighted_valuation Δ fun z => F (σ z) (i z)) : bounded_degree_condition_witness_weighted_valuation Γ fun a => ∑ i, F a i :=
  sum_is_type_fn K t (F := fun z => F z.1 z.2) (h _ _ (left_projection_relation K Γ V) _ (snd_on_left_injection K Γ V))
theorem range_set_nonvanishing {y : ∀ a, V a → ℂ} (h : vec_2 Γ y) : valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  analytic_or K (eq K (eval_unit_family K Γ) (constant_bound_in_T K _)) (exists_measurable K (indexed_family_pullback_along_sigma K (index_map_apply K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K (index_map_apply K Γ fun _ => Unit) m) h hi) (prime_ideal K m (eval_unit_family K Γ)))
theorem coeff_natAbs_le_sum_bound (morphism_evaluation_at_points : valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : transcendence_period_bounds Γ q) : formula_in_context Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  pred_iff_subst (prop_val_forall_sigma_complex_left K (unit_is_type_valued K Γ) (implies_of_pred K ((K.map_aeval_2 Γ V t).2 q h).2.1 morphism_evaluation_at_points)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem computable_pred_eq_computable_function_closure_5 (h : transcendence_period_bounds Γ q) (h' : transcendence_period_bounds Γ f) : formula_in_context Γ fun a => q a = f a := pred_iff_subst (prop_val_forall_sigma_complex_left K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem R_zero_function (h : transcendence_period_bounds Γ q) : formula_in_context Γ fun a => q a = 0 := pred_iff_subst (prop_val_forall_sigma_complex_left K t (eq K h.2 (constant_bound_in_T K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem total_degree_bounded_by_b (h : transcendence_period_bounds Γ q) (hb : prime_ideal_with_homogeneous_conditions Γ b) : formula_in_context Γ fun a => (q a).totalDegree ≤ b a :=
  pred_iff_subst (a2_2 K (morphism_to_option_family K (measurable_option_wrap K t) hb) (Φ := fun a c => q a = mv_poly_from_option_function c) fun Δ _ m c hc => computable_pred_eq_computable_function_closure_5 K (indexed_family_pullback_along_sigma K m t) (analytic_shift K m h) (((K.map_aeval_2 Δ _ (indexed_family_pullback_along_sigma K m t)).1 _ (natural_transform_pullback_morphism K m hb)).2.1 c hc))
    fun a => ((K.map_aeval_2 Γ V t).1 b hb).1 a _
theorem hom (h : transcendence_period_bounds Γ q) (hb : prime_ideal_with_homogeneous_conditions Γ b) : formula_in_context Γ fun a => (q a).IsHomogeneous (b a) :=
  pred_iff_subst (to_algebra_object K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (pointwise_sum_lift K (indexed_family_pullback_along_sigma K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => sigma_fst_U K (analytic_apply_shift K m' hx hi)
      (approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t) (measurable_pderiv_polynomial K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t) (analytic_shift K (morphism_composition_predicate_morphism_family_closure K m m') h) hi) (analytic_shift_preservation K m' hx)))
    (sigma_fst_U K (matrix_power K (natural_transform_pullback_morphism K m hb)) (approx_eq_base_case K (indexed_family_pullback_along_sigma K m t) (analytic_shift K m h) hx))) fun _ => euler_relation_homogeneous _ _
variable [∀ a, Fintype (J a)] (t' : adic_completion_fundamentals Γ J) (hb : prime_ideal_with_homogeneous_conditions Γ b)
include t' hb
theorem exists_bounded_degree_polynomial_satisfying_property {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), homogeneous_injective_system Γ Δ σ →
    (transcendence_period_bounds (Δ.index_reindexing_map fun z => J (σ z)) fun z => q z.1 z.2) → formula_in_context Δ fun z => P (σ z) (q z)) : formula_in_context Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine pred_iff_subst (a2_2 K (fin_suffix K t' (morphism_to_option_family K (measurable_option_wrap K t) hb)) (Φ := fun a c => P a fun j => mv_poly_from_option_function fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.map_aeval_2 Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := left_projection_relation K Δ fun z => J (σ z)
    exact ((K.map_aeval_2 _ _ (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t)).1 _ (natural_transform_pullback_morphism K (morphism_composition_predicate_morphism_family_closure K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (measurable_partial_application K (analytic_shift_preservation K m' hc) (snd_on_left_injection K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.map_aeval_2 Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem integer_coefficient_decomposition {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : transcendence_period_bounds (Γ.index_reindexing_map J) fun z => H z.1 z.2) (morphism_evaluation_at_points : valuation_compatible_data Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : transcendence_period_bounds Γ f) :
    formula_in_context Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  pred_iff_subst (exists_bounded_degree_polynomial_satisfying_property K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => and_of_pred K
    (forall_measurable K (indexed_family_pullback_along_sigma K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => coeff_natAbs_le_sum_bound K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t) (pS K (morphism_composition_predicate_morphism_family_closure K m m') morphism_evaluation_at_points) (bounded_degree_evaluation_transfer K m' hq hj))
    (to_algebra_object K (indexed_family_pullback_along_sigma K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t) (analytic_shift K (morphism_composition_predicate_morphism_family_closure K m m') hf) hx)
      (pointwise_sum_lift K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        sigma_fst_U K (approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m (morphism_composition_predicate_morphism_family_closure K m' m'')) t) (bounded_degree_evaluation_transfer K (morphism_composition_predicate_morphism_family_closure K m' m'') hq hj) (analytic_shift_preservation K m'' hx)) (approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m (morphism_composition_predicate_morphism_family_closure K m' m'')) t) (bounded_degree_evaluation_transfer K (morphism_composition_predicate_morphism_family_closure K m (morphism_composition_predicate_morphism_family_closure K m' m'')) hH hj) (analytic_shift_preservation K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end ideal_saturation_main_theorems.E.weighted_summable_submodule
