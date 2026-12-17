import Proofs.transcendence_degree_subfield

set_option autoImplicit false
noncomputable section
namespace good_triples_height.S
open matrix_quadratic_form_bounds.F approximation_growth_bounds approximation_growth_bounds.graded_finite_generation approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle approximation_growth_bounds.transcendence_degree MvPolynomial IntermediateField
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)

theorem multivariate_polynomial_vanishing_bound_exponential_bound_arithmetic (f : symplectic_structure) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {is_toric_image_set : Set A → Prop}
    {sp : A → Set A} {bound_predicate : Set A → ℕ → Prop} {ζ : ℂ} (hM : presentation_data_descent_data_frobenius_lifting X θ 𝒯) (hS : Spec X θ is_toric_image_set sp bound_predicate ζ) (hζ : ζ ∈ algebraic_closure_Q_in_C)
    {S : Set A} (h : is_toric_image_set S) {w n : ℕ} (hw : dim X (theta_specialization θ) S = w)
    (hn : ∀ (c₀ : κ) (j : Fin w → κ) (s : Fin w → ℂ),
      (proportional_entries_from θ c₀ '' {τ ∈ S | θ τ c₀ ≠ 0 ∧ proportional_entries_from θ c₀ τ ∘ j = s}).Countable → ∀ Q : Finset A,
      (∀ p ∈ Q, p ∈ S ∧ θ p c₀ ≠ 0 ∧ proportional_entries_from θ c₀ p ∘ j = s) → (∀ p ∈ Q, ∀ q ∈ Q, valid_params_probabilistic_independence_bounds (θ p) (θ q) → p = q) → Q.card ≤ n)
    (c : Fin (w + 2) → κ) : ∃ P : MvPolynomial (Fin (w + 2)) ℂ, P ≠ 0 ∧ complex_structure_matrix algebraic_closure_Q_in_C ((w + 1) * n + 1) P ∧
      ∀ τ ∈ S, eval (θ τ ∘ c) P = 0 := by
  classical
  have hac : IsAlgClosed algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hK : Countable algebraic_closure_Q_in_C := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have hN := f.height_bound_implies_2 A X (theta_specialization θ) (f.dimension_equals_height A κ X θ 𝒯 hM).1
  obtain ⟨e2_matrix_product, relation_monotone_zero_level⟩ := hS.sub S h
  have cl := ((f.valuation_bounds_3 A κ X θ).1 S e2_matrix_product.1).2.1 _ relation_monotone_zero_level
  have sub : S ⊆ X := by obtain ⟨T, -, e⟩ := cl; rw [e]; exact Set.sep_subset _ _
  have monomial_inverse_map : ∀ τ ∈ S, unit_avoidance_subset X θ algebraic_closure_Q_in_C τ ⊆ S := fun τ hτ y hy => by
    obtain ⟨T, hT, e⟩ := cl
    rw [e] at hτ ⊢
    exact ⟨hy.1, fun u hu => hy.2 u (hT hu) (hτ.2 u hu)⟩
  have p2 := fun τ hτ => ((f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).2 (hS.sub X hS.top).2 algebraic_closure_Q_in_C hac τ (sub hτ)).2
  obtain ⟨p, hp, hl⟩ := (f.lie_adjoint_bilinear_forms A κ X θ 𝒯 hM).1 S algebraic_closure_Q_in_C e2_matrix_product (Set.countable_coe_iff.1 hK)
  have alg : ∀ c₀ (j : Fin w → κ) s, AlgebraicIndependent algebraic_closure_Q_in_C s → ∀ τ ∈ S, θ τ c₀ ≠ 0 → proportional_entries_from θ c₀ τ ∘ j = s → ∀ a,
      proportional_entries_from θ c₀ τ a ∈ algebraicClosure (true_side_finset algebraic_closure_Q_in_C 1 s) ℂ := fun c₀ j s hs τ hτ hc e a => by
    refine dependent_element_in_algebraic_closure (K := algebraic_closure_Q_in_C) s
      (fun k hk => isAlgebraic_algebraMap (⟨k, le_adjoin_element_and_set s hk⟩ : true_side_finset algebraic_closure_Q_in_C 1 s)) (mem_adjoin_element_and_set _) hs _ fun hi => ?_
    have h1 := ((p2 τ hτ c₀ hc).2 _).2 ⟨Fin.cons a j, by rw [Fin.comp_cons, e]; exact hi⟩
    have h2 := hN.2.2.2.1 _ _ (monomial_inverse_map τ hτ)
    omega
  have deg : ∀ c₀ (j : Fin w → κ), θ p c₀ ≠ 0 → AlgebraicIndependent algebraic_closure_Q_in_C (proportional_entries_from θ c₀ p ∘ j) →
      bounded_field_degree (true_side_finset algebraic_closure_Q_in_C 1 (proportional_entries_from θ c₀ p ∘ j)) n (θ p) := fun c₀ j hc hs => by
    have hE := adjoin_element_and_set_countable (K := algebraic_closure_Q_in_C) (ζ := 1) (proportional_entries_from θ c₀ p ∘ j)
    obtain ⟨d, σ, s1, -, ⟨L, a1, a2, a3⟩, s2⟩ := (f.galois_irred_dim _ hE).2.2 κ (θ p) (hM.ne p (sub hp)) fun c₁ a => by
      rw [← bounded_lattice_approximation.ratio_invariant_under_shift hc]
      exact mem_algebraicClosure_iff.1 (div_mem (alg c₀ j _ hs p hp hc rfl a) (alg c₀ j _ hs p hp hc rfl c₁))
    have z := fun i => s1 i ζ (le_adjoin_element_and_set _ hζ)
    choose q hq _ using fun i => hS.p_adic_main_theorem (σ i) (z i) p (sub hp)
    have inj : ∀ i i', valid_params_probabilistic_independence_bounds (θ (q i)) (θ (q i')) → i = i' := fun i i' e =>
      s2 i i' (relation_transitive_transcendence_and_degree_bounds (hq i).2.2 (hq i').2.2 e)
    refine ⟨L, a1, a2.trans ?_, a3⟩
    have := hn c₀ j (proportional_entries_from θ c₀ p ∘ j) ((Set.countable_pi (s := fun _ : κ =>
        ((algebraicClosure (true_side_finset algebraic_closure_Q_in_C 1 (proportional_entries_from θ c₀ p ∘ j)) ℂ).toSubfield : Set ℂ))
        fun _ => Set.countable_coe_iff.1 (algebraic_closure_countable_algebraic_closure_countability_3 _)).mono (by
          rintro _ ⟨τ, b, rfl⟩ a
          exact alg c₀ j _ hs τ b.1 b.2.1 b.2.2 a)) (Finset.univ.image q)
      (Finset.forall_mem_image.2 fun i _ => by
        obtain ⟨a, a0, e⟩ := (hq i).2.2
        have e' : ∀ c, θ (q i) c = a * σ i (θ p c) := fun c => by simpa using congrFun e c
        refine ⟨(((((f.gaussian_sum_period_domain_2 A κ X θ 𝒯 is_toric_image_set sp bound_predicate ζ hM hS).2.2 (σ i) (z i)).2 p (q i) (hq i)).2 _
          fun y hy => s1 i y (le_adjoin_element_and_set _ hy)).2 S cl).1.1 hp, ?_, funext fun k => ?_⟩
        · rw [e']; exact mul_ne_zero a0 ((map_ne_zero _).2 hc)
        · have := s1 i _ (mem_adjoin_element_and_set (K := algebraic_closure_Q_in_C) (ζ := 1) (proportional_entries_from θ c₀ p ∘ j) k)
          simp only [Function.comp, proportional_entries_from, map_div₀] at this ⊢
          rw [e', e', mul_div_mul_left _ _ a0, this])
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun i' _ e => congrArg q (inj i i' e))
    rwa [Finset.card_image_of_injective _ fun i i' e => inj i i' ⟨1, one_ne_zero, by rw [e, one_smul]⟩, Finset.card_univ,
      Fintype.card_fin] at this
  have : ∃ (k : ℕ) (P : MvPolynomial (Fin (w + 2)) algebraic_closure_Q_in_C), P ≠ 0 ∧ k ≤ (w + 1) * n + 1 ∧
      P.IsHomogeneous k ∧ eval (θ p) (map (algebraMap algebraic_closure_Q_in_C ℂ) (rename c P)) = 0 := by
    by_cases hc : θ p (c 0) = 0
    · exact ⟨1, MvPolynomial.X 0, X_ne_zero _, by omega, isHomogeneous_X _ _, by simpa using hc⟩
    obtain ⟨R, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := algebraic_dependence_from_bounded_cover (A := algebraic_closure_Q_in_C) (n := 1 * n) (proportional_entries_from θ (c 0) p)
      (((p2 p hp _ hc).2 w).1 (hw.ge.trans (hN.2.2.2.1 _ _ hl))) (fun j hj a => by
        obtain ⟨L, a1, a2, a3⟩ := deg _ j hc hj
        exact transcendence_degree_multiplicative (root_of_unity_transcendence one_pos (one_pow 1) _ _ fun L' => ⟨fun x hx => L'.algebraMap_mem (algebraMap algebraic_closure_Q_in_C _ ⟨x, hx⟩),
          fun i => L'.algebraMap_mem ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩⟩) ⟨L, a1, a2, Set.singleton_subset_iff.2 (a3 _ a)⟩)
      (c ∘ Fin.succ)
    obtain ⟨P, p1, two_pow_le_ack_three, pow_four_le_two_pow⟩ := ultrapower_hom_exists R r1
    refine ⟨_, P, p1, (r2.trans (by rw [one_mul])).trans (Nat.le_succ _), two_pow_le_ack_three, ?_⟩
    rw [← bounded_lattice_approximation.eval_vanishing_invariant_under_shift (two_pow_le_ack_three.rename_isHomogeneous.map _) hc, eval_map, ← aeval_def, aeval_rename, ← minimum_exponential_sum_implies_zero_derivative, ← pow_four_le_two_pow]
    congr 2
    funext i
    exact Fin.cases (div_self hc) (fun _ => rfl) i
  obtain ⟨k, P, p1, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := this
  refine ⟨map (algebraMap algebraic_closure_Q_in_C ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap algebraic_closure_Q_in_C ℂ).injective)).2 p1,
    ⟨⟨k, two_pow_le_ack_three, pow_four_le_two_pow.map _⟩, fun m => by rw [coeff_map]; exact (P.coeff m).2⟩, fun τ hτ => ?_⟩
  rw [← eval_rename, ← map_rename]
  exact (hl hτ).2 _ ⟨k, _, pow_four_le_two_pow.rename_isHomogeneous.map _, fun m => by rw [coeff_map]; exact Subtype.prop _, rfl⟩ ad_H_is_diagonalizable

end good_triples_height.S
