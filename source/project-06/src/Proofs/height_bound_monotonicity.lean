import Proofs.height_bound_statements
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField MvPolynomial Module
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds iterated_99_composition level_relation main_estimates_and_descent has_small_degree_annihilator galois_descent_data_galois_descent_heights)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : main_estimates_and_descent e P) :
    main_estimates_and_descent e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (hex : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := hex
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem monotone_in_degree_V {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : bounded_height_framework.V.algebraic_independence_bounding.height_bound_condition_height_bound_generator_system g x v) : bounded_height_framework.V.algebraic_independence_bounding.height_bound_condition_height_bound_generator_system g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def trivial_V_instance (σ : Type) [Fintype σ] : galois_descent_data_galois_descent_heights σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem schmidt_rank_exists (σ : Type) [Fintype σ] (g : ℕ) : (trivial_V_instance σ).size_bound_class g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim,
    fun _ => ⟨by simp [trivial_V_instance], by simp [trivial_V_instance]⟩⟩

private theorem trivial_instance_satisfies_parametrized_height_bounds_3_3 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (trivial_V_instance σ).tale_point_data (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_univ l)⟩⟩

private theorem iterate_bound_by {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g + 1] g) ≤ iterated_99_composition G g := by
  refine (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (k + 1) (i := g + 1) le_rfl).trans (hG.iterate_le_bounded_iterate ?_)
  have h2 : (g + 1) + (g + 1) ≤ G^[2] g :=
    hG.c_plus_8_le_C (by rw [Function.iterate_one]; exact hG.lower_tail_sup g) (by rw [Function.iterate_one]; exact hG.lower_tail_sup g)
  have h3 : G^[2] g ≤ G^[99] g := hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl
  omega

private theorem iterate_bound_by_i {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ iterated_99_composition G g :=
  hG.iterate_le_bounded_iterate (by have := hG.iterate_g_sum_bound 99 g; omega)

theorem graph_property_forward_holds : relation_one_preserves_parametrized_height_bounds_3_3 := by
  intro h_tl_upper_bound G G' left_kernel_of_one_minus_eps level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := left_kernel_of_one_minus_eps.1
  have h_left_kernel_5 : ∀ b, iterated_99_composition G b ≤ G' b := fun b => by simpa using left_kernel_of_one_minus_eps.2 b
  have hmono := (h_tl_upper_bound F).2.1
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g + 1] g := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, height_error_bound (G (G^[k] E)) F ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (hmono _ _ ?_) hH
    rw [← Function.iterate_succ_apply' G k E, hE]
    exact (iterate_bound_by hG hk).trans (h_left_kernel_5 _)
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function k E
    have := hG.iterate_g_sum_bound (g + 1) g
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.size_bound_class (G^[i] g) →
      S.tale_point_data c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      has_small_degree_annihilator (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G^[i + 1] g) ∧
        S'.tale_point_data c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.iterate_growth_lower_bound_field_lifting_and_implicit_function i g
    have hd' : G^[i] g ≤ G^[k] E :=
      hE ▸ (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => integrality_degree_monotone_polynomial_homogenization_lift hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (monotone_in_degree_V hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : galois_descent_data_galois_descent_heights σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.size_bound_class (G^[i] g) → S.tale_point_data c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      has_small_degree_annihilator (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk valuation_subring_integral_2 hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact eval_vanishes_monotone (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk factorial_degree_bound hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', norm_lt_bound, hlt⟩
      · exact eval_vanishes_monotone (hG.iterate_monotone_in_exponent_height_bounds_transfer (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have kernel_nonzero := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (norm_lt_bound j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (trivial_V_instance σ) (fun j => j.elim) hσ (by simp [trivial_V_instance])
    (by simpa [trivial_V_instance] using hσ) (schmidt_rank_exists σ _) (trivial_instance_satisfies_parametrized_height_bounds_3_3 _) (fun j => j.elim)
  exact eval_vanishes_monotone ((iterate_bound_by_i hG le_rfl).trans (h_left_kernel_5 g)) h0

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
