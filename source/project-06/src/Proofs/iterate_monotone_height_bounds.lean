import Proofs.height_bound_statements
import Proofs.fast_growing_iterate_bounds

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
open NumberField MvPolynomial Module bounded_height_framework.V
open diophantine_approximation_height_bounds (ht)
open bounded_height_framework.V.algebraic_independence_bounding (good_function_structure_probabilistic_independence_bounds iterated_99_composition level_relation main_estimates_and_descent has_small_degree_annihilator galois_descent_data_galois_descent_heights iterative_reduction_property)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem eval_vanishes_monotone {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : has_small_degree_annihilator e t) : has_small_degree_annihilator e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, integrality_degree_monotone_polynomial_homogenization_lift h hb, hz⟩

private theorem size_monotone_inductive_step_arithmetic {σ : Type} {S : galois_descent_data_galois_descent_heights σ} {g g' : ℕ} (h : g ≤ g') (hS : S.size_bound_class g) : S.size_bound_class g' :=
  ⟨hS.1.trans h, fun j => integrality_degree_monotone_polynomial_homogenization_lift h (hS.2.1 j), fun i => integrality_degree_monotone_polynomial_homogenization_lift h (hS.2.2 i)⟩

private theorem monotone_in_degree_V {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (boolean_component_weight : algebraic_independence_bounding.height_bound_condition_height_bound_generator_system g x v) : algebraic_independence_bounding.height_bound_condition_height_bound_generator_system g' x v := by
  obtain ⟨a, b, ha, hb, hs⟩ := boolean_component_weight
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hs⟩
  have h0 : 0 ≤ ∑ l, Height.logHeight₁ (x l) := Finset.sum_nonneg fun _ _ => by positivity
  have hg : ((g : ℝ) + 1) ≤ (g' : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hg) h0

private def double_iterate_power (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[2])^[i] g

private theorem double_iterate_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : Monotone (double_iterate_power G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [double_iterate_power, Function.iterate_succ_apply']
    exact hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 _

private theorem iterate_99_upper_bound_height_reduction_main_theorem {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g i : ℕ} (hi : i ≤ g + 1) :
    G^[99] (double_iterate_power G g i) ≤ iterated_99_composition G g := by
  have hrec : G^[99] (double_iterate_power G g (g + 1)) ≤ iterated_99_composition G g := by
    refine hG.iterate_bound_to_lift ?_ (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 99 g) fun j _ => ?_
    · have := hG.iterate_g_sum_bound 97 g
      omega
    · simp only [double_iterate_power, Function.iterate_succ_apply']
      exact hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 2) (j := 99) (by norm_num) le_rfl
  exact (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl (double_iterate_monotone hG g hi)).trans hrec

private theorem iterate_99_shifted_upper_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g i : ℕ} (d : ℕ) (hi : i ≤ g + 1) :
    G^[99] (double_iterate_power G g i + d) ≤ iterated_99_composition G (g + d) := by
  have hrec : G^[99] (double_iterate_power G g (g + 1) + d) ≤ iterated_99_composition G (g + d) := by
    refine hG.iterate_bound_to_lift (x := fun j => double_iterate_power G g j + d) ?_ (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 99 (g + d)) fun j _ => ?_
    · have := hG.iterate_g_sum_bound 97 (g + d)
      omega
    · simp only [double_iterate_power, Function.iterate_succ_apply']
      have h₁ : (G^[2]) ((G^[2])^[j] g) ≤ G^[2] ((G^[2])^[j] g + d) :=
        hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl (Nat.le_add_right _ _)
      have h₂ : d ≤ G^[2] ((G^[2])^[j] g + d) :=
        (Nat.le_add_left _ _).trans (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 2 _)
      exact hG.up (j := 99) (hG.c_plus_8_le_C h₁ h₂) (by norm_num)
  exact (hG.iterate_monotone_in_exponent_height_bounds_transfer le_rfl (Nat.add_le_add_right (double_iterate_monotone hG g hi) d)).trans hrec

theorem to_fin_n : graph_property_transfer_growth_bounds_diophantine := by
  intro h_closed_bound G G' left_kernel_of_one_minus_eps next step g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c htan h_extra_17 h_zero_condition h_cont hc
  have hG := left_kernel_of_one_minus_eps.1
  have hJ' : ∀ b, iterated_99_composition G b ≤ G' b := fun b => by simpa using left_kernel_of_one_minus_eps.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hr0 : 0 ≤ r := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (g + d) : (0 : ℝ) ≤ _) (le_of_lt (not_le.mp hneg))
    linarith
  have h_approx_bound_12 : ∀ y : F, 0 ≤ ht y := fun y => by unfold ht; positivity
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i ≤ g + 1, G^[99] (double_iterate_power G g i) ≤ G' g := fun i hi => (iterate_99_upper_bound_height_reduction_main_theorem hG hi).trans (hJ' g)
  have h_height_error_eq : ∀ i ≤ g + 1, G (double_iterate_power G g i + d) ≤ G' (g + d) := fun i hi =>
    (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 1) (by norm_num) le_rfl).trans ((iterate_99_shifted_upper_bound hG d hi).trans (hJ' _))
  have hgd : g + d ≤ G' (g + d) :=
    (hG.lower_tail_sup (g + d)).le.trans ((hG.G_le_f_omega _).trans (hJ' _))
  have germ_weighted_count : ∀ j, ht (c j) ≤ r * ∑ l, ht (x l) := fun j => by
    have hN : ((g + d : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast hgd
    calc ht (c j) = 1 * ht (c j) := (one_mul _).symm
      _ ≤ ((g + d : ℕ) * r) * ht (c j) := mul_le_mul_of_nonneg_right hr (h_approx_bound_12 _)
      _ ≤ (G' (g + d) * r) * ht (c j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN hr0) (h_approx_bound_12 _)
      _ = r * (G' (g + d) * ht (c j)) := by ring
      _ ≤ r * ∑ l, ht (x l) := mul_le_mul_of_nonneg_left (hc j) hr0
  suffices key : ∀ m i (S₁ : galois_descent_data_galois_descent_heights σ) (c₁ : S₁.γ → F), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.size_bound_class (double_iterate_power G g i) → S₁.tale_point_data c₁ (x ∘ .inl) → S₁.T.card ≤ S.T.card → (∀ j', ∃ j, c₁ j' = c j) →
      has_small_degree_annihilator (G' g) (x ∘ .inl) ∨ ∃ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), S'.size_bound_class (G' g) ∧ S'.tale_point_data c' (x ∘ .inl) ∧
        (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by have := Finset.card_le_univ S.U; have := hS.1; omega) hS h_extra_17 le_rfl fun j => ⟨j, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ h_indep_13 hT₁ hc₁
  have hgi : g ≤ double_iterate_power G g i := double_iterate_monotone hG g (Nat.zero_le i)
  have hi1 : i + 1 ≤ g + 1 := by omega
  have hnext : double_iterate_power G g (i + 1) = G (G (double_iterate_power G g i)) := by
    simp only [double_iterate_power, Function.iterate_succ_apply']
    rfl
  have h_seq_selector_bound : double_iterate_power G g (i + 1) ≤ G' g :=
    (hG.iterate_growth_lower_bound_field_lifting_and_implicit_function 99 _).trans (log_height_upper_bound_height_bounds_and_monotonicity _ hi1)
  have coeff_zero_ne : G (double_iterate_power G g i) ≤ G' g :=
    (hG.lower_tail_sup (G (double_iterate_power G g i))).le.trans (hnext ▸ h_seq_selector_bound)
  have hσ : Fintype.card σ ≤ G (double_iterate_power G g i) := by
    have := Fintype.card_sum (α := σ) (β := ν)
    have := (hG.lower_tail_sup (double_iterate_power G g i)).le
    omega
  have height_error_bound_2 : height_error_bound (G (double_iterate_power G g i + d)) F ≤ height_error_bound (G' (g + d)) F :=
    ((h_closed_bound F).2.1 _ _ (h_height_error_eq i (by omega)))
  have log_inequality : ((G (double_iterate_power G g i + d) : ℕ) : ℝ) ≤ (G' (g + d) : ℝ) := by exact_mod_cast h_height_error_eq i (by omega)
  have reduce_polynomial_identity_to_S := step (double_iterate_power G g i) σ ν ρ S₁ (hcard.trans hgi) (fun k => integrality_degree_monotone_polynomial_homogenization_lift hgi (hρ k)) hS₁ F
    (double_iterate_power G g i + d) r (by omega)
    (hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hgi d) hr0))
    x v c₁ htan h_indep_13 (monotone_in_degree_V hgi h_zero_condition) (height_error_bound_2.trans h_cont)
    (fun j => by
      obtain ⟨j₀, sieve_bound⟩ := hc₁ j
      rw [sieve_bound]
      exact (mul_le_mul_of_nonneg_right log_inequality (h_approx_bound_12 _)).trans (hc j₀))
  have h_j_bound_2 : ∀ (S' : galois_descent_data_galois_descent_heights σ) (c' : S'.γ → F), (∀ j', ∃ j, c' j' = c₁ j) →
      ∀ j, ht (c' j) ≤ r * ∑ l, ht (x l) := fun S' c' hc' j => by
    obtain ⟨j₁, hj₁⟩ := hc' j
    obtain ⟨j₀, sieve_bound⟩ := hc₁ j₁
    rw [hj₁, sieve_bound]
    exact germ_weighted_count j₀
  have hsize' : ∀ (S' : galois_descent_data_galois_descent_heights σ), S'.size_bound_class (G (G (double_iterate_power G g i))) → S'.size_bound_class (G' g) := fun S' h =>
    size_monotone_inductive_step_arithmetic (hnext ▸ h_seq_selector_bound) h
  rcases reduce_polynomial_identity_to_S with hE | hE | hR
  · exact Or.inl (eval_vanishes_monotone coeff_zero_ne hE)
  · obtain ⟨S', c', hS', h_extra_12, hc', hT'⟩ := (next (G (double_iterate_power G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (size_monotone_inductive_step_arithmetic (hG.lower_tail_sup _).le hS₁) h_indep_13).1 hE
    rcases hT' with hlt | ⟨h_t_filter_eq, h_witness_25⟩
    · exact Or.inr ⟨S', c', hsize' S' hS', h_extra_12, h_j_bound_2 S' c' hc', lt_of_lt_of_le hlt hT₁⟩
    · refine ih S'.U.card (hm ▸ h_witness_25) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') h_extra_12 (h_t_filter_eq ▸ hT₁) ?_
      intro j'
      obtain ⟨j₁, hj₁⟩ := hc' j'
      obtain ⟨j₀, sieve_bound⟩ := hc₁ j₁
      exact ⟨j₀, hj₁.trans sieve_bound⟩
  · obtain ⟨S', c', hS', h_extra_12, hc', hlt⟩ := (next (G (double_iterate_power G g i)) σ F S₁ c₁ (x ∘ .inl) hσ
      (size_monotone_inductive_step_arithmetic (hG.lower_tail_sup _).le hS₁) h_indep_13).2 (r * ∑ l, ht (x l)) hR
    refine Or.inr ⟨S', c', hsize' S' hS', h_extra_12, fun j' => ?_, lt_of_lt_of_le hlt hT₁⟩
    rcases hc' j' with ⟨j₁, hj₁⟩ | h
    · obtain ⟨j₀, sieve_bound⟩ := hc₁ j₁
      rw [hj₁, sieve_bound]
      exact germ_weighted_count j₀
    · exact h

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.equal_sums_powers_main
