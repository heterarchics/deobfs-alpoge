import Proofs.witt_vector_approximation_4
import Proofs.null_monotone_approximation
import Proofs.submodule_weight_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial hilbert_nullstellensatz_core hilbert_nullstellensatz_core.submodule_weight_bounds
open bounded_height_framework.E.diophantine_approximation_main_3 (index_type_v1 zero_label nonzero_label count_bound_formula entropy_bound_function scaled_k_pow8 main_approximation_holds shifted_ratio symm_tau_J_relations specialized_shifted_monomial_map witt_algebra_map main_truncation_properties ghost_map_properties_witt_vector_weight_filtration_2 degree_bound_with_growth degree_bound_coefficient_witt_vector_weight_filtration variable_power_element null_monotone_in_index_witt_vector_weight_filtration)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem convex_combination_membership_witt_vector_weight_filtration {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h₁ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω₁ a) (h₂ : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω₂ b) :
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (x * a + y * b) := mem_closed_sublevel_iff.2 fun m hm => by
  have e : ∀ m : spanning_communicator_condition dep, degree_2 p (fun l => x * ω₁ l + y * ω₂ l) m = x * degree_2 p ω₁ m + y * degree_2 p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [degree_2]
    | add a b ha hb => rw [total_degree_add, total_degree_add, total_degree_add, ha, hb]; ring
    | single v c => simp only [degree_2, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (valuation_ring_monotone_in_bound h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (mem_closed_sublevel_iff.1 h₂ m hm) hy

private theorem unit_in_weighted_set {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x := by
  refine monotone_submodule_weight_bounds hx ?_
  simpa using mem_set_mul_pow_grade (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem sum_bound_by_max_function {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    degree_bound_with_growth n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := by
  have h1 : ⌈(count_bound_formula n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [count_bound_formula]
    push_cast
    ring)
  have nat_poly_bound_growth_bound_predicates : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := nat_poly_bound_growth_bound_predicates 4 (by norm_num)
  have h3 := nat_poly_bound_growth_bound_predicates 3 (by norm_num)
  have h4 := nat_poly_bound_growth_bound_predicates 1 (by norm_num)
  have e : degree_bound_coefficient_witt_vector_weight_filtration n k = 12 * ((n + 1) * k ^ 5) := by rw [degree_bound_coefficient_witt_vector_weight_filtration, count_bound_formula]; ring
  have g_inverse_lipschitz : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [degree_bound_with_growth, e, g_inverse_lipschitz]
  omega

theorem main_theorem_from_components_holds : main_theorem_from_components := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn main_result_step_three _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_matrix_div_result, cardinality_val, pair_index_with_even_embedding⟩ := hN ι n s k τ γ g hn main_result_step_three hτ hγ
  have law := hH ι Unit n s k hn τ p (probabilistic_independence_bounds.positive_valuation_set p)
  have phi := hΦ ι Unit n s k hn τ p (probabilistic_independence_bounds.positive_valuation_set p)
  have rel := hR ι κ n s k hn main_result_step_three τ u p ρ E hτ hρ
  have index_to_variable := hP ι κ n s k hn main_result_step_three τ u g p ρ E hτ
  have sum_single_finsupp := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have h_extend_finite : 4 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ) + 2 * k ≤ scaled_k_pow8 k := by exact_mod_cast pair_index_with_even_embedding
  have kappa_injective : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have mu_prime_at_base : (0 : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := Nat.cast_nonneg _
  generalize witt_algebra_map (s := s) (φ := Unit) p (probabilistic_independence_bounds.positive_valuation_set p) n k τ = Φ at phi rel index_to_variable ⊢
  have mul : ∀ {a b : ℕ} {F G : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : index_type_v1 ι Unit s => n}, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (symm_tau_J_relations n k τ) a →
      G ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (symm_tau_J_relations n k τ) b → specialized_shifted_monomial_map p _ n k hn τ (a + b) (F * G) = specialized_shifted_monomial_map p _ n k hn τ a F * specialized_shifted_monomial_map p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [specialized_shifted_monomial_map, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : index_type_v1 ι Unit s => n}, F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 d →
      specialized_shifted_monomial_map p _ n k hn τ a F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) (probabilistic_independence_bounds.positive_valuation_set p) 1 k,
      Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (symm_tau_J_relations n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (convex_combination_membership_witt_vector_weight_filtration (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_matrix_div_result l).2) hA hA)
    refine ⟨monotone_submodule_weight_bounds ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P h_find_spec_3
  obtain ⟨d1, d2, d3⟩ := cardinality_val i hi
  have n_k_plus_deriv_le_degree_bound : (n : ℝ) * k + degree_bound_with_growth n k γ i ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := by exact_mod_cast d2
  have wt : Φ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (symm_tau_J_relations n k τ) (degree_bound_with_growth n k γ i) := by
    refine monotone_submodule_weight_bounds ?_ ((phi P).2.2.1 _ _ h_find_spec_3.1.1 (convex_combination_membership_witt_vector_weight_filtration (Nat.cast_nonneg (count_bound_formula n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_matrix_div_result l).1) h_find_spec_3.1.2 h_find_spec_3.1.1)).1
    linarith
  have weight_condition_commute_frobenius := monotone_submodule_weight_bounds n_k_plus_deriv_le_degree_bound (dg (degree_bound_with_growth n k γ i) (cof P h_find_spec_3.1.1).2)
  refine ⟨wt, ?_⟩
  rw [null_succ_decomposition_submodule_weight_bounds]
  refine Submodule.mem_sup_right ⟨⟨monotone_submodule_weight_bounds (by linarith) weight_condition_commute_frobenius, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : specialized_shifted_monomial_map p _ n k hn τ (degree_bound_with_growth n k γ i) (Φ P) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ (symm_tau_J_relations n k τ) (degree_bound_with_growth n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * degree_bound_with_growth n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ bounded_height_framework.E.diophantine_approximation_main_3.node_scale_map n k := by unfold bounded_height_framework.E.diophantine_approximation_main_3.node_scale_map bounded_height_framework.E.diophantine_approximation_main_3.decay_rate_formula; positivity
    refine monotone_submodule_weight_bounds (by linarith) (convex_combination_membership_witt_vector_weight_filtration (y := ∑ l, |evaluation_with_poly_map (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |evaluation_with_poly_map (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [evaluation_with_poly_map, main_approximation_holds, symm_tau_J_relations, bounded_height_framework.E.diophantine_approximation_main_3.right_component_weight]; ring)
    · exact le_of_eq (by simp only [evaluation_with_poly_map, main_approximation_holds, symm_tau_J_relations, bounded_height_framework.E.diophantine_approximation_main_3.right_component_weight]; ring)
    · simpa only [symm_tau_J_relations, bounded_height_framework.E.diophantine_approximation_main_3.right_component_weight, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {monomial_power_witt p n (index_injection (ι := ι) s) g i f} ⊔
    evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.positive_valuation_set p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) ⊔ null p (probabilistic_independence_bounds.positive_valuation_set p) n (scaled_k_pow8 k)
      (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) (evaluation_with_poly_map n k τ u) (shifted_ratio k γ) (monomial_power_witt p n (index_injection s) g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {monomial_power_witt p n (index_injection (ι := ι) s) g i f} ⊔
    evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.positive_valuation_set p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (probabilistic_independence_bounds.positive_valuation_set p) n (scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) (evaluation_with_poly_map n k τ u) (shifted_ratio k γ)
    (monomial_power_witt p n (index_injection s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : Submodule (probabilistic_independence_bounds.positive_valuation_set p) (main_hypotheses_bundle_automorphic_transfer_framework_2 (probabilistic_independence_bounds.positive_valuation_set p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ specialized_shifted_monomial_map p _ n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k) (Φ X) ∈ S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ)) :=
    ⟨(S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 (2 * (degree_bound_coefficient_witt_vector_weight_filtration n k : ℝ))).comap (({
      toFun := specialized_shifted_monomial_map p _ n k hn τ (degree_bound_coefficient_witt_vector_weight_filtration n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[probabilistic_independence_bounds.positive_valuation_set p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  have rho_commutes_with_smul : g i ≤ k := (hγ i hi).1
  have exists_witness_bounded_search_witness : ∀ j ≤ i, null p _ n k (eval_witt_polynomial_diophantine_approximation_main_9 p n ρ) τ γ (monomial_power_witt p n u g) j * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_sup_bound =>
      rw [null_succ_decomposition_submodule_weight_bounds, Submodule.sup_mul]
      refine sup_le (h_sup_bound (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (one_point_weighted_sum_probabilistic_independence_bounds _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have jacobian_u_bound_exp := sum_bound_by_max_function (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, degree_bound_coefficient_witt_vector_weight_filtration n k = degree_bound_with_growth n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * degree_bound_coefficient_witt_vector_weight_filtration n k := by exact_mod_cast (show n * k + b ≤ 2 * degree_bound_coefficient_witt_vector_weight_filtration n k by omega)
      have e := mul w (monotone_submodule_weight_bounds (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (null_monotone_in_index_witt_vector_weight_filtration p _ n _ _ _ _ _ hj hw)) (monotone_submodule_weight_bounds hb' (dg b (cof A hA).2))
  have tower_one_lower_bound : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 h_find_spec_3.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (exists_witness_bounded_search_witness i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((one_point_weighted_sum_probabilistic_independence_bounds _).2 (mul_le_mul' s1 le_rfl (index_to_variable i hi rho_commutes_with_smul A hA).2))
    · exact (one_point_weighted_sum_probabilistic_independence_bounds _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, degree_bound_coefficient_witt_vector_weight_filtration n k = degree_bound_with_growth n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ degree_bound_coefficient_witt_vector_weight_filtration n k := Nat.cast_le.2 (by omega)
  have gf_le_k : (g i : ℝ) ≤ k := Nat.cast_le.2 rho_commutes_with_smul
  have e := mul wt (unit_in_weighted_set (Nat.cast_nonneg a))
  have e1 : specialized_shifted_monomial_map (ι := ι) (φ := Unit) (s := s) p (probabilistic_independence_bounds.positive_valuation_set p) n k hn τ a 1 = variable_power_element p _ n hn ^ a := by
    rw [variable_power_element, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [one_point_weighted_sum_probabilistic_independence_bounds, e] at tower_one_lower_bound
  obtain ⟨α, β, γ', hα, hβ, hγ', house_one_le_one_house_function_and_theta_polynomials⟩ := (sum_single_finsupp ⟨i, hi⟩).2 a (g i)
  have S_maps_basis_into_U : monomial_power_witt p n (index_injection (ι := ι) s) g i f = conjugate_tau p _ _ (X (nonzero_label ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [monomial_power_witt, index_injection, bounded_height_framework.E.diophantine_approximation_main_3.conditional_index, hi, dite_true]
  rw [← S_maps_basis_into_U] at house_one_le_one_house_function_and_theta_polynomials
  have hb := (sum_single_finsupp ⟨i, hi⟩).1
  generalize specialized_shifted_monomial_map p (probabilistic_independence_bounds.positive_valuation_set p) n k hn τ (degree_bound_with_growth n k γ i) (Φ P) = T at tower_one_lower_bound weight_condition_commute_frobenius ⊢
  rw [← mul_one T, house_one_le_one_house_function_and_theta_polynomials, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul tower_one_lower_bound hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (subadditive_submodule_weight_bounds.trans (monotone_submodule_weight_bounds (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (monotone_submodule_weight_bounds (by linarith) (mem_set_mul_add_grade weight_condition_commute_frobenius hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (monotone_submodule_weight_bounds (by linarith) (mem_set_mul_add_grade weight_condition_commute_frobenius hγ'))

end bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_3
