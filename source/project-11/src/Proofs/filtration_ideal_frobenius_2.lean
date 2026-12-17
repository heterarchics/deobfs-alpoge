import Proofs.witt_vector_matrix_entry
import Proofs.frobenius_witt_constant
import Proofs.witt_vector_eval_bounds
import Proofs.valuation_level_sets
import Proofs.valuation_ball_filtration
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section adjoin_subalgebra
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem factor_extraction_from_Q (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ support_restriction_submodule p K m N s) (hγ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    ∃ Q' : computable_with_exp_bound K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ - G) := by
  classical
  set v₀ : tree_node_tree_pullback_submodule fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : grid_index_type fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have pm_intertwining : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases boolean_component_weight : v = v₀
    · subst boolean_component_weight
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ pm_intertwining] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => boolean_component_weight h.symm)]
      exact Nat.zero_le _
  have h_bound_4 : field_extension_degree p 1 s₀ = G := by
    simp only [s₀, field_extension_degree, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, monomial_weight]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [mem_closed_sublevel_iff]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (mem_closed_sublevel_iff.1 hγ) a ha
    rw [hsum, weighted_sum_additive_in_finsupp, h_bound_4] at this
    linarith
end adjoin_subalgebra


section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem valuation_monotone_height_and_lattice_definitions {a b : ℝ} (h : a ≤ b) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 a ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun c hc => (mem_closed_sublevel_iff.1 hQ c hc).trans h

private theorem filtration_ideal_supermultiplicative (a b : ℝ) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 a * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (a +
    b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy

private theorem span_plus_ideal_monotone_in_D (v : computable_with_exp_bound K dep) (J : Submodule K (computable_with_exp_bound K dep)) {D D' : ℝ} (h : D ≤
    D') :
    Submodule.span K {v} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ≤
      Submodule.span K {v} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D' ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p h)) (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p h))

omit [Fact p.Prime] in
private theorem frobenius_X_formula (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (mk_succ_index m l) ^ p ^ m := by
  rw [map_stab, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem variable_in_valuation_filter_level_one (m : ℕ) (l : ι) : map_stab p (fun _ : ι => m + 1) K (X
    l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  rw [frobenius_X_formula, X_pow_eq_monomial, mem_closed_sublevel_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_single_p_pow_m_sum_one]
end sub

section num
private theorem arithmetic_inequality_bound_polynomial_system_degree_bounds (N q d t : ℕ) :
    (squared_growth_rate_bound N t + 1) * (scaled_cubic N q d t + 1) + (scaled_power_bound_height_and_lattice_definitions N q t + 1) * bound_expression_a N q d t * (1 + scaled_power_bound_height_and_lattice_definitions N q t *
        triple_product_height_and_lattice_definitions N q t) +
      bound_expression_a N q d t ≤ degree_bound_exponent_height_and_lattice_definitions N q d t := by
  unfold degree_bound_exponent_height_and_lattice_definitions
  have hr : squared_growth_rate_bound N t + 1 ≤ bound_expression_a N q d t := by
    unfold bound_expression_a
    nlinarith [Nat.zero_le ((4 * power_of_four_bound N q t + 3) * (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1)), Nat.zero_le
        (power_of_four_bound
        N q t)]
  set T := bound_expression_a N q d t
  set combine_tori := scaled_cubic N q d t
  set log2_color_count := triple_product_height_and_lattice_definitions N q t
  set x := scaled_power_bound_height_and_lattice_definitions N q t
  set e := linear_in_d_bound N q d t
  set B := T * (e + 1) + combine_tori + log2_color_count + x + 4 with hB
  have h_equivariant_perm : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : log2_color_count + 1 ≤ B := by omega
  have d_le_b : combine_tori + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have p_adic_instances : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (squared_growth_rate_bound N t + 1) * (combine_tori + 1) ≤ B ^ 3 * (combine_tori + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_equivariant_perm).trans p_adic_instances)
  have h2 : (x + 1) * T * (1 + x * log2_color_count) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * log2_color_count ≤ (x + 1) * (log2_color_count + 1) := by nlinarith
    have e2 : T * ((x + 1) * (log2_color_count + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_equivariant_perm (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * log2_color_count) ≤ (x + 1) * (T * ((x + 1) * (log2_color_count + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_equivariant_perm.trans p_adic_instances
  calc (squared_growth_rate_bound N t + 1) * (combine_tori + 1) + (x + 1) * T * (1 + x * log2_color_count) + T
      ≤ B ^ 3 * (combine_tori + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (combine_tori + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ d_le_b
    _ = B ^ 4 := by ring

private theorem le_height_and_lattice_definitions_3 (N q d t u : ℕ) : scaled_cubic N q d t ≤ grand_bound_to_the_eighth N q d t u := by
  unfold grand_bound_to_the_eighth
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem pos_height_and_lattice_definitions (N q d t u : ℕ) : 1 ≤ grand_bound_to_the_eighth N q d t u := by
  unfold grand_bound_to_the_eighth
  exact Nat.one_le_pow _ _ (by omega)

private theorem exponent_function_bound (N q t : ℕ) (g : index_type_q_r N q (squared_growth_rate_bound N t)) : sum_adjusted_bound N q t g ≤ triple_product_height_and_lattice_definitions N
    q t := by
  unfold sum_adjusted_bound triple_product_height_and_lattice_definitions
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * squared_growth_rate_bound N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, squared_growth_rate_bound N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * squared_growth_rate_bound N t := by simp
  calc scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) - 1) - offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t * ((∑ i, (g.2 i : ℕ)) -
         1) := Nat.sub_le _ _
    _ ≤ scaled_offset N q t * (N * squared_growth_rate_bound N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = scaled_offset N q t * N * squared_growth_rate_bound N t := by ring
end num


section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem polynomial_minus_product_in_ideal :
    map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.constant_2,
             i)) -
             map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.constant_1, i)) *
               ∏ g : index_type_q_r N q (squared_growth_rate_bound N t), map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.u g,
                   i)) ^ sum_adjusted_bound N q t g ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
        (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) := by
  have h := frobenius_membership_instance N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inl
      1))) i (pos_height_and_lattice_definitions N q d t u)
  convert h using 1
  simp [multivariable_poly_construction, multivariate_polynomial_system_def, map_sub, map_mul, map_prod, map_pow]

private theorem sum_minus_constant_in_ideal_witt_vector_filtration_2 :
    (∑ g : index_type_q_r N q (squared_growth_rate_bound N t), map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (case_sum_type.A g, i)) * ∏ g' ∈ Finset.univ.erase g, map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.u g',
            i)) ^ sum_adjusted_bound N q t g') -
        C ((M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ triple_product_height_and_lattice_definitions N q t) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
        (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) := by
  have h := frobenius_membership_instance N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (pos_height_and_lattice_definitions N q d t u)
  convert h using 1
  simp [multivariable_poly_construction, multivariate_polynomial_system_def, group_product_poly, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem valuation_transfer_lemma (J : Submodule K (computable_with_exp_bound K dep)) {φ' ψ' V : computable_with_exp_bound K dep} {S D :
    ℝ} (T : ℕ) (hS : 0 ≤ S)
    (h_c_prime : 0 ≤ D) (hφ : φ' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hψ : ψ' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : computable_with_exp_bound K dep}
    (morphism_evaluation_at_points : Z ∈ Submodule.span K {V ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1 + S)) ⊔
      J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1 + S)) := by
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have pow_mem_2 : ψ' ^ T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 T := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hψ T
  have h_geom_sum : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 +
      S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hφ j) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hψ hV) (T - 1 - j))
    refine valuation_monotone_height_and_lattice_definitions p ?_ h1
    have h_j_not_mem_t : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel h_geom_sum
  have h_deformation : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p
      dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1 + S)) ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1
          + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ←
        mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 + S))) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D :=
            mul_le_mul' h_deformation le_rfl
        _ = Submodule.span K {φ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔
              J * (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 + S)) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) := by
                  rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p (by linarith))) (mul_le_mul'
              le_rfl ?_)
          refine (filtration_ideal_supermultiplicative p _ _).trans (valuation_monotone_height_and_lattice_definitions p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} *
        weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) := by
                                                              rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (filtration_ideal_supermultiplicative p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact pow_mem_2
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) morphism_evaluation_at_points)
end phi


section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)

private theorem evaluation_composition_identity_polynomial_system_degree_bounds (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) →
    WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => power_of_four_bound N q t + 1) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n p N q d t σ B M i g a) Q =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n_plus_one p N q d t M i g a)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (monomial_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N fun k => (g.2 k : ℕ))
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i
              g.1)) Q)) := by
  rw [witt_vector_matrix_entry_n]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← ev_map_commute, ← ev_map_commute]

private theorem evaluation_X_zero_component (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) (witt_vector_matrix_entry_n_plus_one p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (power_of_four_bound N q t)⟩) = X (mk_succ_index (power_of_four_bound N q t) (case_sum_type.u g, i)) := by
  refine (ev_witt_X_is_coeff (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (dep := fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) _ _).trans ?_
  simp [witt_vector_matrix_entry_n_plus_one, teichm_ller_lift, mk_succ_index]

private theorem product_in_weighted_submodule (i : Fin d) (s : Finset (index_type_q_r N q (squared_growth_rate_bound N t))) :
    (∏ g ∈ s, map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.u g, i)) ^
        sum_adjusted_bound N q t g) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (∑ g ∈ s, (sum_adjusted_bound N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_filter_level_one p (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin
        d) (power_of_four_bound N q t)
      (case_sum_type.constant_1, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_filter_level_one p (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := case_sum_type N q d (squared_growth_rate_bound N t) × Fin d)
        (power_of_four_bound N q t)
      (case_sum_type.u g, i)) (sum_adjusted_bound N q t g)
    rw [mul_one] at h
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 h ih

private theorem evaluation_span_membership_polynomial_system_degree_bounds (h_filtration_bound : derivative_height_bound_polynomial_system_degree_bounds_2) (hM : ¬ (p : ℤ) ∣ M)
    (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => power_of_four_bound N q t + 1) (γ : ℝ) (hP : P ∈ weight_eq_submodule p _ _ 1 γ)
    (h_diag_bound : 0 ≤ γ) (hγ : γ ≤ grand_bound_to_the_eighth N q d t u)
    (add_order_eq_n : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ squared_growth_rate_bound N t) →
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (monomial_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N e)
          (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i
              f)) P) ∈
        support_restriction_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N ((scaled_offset N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - offset_bound_height_and_lattice_definitions N q) *
            bound_expression_a N q d t +
          (power_of_four_bound N q t + 1) * (squared_growth_rate_bound N t + 1)))
    (g : index_type_q_r N q (squared_growth_rate_bound N t)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a) P ∈
      Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
              (case_sum_type.u g, i)) ^
            (sum_adjusted_bound N q t g * bound_expression_a N q d t)} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((squared_growth_rate_bound N t + 1) * (γ + 1)) ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
          (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 ((squared_growth_rate_bound N t + 1) *
              (γ + 1)) := by
  classical
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  have hr0 : (0 : ℝ) ≤ (squared_growth_rate_bound N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (squared_growth_rate_bound N t : ℝ) := Nat.cast_nonneg _
  have h_subset_span : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 hP b hb).le
  have hPx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i
      a) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := by
    have h := evaluation_maps_upper_level_set (fun _ : Fin N => power_of_four_bound N q t + 1)
      (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using witt_vector_entry_coeff_norm_bound p N q d t i a j hl) h_subset_span
    simpa using h
  by_cases hG : sum_adjusted_bound N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (valuation_monotone_height_and_lattice_definitions p (by
        nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with e_def
  have e_exists : ∀ k, e k ≤ squared_growth_rate_bound N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have const_fn_bound : sum_adjusted_bound N q t g = scaled_offset N q t * ((∑ k, e k) - 1) - offset_bound_height_and_lattice_definitions N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [const_fn_bound, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have h_unit_valuation : offset_bound_height_and_lattice_definitions N q ≤ scaled_offset N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [const_fn_bound]; omega)
  have h_sum_adjusted_eq : ((sum_adjusted_bound N q t g * bound_expression_a N q d t : ℕ) : ℝ) =
      (scaled_offset N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - offset_bound_height_and_lattice_definitions N q) * bound_expression_a N q d t := by
    rw [const_fn_bound, Nat.cast_mul, Nat.cast_sub h_unit_valuation, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a) P =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n p N q d t σ B M i g a + witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁
          j₂ i g a) P :=
    DFunLike.congr_fun (ev_witt_truncation_invariant fun j => decompose_polynomial_system_degree_bounds p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ hM
        det_bound_divisibility i g a j) P
  have hsplit := wit_polynomial_evaluation_bound (k := grand_bound_to_the_eighth N q d t u) P hP hγ hr0
    (witt_vector_matrix_entry_n p N q d t σ B M i g a) (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a)
    (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) (witt_vector_matrix_entry_alt_index p N q d t σ B M i g a)
    (fun j l hl => scaled_witt_vector_coeff_bound p N q d t σ B M i g a j hl)
    (fun j l hl => combined_witt_vector_coeff_bound p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n p N q d t σ B M i g a +
    witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) P) (∑ I ∈ (frobenius_composition p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) P).support
        with field_extension_degree p 1 I < 1,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n p N q d t σ B M i g a) (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I P) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : field_extension_degree p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ field_extension_degree p 1 I := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have h_algebraic_closure_bound := h_filtration_bound p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N (squared_growth_rate_bound N t) (power_of_four_bound N q t) 1 (mapped_matrix_inverse p N q d σ B i g.1) e P _
    (mapped_determinant_constant_term_nonzero (p := p) (N := N) (q := q) (d := d) σ B det_bound_divisibility i g.1) e_exists (add_order_eq_n g.1
        e he0 e_exists) I
    (by exact_mod_cast hI1.le)
  have h_base_change : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (monomial_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N e)
      (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (mapped_matrix_inverse p N q d σ B i g.1))
        (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I P)) ∈
      support_restriction_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N ((sum_adjusted_bound N q t g * bound_expression_a N q d t : ℕ) : ℝ) := by
    rw [h_sum_adjusted_eq]
    convert h_algebraic_closure_bound using 2
    push_cast
    ring
  have h_aeval_bound := composed_evaluation_norm_bound (p := p) (N := N) (t := t) (power_of_four_bound N q t) e e_exists (mapped_matrix_inverse p N q d
      σ B i g.1)
    (mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I hP) b hb).le)
  obtain ⟨Q', hQ', deriv_nat_deg_le⟩ := factor_extraction_from_Q p (power_of_four_bound N q t) N (sum_adjusted_bound N q t g *
      bound_expression_a N q d t)
    le_rfl h_base_change h_aeval_bound
  have hbase : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n p N q d t σ B M i g a) (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I P) =
      map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (case_sum_type.u
               g, i)) ^
               (sum_adjusted_bound N q t g * bound_expression_a N q d t) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n_plus_one p N q d t M i g a) Q' := by
    rw [evaluation_composition_identity_polynomial_system_degree_bounds, hQ', map_mul, map_pow, evaluation_X_zero_component, frobenius_X_formula, ← pow_mul]
  have h_ev_in_set : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_n_plus_one p N q d t M i g a) Q' ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((squared_growth_rate_bound N t + 1) * γ) := by
    have h := evaluation_maps_upper_level_set (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1)
      (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_matrix_entry_n_plus_one p N q d t M i g
          a) zero_le_one
      (fun k l hl => by simpa using witt_vector_coeff_norm_bound p N q d t M i g a k hl) deriv_nat_deg_le
    refine valuation_monotone_height_and_lattice_definitions p ?_ h
    have : (0 : ℝ) ≤ ((sum_adjusted_bound N q t g * bound_expression_a N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have eigenvalue_ratio : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) (monomial I 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (squared_growth_rate_bound N t + 1) := by
    have h_nat_degree_bound : (monomial I (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => power_of_four_bound N q t +
        1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (field_extension_degree p 1 I) := mem_closed_sublevel_iff.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := evaluation_maps_upper_level_set (fun _ : Fin N => power_of_four_bound N q t + 1)
      (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (witt_vector_matrix_entry_composed p N q d t σ B h_lift_growth_bound M M₀ pair_element
          j₁ j₂ i g a) hr0
      (fun j l hl => coeff_p_adic_bound p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j hl) h_nat_degree_bound
    exact valuation_monotone_height_and_lattice_definitions p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact valuation_monotone_height_and_lattice_definitions p (by nlinarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_ev_in_set eigenvalue_ratio)
end type


section top

theorem approximation_span_property_polynomial_system_degree_bounds_2 : approximation_span_property_polynomial_system_degree_bounds_3 := by
  intro h_filtration_bound N q d t u hN hd p _ hkp R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ hM det_bound_divisibility i a P γ hP hγ add_order_eq_n
  classical
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, scaled_evaluation_product_polynomial_system_degree_bounds, map_zero, mul_zero]
    exact zero_mem _
  have h_diag_bound : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_valuation_set_iff_val_eq.1 hP b (mem_support_iff.2 hb)]
    exact finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) b
  have h_assumption : γ ≤ grand_bound_to_the_eighth N q d t u := hγ.trans (by exact_mod_cast le_height_and_lattice_definitions_3 N q d t u)
  have hr0 : (0 : ℝ) ≤ (squared_growth_rate_bound N t : ℝ) := Nat.cast_nonneg _
  set J := evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t + 1) (grand_bound_to_the_eighth N q d t u)
    (witt_poly_eval_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1)) with left_kernel_of_one_minus_eps
  set D : ℝ := ((squared_growth_rate_bound N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i
      a) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D := by
    have h_subset_span : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 hP b hb).le
    have h := evaluation_maps_upper_level_set (fun _ : Fin N => power_of_four_bound N q t + 1)
      (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (witt_vector_linear_combination_polynomial_system_degree_bounds_3 p N q d t (power_of_four_bound N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using witt_vector_entry_coeff_norm_bound p N q d t i a j hl) h_subset_span
    refine valuation_monotone_height_and_lattice_definitions p ?_ h
    nlinarith
  have hc : ((M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ triple_product_height_and_lattice_definitions N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p M).1 h)
  have h4 := generalized_balls_submodule_bound p J
    (fun g => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.u g, i)))
    (fun g => map_stab p (fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X
        (case_sum_type.A g, i)))
    (sum_adjusted_bound N q t) (bound_expression_a N q d t) _ hc (fun g => variable_in_valuation_filter_level_one p _ _) (fun g => variable_in_valuation_filter_level_one p _ _)
    (sum_minus_constant_in_ideal_witt_vector_filtration_2 p N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i) hPx
    (fun g => evaluation_span_membership_polynomial_system_degree_bounds p N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ h_filtration_bound hM det_bound_divisibility i a P γ hP h_diag_bound
        h_assumption add_order_eq_n g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : index_type_q_r N q (squared_growth_rate_bound N t), (sum_adjusted_bound N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have disc_ne_zero : (0 : ℝ) ≤ D + Fintype.card (index_type_q_r N q (squared_growth_rate_bound N t)) * bound_expression_a N q d t *
      (1 + ∑ g : index_type_q_r N q (squared_growth_rate_bound N t), (sum_adjusted_bound N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
        linarith))
  have h5 := valuation_transfer_lemma p J (bound_expression_a N q d t) hS0 disc_ne_zero (variable_in_valuation_filter_level_one
      p _ _) (variable_in_valuation_filter_level_one p _ _)
    (product_in_weighted_submodule p N q d t i Finset.univ) (polynomial_minus_product_in_ideal p N q d t u σ B h_lift_growth_bound M M₀
        pair_element j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_plus_ideal_monotone_in_D p _ _ ?_ h5
  have hcard : (Fintype.card (index_type_q_r N q (squared_growth_rate_bound N t)) : ℝ) = scaled_power_bound_height_and_lattice_definitions N q t := by
    simp [index_type_q_r, scaled_power_bound_height_and_lattice_definitions, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h_s_le_bound : ∑ g : index_type_q_r N q (squared_growth_rate_bound N t), (sum_adjusted_bound N q t g : ℝ) ≤ scaled_power_bound_height_and_lattice_definitions N q t * triple_product_height_and_lattice_definitions N q t := by
    calc ∑ g : index_type_q_r N q (squared_growth_rate_bound N t), (sum_adjusted_bound N q t g : ℝ) ≤ ∑ _g : index_type_q_r N q (squared_growth_rate_bound N t), (triple_product_height_and_lattice_definitions
           N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast exponent_function_bound N q t g
      _ = scaled_power_bound_height_and_lattice_definitions N q t * triple_product_height_and_lattice_definitions N q t := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have h_product_bound : (((squared_growth_rate_bound N t + 1) * (scaled_cubic N q d t + 1) + (scaled_power_bound_height_and_lattice_definitions N q t + 1) * bound_expression_a N q d t *
      (1 + scaled_power_bound_height_and_lattice_definitions N q t * triple_product_height_and_lattice_definitions N q t) + bound_expression_a N q d t : ℕ) : ℝ) ≤ degree_bound_exponent_height_and_lattice_definitions N q d t := by
    exact_mod_cast arithmetic_inequality_bound_polynomial_system_degree_bounds N q d t
  push_cast at h_product_bound
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ bound_expression_a N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ scaled_power_bound_height_and_lattice_definitions N q t := Nat.cast_nonneg _
  have h1 : ((squared_growth_rate_bound N t : ℝ) + 1) * (γ + 1) ≤ ((squared_growth_rate_bound N t : ℝ) + 1) * (scaled_cubic N q d t + 1) := by
    have : γ ≤ scaled_cubic N q d t := hγ
    nlinarith
  have h2 : (scaled_power_bound_height_and_lattice_definitions N q t : ℝ) * bound_expression_a N q d t * (1 + ∑ g : index_type_q_r N q (squared_growth_rate_bound N t), (sum_adjusted_bound N q t g
      : ℝ)) ≤
      scaled_power_bound_height_and_lattice_definitions N q t * bound_expression_a N q d t * (1 + scaled_power_bound_height_and_lattice_definitions N q t * triple_product_height_and_lattice_definitions N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (bound_expression_a N q d t : ℝ) * (1 + ∑ g : index_type_q_r N q (squared_growth_rate_bound N t), (sum_adjusted_bound N q t g : ℝ)) ≤
      bound_expression_a N q d t * (1 + scaled_power_bound_height_and_lattice_definitions N q t * triple_product_height_and_lattice_definitions N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
