import Proofs.number_field_height_approx
import Proofs.mixed_embedding_approx
import Proofs.witt_vector_filtration_norm

namespace bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open NumberField Module

private theorem house_degree_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := by
  unfold normalized_log_discriminant_algebraic_number_theory_minkowski
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private theorem one_le_one_plus_log_finrank (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith

theorem degree_function_properties_hold : height_bound_monotonicity_number_field_height_approximation := by
  intro F _ _
  have hd := one_le_one_plus_log_finrank F
  have hD : 1 ≤ 1 + normalized_log_discriminant_algebraic_number_theory_minkowski F := by linarith [house_degree_nonneg F]
  refine ⟨by simp [height_bound_function_number_field_height_approximation, height_offset], fun B => ⟨?_, ?_, fun B' hB => ?_⟩⟩
  · unfold height_bound_function_number_field_height_approximation
    linarith [one_le_pow₀ (n := B) hd]
  · unfold height_error_bound height_bound_function_number_field_height_approximation
    ring
  · unfold height_bound_function_number_field_height_approximation
    exact add_le_add (pow_le_pow_right₀ hd hB) le_rfl

end bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_7
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem bounded_height_framework.algebraic_number_theory_minkowski
  bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership
open bounded_height_framework.V.number_field_p_adic_transfer (submodule_approximation_condition_number_field_p_adic_transfer_3)

namespace frobenius_witt_vector_properties

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem module_membership_scaling {ω : ι → ℝ} {t c : ℝ} (ht : ∀ l, ω l ≤ t) (height_of_finite_family_nonneg : 0 ≤ t) {Q : computable_with_exp_bound K dep}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (t * c) := by
  rw [mem_closed_sublevel_iff] at hQ ⊢
  intro a ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hQ a ha) height_of_finite_family_nonneg)
  simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, one_mul,
      nsmul_eq_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  have h_forall_k_j : 0 ≤ monomial_weight p v := by unfold monomial_weight; positivity
  have := mul_le_mul_of_nonneg_right (ht v.1.1) h_forall_k_j
  have ha0 : (0 : ℝ) ≤ a v := Nat.cast_nonneg _
  nlinarith
end degrees

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem eval_witt_poly_as_aeval (m : ℕ) {ι : Type} (x : tree_lift_data p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (map_stab p (fun _ : ι => m + 1) K P) =
        eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (map_stab p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, frobenius_power_identity_frobenius_twist_valuation_ideal_membership, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (ev_coeff_at_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem coeff_zero_pow_map_commute (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (frobenius_iterate_composed_with_constant_coeff K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← frobenius_iterate_composed_constant_coeff_eval, h, eval₂_comp_left, eval_map]
  rfl

theorem homogeneous_poly_monomial_decomposition_frobenius_witt_vector_properties {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (h_nat_degree_bound : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  refine MvPolynomial.ext _ _ fun s => ?_
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (h_nat_degree_bound h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (e : σ → α) (E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem mapped_poly_in_module (m k : ℕ) (hk : 1 ≤ k) (q : β ⊕ Unit ⊕ μ × μ) :
    map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) K (map (frobenius_iterate_composed_with_constant_coeff K m) (denominator_constraints den num e E mon q)) ∈
      evaluation_submodule_bounded_height_framework p K (m + 1) k (fun i => eval₂ (WittVector.map C)
          (teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) K)
        (denominator_constraints den num e E mon i)) := by
  have h := ghost_rename_in_ideal_membership (p := p) (K := K) m k hk (denominator_constraints den num e E mon) (fun _ => id) q
  rwa [rename_id] at h

omit [CharP K p] in
theorem rel_witt_map_evaluation (n : ℕ) (l : β) :
    WittVector.map (pull p K n (Sum.inl : α ⊕ β → variable_index_type_number_field_p_adic_transfer α β μ)).toRingHom (rel p K n den num l) =
      eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => n) K)
          (denominator_constraints den num e E mon (.inl l)) := by
  simp only [rel, witt_vector_eval_hom, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
      pull_map_eval2_ghost,
    pull_map_ghost_component, denominator_constraints, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def]
end relations

end frobenius_witt_vector_properties

open frobenius_witt_vector_properties in
set_option maxHeartbeats 1000000 in
theorem witt_vector_module_instance_diophantine_approximation_main_5 : frobenius_witt_vector_properties := by
  intro iterated_exp_properties_hold N n k a a' κ E hn G k' hk' p _ α β σ μ _ _ _ _ den num e u mon τ γ' t s γ hden h_nat_degree_bound
      hsurj g_nonzero_tau h_embed_fixed aeval_homogeneous_scaling_span_integrality_transcendence
    h_forall_b_y h_diag_bound h_gamma_bound_3 bounded_shift_2 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, -, -, h_intro_var_24, -⟩ := iterated_exp_properties_hold p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1)
  set S := a + a' + κ + E + k + N + G + 4 with hS
  have main_implication_2 : S * S ≤ k' := by
    have h1 : S * S ≤ S ^ 3 := by nlinarith
    omega
  have h_nonneg_5 : E * N ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_mul_bound_2 : (a' + G) * (κ + 2) ≤ S * S := Nat.mul_le_mul (by omega) (by omega)
  have h_local_property : k + 1 ≤ S := by omega
  have hS1 : 4 ≤ S := by omega
  have logHeight_nat_bound : k + E * N + 2 * ((a' + G) * (κ + 2)) ≤ k' := by nlinarith
  have from_membership : 1 ≤ k' := by nlinarith
  have degree_le_x : k ≤ k' := by nlinarith
  have hak : a + k + 1 ≤ k' := by nlinarith
  set c₀ := (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k with hc₀
  have h_a_plus_k_le_c0 : a + k ≤ c₀ := by omega
  have e_n_le_c0 : E * N ≤ c₀ := by
    have h1 : E * N ≤ (E + 1) * (N + 1) * (κ + 1) * (a' + 1) := by
      calc E * N ≤ (E + 1) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (E + 1) * (N + 1) * ((κ + 1) * (a' + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have height_of_finite_family_nonneg : 0 ≤ t := (g_nonzero_tau (.inl (.inl u))).trans (h_embed_fixed (.inl u))
  have h_k_prime_eq_2 : ((k + E * N + 2 * ((a' + G) * (κ + 2)) : ℕ) : ℝ) ≤ k' := by exact_mod_cast logHeight_nat_bound
  push_cast at h_k_prime_eq_2
  have h_a_bound : (a : ℝ) + k + 1 ≤ k' := by exact_mod_cast hak
  have k_le_k_prime : (k : ℝ) ≤ k' := by exact_mod_cast degree_le_x
  have a_plus_k_le_c0 : ((a : ℝ) + k) ≤ c₀ := by exact_mod_cast h_a_plus_k_le_c0
  have h_en_le_c0 : ((E : ℝ) * N) ≤ c₀ := by exact_mod_cast e_n_le_c0
  have h_e_eq_zero : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h_min_spec : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have h_a_ne_zero : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  unfold submodule_approximation_condition_number_field_p_adic_transfer_3 at h_forall_b_y
  obtain ⟨𝒳, h_x_exists, h_form, hloc, h, height_bound_with_discriminant_height_and_lattice_definitions, hhom, htop⟩ := h_forall_b_y
  set r : tree_lift_data p (β ⊕ Unit ⊕ μ × μ) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) := fun i =>
    eval₂ (WittVector.map C) (teichm_ller_lift p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
      (denominator_constraints den num e E mon i) with hr
  set U : ℕ → Unit → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) := fun j _ =>
    map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
             (X (variable_selection_map (β := β) (μ := μ) u j)) ^
      coefficient_sequence a G j with hU
  set automorphic_form_group_action_relations := evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k' r with term_uohczk
  set Z := fun j => null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k' r τ γ U j with morphism_evaluation_at_points
  have hx' : ∀ Q ∈ Z 3, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) x Q = 0 := hx
  set height_of_variable_algebraic_adjoin_dependence := fun l : variable_index_type_number_field_p_adic_transfer α β μ => map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (X l) with b_bound
  set integrally_bounded := map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (rename (Sum.inl ∘ Sum.inl) (map (frobenius_iterate_composed_with_constant_coeff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) den)) with h_param_power_bound
  set derivation_height_bounds_2 := map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (rename (fun s => (Sum.inl (Sum.inl (e s)) : variable_index_type_number_field_p_adic_transfer α β μ)) h) with h_second_component_8
  set P := pull p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (Sum.inl : α ⊕ β → variable_index_type_number_field_p_adic_transfer α β μ) with hP
  have h_injective_transfer := h_intro_var_24 (Sum.inl : α ⊕ β → variable_index_type_number_field_p_adic_transfer α β μ) Sum.inl_injective
  have hR1 : height_of_variable_algebraic_adjoin_dependence (.inr (.inl 1)) - (1 + height_of_variable_algebraic_adjoin_dependence (.inr (.inl 0)) * integrally_bounded ^ E) ∈ automorphic_form_group_action_relations := by
    have h1 := mapped_poly_in_module den num e E mon m k' from_membership (.inr (.inl ()))
    simp only [denominator_constraints, map_sub, map_add, map_one, map_mul, map_pow, map_X, map_rename] at h1
    exact h1
  have valuation_compat_expansion : ∀ b j, height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, true)))) - (height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inl b))) *
      map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (rename (fun s => (Sum.inl (Sum.inl (e s)) : variable_index_type_number_field_p_adic_transfer α β μ))
            (monomial (mon j) (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) +
      height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, false))))) ∈ automorphic_form_group_action_relations := by
    intro b j
    have h1 := mapped_poly_in_module den num e E mon m k' from_membership (.inr (.inr (b, j)))
    simp only [denominator_constraints, map_sub, map_add, map_mul, map_X, map_rename, map_monomial, map_one,
      Function.comp_def] at h1
    exact h1
  have symplectic_period_result : ∀ (ω : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) c A,
      A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ω ∘ Sum.inl) c →
      P A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω c :=
          fun ω c A hA => h_injective_transfer.1 ω c A hA
  have hP1 : ∀ c A, A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c →
      P A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c :=
          fun c A hA => h_injective_transfer.1 1 c A hA
  have h_forall_f : ∀ f : MvPolynomial (α ⊕ β) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p),
      P (map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) f) = map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename Sum.inl f) := h_injective_transfer.2.2.2.1
  have h_forall_i : (evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) k (rel p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) den num)).map
      P.toLinearMap ≤ automorphic_form_group_action_relations :=
    (Submodule.map_mono (witt_poly_trunc_monotone_in_level degree_le_x _)).trans
        (h_injective_transfer.2.2.2.2 (Sum.inl : β → β ⊕ Unit ⊕ μ × μ) _ r k'
      Sum.inl_injective fun l j _ => by rw [rel_witt_map_evaluation den num e E mon (m + 1) l])
  have p_mem_prime : ∀ (M : Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : α ⊕ β => m + 1))
      (c : ℝ) A,
      A ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c →
        P A ∈ M.map P.toLinearMap * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1)
            (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c := by
    intro M c A hA
    have h1 := Submodule.mem_map_of_mem (f := P.toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl ((Submodule.map_le_iff_le_comap (f := P.toLinearMap)
      (q := weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c)).2 fun B hB =>
          hP1 c B hB) h1
  have h_witt_denominator_bound : P (denominator_power_element p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) den) = integrally_bounded := by
    rw [ghost_component_map_rename, h_forall_f, rename_rename]
  have surj_witness : P (localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u) = height_of_variable_algebraic_adjoin_dependence (.inl (.inl u)) := by
    rw [ghost_component_of_variable_frobenius_twist_valuation_ideal_membership, h_forall_f, rename_X]
  have h_nonvanishing_2 : P (map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename (fun s => Sum.inl (e s)) h)) = derivation_height_bounds_2 := by
    rw [h_forall_f, rename_rename]
    rfl
  have hX1 : ∀ l, height_of_variable_algebraic_adjoin_dependence l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := fun l => by
    simpa using constant_poly_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (1 : variable_index_type_number_field_p_adic_transfer α β μ → ℝ) l
        (by norm_num)
  have h_var_index : ∀ l, height_of_variable_algebraic_adjoin_dependence l ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (τ l) :=
    fun l => constant_poly_membership m τ l (g_nonzero_tau l)
  have h_total_degree_bound_2 : (rename (Sum.inl ∘ Sum.inl : α → variable_index_type_number_field_p_adic_transfer α β μ)
      (map (frobenius_iterate_composed_with_constant_coeff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m) den)).totalDegree ≤ N :=
    (totalDegree_rename_le _ _).trans ((map_totalDegree_le_frobenius_twist_valuation_ideal_membership _ den).trans hden)
  have integrally_bounded_2 : integrally_bounded ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 N := by
    refine filter_monotone_in_gamma ?_ (polynomial_norm_bound_frobenius_twist_valuation_ideal_membership m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast h_total_degree_bound_2
  have h_int_bound : integrally_bounded ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ (t * N) := by
    refine filter_monotone_in_gamma ?_ (polynomial_norm_bound_frobenius_twist_valuation_ideal_membership m _ τ t height_of_finite_family_nonneg fun l hl => ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_total_degree_bound_2) height_of_finite_family_nonneg
    · classical
      obtain ⟨l₀, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hl)
      exact h_embed_fixed _
  have derivation_height_in_weight : derivation_height_bounds_2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 κ := by
    refine filter_monotone_in_gamma ?_ (polynomial_norm_bound_frobenius_twist_valuation_ideal_membership m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans hhom.totalDegree_le
  have u_in_weight_submodule : localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
    rw [ghost_component_of_variable_frobenius_twist_valuation_ideal_membership]
    simpa using constant_poly_membership (p := p) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (1 : α ⊕ β → ℝ) (.inl u)
        (by norm_num)
  have h_bound_16 : ∀ f, U 0 f = height_of_variable_algebraic_adjoin_dependence (.inr (.inl 1)) := fun _ => pow_one _
  have extension_defect : ∀ f, U 1 f = height_of_variable_algebraic_adjoin_dependence (.inl (.inl u)) ^ a := fun _ => rfl
  have threshold_bound_indexing_construction : ∀ f, U 2 f = height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) ^ G := fun _ => rfl
  have h_recursive_bound : ∀ Q ∈ 𝒳, P Q ∈ Z 2 := by
    intro Q hQ
    obtain ⟨B, hB, h_loc_result⟩ := hloc Q hQ
    have h_r_bound_le_qy : Q - localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u ^ a * B ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α ⊕ β => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (a + k) :=
      sub_mem (filter_monotone_in_gamma (by linarith) (h_x_exists hQ))
        (filter_monotone_in_gamma (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 u_in_weight_submodule a) hB))
    have h_diag : P (Q - localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u ^ a * B) =
        P Q - height_of_variable_algebraic_adjoin_dependence (.inl (.inl u)) ^ a * P B := by
      rw [map_sub, map_mul, map_pow, surj_witness]
    have h_fiberwise_renaming : integrally_bounded ^ E * P (Q - localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u ^ a * B) ∈
        automorphic_form_group_action_relations * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
      have h1 := p_mem_prime _ k _ h_loc_result
      rw [map_mul, map_pow, h_witt_denominator_bound] at h1
      exact mul_le_mul' h_forall_i le_rfl h1
    have map_eq_target : P (Q - localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u ^ a * B) ∈ Z 1 := by
      refine null_space_step (j := 0) (filter_monotone_in_gamma (by linarith) (hP1 _ _ h_r_bound_le_qy)) ?_ fun f => ?_
      · have h1 := symplectic_period_result τ _ _ (module_membership_scaling (ω := τ ∘ Sum.inl) (fun l => h_embed_fixed l) height_of_finite_family_nonneg h_r_bound_le_qy)
        refine filter_monotone_in_gamma ?_ h1
        nlinarith
      · rw [h_bound_16 f]
        exact product_submodule_monotone_filtered_submodule_main_theorem le_sup_left le_rfl
            (filtration_element_transfer (N := automorphic_form_group_action_relations) le_rfl (k := 0)
          (module_in_filtration_nonneg le_rfl hR1) (hX1 _) (hP1 _ _ h_r_bound_le_qy) h_fiberwise_renaming (by linarith) (by linarith)
              (by linarith))
    refine null_space_step (j := 1) (filter_monotone_in_gamma k_le_k_prime (hP1 _ _ (h_x_exists hQ)))
      (filter_monotone_in_gamma h_gamma_bound_3 (symplectic_period_result τ _ _ (h_form hQ))) fun f => ?_
    rw [extension_defect f, show P Q = height_of_variable_algebraic_adjoin_dependence (.inl (.inl u)) ^ a * P B + P
        (Q - localized_power p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (m + 1) (β := β) u ^ a * B)
      by rw [h_diag]; ring]
    refine add_mem ?_ (module_in_filtration_nonneg (by linarith) (Submodule.mem_sup_right map_eq_target))
    exact product_submodule_monotone_filtered_submodule_main_theorem (le_sup_left.trans le_sup_left) (filter_monotone_in_gamma k_le_k_prime)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hP1 _ _ hB))
  have hV : 𝒳.map P.toLinearMap ≤ Z 2 := Submodule.map_le_iff_le_comap.2 fun Q hQ => h_recursive_bound Q hQ
  have h_in_ideal_prod : integrally_bounded ^ E * derivation_height_bounds_2 ^ a' ∈ (Z 2 ⊔ automorphic_form_group_action_relations) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1)
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k := by
    have h1 := p_mem_prime _ k _ htop
    rw [map_mul, map_pow, map_pow, h_witt_denominator_bound, h_nonvanishing_2, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup hV h_forall_i) le_rfl h1
  set α' := fun j : μ => h.coeff (mon j) with hα'
  have h_derivation_height_eq_sum : derivation_height_bounds_2 = ∑ j, α' j • map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : variable_index_type_number_field_p_adic_transfer α β μ))
          (monomial (mon j) (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) := by
    have h1 := congrArg (fun F => map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
      (rename (fun s => (Sum.inl (Sum.inl (e s)) : variable_index_type_number_field_p_adic_transfer α β μ)) F))
          (homogeneous_poly_monomial_decomposition_frobenius_witt_vector_properties mon h_nat_degree_bound hsurj hhom)
    simp only [map_sum, map_smul] at h1
    exact h1
  have h_sum_bound_14 : ∀ (b : μ) (flag : Bool), ∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, flag)))) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 :=
    fun b flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hX1 _)
  have h_softplus_cont_diff : (1 : ℝ) ≤ κ + 2 := by linarith
  have hlast : ∀ b : μ, integrally_bounded ^ E * (∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) ∈
      Z 3 := by
    intro b
    have hrel : ∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, true)))) - (height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inl b))) * derivation_height_bounds_2 +
        height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * ∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, false))))) ∈ automorphic_form_group_action_relations := by
      rw [h_derivation_height_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
      exact Submodule.smul_mem _ _ (valuation_compat_expansion b j)
    have hx2 : height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inl b))) * derivation_height_bounds_2 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (κ + 2) :=
      filter_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) derivation_height_in_weight)
    have hz2 : height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * ∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, false)))) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (κ + 2) :=
      filter_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) (h_sum_bound_14 b false))
    have hdiff := degree_at_least_pow_diff (M := automorphic_form_group_action_relations) (by linarith)
        (filter_monotone_in_gamma (by linarith) (h_sum_bound_14 b true))
      (add_mem hx2 hz2) hrel (a' + G)
    refine null_space_step (j := 2) ?_ ?_ fun f => ?_
    · refine filter_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 integrally_bounded_2 E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_sum_bound_14 b true) (a' + G)))
      push_cast
      nlinarith
    · refine filter_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_int_bound E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (filter_monotone_in_gamma (aeval_homogeneous_scaling_span_integrality_transcendence b j) (h_var_index _))) (a' + G)))
      push_cast
      nlinarith
    rw [threshold_bound_indexing_construction f, show integrally_bounded ^ E * (∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) =
      ((∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, true))))) ^ (a' + G) - (height_of_variable_algebraic_adjoin_dependence
          (.inr (.inr (.inl b))) * derivation_height_bounds_2 +
        height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * ∑ j, α' j • height_of_variable_algebraic_adjoin_dependence
                                                        (.inr (.inr (.inr (b, j, false))))) ^ (a' + G)) * integrally_bounded ^ E +
      integrally_bounded ^ E * (height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inl b))) * derivation_height_bounds_2 +
        height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * ∑ j, α' j • height_of_variable_algebraic_adjoin_dependence (.inr (.inr (.inr (b, j, false))))) ^ (a' + G) by ring]
    refine add_mem (mixed_submodule_monotone (le_sup_right.trans le_sup_left) ?_
        (mul_mem_span_mul_ball_add hdiff (pow_mem_valuation_set_graded_ideal_witt_constructions_2 integrally_bounded_2 E)))
      ?_
    · push_cast
      nlinarith
    rw [add_pow, Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have opaque_X_property_from_group_data : i ≤ a' + G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show ∀ y z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1),
        integrally_bounded ^ E * (y ^ i * z ^ (a' + G - i) *
      ((a' + G).choose i : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1))) =
        (a' + G).choose i • (integrally_bounded ^ E * (y ^ i * z ^ (a' + G - i))) from fun y z => by
          rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    by_cases hi' : a' ≤ i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi'
      rw [show ∀ y z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1),
          integrally_bounded ^ E * ((y * derivation_height_bounds_2) ^ (a' + j) * z ^ (a' + G - (a' + j))) =
        (integrally_bounded ^ E * derivation_height_bounds_2 ^ a') * (y ^ (a' + j) * derivation_height_bounds_2 ^ j * z ^ (a' + G - (a' + j))) from fun y
                            z => by ring]
      refine mixed_submodule_monotone (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_
        (mul_mem_span_mul_ball_add h_in_ideal_prod (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hX1 _) _) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 derivation_height_in_weight j))
            (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hz2 _)))
      have hc : ((a' + G - (a' + j) : ℕ) : ℝ) = G - j := by
        rw [Nat.cast_sub opaque_X_property_from_group_data]
        push_cast
        ring
      rw [hc]
      push_cast
      have h_j_le_g : (j : ℝ) ≤ G := by exact_mod_cast (show j ≤ G by omega)
      nlinarith
    · push Not at hi'
      obtain ⟨q, hq⟩ : ∃ q, a' + G - i = G + q := ⟨a' + G - i - G, by omega⟩
      rw [hq, show ∀ y z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1),
        integrally_bounded ^ E * (y ^ i * (height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * z) ^ (G + q)) =
          height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) ^ G * (integrally_bounded ^ E * y ^ i * z ^ G * (height_of_variable_algebraic_adjoin_dependence (.inr (.inl 2)) * z) ^ q) from
                                                          fun y z => by ring]
      refine product_submodule_monotone_filtered_submodule_main_theorem (le_sup_left.trans le_sup_left) (filter_monotone_in_gamma ?_)
        (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _)
          (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 integrally_bounded_2 E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx2 i)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_sum_bound_14 b false) G))
              (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hz2 q)))
      have i_le_r_p_pow : (i : ℝ) + G + q = a' + G := by exact_mod_cast (show i + G + q = a' + G by omega)
      nlinarith
  have h_eventually_eq_neg_imag : ∀ l, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_index_type_number_field_p_adic_transfer α β μ => m + 1) x (height_of_variable_algebraic_adjoin_dependence l) =
      (x l).coeff 0 ^ p ^ m :=
    fun l => by rw [b_bound, eval_witt_poly_as_aeval, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  by_contra hcon
  rw [WittVector.mul_coeff_zero] at hcon
  have h_denom_witness : (eval (fun l => x (.inl (.inl l))) den).coeff 0 ≠ 0 := left_ne_zero_of_mul hcon
  have h_scalar_det_zero : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det ≠ 0 := by
    have det_bound_divisibility : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true)))))).symm
    rw [det_bound_divisibility]
    exact right_ne_zero_of_mul hcon
  have hα0 : α' ≠ 0 := by
    intro h0
    apply height_bound_with_discriminant_height_and_lattice_definitions
    rw [homogeneous_poly_monomial_decomposition_frobenius_witt_vector_properties mon h_nat_degree_bound hsurj hhom]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show h.coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have height_bound_bilinear : ∃ b, ∑ j, α' j * (x (.inr (.inr (.inr (b, j, true))))).coeff 0 ^ p ^ m ≠ 0 := by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have h_statement : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨α', hα0, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← cubic_diophantine_bound_for_helper_fn b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h_coeff_product := RingHom.map_det (iterateFrobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff 0)
    have h1 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))))).coeff
        0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h_coeff_product]
      exact h_statement
    exact h_scalar_det_zero ((pow_eq_zero_iff hp0).1 h1)
  obtain ⟨b, hb⟩ := height_bound_bilinear
  have homogeneous_form_eval_diophantine_approximation_main_2 := hx' _ (hlast b)
  rw [map_mul, map_pow, map_pow] at homogeneous_form_eval_diophantine_approximation_main_2
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) homogeneous_form_eval_diophantine_approximation_main_2
  · rw [h_param_power_bound, eval_witt_poly_as_aeval, eval_rename]
    have h2 := pow_ne_zero (p ^ m) h_denom_witness
    rw [coeff_zero_pow_map_commute] at h2
    exact h2
  · rw [map_sum]
    simp only [map_smul, smul_eq_mul, h_eventually_eq_neg_imag]
    exact hb

end bounded_height_framework.diophantine_approximation_bounds.diophantine_approximation_main_7

end
