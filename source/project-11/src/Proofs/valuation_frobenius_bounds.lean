import Proofs.witt_vector_matrix
import Proofs.witt_frobenius_coeff_2
import Proofs.witt_vector_filtration_4
import Proofs.valuation_level_sets
import Proofs.valuation_ball_schwarz_lemma

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem valuation_monotone_height_and_lattice_definitions {a b : ℝ} (h : a ≤ b) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 a ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun c hc => (mem_closed_sublevel_iff.1 hQ c hc).trans h

private theorem filtration_ideal_supermultiplicative (a b : ℝ) : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 a * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b ≤
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hx hy

private theorem span_plus_ideal_monotone_in_D (v : computable_with_exp_bound K dep) (J : Submodule K (computable_with_exp_bound K dep)) {D D' : ℝ}
    (h : D ≤ D') :
    Submodule.span K {v} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ≤
      Submodule.span K {v} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D' ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p h)) (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p h))

private theorem frobenius_X_formula (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (mk_succ_index m l) ^ p ^ m := by
  rw [map_stab, aeval_X, Nat.add_sub_cancel]
  congr 1

private theorem variable_in_valuation_filter_level_one (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := by
  rw [frobenius_X_formula, X_pow_eq_monomial, mem_closed_sublevel_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsupp_single_p_pow_m_sum_one]
end sub

section num
private theorem arithmetic_bound_product_le_degree_exponent (N q d t : ℕ) :
    (linear_in_derived_param N q t + 1) * (triple_product_param N q d t + 1) + (q_times_N N q t + 1) * cubic_expansion_param N q d
                             t * (1 + q_times_N N q t * count_times_N_times_f N q t) +
      cubic_expansion_param N q d t ≤ degree_bound_exponent_witt_vector_filtration_2 N q d t := by
  unfold degree_bound_exponent_witt_vector_filtration_2
  have hr : linear_in_derived_param N q t + 1 ≤ cubic_expansion_param N q d t := by
    unfold cubic_expansion_param
    nlinarith [Nat.zero_le ((4 * squared_base_times_linear_param N q t + 3) * (squared_base_times_linear_param N q t + 1) * (linear_in_derived_param N q t + 1)),
        Nat.zero_le (squared_base_times_linear_param N q t)]
  set T := cubic_expansion_param N q d t
  set combine_tori := triple_product_param N q d t
  set log2_color_count := count_times_N_times_f N q t
  set x := q_times_N N q t
  set e := scaled_product_param N q d t
  set B := T * (e + 1) + combine_tori + log2_color_count + x + 4 with hB
  have h_equivariant_perm : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : log2_color_count + 1 ≤ B := by omega
  have d_le_b : combine_tori + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have p_adic_instances : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (linear_in_derived_param N q t + 1) * (combine_tori + 1) ≤ B ^ 3 * (combine_tori + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans h_equivariant_perm).trans p_adic_instances)
  have h2 : (x + 1) * T * (1 + x * log2_color_count) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * log2_color_count ≤ (x + 1) * (log2_color_count + 1) := by nlinarith
    have e2 : T * ((x + 1) * (log2_color_count + 1)) ≤ B * (B * B) := Nat.mul_le_mul h_equivariant_perm (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * log2_color_count) ≤ (x + 1) * (T * ((x + 1) * (log2_color_count + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := h_equivariant_perm.trans p_adic_instances
  calc (linear_in_derived_param N q t + 1) * (combine_tori + 1) + (x + 1) * T * (1 + x * log2_color_count) + T
      ≤ B ^ 3 * (combine_tori + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (combine_tori + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ d_le_b
    _ = B ^ 4 := by ring

private theorem triple_product_le_grand_bound_eighth (N q d t u : ℕ) : triple_product_param N q d t ≤ grand_bound_to_the_eight N q d t u := by
  unfold grand_bound_to_the_eight
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega

private theorem lower_bound_on_key_parameter (N q d t u : ℕ) : 1 ≤ grand_bound_to_the_eight N q d t u := by
  unfold grand_bound_to_the_eight
  exact Nat.one_le_pow _ _ (by omega)

end num


def product_polynomial_def_witt_vector_filtration_2 (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i : Fin d) (g : Fin q) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1 :=
  ∏ k, map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.u g k, i)) ^ diff_times_count N q t

section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d)

private theorem polynomial_minus_product_in_ideal :
    map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_2, i)) -
             map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.constant_1, i)) *
               ∏ g, product_polynomial_def_witt_vector_filtration_2 p N q d t i g ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
        (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
  have h := frobenius_constant_coeff_ideal_membership_holds N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inl 1))) i
      (lower_bound_on_key_parameter N q d t u)
  convert h using 1
  simp [define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, product_power_vars, product_polynomial_def_witt_vector_filtration_2, map_sub, map_mul, map_prod, map_pow]

private theorem sum_minus_constant_in_ideal_witt_vector_filtration_2 :
    (∑ g : Fin q, map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
        (X (index_type_injections.A g, i)) * ∏ g' ∈ Finset.univ.erase g, product_polynomial_def_witt_vector_filtration_2 p N q d t i g') -
        C ((M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ count_times_N_times_f N q t) ∈
      evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
        (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) := by
  have h := frobenius_constant_coeff_ideal_membership_holds N q d t u p R σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (lower_bound_on_key_parameter N q d t u)
  convert h using 1
  simp [define_auxiliary_polynomial_witt_vector_filtration_2, constraint_polynomial_system_witt_vector_filtration_2, product_power_vars, product_polynomial_def_witt_vector_filtration_2, product_exclude_one, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel

section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem valuation_transfer_lemma (J : Submodule K (computable_with_exp_bound K dep)) {φ' ψ' V : computable_with_exp_bound K dep} {S D : ℝ}
    (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hψ : ψ' ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hV : V ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : computable_with_exp_bound K dep}
    (morphism_evaluation_at_points : Z ∈ Submodule.span K {V ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1 + S)) ⊔
      J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1 + S)) := by
  have valuation_subring_integral_2 : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have pow_mem_2 : ψ' ^ T ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 T := by simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 hψ T
  have h_geom_sum : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1
      (T * (1 + S)) := by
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
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K
      {V ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + T * (1 + S)) ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1
          (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
        ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 + S))) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D :=
            mul_le_mul' h_deformation le_rfl
        _ = Submodule.span K {φ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔
              J * (weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T * (1 + S)) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) := by
                rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p (by linarith)))
              (mul_le_mul' le_rfl ?_)
          refine (filtration_ideal_supermultiplicative p _ _).trans (valuation_monotone_height_and_lattice_definitions p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) =
            J * (Submodule.span K {ψ' ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (filtration_ideal_supermultiplicative p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact pow_mem_2
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) morphism_evaluation_at_points)
end phi


section frame
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N)

private theorem evaluation_commutation_witt_vector_filtration_2 (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_matrix_construction p N q d t σ B M i g a) Q =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
          (fun k => teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
          (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.u g k, i) ^ linear_in_derived_param N q t * matrix_entry_definition p N q d t M i g a k)
        (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N (inverse_matrix_witt_map p N q d σ B i g))
            Q) := by
  rw [mapped_matrix_construction]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← ev_map_commute]

private theorem product_in_valued_set {α : Type} (i : Fin d) (s : Finset α) {c : ℝ}
    {f : α → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1}
    (h : ∀ x, f x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 c) :
    ∏ x ∈ s, f x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (s.card * c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_filter_level_one p (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ι := index_type_injections N q d × Fin d) (squared_base_times_linear_param N q t)
        (index_type_injections.constant_1, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_succ, add_one_mul,
        add_comm _ c]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h g) ih

private theorem valuation_bound_witt_vector_filtration_2 (i : Fin d) (g : Fin q) :
    product_polynomial_def_witt_vector_filtration_2 p N q d t i g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (count_times_N_times_f N q t) := by
  refine valuation_monotone_height_and_lattice_definitions p ?_ (product_in_valued_set p N q d t i _ fun k => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_filter_level_one p _ _) _)
  rw [Finset.card_univ, Fintype.card_fin, mul_one]
  exact_mod_cast (Nat.mul_le_mul_left N (Nat.mul_le_mul_right _ (Nat.sub_le _ _))).trans_eq
      (by unfold count_times_N_times_f; ring)

private theorem main_evaluation_bound (adjoin_subalgebra : evaluation_factorization_conjecture) (h_finite_dim : differential_operator_height_bound_polynomial_system_degree_bounds_3) (hN : 1 ≤ N)
    (hM : ¬ (p : ℤ) ∣ M)
    (det_bound_divisibility : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin N => squared_base_times_linear_param N q t + 1) (γ : ℝ) (hP : P ∈ weight_eq_submodule p _ _ 1 γ)
    (h_diag_bound : 0 ≤ γ) (hγ : γ ≤ grand_bound_to_the_eight N q d t u)
    (add_order_eq_n : ∀ f j, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N
        (inverse_matrix_witt_map p N q d σ B i f)) P ∈
      weight_ge_submodule_graded_ideal_witt_constructions_2 p _ _ (indicator_function_graded_ideal_witt_constructions {j}) (scaled_offset N q t * cubic_expansion_param N q d t + 1)) (g : Fin q) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P ∈
      Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {product_polynomial_def_witt_vector_filtration_2 p N q d t i g ^ cubic_expansion_param N q d t} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1
          ((linear_in_derived_param N q t + 1) * (γ + 1)) ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
          (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1
              ((linear_in_derived_param N q t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  have hr0 : (0 : ℝ) ≤ (linear_in_derived_param N q t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (linear_in_derived_param N q t : ℝ) := Nat.cast_nonneg _
  have hx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P =
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_matrix_construction p N q d t σ B M i g a + evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i
          g a) P :=
    DFunLike.congr_fun (ev_witt_truncation_invariant fun j => truncated_witt_vector_additivity p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ hM det_bound_divisibility
        i g a j) P
  have hsplit := wit_polynomial_evaluation_bound (k := grand_bound_to_the_eight N q d t u) P hP hγ hr0
    (mapped_matrix_construction p N q d t σ B M i g a) (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a)
    (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) (alternative_matrix_entry p N q d t σ B M i g a)
    (fun j l hl => coeff_l_bound_for_witt_vector_expression p N q d t σ B M i g a j hl)
    (fun j l hl => mapped_entry_coeff_bound p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_matrix_construction p N q d t σ B M i g a +
    evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) P)
        (∑ I ∈ (frobenius_composition p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) P).support with field_extension_degree p 1 I < 1,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_matrix_construction p N q d t σ B M i g a) (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I P) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (valuation_monotone_height_and_lattice_definitions p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : field_extension_degree p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ field_extension_degree p 1 I := finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) I
  have h_m_le_n : squared_base_times_linear_param N q t ≤ linear_in_derived_param N q t :=
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))).trans
        (Nat.le_mul_of_pos_right _ t.succ_pos)
  have h_aeval_bound := evaluation_maps_upper_level_set (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
      (fun _ : Fin N => squared_base_times_linear_param N q t + 1) _ zero_le_one
    (fun k l hl => by simpa using matrix_witt_vector_coeff_bound p N (inverse_matrix_witt_map p N q d σ B i g) k hl)
    (mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 (derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I hP) b hb).le.trans (sub_le_self γ hI0))
  obtain ⟨Q', h_ev_in_set, hQ'⟩ := adjoin_subalgebra p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ N _ _ (scaled_offset N q t * cubic_expansion_param N q d t)
      (fun k => (index_type_injections.u g k, i)) _ _ _ h_m_le_n
    (fun k l hl => witt_vector_construction_coeff_bound p N q d t M i g a k hl) h_aeval_bound fun k => by
      simpa using h_finite_dim p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N _ _ P _ 1
        (mapped_matrix_det_coeff_zero_nonzero (p := p) (N := N) (q := q) (d := d) σ B det_bound_divisibility i g)
            (add_order_eq_n g) I hI1.le k
  have hbase : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (mapped_matrix_construction p N q d t σ B M i g a) (D p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) I P) =
      product_polynomial_def_witt_vector_filtration_2 p N q d t i g ^ cubic_expansion_param N q d t * Q' := by
    rw [evaluation_commutation_witt_vector_filtration_2, hQ', product_polynomial_def_witt_vector_filtration_2, ← Finset.prod_pow]
    simp only [← pow_mul, diff_times_count, mul_assoc]
  have eigenvalue_ratio : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) (monomial I 1) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (linear_in_derived_param N q t + 1) := by
    have h_nat_degree_bound : (monomial I (1 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
        (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1
        (field_extension_degree p 1 I) := mem_closed_sublevel_iff.2 fun b hb => by
          rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := evaluation_maps_upper_level_set (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
      (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (evaluation_mapped_construction p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a) hr0
      (fun j l hl => coeff_l_bound_second_expression p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i g a j hl) h_nat_degree_bound
    exact valuation_monotone_height_and_lattice_definitions p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact valuation_monotone_height_and_lattice_definitions p (by nlinarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 h_ev_in_set eigenvalue_ratio)
end frame


section top

theorem ideal_containment_final_result : ideal_containment_statement_witt_vector_filtration_2 := by
  intro adjoin_subalgebra h_finite_dim N q d t u hN hd p _ hkp R _ σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ hM det_bound_divisibility i a P γ hP hγ add_order_eq_n
  classical
  haveI : CharP (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, scaled_witt_vector_evaluation, map_zero, mul_zero]
    exact zero_mem _
  have h_diag_bound : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← mem_valuation_set_iff_val_eq.1 hP b (mem_support_iff.2 hb)]
    exact finsupp_nonneg_degree_nonneg (fun _ => zero_le_one) b
  have h_assumption : γ ≤ grand_bound_to_the_eight N q d t u := hγ.trans (by exact_mod_cast triple_product_le_grand_bound_eighth N q d t u)
  have hr0 : (0 : ℝ) ≤ (linear_in_derived_param N q t : ℝ) := Nat.cast_nonneg _
  set J := evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t + 1) (grand_bound_to_the_eight N q d t u)
    (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1)) with left_kernel_of_one_minus_eps
  set D : ℝ := ((linear_in_derived_param N q t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _
      (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 D := by
    have h_subset_span : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ := mem_closed_sublevel_iff.2 fun b hb => (mem_valuation_set_iff_val_eq.1 hP b hb).le
    have h := evaluation_maps_upper_level_set (fun _ : Fin N => squared_base_times_linear_param N q t + 1)
      (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1)
      (witt_vector_linear_combination_witt_vector_filtration_2 p N q d (squared_base_times_linear_param N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using witt_vector_entry_coeff_bound p N q d t i a j hl) h_subset_span
    refine valuation_monotone_height_and_lattice_definitions p ?_ h
    nlinarith
  have hc : ((M : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ count_times_N_times_f N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p M).1 h)
  have h4 := schwarz_lemma_ideal_bound p J (product_polynomial_def_witt_vector_filtration_2 p N q d t i)
    (fun g => map_stab p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (index_type_injections.A g, i)))
    (fun _ => count_times_N_times_f N q t) (cubic_expansion_param N q d t) _ hc (valuation_bound_witt_vector_filtration_2 p N q d t i) (fun g => variable_in_valuation_filter_level_one p _ _)
    (sum_minus_constant_in_ideal_witt_vector_filtration_2 p N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i) hPx
    (fun g => main_evaluation_bound p N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ adjoin_subalgebra h_finite_dim
        (by omega) hM det_bound_divisibility i a P γ hP h_diag_bound h_assumption add_order_eq_n g)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul] at h4
  have hS0 : (0 : ℝ) ≤ q * count_times_N_times_f N q t := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have disc_ne_zero : (0 : ℝ) ≤ D + q * cubic_expansion_param N q d t * (1 + q * count_times_N_times_f N q t) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := valuation_transfer_lemma p J (cubic_expansion_param N q d t) hS0 disc_ne_zero (variable_in_valuation_filter_level_one p _ _)
      (variable_in_valuation_filter_level_one p _ _)
    (by simpa using product_in_valued_set p N q d t i Finset.univ (valuation_bound_witt_vector_filtration_2 p N q d t i))
    (polynomial_minus_product_in_ideal p N q d t u σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine span_plus_ideal_monotone_in_D p _ _ ?_ h5
  have hq : (q : ℝ) ≤ q_times_N N q t := Nat.cast_le.2 (Nat.le_mul_of_pos_right q (by omega))
  have h_s_le_bound := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) (count_times_N_times_f N q t))
  have h_product_bound : (((linear_in_derived_param N q t + 1) * (triple_product_param N q d t + 1) + (q_times_N N q t + 1) * cubic_expansion_param N q d t *
      (1 + q_times_N N q t * count_times_N_times_f N q t) + cubic_expansion_param N q d t : ℕ) : ℝ) ≤ degree_bound_exponent_witt_vector_filtration_2 N q d t := by
    exact_mod_cast arithmetic_bound_product_le_degree_exponent N q d t
  push_cast at h_product_bound
  rw [hD]
  have hT : (0 : ℝ) ≤ cubic_expansion_param N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ q_times_N N q t := Nat.cast_nonneg _
  have h1 : ((linear_in_derived_param N q t : ℝ) + 1) * (γ + 1) ≤ ((linear_in_derived_param N q t : ℝ) + 1) * (triple_product_param N q d t + 1) := by
    have : γ ≤ triple_product_param N q d t := hγ
    nlinarith
  have h2 : (q : ℝ) * cubic_expansion_param N q d t * (1 + q * count_times_N_times_f N q t) ≤
      q_times_N N q t * cubic_expansion_param N q d t * (1 + q_times_N N q t * count_times_N_times_f N q t) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hq hT) (by linarith) (by linarith) (mul_nonneg hn hT)
  have h3 : (cubic_expansion_param N q d t : ℝ) * (1 + q * count_times_N_times_f N q t) ≤
      cubic_expansion_param N q d t * (1 + q_times_N N q t * count_times_N_times_f N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
