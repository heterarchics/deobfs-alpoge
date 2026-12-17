module
public import Proofs.diophantine_complexity_bounds_4
public import Proofs.witt_product_decomposition_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def map_homogeneous_poly (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    tree_truncation_data p (index_type_b_diophantine_approximation_bounds_3 R) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) :=
  fun j => aeval (teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (constraint_polynomials_diophantine_approximation_bounds_3 F R j)

def rename_algebra_hom (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) →ₐ[probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) :=
  rename fun v => (⟨(embed_fin2 R v.1.1, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n))

def indicator_at_two (R : ℕ) : index_type_a_diophantine_approximation_bounds_3 R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def coprime_divisibility_property : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ eval_two_var F x y → (l : ℤ) ^ k ∣ eval_two_var F 1 0

def factorization_coprime_decomposition_diophantine_approximation_bounds_3_2 : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    coprime_part a₀ y m * common_divisor_part a₀ y m = y.natAbs ∧ common_divisor_part a₀ y m ∣ a₀.natAbs ∧ residual_part a₀ y m ∣ m.natAbs ∧
      m.natAbs / residual_part a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (residual_part a₀ y m) (coprime_part a₀ y m)

def bounded_counting_property_diophantine_approximation_bounds_3_2 : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    adjusted_exponent_diophantine_approximation_bounds_3 r v ≤ r ^ 2 ∧ threshold_divisor r v * adjusted_exponent_diophantine_approximation_bounds_3 r v ≤ v ∧
      (v : ℝ) - ((threshold_divisor r v * (adjusted_exponent_diophantine_approximation_bounds_3 r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def pairwise_coprime_components : Prop :=
  bounded_counting_property_diophantine_approximation_bounds_3_2 → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, filtered_prime_power r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (filtered_prime_power r e a₀ y m) (filtered_prime_power r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (filtered_prime_power r e a₀ y m) (coprime_part a₀ y m)

def log_sum_inequality_diophantine_approximation_bounds_3 : Prop :=
  bounded_counting_property_diophantine_approximation_bounds_3_2 → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (residual_part a₀ y m) - defect_sum (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (filtered_prime_power r e a₀ y m)

def real_inequality_chain_diophantine_approximation_bounds_3 : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M lie_subalgebra_from_embedding G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ lie_subalgebra_from_embedding →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * lie_subalgebra_from_embedding + ((t₀ : ℝ) - 2) * G

def ideal_coefficient_membership_diophantine_approximation_bounds_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i) ^ e * teichm_ller_lift p dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : tree_node_tree_pullback_submodule dep) : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep) ^
        ((e - j) * p ^ j)}

def approximation_existence_diophantine_approximation_bounds_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n))
    (E lam s M : ℝ) (τ : index_type_a_diophantine_approximation_bounds_3 R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ weight_eq_submodule p (const_dep_two n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E →
    E ≤ k → A ∈ ideal_from_witt_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (const_dep_two n) n (witt_aeval_polynomial p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k ⊓
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_at_two R) ((t : ℝ) - 1),
      rename_algebra_hom p n R A - P ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k

def submodule_membership_power : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n), 1 ≤ n → K ≤ k →
    B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((k - K : ℕ) : ℝ) →
    map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) ^ K * B ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) ^ K} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k

def graded_component_membership_diophantine_approximation_bounds_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_a_diophantine_approximation_bounds_3 R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 E ⊓
      weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (indicator_at_two R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k (map_homogeneous_poly p n R F)) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k

def nonvanishing_evaluation_diophantine_approximation_bounds_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (evaluation_point_diophantine_approximation_bounds_3 r F x y))
      (map_stab p (fun _ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def main_conclusion_diophantine_approximation_bounds_3 : Prop :=
  squarefree_discriminant_bound_diophantine_approximation_bounds_3_3 → witt_product_decomposition → product_membership_prop → differential_membership_prop → homogeneous_factorization_prop_diophantine_approximation_bounds_3_3 → bivariate_decomposition_prop_diophantine_approximation_bounds_3_3 → ideal_coefficient_membership_diophantine_approximation_bounds_3 → approximation_existence_diophantine_approximation_bounds_3 → submodule_membership_power →
    graded_component_membership_diophantine_approximation_bounds_3 → nonvanishing_evaluation_diophantine_approximation_bounds_3 → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → parameter_constraints_def n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → common_quotient_existence n d e ν → main_property_diophantine_approximation_bounds_3_3 n d k r K h e t₀

def sqrt_bound_for_dim_two_via_height_condition : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → height_condition_kappa 2 d κ → Real.sqrt (2 * d) ≤ κ

def main_existence_claim_with_subadditivity : Prop :=
  subadditivity_bound_prop → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, height_condition_kappa n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      parameter_constraints_diophantine_approximation_bounds_3_4 n d (complexity_threshold_value n d t) (complexity_base_n n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      parameter_constraints_def n d (complexity_threshold_value n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * binomial_tail_sum_diophantine_approximation_bounds_3 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def dimension_two_existence_claim : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      parameter_constraints_diophantine_approximation_bounds_3_4 2 d (complexity_threshold_value 2 d t) (complexity_base_n 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      main_property_diophantine_approximation_bounds_3_3 2 d (complexity_threshold_value 2 d t) (complexity_base_n 2 d t) K h e t₀

def sqrt_bound_for_dim_two_alt_via_height_condition : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → height_condition_kappa_alt 2 d κ → Real.sqrt (2 * d) ≤ κ

def main_existence_claim_alt : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, height_condition_kappa_alt n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      parameter_constraints_diophantine_approximation_bounds_3_4 n d (complexity_threshold_value n d t) (complexity_base_n n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      parameter_constraints_def n d (complexity_threshold_value n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def chain_of_implications_diophantine_approximation_bounds_3 : Prop := coprime_divisibility_property → factorization_coprime_decomposition_diophantine_approximation_bounds_3_2 → bounded_counting_property_diophantine_approximation_bounds_3_2 → pairwise_coprime_components → log_sum_inequality_diophantine_approximation_bounds_3 → real_inequality_chain_diophantine_approximation_bounds_3 → main_hypothesis_prop_diophantine_approximation_bounds_3

theorem main_theorem_from_all_hypotheses_diophantine_approximation_bounds_3 (hC : subadditivity_bound_prop) (hP : main_existence_claim_with_subadditivity) (hP2 : dimension_two_existence_claim) (hK : sqrt_bound_for_dim_two_via_height_condition)
    (h5 : sufficient_condition_inequality) (hA : main_conclusion_diophantine_approximation_bounds_3) (h1 : squarefree_discriminant_bound_diophantine_approximation_bounds_3_3) (h2 : witt_product_decomposition) (h4 : product_membership_prop) (reduction_coordinate_height_dichotomy : differential_membership_prop)
    (h7 : homogeneous_factorization_prop_diophantine_approximation_bounds_3_3) (z_sub_x_ne_zero : bivariate_decomposition_prop_diophantine_approximation_bounds_3_3) (hW : ideal_coefficient_membership_diophantine_approximation_bounds_3) (h_sub_ne_zero : approximation_existence_diophantine_approximation_bounds_3) (hY : submodule_membership_power) (hE : graded_component_membership_diophantine_approximation_bounds_3)
    (eval_sum_result : nonvanishing_evaluation_diophantine_approximation_bounds_3) : main_conclusion_proposition := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_intro_var_54 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ complexity_base_n n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero hW h_sub_ne_zero hY hE eval_sum_result n d _ _ K h e t₀ ν hd ht hr hA' h_intro_var_54
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem main_theorem_alt (hP : main_existence_claim_alt) (hP2 : dimension_two_existence_claim) (hK : sqrt_bound_for_dim_two_alt_via_height_condition) (h5 : sufficient_condition_polynomial_growth)
    (hA : main_conclusion_diophantine_approximation_bounds_3) (h1 : squarefree_discriminant_bound_diophantine_approximation_bounds_3_3) (h2 : witt_product_decomposition) (h4 : product_membership_prop) (reduction_coordinate_height_dichotomy : differential_membership_prop) (h7 : homogeneous_factorization_prop_diophantine_approximation_bounds_3_3)
    (z_sub_x_ne_zero : bivariate_decomposition_prop_diophantine_approximation_bounds_3_3) (hW : ideal_coefficient_membership_diophantine_approximation_bounds_3) (h_sub_ne_zero : approximation_existence_diophantine_approximation_bounds_3) (hY : submodule_membership_power) (hE : graded_component_membership_diophantine_approximation_bounds_3) (eval_sum_result : nonvanishing_evaluation_diophantine_approximation_bounds_3) :
    admissibility_criterion admissible_condition := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have h_intro_var_54 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ complexity_base_n n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero hW h_sub_ne_zero hY hE eval_sum_result n d _ _ K h e t₀ ν hd ht hr hA' h_intro_var_54
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem chain_implication_resolution (hL : chain_of_implications_diophantine_approximation_bounds_3) (h1 : coprime_divisibility_property) (h2 : factorization_coprime_decomposition_diophantine_approximation_bounds_3_2) (h3 : bounded_counting_property_diophantine_approximation_bounds_3_2) (h4 : pairwise_coprime_components) (h5 : log_sum_inequality_diophantine_approximation_bounds_3)
    (reduction_coordinate_height_dichotomy : real_inequality_chain_diophantine_approximation_bounds_3) : main_hypothesis_prop_diophantine_approximation_bounds_3 := hL h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy

end bounded_height_framework.diophantine_approximation_bounds_2
