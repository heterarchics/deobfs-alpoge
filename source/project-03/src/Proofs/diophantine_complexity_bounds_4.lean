module
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.diophantine_tower_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

def complexity_base_n (n d t : ℕ) : ℕ := 2 * n * (d + 1) * (t + 1)

def complexity_threshold_value (n d t : ℕ) : ℕ :=
  (complexity_base_n n d t ^ 2 + 1) * (aux_final n d t + (d + 2 * delta_n_linear_bound d t + 2) ^ 8 + 1) + 2 * complexity_base_n n d t ^ 2 + 7

def iterated_bound_from_threshold (B : ℕ → ℕ) (n d t : ℕ) : ℕ := aux_c_d (aux_j0qk (B (complexity_threshold_value n d t)) (B (complexity_threshold_value n d t)) (complexity_threshold_value n d t)) d

def auxiliary_expression_c (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  (d + 6) * (C (aux_param_d_t (d + 2) t) (d + 2) (aux_param_t t) + 8 * (d + 4) * (t + 1)) + 6 * (t + 1) * aux_param_d_t (d + 2) t

def auxiliary_expression_t (C : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ := 2 * C 2 3 (40 * t + 39) + 8 * t + 10

end bounded_height_framework.diophantine_approximation_bounds_2

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

abbrev index_type_a_diophantine_approximation_bounds_3 (R : ℕ) : Type := Fin 5 ⊕ (Fin R × Fin 2)

abbrev index_type_b_diophantine_approximation_bounds_3 (R : ℕ) : Type := Fin 2 ⊕ Fin R

abbrev index_type_diophantine_approximation_bounds_3 (R : ℕ) : Type := Fin 2 ⊕ Fin R

def embed_fin2 (R : ℕ) (i : Fin 2) : index_type_a_diophantine_approximation_bounds_3 R := Sum.inl (Fin.castSucc (Fin.castSucc (Fin.castSucc i)))

def constraint_polynomials_diophantine_approximation_bounds_3 (F : MvPolynomial (Fin 2) ℤ) (R : ℕ) : index_type_b_diophantine_approximation_bounds_3 R → MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ :=
  Sum.elim ![X (Sum.inl 2) - rename (embed_fin2 R) F, X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)]
    fun e => X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1))

def weight_polynomials (R : ℕ) : ℕ → index_type_diophantine_approximation_bounds_3 R → MvPolynomial (index_type_a_diophantine_approximation_bounds_3 R) ℤ
  | 0 => Sum.elim ![X (Sum.inl 3), 1] fun e => X (Sum.inr (e, 0))
  | _ + 1 => Sum.elim ![X (Sum.inl 0), X (Sum.inl 1)] fun _ => 1

def exponent_function_diophantine_approximation_bounds_3 (R μ K g t₀ : ℕ) : ℕ → index_type_diophantine_approximation_bounds_3 R → ℕ
  | 0 => Sum.elim ![K, 0] fun e => ((e : ℕ) - μ) * (t₀ - 2)
  | _ + 1 => Sum.elim ![g, g] fun _ => 0

def common_divisor_part (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ y.natAbs.primeFactors.filter
      (fun l => l ∣ m.natAbs ∧ y.natAbs.factorization l ≤ a₀.natAbs.factorization l),
    l ^ y.natAbs.factorization l

def coprime_part (a₀ y m : ℤ) : ℕ := y.natAbs / common_divisor_part a₀ y m

def residual_part (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ m.natAbs.primeFactors.filter (fun l => ¬ l ∣ coprime_part a₀ y m), l ^ m.natAbs.factorization l

def threshold_divisor (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r

def adjusted_exponent_diophantine_approximation_bounds_3 (r v : ℕ) : ℕ := v / threshold_divisor r v

def filtered_prime_power (r e : ℕ) (a₀ y m : ℤ) : ℕ :=
  ∏ l ∈ (residual_part a₀ y m).primeFactors.filter (fun l => adjusted_exponent_diophantine_approximation_bounds_3 r (m.natAbs.factorization l) = e),
    l ^ threshold_divisor r (m.natAbs.factorization l)

def evaluation_point_diophantine_approximation_bounds_3 (r : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) → ℤ :=
  Sum.elim ![x, y, eval_two_var F x y, coprime_part (eval_two_var F 1 0) y (eval_two_var F x y), common_divisor_part (eval_two_var F 1 0) y (eval_two_var F x y)]
    fun q => if q.2 = 0 then (filtered_prime_power r q.1 (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ)
      else eval_two_var F x y / (filtered_prime_power r q.1 (eval_two_var F 1 0) y (eval_two_var F x y) : ℤ) ^ (q.1 : ℕ)

def nonvanishing_condition_diophantine_approximation_bounds_3_3 (p : ℕ) [Fact p.Prime] (n k R K h t₀ : ℕ) (F : MvPolynomial (Fin 2) ℤ) (z : index_type_a_diophantine_approximation_bounds_3 R → ℤ)
    (τ : index_type_a_diophantine_approximation_bounds_3 R → ℝ) (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n k
      (fun j => aeval (teichm_ller_lift p (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (constraint_polynomials_diophantine_approximation_bounds_3 F R j)) τ (gamma_sequence γ₀ γ₁)
      (fun j f => map_stab p _ _ (MvPolynomial.map (Int.castRingHom _) (weight_polynomials R j f)) ^
        exponent_function_diophantine_approximation_bounds_3 R (n - 1) K (3 * h) t₀ j f) 2,
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : index_type_a_diophantine_approximation_bounds_3 R => n) (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0

def main_property_diophantine_approximation_bounds_3_3 (n d k r K h e t₀ : ℕ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → eval_two_var F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ negation_vector D ≤ k * (1 + Real.log (continuity_law_structure F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → eval_two_var F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * eval_two_var F x y * D →
  ∀ (lam s M : ℝ) (τ : index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1) → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ M → M ≤ d * (1 + s) →
    (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam → τ (Sum.inl 2) ≤ M * lam →
    nonvanishing_condition_diophantine_approximation_bounds_3_3 p n k (r ^ 2 + 1) K h t₀ F (evaluation_point_diophantine_approximation_bounds_3 r F x y) τ
      (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - M))) (lam * (4 * h * (1 + s)))

def parameter_constraints_diophantine_approximation_bounds_3_4 (n d k r K h e t₀ : ℕ) (κ β : ℝ) : Prop :=
  1 ≤ h ∧ 3 ≤ t₀ ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    2 * r ^ 2 + 7 ≤ k ∧ (r ^ 2 + 1) * (K + e) ≤ k ∧ d * (t₀ - 1) ≤ K + e ∧ 2 ≤ r ∧ 0 < β ∧
    2 * n * (d + 1) ≤ β * r ∧ 0 ≤ κ ∧ (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2)

def admissibility_criterion (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ, parameter_constraints_diophantine_approximation_bounds_3_4 n d (complexity_threshold_value n d t) (complexity_base_n n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      main_property_diophantine_approximation_bounds_3_3 n d (complexity_threshold_value n d t) (complexity_base_n n d t) K h e t₀

def main_conclusion_proposition : Prop := admissibility_criterion good_kappa_condition_disjunction

def log_bound_condition_diophantine_approximation_bounds_3 (n d : ℕ) (κ β C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → eval_two_var F x y ≠ 0 →
    C * (1 + Real.log (continuity_law_structure F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ - 2 * β) * Real.log (min x y : ℝ) < defect_sum (n - 1) (eval_two_var F x y)

def main_hypothesis_prop_diophantine_approximation_bounds_3 : Prop :=
  ∀ (n d k r K h e t₀ J₀ Q : ℕ) (κ β : ℝ), 3 ≤ d → parameter_constraints_diophantine_approximation_bounds_3_4 n d k r K h e t₀ (κ + β) β →
    main_property_diophantine_approximation_bounds_3_3 n d k r K h e t₀ →
    witt_vector_submodule_bounds (index_type_a_diophantine_approximation_bounds_3 (r ^ 2 + 1)) (index_type_b_diophantine_approximation_bounds_3 (r ^ 2 + 1)) (index_type_diophantine_approximation_bounds_3 (r ^ 2 + 1)) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → eval_two_var F 1 0 ≠ 0 → log_bound_condition_diophantine_approximation_bounds_3 n d κ β (aux_j0qk J₀ Q k) F

def constant_upgrade_prop : Prop :=
  ∀ (n d C : ℕ) (κ β : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → eval_two_var F 1 0 ≠ 0 → log_bound_condition_diophantine_approximation_bounds_3 n d κ β C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, height_bound_framework d F → diophantine_approximation_bound_diophantine_approximation_bounds_3_4 n d κ β (aux_c_d C d) F

def admissibility_implies_coverage_diophantine_approximation_bounds_3_2 : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), bound_property_diophantine_approximation_bounds_3_2 adm C → bound_property_diophantine_approximation_bounds_3_3 adm C

def coverage_implies_main : Prop :=
  ∀ (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ), bound_property_diophantine_approximation_bounds_3_3 adm C → bound_property_diophantine_approximation_bounds_3_4 adm C

def specific_admissibility_coverage : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, bound_property_diophantine_approximation_bounds_3_3 admissible_condition C → computable_irrationality_measure (auxiliary_expression_c C)

def specific_admissibility_main : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, bound_property_diophantine_approximation_bounds_3_2 admissible_condition C → computable_abc_bound (auxiliary_expression_t C)

def combined_admissibility_conjunction : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, bound_property_diophantine_approximation_bounds_3_2 admissible_condition C → bound_property_diophantine_approximation_bounds_3_3 admissible_condition C →
  specialized_bound_diophantine_approximation_bounds_3_2 aux_param_d_t (fun d t => C (aux_param_d_t d t) d (aux_param_t t)) ∧ specialized_bound_diophantine_approximation_bounds_3_3 aux_param_d_t (fun d t => C (aux_param_d_t d t) d (aux_param_t t))

def specific_implies_conclusion_2 : Prop := ∀ (n d : ℕ) (κ : ℝ), admissible_condition n d κ → good_kappa_condition_disjunction n d κ

end bounded_height_framework.diophantine_approximation_bounds_2
