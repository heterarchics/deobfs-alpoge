import Proofs.filtration_product_map
import Proofs.witt_vector_poly_bounds
import Proofs.weighted_poly_membership

section

noncomputable section

namespace multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds

open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial multivariate_polynomial_homogeneous.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem null_step_one {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} {x : computable_with_exp_bound K fun _ : ι => n}
    (h₁ : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) (h₂ : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rel ⊔
      bounded_height_framework.null p K n k rel τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem null_induction {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d ceil_t_pow : ℕ} {rel : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n} (F : ℕ → computable_with_exp_bound K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * ceil_t_pow ≤ k)
    (h₀ : F 0 ∈ (bounded_height_framework.null p K n k rel τ γ U 1 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rel) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ))
    (reduce_polynomial_identity_to_S : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k
        rel ⊔
      Submodule.span K {F j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ))
    (total_coeff_degree : ∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ bounded_height_framework.null p K n k rel τ γ U (d + 1) := by
  have degree_le_x : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k : ℝ) :=
    ball_monotone_inclusion (by exact_mod_cast (by omega : ceil_t_pow ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ bounded_height_framework.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ h_j_def
    obtain ⟨q1_nat_degree, h_total_degree⟩ := total_coeff_degree (j + 1) (by omega) h_j_def
    refine null_step_one q1_nat_degree h_total_degree fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rel ⊔
      bounded_height_framework.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ) ≤ S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ)
            ≤ (bounded_height_framework.null p K n k rel τ γ U 1 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rel) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ) *
                weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (bounded_height_framework.null p K n k rel τ γ U 1 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rel) *
                (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ)) := mul_assoc _ _ _
          _ ≤ S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((ideal_mul_le_add _ _).trans (ball_monotone_inclusion (by exact_mod_cast (by omega : ceil_t_pow + ceil_t_pow ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) degree_le_x
    have hle : (Submodule.span K {U (j + 1) f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k rel ⊔ Submodule.span K {F
        j}) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (ceil_t_pow : ℝ) ≤ S * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left degree_le_x) hF
    exact hle (reduce_polynomial_identity_to_S j (by omega) f)

theorem null_space_specialized_membership (p : ℕ) [Fact p.Prime] (d r m k ceil_t_pow : ℕ) (τ : bounded_height_framework.height_bound_monomial_system.index_type_convenience r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (constant_dim_product_value d r m)) (hd : 1 ≤ d) (hk : 2 * ceil_t_pow ≤ k)
    (h₀ : F 0 ∈ (bounded_height_framework.height_bound_monomial_system.null_submodule_family p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ γ g 1 ⊔ submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m
        k) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (ceil_t_pow : ℝ))
    (reduce_polynomial_identity_to_S : ∀ j < d, F (j + 1) ∈
      (Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {(∏ i, map_stab p (constant_dim_product_value d r m) _ (X (bounded_height_framework.height_bound_monomial_system.index_type_convenience.c, i))) ^ g
          (j + 1)} ⊔
          submodule_from_eval_product_at_k p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k ⊔ Submodule.span (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {F j}) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (ceil_t_pow : ℝ))
    (total_coeff_degree : ∀ j, 1 ≤ j → j ≤ d → F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ 1 (k : ℝ) ∧
      F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_dim_product_value d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ bounded_height_framework.height_bound_monomial_system.null_submodule_family p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k τ γ g (d + 1) :=
  null_induction F hd hk h₀ (fun j hj _ => reduce_polynomial_identity_to_S j hj) total_coeff_degree

theorem combine_conjectures_to_existence : bounded_height_framework.height_bound_monomial_system.main_theorem_statement_height_bound_monomial_system_2 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := bound_triple_inequality_witt_vector_polynomial_bounds_2 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_analytic_at_4⟩ := hC p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (r ^ 2) (by omega) (by omega)
  refine ⟨delta_plus_sum_excluding d κ δ, alias_exponent_function d κ, ?_⟩
  rw [← iterated_poly_at_full_depth (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r κ δ h]
  exact null_space_specialized_membership p d r m k (bounded_height_framework.height_bound_monomial_system.threshold_k d r s l m κ / 2) τ (bounded_height_framework.height_bound_monomial_system.indicator_nnreal_module_map_teichmuller d r s l m κ τ)
      (bounded_height_framework.height_bound_monomial_system.degree_sequence d s l m κ)
    (fun j => map_stab p (constant_dim_product_value d r m) _ (split_product_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r h κ δ j)) hd (by omega)
    (homogeneous_poly_filtration_membership s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_analytic_at_4 τ hτ)
    (fun j hj => main_submodule_membership s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := main_weighted_membership_conjunction s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨ball_monotonicity hF.1 (by exact_mod_cast hk), hF.2⟩

end multivariate_polynomial_homogeneous.witt_vector_polynomial_bounds
