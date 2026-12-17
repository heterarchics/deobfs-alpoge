import Proofs.constant_shift_index

noncomputable section
namespace bounded_height_framework.A
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : tree_lift_data p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n}

theorem integral_monotone_weight_bound_inductive_estimates {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω a ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact mem_closed_sublevel_iff.2 fun x hx => (mem_closed_sublevel_iff.1 hQ x hx).trans h

theorem height_subadditivity_weight_bound_inductive_estimates {ω : ι → ℝ} {a b : ℝ} :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω a * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω b ≤
                                                          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR

theorem submodule_mul_monotone_weight_bound_inductive_estimates {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem null_space_step_j_to_j_plus_one {j : ℕ} {x : computable_with_exp_bound K fun _ : ι => n} (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U j) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k) :
    x ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
  rw [bounded_height_framework.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem null_space_inductive_chain {d ceil_t_pow : ℕ} (F : ℕ → computable_with_exp_bound K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * ceil_t_pow ≤ k)
    (h0 : F 0 ∈ (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1
        (ceil_t_pow : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔
      Submodule.span K {F j}) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ))
    (total_coeff_degree : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ bounded_height_framework.null p K n k rr τ γ U (d + 1) := by
  have degree_le_x : (ceil_t_pow : ℝ) ≤ k := by exact_mod_cast (by omega : ceil_t_pow ≤ k)
  have h2 : (ceil_t_pow : ℝ) + ceil_t_pow ≤ k := by exact_mod_cast (by omega : ceil_t_pow + ceil_t_pow ≤ k)
  have hD : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) :=
      integral_monotone_weight_bound_inductive_estimates degree_le_x
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ bounded_height_framework.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_j_def
      obtain ⟨moller_column_decomposition, modular_difference_expression_derivative⟩ := total_coeff_degree (j + 1) (by omega) h_j_def
      refine null_space_step_j_to_j_plus_one moller_column_decomposition modular_difference_expression_derivative fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : evaluation_submodule_bounded_height_framework p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : bounded_height_framework.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1)) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1
                  (ceil_t_pow : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ)
              ≤ (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) * weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1
                  (ceil_t_pow : ℝ) *
                  weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) := submodule_mul_monotone_weight_bound_inductive_estimates hs0 le_rfl
            _ = (bounded_height_framework.null p K n k rr τ γ U 1 ⊔ evaluation_submodule_bounded_height_framework p K n k rr) *
                (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) *
                  weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := submodule_mul_monotone_weight_bound_inductive_estimates (sup_le hC hB) (height_subadditivity_weight_bound_inductive_estimates.trans (integral_monotone_weight_bound_inductive_estimates h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U
                  (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact submodule_mul_monotone_weight_bound_inductive_estimates hs1 hD
      have cubic_diophantine_bound_for_helper_fn : (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ Submodule.span K {F j}) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (ceil_t_pow : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ evaluation_submodule_bounded_height_framework p K n k rr ⊔ bounded_height_framework.null p K n k rr τ γ U (j + 1)) *
            weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (submodule_mul_monotone_weight_bound_inductive_estimates hA hD) (submodule_mul_monotone_weight_bound_inductive_estimates hB hD)) hF
      exact cubic_diophantine_bound_for_helper_fn (hs j (by omega) f)
  exact key d hd le_rfl
end

end bounded_height_framework.A
