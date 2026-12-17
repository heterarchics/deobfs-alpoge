import Proofs.diophantine_weight_bounds
import Proofs.diophantine_approx_construction

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def recursive_polynomial_evaluation_diophantine_approximation_construction (u : ℤ) (c : partition_block dep → ℕ) (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) :
    extended_index_type_diophantine_approximation_construction K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (index_split_def K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def single_step_update_diophantine_approximation_construction (u : ℤ) (β : partition_block dep) (i : ℕ) (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) :
    extended_index_type_diophantine_approximation_construction K dep → ℤ :=
  Function.update v (index_split_def K dep β (i + 1)) (v (index_split_def K dep β (i + 1)) + u * v (index_split_def K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem recursive_eval_zero_is_identity (u : ℤ) : recursive_polynomial_evaluation_diophantine_approximation_construction K dep u 0 = id := by
  funext v x
  cases x <;> simp [recursive_polynomial_evaluation_diophantine_approximation_construction]

omit [Fintype ι] [DecidableEq ι] in
private theorem recursive_eval_equals (u : ℤ) :
    recursive_polynomial_evaluation_diophantine_approximation_construction K dep u (fun β => degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) = g_interpolation_def K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem index_shift_formula_diophantine_approximation_construction (β : partition_block dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    index_split_def K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  successor_of_element_inl (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem recursive_eval_sum_formula (u : ℤ) (c : partition_block dep → ℕ) (v : extended_index_type_diophantine_approximation_construction K dep → ℤ)
    (β : partition_block dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    recursive_polynomial_evaluation_diophantine_approximation_construction K dep u c v (index_split_def K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (index_split_def K dep β k) := by
  cases i with
  | zero => simp [recursive_polynomial_evaluation_diophantine_approximation_construction, index_split_def]
  | succ j =>
    rw [index_shift_formula_diophantine_approximation_construction β (by omega)]
    simp [recursive_polynomial_evaluation_diophantine_approximation_construction, hi]

omit [Fintype ι] in
private theorem recursive_eval_increment_decomposition (u : ℤ) (c : partition_block dep → ℕ) (β : partition_block dep)
    (hc : c β < K.Q ^ 13 + 1) :
    recursive_polynomial_evaluation_diophantine_approximation_construction K dep u (c + Pi.single β 1) =
      single_step_update_diophantine_approximation_construction K dep u β (c β) ∘ recursive_polynomial_evaluation_diophantine_approximation_construction K dep u c := by
  funext v x
  have hr := index_shift_formula_diophantine_approximation_construction (K := K) β hc
  simp only [Function.comp_apply, single_step_update_diophantine_approximation_construction]
  by_cases hx : x = index_split_def K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, recursive_eval_sum_formula u c v β le_rfl hc.le, hr]
    simp only [recursive_polynomial_evaluation_diophantine_approximation_construction, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have h_nilpotent_2 : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : partition_block dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have kernel_nonzero : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [recursive_polynomial_evaluation_diophantine_approximation_construction, h_nilpotent_2]
    · rfl

private theorem locality_bound_under_recursive_eval (hs : valid_dependency_structure K dep τ) {q : Nat.Primes}
    {Z : extended_index_type_diophantine_approximation_construction K dep → integer_field_index} {pt : A.X q} {u : ℤ} {p δ : ℝ} (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (reduce_polynomial_identity_to_S : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) →
      approximation_existence_diophantine_approximation_construction Z pt (single_step_update_diophantine_approximation_construction K dep u β i) p δ) (N : ℕ) :
    ∀ c : partition_block dep → ℕ, (∀ β, c β ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) → ∑ β, c β = N →
      approximation_existence_diophantine_approximation_construction Z pt (recursive_polynomial_evaluation_diophantine_approximation_construction K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [recursive_eval_zero_is_identity] using base_case_diophantine_approximation_construction
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! cubic_diophantine_bound_for_helper_fn
      simp [cubic_diophantine_bound_for_helper_fn] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_sum_eq_n : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have h_threshold_bound : ∀ β', c₀ β' ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (weight_two_sided_bounds hs (G.partition_block.fst_2 β)).2.1
      omega
    have alg_hom_result := (ih c₀ h_threshold_bound h_sum_eq_n).comp morphism_evaluation_at_points (reduce_polynomial_identity_to_S β (c₀ β) htop)
    rw [← recursive_eval_increment_decomposition u c₀ β hQ, ← hsplit] at alg_hom_result
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem global_locality_bound (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) {q : Nat.Primes}
    {Z : extended_index_type_diophantine_approximation_construction K dep → integer_field_index} {pt : A.X q} {u : ℤ} {p δ : ℝ} (morphism_evaluation_at_points : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (reduce_polynomial_identity_to_S : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) → approximation_existence_diophantine_approximation_construction Z pt
      (fun v => Function.update v (index_split_def K dep β (i + 1))
        (v (index_split_def K dep β (i + 1)) + u * v (index_split_def K dep β i))) p δ) :
    approximation_existence_diophantine_approximation_construction Z pt (g_interpolation_def K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : partition_block dep, degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) ≤ K.Q ^ 15 :=
    calc ∑ β : partition_block dep, degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) ≤ ∑ _β : partition_block dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (weight_two_sided_bounds hs _).2.1
      _ = Fintype.card (index_type_with_power K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (card_bound_Q15 h hs).2.1
  have hN' : ((∑ β : partition_block dep, degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have alg_hom_result := locality_bound_under_recursive_eval hs morphism_evaluation_at_points reduce_polynomial_identity_to_S _ _ (fun _ => le_rfl) rfl
  rw [recursive_eval_equals] at alg_hom_result
  exact alg_hom_result.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end multivariate_polynomial_homogeneous.scale_params
