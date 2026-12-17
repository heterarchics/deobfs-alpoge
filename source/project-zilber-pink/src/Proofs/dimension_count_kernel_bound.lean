import Proofs.bounded_field_degree
import Proofs.power_growth_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
open Matrix MvPowerSeries filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition filtration_structure_module_map_teichmuller_2.p_adic_quotient_completion
open W (bounded_integral_element_conjecture_hypothesis_coercions)
open W.matrix_determinant_and_nullspace (mono integrable_zero_2 one_2 mul prop_to_sign height_prod_le linear_combination_of_evaluations null_space_span_bound_bounded_integral_element one_point_case_split_teichmuller_lift_aggregation)
open fast_growing_bounds_algebraic (A growth_param_conditions)
open fast_growing_bounds_algebraic.bounded_field_degree_framework (coeff_bound_for_M1_M2 A_doubling_in_k A_monotone_in_k_bounded_field_degree_framework rational_num_bound bound_a_pow_c bound_chain_for trace_nilpotency_bound)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def element_p_is_regular : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def extended_dimension_count : ℕ := Fintype.card (Option α) * (element_p_is_regular ρ (Option α) β + Fintype.card (Option α))
theorem existence_bounded_projection_matrix : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, bounded_rational_scaling B (M i j)) → (∀ i j, bounded_rational_scaling B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, bounded_integral_element_conjecture_hypothesis_coercions (element_p_is_regular ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [element_p_is_regular]
  set r := Fintype.card ρ with hr
  intro B M M' germ_valuation_axioms h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', h_finrank_nonneg_2, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := null_space_span_bound_bounded_integral_element β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, h_finrank_nonneg_2, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, bounded_integral_element_conjecture_hypothesis_coercions (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v boolean_component_weight => by
    induction boolean_component_weight using Submodule.span_induction with
    | mem v boolean_component_weight => exact h v boolean_component_weight
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => integrable_zero_2⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, boolean_component_weight, e⟩ := row i
    have := linear_combination_of_evaluations (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (boolean_component_weight.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have height_zero_real : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left germ_valuation_axioms height_zero_real, mul_le_mul_of_nonneg_left germ_valuation_axioms (mul_nonneg height_zero_real height_zero_real)]
  · obtain ⟨v, boolean_component_weight, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, boolean_component_weight.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine eval_alg_hom (sp S _ (fun v boolean_component_weight => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, boolean_component_weight, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact alg_hom_def.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem solution_vector_entry_bound : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, bounded_rational_scaling B (M i j)) → (∀ i j, bounded_rational_scaling B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, bounded_rational_scaling (extended_dimension_count ρ α β * B) (x i) := by
  have h := existence_bounded_projection_matrix ρ (Option α) β
  rw [extended_dimension_count]
  generalize element_p_is_regular ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x germ_valuation_axioms a b c i
  obtain ⟨L, l1, choice_q_H_pi_bound⟩ := h B M M' germ_valuation_axioms a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := one_point_case_split_teichmuller_lift_aggregation (j := none) (null_space_span_bound_bounded_integral_element _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((choice_q_H_pi_bound _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine integral_monotone_bound ⟨_, v0, v2 none, (c v).1 ((choice_q_H_pi_bound v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have height_zero_real : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left germ_valuation_axioms (mul_nonneg height_zero_real height_zero_real)]
variable {ρ α β}
theorem dimension_count_cubic_bound {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : element_p_is_regular ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [element_p_is_regular, Fintype.card_prod]
  nlinarith
end
theorem dimension_count_bounded_by_A (s : approx_condition_A) {d R : ℕ} (b : growth_param_conditions R) (n : s.s.N ≤ R) (l : d ≤ R) :
    element_p_is_regular (is_morphism_data s d) (Fin s.s.N) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d) ≤ A 1 R ∧ extended_dimension_count (is_morphism_data s d ⊕ is_morphism_data s d) (Fin s.s.N) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, minimum_exponential_sum_implies_zero_derivative⟩ := bound_chain_for b
  have c1 : Fintype.card (cyclic_vector_property_cartan_subalgebra_spectral d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using bound_a_pow_c b (by omega) (by omega))
  have n1 := (rational_num_bound b le_rfl (show 10 ≤ R ^ 3 by have := trace_nilpotency_bound b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans minimum_exponential_sum_implies_zero_derivative)
  clear minimum_exponential_sum_implies_zero_derivative
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (is_morphism_data s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have abs_le_one_cases : Fintype.card (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have main_result_step_three : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have linear_bound_coefficient := dimension_count_cubic_bound ((Fintype.card_sum (α := is_morphism_data s d) (β := is_morphism_data s d)).trans_le (by omega)) main_result_step_three abs_le_one_cases
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((dimension_count_cubic_bound c2 (by rw [Fintype.card_option] at main_result_step_three; omega) abs_le_one_cases).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul main_result_step_three (Nat.add_le_add linear_bound_coefficient main_result_step_three)).trans (by ring_nf; omega)).trans n1⟩
theorem bounded_approximation_with_bound_bounded_approximation_and_integrality : fast_growing_bounds_algebraic.bounded_field_degree_framework.bounded_approximation_with_bound_bounded_field_degree_framework := fun s R b submatrix_2 hs => by
  have hc := fun d => coeff_bound_for_M1_M2 s d R b submatrix_2
  have hK := fun d => existence_bounded_projection_matrix (is_morphism_data s d) (Fin s.s.N) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d)
  have hK' := fun d => solution_vector_entry_bound (is_morphism_data s d ⊕ is_morphism_data s d) (Fin s.s.N) (Fin d × cyclic_vector_property_cartan_subalgebra_spectral d)
  refine ⟨A 3 R, A_monotone_in_k_bounded_field_degree_framework R (by omega), fun X Λ q W Z span_of_pair hq hW one_point_weighted_sum_probabilistic_independence_bounds h0 inj f hW' => ?_⟩
  have n1 := dimension_count_bounded_by_A s b submatrix_2.1 (d := evaluate_group_homomorphism_at_point s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans submatrix_2.1)
  have shift_two : 2 * A 1 R ≤ A 3 R := (A_doubling_in_k 1 R).trans (A_monotone_in_k_bounded_field_degree_framework R (by omega))
  have span_of_bilinear_pair : 1 ≤ X := by linarith
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [nat_poly_bound_growth_bound_predicates span_of_pair k (A 1 R), pow_le_pow_right₀ span_of_bilinear_pair h]
  have t1 := fun a c => congruence_equiv_under_gauge_transform (a := a) (c := c) hq hW (weaken_filter one_point_weighted_sum_probabilistic_independence_bounds) f
  have t2 := fun b => iff_exists_congruence (b := b) rfl one_point_weighted_sum_probabilistic_independence_bounds inj fun i => (h0 i).2
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := hc _ X W span_of_pair hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, choice_q_H_pi_bound⟩ := hK _ _ _ _ (one_le_pow₀ span_of_bilinear_pair) w_of_EE_identity w_of_WEx_identity
    refine ⟨L, fun i j => integral_of_nonneg_bound (mono (l1 i j) (extract_witness_from_existential_bounded_field_degree_framework _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← choice_q_H_pi_bound, ← cond_equiv_matrix_vec_eq, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (exists_preimage_equiv c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨integer_matrix_one, total_scale⟩ := hc _ X Z span_of_pair hZ'
  have q0 : bounded_rational_scaling (X ^ A 1 R) 0 := integral_of_nonneg_bound integrable_zero_2 (by positivity)
  refine integral_monotone_bound (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ span_of_bilinear_pair) ?_ ?_ (fun u => ?_) i) (extract_witness_from_existential_bounded_field_degree_framework _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [w_of_EE_identity _ _, q0, q0, integer_matrix_one _ _]
  · rintro (r | r) a
    exacts [w_of_WEx_identity _ _, total_scale _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← cond_equiv_matrix_vec_eq]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => vanishing_under_ideal_membership rfl one_point_weighted_sum_probabilistic_independence_bounds inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (exists_preimage_equiv c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.p_adic_quotient_completion
