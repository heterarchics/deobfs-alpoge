import Proofs.frobenius_height_bounds

noncomputable section

namespace multivariate_polynomial_homogeneous.number_field_height_closure

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem valuation_module_monotone_in_gamma {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem one_in_valuation_module_nonneg {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  refine valuation_module_monotone_in_gamma h ?_
  simpa using pow_mem_valuation_set_graded_ideal_witt_constructions_2 (p := p) (ω := ω) (γ := 0) (Q := (0 : computable_with_exp_bound K dep)) (zero_mem _) 0

private theorem submodule_product_monotone_valuation_set_filtration_properties {M M' N N' : Submodule K (computable_with_exp_bound K dep)} (hM : M ≤ M') (hN : N ≤ N')
    {x : computable_with_exp_bound K dep} (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

private theorem valuation_module_product_subadditive {ω : ι → ℝ} (γ γ' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_valuation_set_graded_ideal_witt_constructions_2 hQ hR

theorem submodule_times_valuation_module_additive {ω : ι → ℝ} {M : Submodule K (computable_with_exp_bound K dep)} {s t : ℝ} {x y : computable_with_exp_bound K dep}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t) :
    x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (s + t) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (valuation_module_product_subadditive s t) h

theorem submodule_valuation_module_monotone {ω : ι → ℝ} {M M' : Submodule K (computable_with_exp_bound K dep)} {s s' : ℝ} {x : computable_with_exp_bound K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) : x ∈ M' * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s' :=
  mul_le_mul' hM (valuation_module_monotone_in_gamma hs) hx

theorem submodule_in_valuation_module_nonneg {ω : ι → ℝ} {M : Submodule K (computable_with_exp_bound K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : computable_with_exp_bound K dep} (hx : x ∈ M) : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s := by
  simpa using Submodule.mul_mem_mul hx (one_in_valuation_module_nonneg (p := p) (ω := ω) hs)

omit [Fact p.Prime] in
theorem valuation_module_in_span_join {ω : ι → ℝ} (S S' : Submodule K (computable_with_exp_bound K dep)) {s : ℝ} {x : computable_with_exp_bound K dep}
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) :
    x ∈ (Submodule.span K {(1 : computable_with_exp_bound K dep)} ⊔ S ⊔ S') * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s := by
  have h1 : (1 : computable_with_exp_bound K dep) ∈ Submodule.span K {(1 : computable_with_exp_bound K dep)} ⊔ S ⊔ S' :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self 1))
  simpa using Submodule.mul_mem_mul h1 hx

private theorem element_in_span_join_valuation_module {N M : Submodule K (computable_with_exp_bound K dep)} (hNM : N ≤ M)
    {v a g Y : computable_with_exp_bound K dep} {k q s b : ℝ} (boolean_component_weight : v - (1 + a * g) ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k)
    (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1) (hY : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 q) (h_fiberwise_renaming : g * Y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s)
    (hq : q ≤ b) (hs : s + 1 ≤ b) (nat_degree_le_k : k + q ≤ b) :
    Y ∈ (Submodule.span K {v} ⊔ M) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b := by
  rw [show Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y by ring]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_left (valuation_module_monotone_in_gamma hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact submodule_valuation_module_monotone le_sup_right hs (submodule_times_valuation_module_additive h_fiberwise_renaming ha)
  · exact submodule_valuation_module_monotone (hNM.trans le_sup_right) nat_degree_le_k (submodule_times_valuation_module_additive boolean_component_weight hY)

end

theorem null_space_step_induction {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : witt_vector_family p κ (computable_with_exp_bound K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n}
    {j : ℕ} {x : computable_with_exp_bound K fun _ : ι => n} (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r ⊔ bounded_height_framework.null p K n k r τ γ U
        j) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    x ∈ bounded_height_framework.null p K n k r τ γ U (j + 1) := by
  rw [bounded_height_framework.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem weight_monotone_in_index {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k') (r : witt_vector_family p κ (computable_with_exp_bound K
        fun _ : ι => n)) : bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r ≤ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (valuation_module_monotone_in_gamma (Nat.cast_le.2 hk)))

theorem nullstellensatz_membership_result : nullstellensatz_membership_prop := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ boolean_component_weight ha hg ht hw _ hℓ mem_weight_submodule h_coset_not_subset h_form hX hgh h_final_2
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := weight_monotone_in_index (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_submodule_closed : ∀ Y, Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 0) →
      g * Y ∈ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → Y ∈ bounded_height_framework.null p K n k' r τ γ (conditional_option_eval v
          u) 1 := by
    intro Y hY hyp_cond h_fiberwise_renaming
    refine null_space_step_induction (j := 0) (valuation_module_monotone_in_gamma (by linarith) hY) hyp_cond ?_
    rintro (_ | _)
    · refine submodule_valuation_module_monotone (sup_le (le_sup_left.trans le_sup_left)
        (hN.trans (le_sup_right.trans le_sup_left))) le_rfl ?_
      exact element_in_span_join_valuation_module le_rfl boolean_component_weight ha hY h_fiberwise_renaming (by linarith) (by linarith)
        (by linarith)
    · exact valuation_module_in_span_join _ _ (valuation_module_monotone_in_gamma (by linarith) hY)
  have h_card_le : 𝒳 ≤ bounded_height_framework.null p K n k' r τ γ (conditional_option_eval v u) 2 := by
    intro X h_x
    refine null_space_step_induction (j := 1) (valuation_module_monotone_in_gamma (by linarith) (h_coset_not_subset h_x)) (h_form h_x) ?_
    rintro (_ | f)
    · exact valuation_module_in_span_join _ _ (valuation_module_monotone_in_gamma (by linarith) (h_coset_not_subset h_x))
    obtain ⟨B, hB, hY, hyp_cond, h_fiberwise_renaming⟩ := hX f X h_x
    rw [show X = u f * B + (X - u f * B) by ring]
    refine add_mem ?_ (submodule_valuation_module_monotone le_sup_right le_rfl
      (submodule_in_valuation_module_nonneg (by linarith) (h_submodule_closed _ hY hyp_cond h_fiberwise_renaming)))
    exact submodule_product_monotone_valuation_set_filtration_properties (le_sup_left.trans le_sup_left) (valuation_module_monotone_in_gamma (by linarith))
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
  refine null_space_step_induction (j := 2) (valuation_module_monotone_in_gamma (by linarith) hℓ) mem_weight_submodule ?_
  rintro (_ | _)
  · have h_g_mul_l_mem : g * ℓ ∈ (𝒳 ⊔ bounded_height_framework.evaluation_submodule_bounded_height_framework p K n k r ⊔ Submodule.span K {v}) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k +
      1) := by
      rw [show g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g by ring]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact submodule_valuation_module_monotone le_sup_left le_rfl (submodule_times_valuation_module_additive hgh ht)
      · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hg hw))
      · exact submodule_valuation_module_monotone (le_sup_right.trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_final_2 hg)
    refine submodule_valuation_module_monotone ?_ le_rfl (element_in_span_join_valuation_module
      (le_sup_right.trans le_sup_left) boolean_component_weight ha hℓ h_g_mul_l_mem (by linarith) (by linarith) (by linarith))
    exact sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le (h_card_le.trans le_sup_right)
      (hN.trans (le_sup_right.trans le_sup_left))) (le_sup_left.trans le_sup_left))
  · exact valuation_module_in_span_join _ _ (valuation_module_monotone_in_gamma (by linarith) hℓ)

end multivariate_polynomial_homogeneous.number_field_height_closure
