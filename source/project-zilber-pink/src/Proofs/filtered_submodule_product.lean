module
public import Proofs.diophantine_approximation_7

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem filter_monotone_in_gamma {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem one_in_filtered_module_at_zero {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ := by
  have h0 : (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
    simpa using mem_set_mul_pow_grade (p := p) (ω := ω) (γ := 0) (Q := (0 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (zero_mem _) 0
  exact filter_monotone_in_gamma h h0

theorem submodule_product_monotone_valuation_set_filtration_properties {M M' N N' : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem filtered_module_submultiplicative {ω : ι → ℝ} (γ γ' : ℝ) :
    weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mem_set_mul_add_grade hQ hR

theorem submodule_valuation_mul {ω : ι → ℝ} {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {s t : ℝ} {x y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω t) : x * y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact submodule_product_monotone_valuation_set_filtration_properties le_rfl (filtered_module_submultiplicative s t) this

theorem mixed_submodule_monotone {ω : ι → ℝ} {M M' : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {s s' : ℝ} {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) : x ∈ M' * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s' :=
  submodule_product_monotone_valuation_set_filtration_properties hM (filter_monotone_in_gamma hs) hx

theorem submodule_in_filtered_product_nonneg {ω : ι → ℝ} {M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} {s : ℝ} (hs : 0 ≤ s) {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hx : x ∈ M) : x ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_in_filtered_module_at_zero (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem filtered_element_in_span_join_product {ω : ι → ℝ} (S S' : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) {s : ℝ} {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s) : x ∈ (Submodule.span K {(1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} ⊔ S ⊔ S') * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)))) hx
  rwa [one_mul] at h

theorem filtration_element_transfer {N M : Submodule K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)} (hNM : N ≤ M) {v a g Y : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    {k q s b : ℝ} (boolean_component_weight : v - (1 + a * g) ∈ N * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 k) (ha : a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hY : Y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 q) (h_fiberwise_renaming : g * Y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (nat_degree_le_k : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_left (filter_monotone_in_gamma hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mixed_submodule_monotone le_sup_right hs (submodule_valuation_mul h_fiberwise_renaming ha)
  · exact mixed_submodule_monotone (hNM.trans le_sup_right) nat_degree_le_k (submodule_valuation_mul boolean_component_weight hY)
end

section card_bound_option
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem recursive_op_at_zero_none_equals_v : card_bound_option v u 0 none = v := rfl
theorem recursive_op_at_zero_some_equals_one : card_bound_option v u 0 (some f) = 1 := rfl
theorem recursive_op_at_one_none_equals_one : card_bound_option v u 1 none = 1 := rfl
theorem recursive_op_at_one_some_equals_u_f : card_bound_option v u 1 (some f) = u f := rfl
theorem eval_step_none_eq_self : card_bound_option v u 2 none = v := rfl
theorem eval_step_some_eq_one : card_bound_option v u 2 (some f) = 1 := rfl
end card_bound_option

theorem nullspace_membership_step {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n} {j : ℕ}
    {x : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n} (h1 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) (h2 : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ evaluation_submodule_bounded_height_framework p K n k r ⊔ null p K n k r τ γ U j) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem witt_poly_trunc_monotone_in_level {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : triplet_structure p κ (main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => n)) : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (filter_monotone_in_gamma (Nat.cast_le.2 hk)))

theorem null_membership_proposition_holds : null_membership_proposition := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ boolean_component_weight ha hg ht hw _ hℓ mem_weight_submodule h_coset_not_subset h_form hX hgh h_final_6
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := witt_poly_trunc_monotone_in_level (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have h_submodule_closed : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k, X - u f * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
      X - u f * B ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ 0) → g * (X - u f * B) ∈ evaluation_submodule_bounded_height_framework p K n k r * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (card_bound_option v u) 1 := by
    intro f X _ B _ hY hyp_cond h_fiberwise_renaming
    refine nullspace_membership_step (j := 0) (filter_monotone_in_gamma (by linarith) hY) hyp_cond ?_
    rintro (_ | f')
    · rw [recursive_op_at_zero_none_equals_v]
      have := filtration_element_transfer (b := k') le_rfl boolean_component_weight ha hY h_fiberwise_renaming (by linarith) (by linarith) (by linarith)
      exact mixed_submodule_monotone (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [recursive_op_at_zero_some_equals_one]
      exact filtered_element_in_span_join_product _ _ (filter_monotone_in_gamma (by linarith) hY)
  have h_card_le_3 : 𝒳 ≤ null p K n k' r τ γ (card_bound_option v u) 2 := by
    intro X h_x
    refine nullspace_membership_step (j := 1) (filter_monotone_in_gamma (by linarith) (h_coset_not_subset h_x)) (h_form h_x) ?_
    rintro (_ | f)
    · rw [recursive_op_at_one_none_equals_one]
      exact filtered_element_in_span_join_product _ _ (filter_monotone_in_gamma (by linarith) (h_coset_not_subset h_x))
    · obtain ⟨B, hB, hY, hyp_cond, h_fiberwise_renaming⟩ := hX f X h_x
      rw [recursive_op_at_one_some_equals_u_f]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact submodule_product_monotone_valuation_set_filtration_properties (le_sup_left.trans le_sup_left) (filter_monotone_in_gamma (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact mixed_submodule_monotone le_sup_right le_rfl
          (submodule_in_filtered_product_nonneg (by linarith) (h_submodule_closed f X h_x B hB hY hyp_cond h_fiberwise_renaming))
  refine nullspace_membership_step (j := 2) (filter_monotone_in_gamma (by linarith) hℓ) mem_weight_submodule ?_
  rintro (_ | f)
  · rw [eval_step_none_eq_self]
    have h_g_mul_l_mem : g * ℓ ∈ (𝒳 ⊔ evaluation_submodule_bounded_height_framework p K n k r ⊔ Submodule.span K {v}) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mixed_submodule_monotone le_sup_left le_rfl (submodule_valuation_mul hgh ht)
      · exact submodule_product_monotone_valuation_set_filtration_properties le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mem_set_mul_add_grade hg hw))
      · exact mixed_submodule_monotone ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul h_final_6 hg)
    have := filtration_element_transfer (b := k') (le_sup_right.trans le_sup_left) boolean_component_weight ha hℓ h_g_mul_l_mem
      (by linarith) (by linarith) (by linarith)
    refine mixed_submodule_monotone ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact h_card_le_3.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [eval_step_some_eq_one]
    exact filtered_element_in_span_join_product _ _ (filter_monotone_in_gamma (by linarith) hℓ)

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
