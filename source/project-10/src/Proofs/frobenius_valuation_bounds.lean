module
public import Proofs.witt_vector_polynomials_3
public import Proofs.filtered_submodule_product
public import Proofs.finsupp_weighted_map

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

namespace frobenius_iterate_valuation

section T_structure_bundle
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

def embed_index_with_zero_witness (m : ℕ) (l : ι) : tree_node_tree_pullback_submodule fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem coeff_zero_equals_X (m : ℕ) (l : ι) :
    (teichm_ller_lift p (fun _ : ι => m + 1) K l).coeff 0 = X (embed_index_with_zero_witness m l) := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, dif_pos (Nat.succ_pos m)]
  try rfl

theorem teichmuller_X_pow (m : ℕ) (l : ι) :
    map_stab p (fun _ : ι => m + 1) K (X l) = X (embed_index_with_zero_witness m l) ^ p ^ m := by
  rw [map_stab, aeval_X, coeff_zero_equals_X, Nat.add_sub_cancel]
  try rfl

theorem norm_coeff_times_frobenius_eq_one (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * monomial_weight p (embed_index_with_zero_witness m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, embed_index_with_zero_witness, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem frobenius_twist_valuation_bound (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ) (ht : 0 ≤ t₀)
    (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    map_stab p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_closed_sublevel_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := weighted_degree_support.support_of_image_bounded
    (f := fun l => (embed_index_with_zero_witness m l)) (e := fun _ => p ^ m)
    (fun l => teichmuller_X_pow m l) hb
  have hw : dual_vector_sum_formula p τ (weighted_degree_support.up (fun l => (embed_index_with_zero_witness m l))
      (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    weighted_degree_support.finsupp_weight_up (fun l => norm_coeff_times_frobenius_eq_one m τ l) a
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by
    have := le_totalDegree ha
    rw [Finsupp.sum] at this
    exact_mod_cast this
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, (a l : ℝ) * t₀ :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hτ l ((mem_vars l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ = t₀ * ∑ l ∈ a.support, (a l : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ t₀ * F.totalDegree := mul_le_mul_of_nonneg_left hle ht
end T_structure_bundle

section frobenius
variable {p : ℕ} [Fact p.Prime]

def frobenius_iterate_composed_with_constant_coeff (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem frobenius_iterate_composed_constant_coeff_eval (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    frobenius_iterate_composed_with_constant_coeff R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem eval2_commutes_with_frobenius_rename {ι γ : Type} (m : ℕ) (y : γ → ι) (P : MvPolynomial γ (WittVector p K)) :
    frobenius_iterate_composed_with_constant_coeff (computable_with_exp_bound K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) P) =
      map_stab p (fun _ : ι => m + 1) K (rename y (map (frobenius_iterate_composed_with_constant_coeff K m) P)) := by
  have h : (frobenius_iterate_composed_with_constant_coeff (computable_with_exp_bound K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) =
      (map_stab p (fun _ : ι => m + 1) K).toRingHom.comp ((rename y).toRingHom.comp (map (frobenius_iterate_composed_with_constant_coeff K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, frobenius_iterate_composed_constant_coeff_eval, WittVector.map_coeff, map_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, map_stab, aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', frobenius_iterate_composed_constant_coeff_eval, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, map_stab, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

theorem teichmuller_expansion_via_frobenius_rename {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    witt_denominator_power p K (m + 1) (β := β) den = map_stab p _ K (rename Sum.inl (map (frobenius_iterate_composed_with_constant_coeff K m) den)) := by
  rw [← eval2_commutes_with_frobenius_rename m Sum.inl den, frobenius_iterate_composed_constant_coeff_eval, witt_denominator_power, witt_eval_hom_witt_vector_polynomial_idioms, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel,
    coe_eval₂Hom]

theorem teichmuller_on_variable_eq_frobenius_variable {α β : Type} (n : ℕ) (a : α) : localized_power p K n (β := β) a = map_stab p _ K (X (.inl a)) := by
  rw [localized_power, map_stab, aeval_X]

theorem map_total_degree_leq_original_frobenius_iterate_valuation {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (P : MvPolynomial γ R) :
    (map f P).totalDegree ≤ P.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem variable_in_valuation_ball {ι : Type} (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (τ l) := by
  have h := frobenius_twist_valuation_bound (p := p) (K := K) m (X l) τ (τ l) hl (fun l' hl' => by
    rw [vars_X, Finset.mem_singleton] at hl'
    rw [hl'])
  rwa [totalDegree_X, Nat.cast_one, mul_one] at h
end frobenius


section frame_span_set
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem product_in_valuation_ring_witt_valuation_ring_filtration {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → computable_with_exp_bound K dep) (b : ι' → ℝ)
    (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b i)) : ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_in_filtered_module_at_zero le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h j (Finset.mem_insert_self j S)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem power_difference_in_ideal {M : Submodule K (computable_with_exp_bound K dep)} {x y : computable_with_exp_bound K dep} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) : x ^ E - y ^ E ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine filter_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem product_update_factorization_frobenius_iterate_valuation {ι' : Type} [Fintype ι'] [DecidableEq ι'] (g z : ι' → computable_with_exp_bound K dep) (j : ι') (y : computable_with_exp_bound K dep) :
    ∏ i, g i * Function.update z j y i = y * ∏ i, g i * Function.update z j 1 i := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have h_prod_bound : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
      ∏ i ∈ Finset.univ.erase j, g i * z i :=
    fun w => Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h_prod_bound, h_prod_bound]
  ring

theorem product_membership_with_partial_submodule_control {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (computable_with_exp_bound K dep))
    (N Z : Submodule K (computable_with_exp_bound K dep)) (g : ι' → computable_with_exp_bound K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₂)
    (morphism_evaluation_at_points : ∀ q : ι' → computable_with_exp_bound K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → computable_with_exp_bound K dep, (∀ i, z i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) → (∀ i ∈ S, z i ∈ (V i ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) →
      (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈ (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    refine submodule_in_filtered_product_nonneg (by simpa using hA) (Submodule.mem_sup_left (morphism_evaluation_at_points z fun i => hz i ?_))
    exact Finset.notMem_empty i
  | insert j S hj ih =>
    intro z hz₁ h_witness_3 hzV
    have hφ : ∏ i, g i * Function.update z j 1 i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ (fun i => g i * Function.update z j 1 i) (fun _ => c₂ + c₁) fun i _ => by
        refine mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hg i) ?_
        by_cases hij : i = j
        · subst hij
          rw [Function.update_self]
          exact one_in_filtered_module_at_zero hc₁
        · rw [Function.update_of_ne hij]
          exact hz₁ i
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rwa [add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have key : z j * ∏ i, g i * Function.update z j 1 i ∈
        (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)) := by
      refine Submodule.mul_induction_on (C := fun y => y * ∏ i, g i * Function.update z j 1 i ∈
          (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
        (h_witness_3 j (Finset.mem_insert_self j S)) (fun v boolean_component_weight b hb => ?_) (fun x y hx hy => ?_)
      · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
        have e : (v₁ + n₁) * b * ∏ i, g i * Function.update z j 1 i =
            (v₁ * ∏ i, g i * Function.update z j 1 i) * b + (n₁ * ∏ i, g i * Function.update z j 1 i) * b := by
          ring
        rw [e]
        refine add_mem ?_ ?_
        · have h1 : v₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
            rw [← product_update_factorization_frobenius_iterate_valuation]
            refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hV i hv₁
              · rw [Function.update_of_ne hij]
                exact hz₁ i
            · have hij : i ≠ j := fun h => hj (h ▸ hi)
              rw [Function.update_of_ne hij]
              exact h_witness_3 i (Finset.mem_insert_of_mem hi)
            · by_cases hij : i = j
              · subst hij
                rw [Function.update_self]
                exact hv₁
              · rw [Function.update_of_ne hij]
                exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
          refine mixed_submodule_monotone le_rfl ?_ (graded_component_product h1 hb)
          rw [hcard]
          linarith
        · have h2 : n₁ * ∏ i, g i * Function.update z j 1 i ∈
              (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
            mixed_submodule_monotone le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
          refine mixed_submodule_monotone le_rfl ?_ (graded_component_product h2 hb)
          rw [hcard]
          linarith
      · rw [add_mul]
        exact add_mem hx hy
    have e : ∏ i, g i * z i = z j * ∏ i, g i * Function.update z j 1 i := by
      rw [← product_update_factorization_frobenius_iterate_valuation, Function.update_eq_self]
    rw [e]
    exact key

theorem product_membership_uniform_submodule_bound {ι' : Type} [Fintype ι'] [DecidableEq ι'] (V : ι' → Submodule K (computable_with_exp_bound K dep))
    (N Z : Submodule K (computable_with_exp_bound K dep)) (g z : ι' → computable_with_exp_bound K dep) {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₂)
    (morphism_evaluation_at_points : ∀ q : ι' → computable_with_exp_bound K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hz₁ : ∀ i, z i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := product_membership_with_partial_submodule_control V N Z g hc hc₁ hc₂ hV hg morphism_evaluation_at_points Finset.univ z hz₁ (fun i _ => hz i)
    (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  refine mixed_submodule_monotone le_rfl (le_of_eq ?_) h
  ring
end frame_span_set


end frobenius_iterate_valuation

open frobenius_iterate_valuation in
theorem main_teachmuller_implication : main_implication_step2_proposition := by
  intro collective_hypotheses_height_bound_implications T_structure_bundle d N n k a a' κ E hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1, fun k' hk' p _ K α β σ μ _ _ _ _ _ _
    den num e u mon τ γ' t γ G hden hτ h_forall_b_y h_diag_bound => ?_⟩
  have hc : ((d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 : ℕ) : ℝ) ≤ k' :=
    Nat.cast_le.2 hk'
  push_cast at hc
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_e_eq_zero : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have transition_matrix_existence : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h_nonneg_11 : (0 : ℝ) ≤ E * N := by positivity
  have nonneg_product_6 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
  have h_nonneg_product_16 : (0 : ℝ) ≤ a' * κ := by positivity
  have hbound : ∀ x : ℝ, x ≤ 2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ →
      (d : ℝ) * x ≤ d * (2 * E * (N + 1) + a + 2 * E + 2 * k + 1 + E * N + a' * κ) + k + 1 := fun x hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx moller_character_formula]
  have from_membership : 1 ≤ k' := le_trans (Nat.le_add_left 1 _) hk'
  have degree_le_x : k ≤ k' := le_trans (by omega) hk'
  have hb := T_structure_bundle p K α β σ μ (m + 1) d k' a E den num e u mon (Nat.succ_pos m) from_membership
  have pf := fun i : Fin d => (collective_hypotheses_height_bound_implications p K (m + 1)).2.2.2.1 (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))
    fun x y hxy => Sum.inl_injective (Prod.ext_iff.1 hxy).1
  choose 𝒳 four_k_eq h_var_index height_bound_result h height_bound_with_discriminant_height_and_lattice_definitions hhom h_homomorphism using h_forall_b_y
  have h_eval_bound : ∀ i : Fin d, ∀ x ∈ evaluation_submodule_bounded_height_framework p K (m + 1) k (rel p K (m + 1) (den i) (num i)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) x ∈
        evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul] at h1
    have hdl : (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul ((hb i).2.2.2 k degree_le_x ha) (hdl hb')) h1
  have h_proj_in_span : ∀ i : Fin d, ∀ x ∈ (𝒳 i ⊔ evaluation_submodule_bounded_height_framework p K (m + 1) k (rel p K (m + 1) (den i) (num i))) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k,
      pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) x ∈
        ((𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap ⊔
          evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon)) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
    intro i x hx
    have h1 := Submodule.mem_map_of_mem
      (f := (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap) hx
    rw [Submodule.map_mul, Submodule.map_sup] at h1
    have hdl : (weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k).map
        (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := by
      rintro _ ⟨y, hy, rfl⟩
      exact (pf i).1 1 k y hy
    exact Submodule.mul_le.2 (fun _ ha _ hb' => Submodule.mul_mem_mul (sup_le_sup le_rfl ((hb i).2.2.2 k degree_le_x) ha) (hdl hb')) h1
  have h_denom_coeff : ∀ i : Fin d, denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i =
      map_stab p _ K (rename (fun l => ((.inl (.inl l) : variable_index_type_number_field_p_adic_transfer α β μ), i)) (map (frobenius_iterate_composed_with_constant_coeff K m) (den i))) := by
    intro i
    rw [← eval2_commutes_with_frobenius_rename, denominator_coefficient_power, Nat.add_sub_cancel]
    rfl
  have h_pull_exists : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))
      (witt_denominator_power p K (m + 1) (β := β) (den i)) = denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i := by
    intro i
    rw [teichmuller_expansion_via_frobenius_rename, (pf i).2.2.2.1, rename_rename, h_denom_coeff]
    rfl
  have h_pull_weight : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))
      (localized_power p K (m + 1) (β := β) u) = map_stab p _ K (X ((.inl (.inl u) : variable_index_type_number_field_p_adic_transfer α β μ), i)) := by
    intro i
    rw [teichmuller_on_variable_eq_frobenius_variable, (pf i).2.2.2.1, rename_X]
  have quadratic_form_congruence : ∀ i : Fin d, pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))
      (map_stab p _ K (rename (fun s => Sum.inl (e s)) (h i))) = renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i := by
    intro i
    rw [(pf i).2.2.2.1, rename_rename]
    rfl
  have uniform_avg_mem : ∀ l : variable_index_type_number_field_p_adic_transfer α β μ × Fin d, map_stab p (fun _ : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => m + 1) K (X l) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 1 := fun l => variable_in_valuation_ball m 1 l zero_le_one
  have hδ : ∀ i : Fin d, denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 N := by
    intro i
    rw [h_denom_coeff]
    refine filter_monotone_in_gamma ?_ (frobenius_twist_valuation_bound m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((map_total_degree_leq_original_frobenius_iterate_valuation _ _).trans (hden i))
  have hf : ∀ i : Fin d, renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 κ := by
    intro i
    refine filter_monotone_in_gamma ?_ (frobenius_twist_valuation_bound m _ 1 1 zero_le_one fun _ _ => le_rfl)
    rw [one_mul]
    exact_mod_cast (totalDegree_rename_le _ _).trans ((hhom i).totalDegree_le)
  have hcong : ∀ (i : Fin d), ∀ q ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap,
      witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q ∈
        (Submodule.span K {witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i} ⊔
          evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (2 * E * (N + 1) + a + E + k : ℝ) := by
    intro i q hq
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨B, hB, q_diagonal_mul_b⟩ := height_bound_result i Q hQ
    have bound_from_index := h_eval_bound i _ q_diagonal_mul_b
    rw [map_mul, map_pow, map_sub, map_mul, map_pow, h_pull_exists, h_pull_weight] at bound_from_index
    have hq' := (pf i).1 1 k Q (four_k_eq i hQ)
    have hB' := (pf i).1 1 k B hB
    have hg : witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N + 1 : ℝ) :=
      filter_monotone_in_gamma (by linarith) (uniform_avg_mem _)
    have h_extra_31 : witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 0 i * denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (N + 1 : ℝ) := filter_monotone_in_gamma (le_of_eq (by ring)) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (uniform_avg_mem _) (hδ i))
    have h1 := power_difference_in_ideal (by linarith) hg h_extra_31 (hb i).1 E
    have hU := (hb i).2.1
    have e1 : witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E *
          pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) Q =
        witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i *
            pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) B +
          ((witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
              (witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 0 i * denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) Q +
            denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i ^ E *
                (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) Q -
                  map_stab p _ K (X ((.inl (.inl u) : variable_index_type_number_field_p_adic_transfer α β μ), i)) ^ a *
                    pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) B) *
              witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 0 i ^ E +
            -(witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E -
                (witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 0 i * denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i) ^ E) *
              (map_stab p _ K (X ((.inl (.inl u) : variable_index_type_number_field_p_adic_transfer α β μ), i)) ^ a *
                pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) B) +
            -(witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i -
                map_stab p _ K (X ((.inl (.inl u) : variable_index_type_number_field_p_adic_transfer α β μ), i)) ^ a *
                  witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E) *
              pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i)) B) := by
      ring
    rw [AlgHom.toLinearMap_apply, e1]
    refine add_mem (mixed_submodule_monotone le_sup_left (by linarith)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hB')) (mixed_submodule_monotone le_sup_right le_rfl ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact mixed_submodule_monotone le_rfl (by linarith) (graded_component_product h1 hq')
    · exact mixed_submodule_monotone le_rfl (by linarith) (graded_component_product bound_from_index (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (uniform_avg_mem _) E))
    · exact mixed_submodule_monotone le_rfl (by linarith)
        (graded_component_product (neg_mem h1) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (uniform_avg_mem _) a) hB'))
    · exact mixed_submodule_monotone le_rfl (by linarith)
        (graded_component_product (submodule_in_filtered_product_nonneg le_rfl (neg_mem hU)) hB')
  have morphism_evaluation_at_points : ∀ q : Fin d → witt_mv_polynomial K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d), (∀ i, q i ∈ (𝒳 i).map
      (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap) →
      ∏ i, witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        module_morphism_id p K (m + 1) k' den num e u a E mon τ γ G 1 := by
    intro q hq
    have q_in_weight_submodule : ∀ i, q i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 1 k Q (four_k_eq i hQ)
    have h_eq_num : ∀ i, q i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => τ l.1) γ' := fun i => by
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      rw [← hQq]
      exact (pf i).1 _ γ' Q (h_var_index i hQ)
    have h1 : ∏ i, witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k' := by
      have := product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ (fun i => witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * 1 + k : ℝ)) fun i _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (uniform_avg_mem _) E) (q_in_weight_submodule i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact filter_monotone_in_gamma (by linarith [hbound (E * 1 + k) (by linarith)]) this
    have h2 : ∏ i, witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (fun l : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => τ l.1) (γ 0) := by
      have := product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ (fun i => witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
        (fun _ => (E * τ (.inr (.inl 1)) + γ' : ℝ)) fun i _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_valuation_ball m
          (fun l : variable_index_type_number_field_p_adic_transfer α β μ × Fin d => τ l.1) ((.inr (.inl 1) : variable_index_type_number_field_p_adic_transfer α β μ), i) (hτ _).1) E) (h_eq_num i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      refine filter_monotone_in_gamma ?_ this
      linarith [h_diag_bound, show (d : ℝ) * (E * τ (.inr (.inl 1)) + γ') = d * (γ' + E * τ (.inr (.inl 1))) by ring]
    have hZ' : ∀ q' : Fin d → witt_mv_polynomial K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d),
        (∀ i, q' i ∈ Submodule.span K {witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i}) →
        ∏ i, (fun _ => (1 : witt_mv_polynomial K (m + 1) (variable_index_type_number_field_p_adic_transfer α β μ × Fin d))) i * q' i ∈
          Submodule.span K {∏ i, witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i} := by
      intro q' hq'
      choose c hc' using fun i => Submodule.mem_span_singleton.1 (hq' i)
      refine Submodule.mem_span_singleton.2 ⟨∏ i, c i, ?_⟩
      simp only [one_mul, ← hc', smul_eq_C_mul, Finset.prod_mul_distrib, map_prod]
    have h3 := product_membership_uniform_submodule_bound (fun i => Submodule.span K {witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i})
      (evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon))
      (Submodule.span K {∏ i, witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 2 i}) (fun _ => 1)
      (fun i => witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * q i)
      (c := 2 * E * (N + 1) + a + E + k) (c₁ := E + k + 1) (c₂ := 0) (by linarith) (by linarith) le_rfl
      (fun i => (Submodule.span_singleton_le_iff_mem _ _).2 (filter_monotone_in_gamma (by linarith) (uniform_avg_mem _)))
      (fun _ => one_in_filtered_module_at_zero le_rfl) hZ' (fun i => hcong i (q i) (hq i))
      (fun i => filter_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (uniform_avg_mem _) E) (q_in_weight_submodule i)))
    simp only [one_mul, Fintype.card_fin] at h3
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩,
      (Submodule.mem_iInf _).2 fun _ => ?_⟩)
    simp only [choose_witness, ite_true, pow_one]
    exact mixed_submodule_monotone le_sup_left
      (by linarith [hbound (2 * E * (N + 1) + a + E + k + (E + k + 1) + 0) (by linarith)]) h3
  have h_submodule_bound := product_membership_uniform_submodule_bound
    (fun i => (𝒳 i).map (pull p K (m + 1) (fun l : α ⊕ β => ((.inl l : variable_index_type_number_field_p_adic_transfer α β μ), i))).toLinearMap)
    (evaluation_submodule_bounded_height_framework p K (m + 1) k' (evaluated_witt_polynomial p K (m + 1) den num e u a E mon))
    (module_morphism_id p K (m + 1) k' den num e u a E mon τ γ G 1)
    (fun i => witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E)
    (fun i => denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i ^ E *
      renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a')
    (c := k) (c₁ := E * N + a' * κ + k) (c₂ := E) transition_matrix_existence (by positivity) h_e_eq_zero
    (fun i => by
      rintro _ ⟨Q, hQ, rfl⟩
      exact filter_monotone_in_gamma (by linarith) ((pf i).1 1 k Q (four_k_eq i hQ)))
    (fun i => filter_monotone_in_gamma (le_of_eq (mul_one _)) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (uniform_avg_mem _) E)) morphism_evaluation_at_points
    (fun i => by
      have := h_proj_in_span i _ (h_homomorphism i)
      rwa [map_mul, map_pow, map_pow, h_pull_exists, quadratic_form_congruence] at this)
    (fun i => filter_monotone_in_gamma (by linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hδ i) E) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hf i) a')))
  refine ⟨h, fun i => ⟨height_bound_with_discriminant_height_and_lattice_definitions i, hhom i⟩, ?_⟩
  have heq : denominator_product_power (β := β) (μ := μ) p K (m + 1) den E *
      ∏ i, renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a' =
      ∏ i, witt_vector_coefficient_power (β := β) (μ := μ) p K (m + 1) 1 i ^ E * (denominator_coefficient_power (β := β) (μ := μ) p K (m + 1) den i ^ E *
        renamed_polynomial_element (β := β) (μ := μ) p K (m + 1) e (h i) i ^ a') := by
    rw [denominator_product_power, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [heq]
  rw [Fintype.card_fin] at h_submodule_bound
  refine mixed_submodule_monotone le_rfl ?_ h_submodule_bound
  push_cast
  linarith [hbound (k + (E * N + a' * κ + k) + E) (by linarith)]

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.witt_vector_teichmuller_main
