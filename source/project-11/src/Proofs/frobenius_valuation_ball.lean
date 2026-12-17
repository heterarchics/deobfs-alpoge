import Proofs.teichmuller_witt_evaluation
import Proofs.valuation_module_properties
import Proofs.polynomial_system_height
import Proofs.witt_frobenius_coeff
import Proofs.basis_existence_good_poly

noncomputable section

namespace multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial number_field_height_closure

section T_structure_bundle
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem bounded_eval_membership (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    map_stab p (fun _ : ι => m + 1) K F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (t₀ * F.totalDegree) :=
  multivariate_polynomial_homogeneous.adelic_transcendence_setup.bounded_eval_membership m F τ t₀ ht hτ

theorem variable_in_valuation_filter_level_one (m : ℕ) (τ : ι → ℝ) (l : ι) (hl : 0 ≤ τ l) :
    map_stab p (fun _ : ι => m + 1) K (X l) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (τ l) := by
  simpa using bounded_eval_membership (p := p) (K := K) m (X l) τ (τ l) hl
    fun l' hl' => by rw [vars_X, Finset.mem_singleton] at hl'; rw [hl']

end T_structure_bundle

section frobenius
variable {p : ℕ} [Fact p.Prime]

def iterate_frobenius_comp_const (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) : WittVector p R →+* R :=
  (iterateFrobenius R p m).comp WittVector.constantCoeff

theorem iterate_frobenius_const_coeff_formula (R : Type) [CommRing R] [ExpChar R p] (m : ℕ) (w : WittVector p R) :
    iterate_frobenius_comp_const R m w = w.coeff 0 ^ p ^ m := rfl

variable {K : Type} [Field K] [CharP K p]

theorem frobenius_eval_commute {ι γ : Type} (m : ℕ) (y : γ → ι)
    (P : MvPolynomial γ (WittVector p K)) :
    iterate_frobenius_comp_const (computable_with_exp_bound K fun _ : ι => m + 1) m
        (eval₂ (WittVector.map C) (fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) P) =
      map_stab p (fun _ : ι => m + 1) K (rename y (map (iterate_frobenius_comp_const K m) P)) := by
  have h : (iterate_frobenius_comp_const (computable_with_exp_bound K fun _ : ι => m + 1) m).comp
        (eval₂Hom (WittVector.map C) fun l => teichm_ller_lift p (fun _ : ι => m + 1) K (y l)) =
      (map_stab p (fun _ : ι => m + 1) K).toRingHom.comp
        ((rename y).toRingHom.comp (map (iterate_frobenius_comp_const K m))) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_C, iterate_frobenius_const_coeff_formula,
        WittVector.map_coeff, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_C, map_stab,
        aeval_C, MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, eval₂Hom_X', iterate_frobenius_const_coeff_formula, map_X,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, rename_X, map_stab, aeval_X, Nat.add_sub_cancel]
  exact RingHom.congr_fun h P

end frobenius

section frame_span_set
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem product_in_valued_set {ι' : Type} {ω : ι → ℝ} (S : Finset ι') (f : ι' → computable_with_exp_bound K dep)
    (b : ι' → ℝ) (h : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (b i)) :
    ∏ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_in_valuation_module_nonneg (p := p) (dep := dep) (K := K) (ω := ω) le_rfl
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h j (Finset.mem_insert_self j S))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_diff_mem_valuation {M : Submodule K (computable_with_exp_bound K dep)} {x y : computable_with_exp_bound K dep} {c : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hy : y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hxy : x - y ∈ M) (E : ℕ) :
    x ^ E - y ^ E ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * E * c) := by
  have hs : ∑ i ∈ Finset.range E, x ^ i * y ^ (E - 1 - i) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (2 * E * c) := by
    refine Submodule.sum_mem _ fun i hi => ?_
    have hi' : i ≤ E := (Finset.mem_range.1 hi).le
    refine valuation_module_monotone_in_gamma ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hx i) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hy (E - 1 - i)))
    have h1 : (i : ℝ) * c ≤ E * c := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi') hc
    have h2 : ((E - 1 - i : ℕ) : ℝ) * c ≤ E * c :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hc
    linarith
  rw [← (Commute.all x y).geom_sum₂_mul E, Submodule.mul_comm]
  exact Submodule.mul_mem_mul hs hxy

theorem finset_prod_diff_mem_valuation {ι' : Type} {M : Submodule K (computable_with_exp_bound K dep)} (S : Finset ι')
    (f g : ι' → computable_with_exp_bound K dep) {c s : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hg : ∀ i ∈ S, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c)
    (hfg : ∀ i ∈ S, f i - g i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) :
    ∏ i ∈ S, f i - ∏ i ∈ S, g i ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + S.card * c) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have h_bound_instance : ∏ i ∈ S, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c) := by
      have := product_in_valued_set S g (fun _ => c) fun i hi => hg i (Finset.mem_insert_of_mem hi)
      rwa [Finset.sum_const, nsmul_eq_mul] at this
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    rw [show f j * ∏ i ∈ S, f i - g j * ∏ i ∈ S, g i =
        (∏ i ∈ S, f i - ∏ i ∈ S, g i) * f j + (f j - g j) * ∏ i ∈ S, g i by ring]
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    refine add_mem (submodule_valuation_module_monotone le_rfl ?_ (submodule_times_valuation_module_additive
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (hf j (Finset.mem_insert_self j S))))
      (submodule_valuation_module_monotone le_rfl ?_
        (submodule_times_valuation_module_additive (hfg j (Finset.mem_insert_self j S)) h_bound_instance)) <;>
      · push_cast
        linarith

theorem span_single_element_mul_ball_submodule_bound {M : Submodule K (computable_with_exp_bound K dep)} {y : computable_with_exp_bound K dep} {s t : ℝ}
    (hy : y ∈ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 s) :
    Submodule.span K {y} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 t ≤ M * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (s + t) := by
  refine Submodule.mul_le.2 fun a ha b hb => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ c (submodule_times_valuation_module_additive hy hb)

private theorem partial_product_submodule_bound {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (computable_with_exp_bound K dep)) (N Z : Submodule K (computable_with_exp_bound K dep)) (g : ι' → computable_with_exp_bound K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₂)
    (morphism_evaluation_at_points : ∀ q : ι' → computable_with_exp_bound K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z) (S : Finset ι') :
    ∀ z : ι' → computable_with_exp_bound K dep, (∀ i, z i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) →
      (∀ i ∈ S, z i ∈ (V i ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) → (∀ i ∉ S, z i ∈ V i) →
      ∏ i, g i * z i ∈
        (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
  classical
  have hA : (0 : ℝ) ≤ Fintype.card ι' * (c₁ + c₂) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  induction S using Finset.induction_on with
  | empty =>
    intro z _ _ hz
    exact submodule_in_valuation_module_nonneg (by simpa using hA)
      (Submodule.mem_sup_left (morphism_evaluation_at_points z fun i => hz i (Finset.notMem_empty i)))
  | insert j S hj ih =>
    intro z hz₁ h_witness hzV
    let lower_step_map : computable_with_exp_bound K dep → computable_with_exp_bound K dep := fun y => ∏ i, g i * Function.update z j y i
    have h_prod_bound_2 : ∀ y, lower_step_map y = y * lower_step_map 1 := by
      have h : ∀ w, ∏ i ∈ Finset.univ.erase j, g i * Function.update z j w i =
          ∏ i ∈ Finset.univ.erase j, g i * z i := fun w =>
        Finset.prod_congr rfl fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      intro y
      simp only [lower_step_map, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, h]
      ring
    have hφ : lower_step_map 1 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) := by
      have := product_in_valued_set Finset.univ (fun i => g i * Function.update z j 1 i)
        (fun _ => c₂ + c₁) fun i _ => mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hg i) (by
          rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact one_in_valuation_module_nonneg hc₁
          · rw [Function.update_of_ne hij]; exact hz₁ i)
      rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm c₂] at this
    have hcard : ((insert j S).card : ℝ) = S.card + 1 := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    have hS0 : (0 : ℝ) ≤ S.card * c := mul_nonneg (Nat.cast_nonneg _) hc
    have hz : ∏ i, g i * z i = z j * lower_step_map 1 := by
      rw [← h_prod_bound_2]; simp only [lower_step_map, Function.update_eq_self]
    rw [hz]
    refine Submodule.mul_induction_on (C := fun y => y * lower_step_map 1 ∈
        (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 ((insert j S).card * c + Fintype.card ι' * (c₁ + c₂)))
      (h_witness j (Finset.mem_insert_self j S)) (fun v boolean_component_weight b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨v₁, hv₁, n₁, hn₁, rfl⟩ := Submodule.mem_sup.1 boolean_component_weight
      have h1 : v₁ * lower_step_map 1 ∈
          (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (S.card * c + Fintype.card ι' * (c₁ + c₂)) := by
        rw [← h_prod_bound_2]
        refine ih (Function.update z j v₁) (fun i => ?_) (fun i hi => ?_) (fun i hi => ?_)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hV i hv₁
          · rw [Function.update_of_ne hij]; exact hz₁ i
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact h_witness i (Finset.mem_insert_of_mem hi)
        · rcases eq_or_ne i j with rfl | hij
          · rw [Function.update_self]; exact hv₁
          · rw [Function.update_of_ne hij]
            exact hzV i fun h => hi ((Finset.mem_insert.1 h).resolve_left hij)
      have h2 : n₁ * lower_step_map 1 ∈ (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c₁ + c₂)) :=
        submodule_valuation_module_monotone le_sup_right le_rfl (Submodule.mul_mem_mul hn₁ hφ)
      rw [show (v₁ + n₁) * b * lower_step_map 1 = v₁ * lower_step_map 1 * b + n₁ * lower_step_map 1 * b by ring]
      refine add_mem (submodule_valuation_module_monotone le_rfl ?_ (submodule_times_valuation_module_additive h1 hb))
        (submodule_valuation_module_monotone le_rfl ?_ (submodule_times_valuation_module_additive h2 hb)) <;>
        rw [hcard] <;> linarith
    · rw [add_mul]
      exact add_mem hx hy

theorem product_submodule_ball_bound {ι' : Type} [Fintype ι']
    (V : ι' → Submodule K (computable_with_exp_bound K dep)) (N Z : Submodule K (computable_with_exp_bound K dep)) (g z : ι' → computable_with_exp_bound K dep)
    {c c₁ c₂ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hV : ∀ i, V i ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) (hg : ∀ i, g i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₂)
    (morphism_evaluation_at_points : ∀ q : ι' → computable_with_exp_bound K dep, (∀ i, q i ∈ V i) → ∏ i, g i * q i ∈ Z)
    (hz : ∀ i, z i ∈ (V i ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c) (hz₁ : ∀ i, z i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 c₁) :
    ∏ i, g i * z i ∈ (Z ⊔ N) * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (Fintype.card ι' * (c + c₁ + c₂)) := by
  have h := partial_product_submodule_bound V N Z g hc hc₁ hc₂ hV hg morphism_evaluation_at_points Finset.univ z hz₁
    (fun i _ => hz i) (fun i hi => absurd (Finset.mem_univ i) hi)
  rw [Finset.card_univ] at h
  exact submodule_valuation_module_monotone le_rfl (le_of_eq (by ring)) h

end frame_span_set

section section_block
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem witt_poly_degree_shift {α β : Type} (m : ℕ) (den : MvPolynomial α (WittVector p K)) :
    witt_poly_invertibility_element p K (m + 1) (β := β) den =
      map_stab p _ K (rename Sum.inl (map (iterate_frobenius_comp_const K m) den)) := by
  rw [← frobenius_eval_commute m Sum.inl den, iterate_frobenius_const_coeff_formula, witt_poly_invertibility_element, witt_eval_hom_number_field_height_closure,
    MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, coe_eval₂Hom]

omit [Fact p.Prime] [CharP K p] in
theorem witt_poly_variable_eq_X {α β : Type} (n : ℕ) (a : α) :
    witt_coeff_power p K n (β := β) a = map_stab p _ K (X (.inl a)) := by
  rw [witt_coeff_power, map_stab, aeval_X]

end section_block

theorem map_totalDegree_le_tower_exponential_bounds {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

end multivariate_polynomial_homogeneous.approximation_teichmuller.number_field_p_adic_transfer
