import Proofs.empty_module_15
import Proofs.valuation_height_axioms
import Proofs.algebraic_height_properties
import Proofs.valuation_polynomial_bounds
set_option autoImplicit false

noncomputable section
namespace bounded_ackermann_dependence_framework
open algebraic_height_dependence bounded_polynomial_systems.algebraic_independence_bounding Height MvPolynomial
namespace entropy_height_bounds
section
variable {K κ : Type} [Field K] [Fintype κ] (w : κ → K) (v : AbsoluteValue K ℝ) {g : ℕ} {P : MvPolynomial κ ℤ}
theorem eval_bound_exponential (h : main_estimates_and_descent g P) : v (eval₂ (Int.castRingHom K) w P) ≤ 2 ^ g * max_valuation w v ^ g :=
  (eval_fst_map w v P).trans (mul_le_mul (by exact_mod_cast h.2) (pow_le_pow_right₀ (max_weight_product_ge_one w v) h.1)
    (pow_nonneg (zero_le_one.trans (max_weight_product_ge_one w v)) _) (by positivity))
theorem eval_bound_nonarchimedean (n : IsNonarchimedean v) (h : main_estimates_and_descent g P) : v (eval₂ (Int.castRingHom K) w P) ≤ max_valuation w v ^ g :=
  (eval_snd_map w v n P).trans (pow_le_pow_right₀ (max_weight_product_ge_one w v) h.1)
end
variable (K : reduction_valuation_roth.number_field_data) {κ : Type} [Fintype κ]
theorem finrank_pos_2 : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.2 (by have := K.fin; exact Module.finrank_pos)
theorem totalWeight_eq_finrank_valuation_polynomial_bounds : (totalWeight K.F : ℝ) = Module.finrank ℚ K.F := congrArg Nat.cast (NumberField.totalWeight_eq_finrank K.F)
theorem monomial_weight {a : K.F} {w : κ → K.F} {k e : ℕ} (h : logHeight₁ a ≤ k * totalWeight K.F + e * ∑ l, logHeight₁ (w l)) :
    ht_power_le_one a ≤ k + e * ∑ l, ht_power_le_one (w l) := by
  simp only [monomial_decomposition.log_height_one_eq_normalized K]
  rw [← Finset.sum_div, div_le_iff₀ (finrank_pos_2 K), add_mul, mul_assoc, div_mul_cancel₀ _ (finrank_pos_2 K).ne', ← totalWeight_eq_finrank_valuation_polynomial_bounds]
  exact h
theorem add (a b : K.F) : ht_power_le_one (a + b : K.F) ≤ ht_power_le_one a + ht_power_le_one b + 1 := by
  have := div_le_div_of_nonneg_right (logHeight₁_add_le a b) (finrank_pos_2 K).le
  rw [add_div, add_div, ← monomial_decomposition.log_height_one_eq_normalized K, ← monomial_decomposition.log_height_one_eq_normalized K, ← monomial_decomposition.log_height_one_eq_normalized K, totalWeight_eq_finrank_valuation_polynomial_bounds, mul_div_cancel_left₀ _ (finrank_pos_2 K).ne'] at this
  linarith [Real.log_two_lt_d9]
omit [Fintype κ] in
theorem trace_and_rank_formula (w : κ → K.F) : (aeval fun l => (w l : algebraic_closure_Q_ideal_saturation_main_theorems) : MvPolynomial κ ℤ →ₐ[ℤ] algebraic_closure_Q_ideal_saturation_main_theorems).toRingHom =
    (algebraMap K.F algebraic_closure_Q_ideal_saturation_main_theorems).comp (eval₂Hom (Int.castRingHom K.F) w) :=
  ringHom_ext' (Subsingleton.elim _ _) fun l =>
    (aeval_X (R := ℤ) (fun l => (w l : algebraic_closure_Q_ideal_saturation_main_theorems)) l).trans (congrArg (algebraMap K.F algebraic_closure_Q_ideal_saturation_main_theorems) (eval₂_X (Int.castRingHom K.F) w l)).symm
theorem lift (a : algebraic_closure_Q_ideal_saturation_main_theorems) (w : κ → algebraic_closure_Q_ideal_saturation_main_theorems) : ∃ (K : reduction_valuation_roth.number_field_data) (a' : K.F) (w' : κ → K.F), a = a' ∧ w = fun l => (w' l : algebraic_closure_Q_ideal_saturation_main_theorems) :=
  ⟨.gen fun o : Option κ => o.elim a w, ⟨a, reduction_valuation_roth.number_field_data.mem_3 (fun o : Option κ => o.elim a w) none⟩,
    fun l => ⟨w l, reduction_valuation_roth.number_field_data.mem_3 (fun o : Option κ => o.elim a w) (some l)⟩, rfl, rfl⟩
end entropy_height_bounds
open entropy_height_bounds
theorem valuation_height_axiom_holds : number_theoretic_transfer := by
  refine ⟨fun a b => ⟨reduction_valuation_roth.abs_log_height_nonneg _, ?_, monomial_decomposition.height_one_submultiplicative a b, monomial_decomposition.height_one_power_rule a⟩, fun κ _ g w => ⟨fun P hP => ?_, fun P a hP h0 ha => ?_⟩⟩
  · exact entropy_height_bounds.add (.gen ![a, b]) ⟨a, reduction_valuation_roth.number_field_data.mem_3 ![a, b] 0⟩ ⟨b, reduction_valuation_roth.number_field_data.mem_3 ![a, b] 1⟩
  · obtain ⟨K, -, w, -, rfl⟩ := entropy_height_bounds.lift 0 w
    have := monomial_weight K (def_reindex_slice w one_ne_zero (eval₂ (Int.castRingHom K.F) w P) g g (fun v => by
      rw [map_one, one_mul]
      exact max_le (eval_bound_exponential w v hP) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ (max_weight_product_ge_one w v)))) fun v n => by
      rw [map_one, one_mul]
      exact max_le (eval_bound_nonarchimedean w v n hP) (one_le_pow₀ (max_weight_product_ge_one w v)))
    exact (congrArg ht_power_le_one (RingHom.congr_fun (entropy_height_bounds.trace_and_rank_formula K w) P)).trans_le (this.trans_eq (by ring))
  · obtain ⟨K, a, w, rfl, rfl⟩ := entropy_height_bounds.lift a w
    rw [entropy_height_bounds.trace_and_rank_formula K w] at h0 ha
    have p0 : P.map (eval₂Hom (Int.castRingHom K.F) w) ≠ 0 := fun e => h0 (by rw [← Polynomial.map_map, e, Polynomial.map_zero])
    have pa : (P.map (eval₂Hom (Int.castRingHom K.F) w)).eval a = 0 := (map_eq_zero (algebraMap K.F algebraic_closure_Q_ideal_saturation_main_theorems)).1 (by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂]
      exact ha)
    have dg : (P.map (eval₂Hom (Int.castRingHom K.F) w)).natDegree ≤ 2 ^ g :=
      (Polynomial.natDegree_map_le.trans hP.1).trans Nat.lt_two_pow_self.le
    have := monomial_weight K (def_reindex_slice w (Polynomial.leadingCoeff_ne_zero.2 p0) a g (g + g) (fun v => by
      rw [pow_add, mul_assoc]
      refine complex_e_root v pa (one_le_pow₀ one_le_two) (fun i => ?_) fun f C c h => (valuation_sum_le_card_times_bound v _ f h).trans (mul_le_mul_of_nonneg_right ?_ c)
      · rw [Polynomial.coeff_map]
        exact eval_bound_exponential w v (hP.2 i)
      · rw [Finset.card_range]
        exact_mod_cast dg) fun v n => by
      refine (complex_e_root v pa le_rfl (fun i => ?_) fun f C c h => (bounded_height_via_log_composition v n _ f c h).trans_eq (one_mul C).symm).trans_eq (one_mul _)
      rw [Polynomial.coeff_map]
      exact eval_bound_nonarchimedean w v n (hP.2 i))
    have s : 0 ≤ ∑ l, ht_power_le_one (w l) := Finset.sum_nonneg fun l _ => reduction_valuation_roth.abs_log_height_nonneg _
    have t := mul_nonneg (Nat.cast_nonneg g : (0 : ℝ) ≤ g) s
    rw [Nat.cast_add] at this
    beta_reduce
    nlinarith
end bounded_ackermann_dependence_framework
