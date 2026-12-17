import Proofs.schanuel_height_dichotomy
import Proofs.bounded_coefficient_transfer
import Proofs.valuation_discriminant_transcendence

namespace bounded_height_framework.algebraic_independence_derivations

open MvPolynomial NumberField Height Module V.algebraic_independence_bounding transcendence_height_bounds transcendence_height_bounds_2 valuation_transcendence

variable {K G G₁ G' : ℕ → ℕ}

theorem lift_transitivity_composition (mono : bounded_degree_algebraic_independence_prop) (integer_weight_existence : combined_bound_implies_predicate) (adj : main_inductive_step_transcendence_height_bounds_2) (lift : Lift K G) (adjoin_trdeg_dependence : upper_bound_from_generation K)
    (hL : Lift G G') (dominance_via_pointwise_bounds : height_bound_main_estimate G) : height_bound_with_polynomials_algebraic_independence_derivations_3 G' := by
  intro g M r m B e X f hd hX m₀ hm ne sec ind F _ _ y hy
  have hG := hL.1
  have hM := hd.1
  have hn := X.pair_size_bound
  obtain ⟨a, ha, s, q, s₀, q₀, equivalence_implies_property_transfer⟩ : ∃ a ≤ G g, X.reduction_axioms B a 0 X.x := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · exact ⟨0, Nat.zero_le _, 1, 1, one_pos, one_ne_zero, fun i O _ hO => absurd (X.regulated_empty_breakpoints_implies_top n₀ O hO.1) hO.2.1⟩
    have two : g + 2 ≤ K^[1] g := lift.1.grows_at_least_b_plus_two g
    exact modular_function_height_reduction (Q := fun g X B => ∃ v ≤ K^[4] g, linear_independence_bound_property_transcendence_height_bounds_3 X B v) lift integer_weight_existence adjoin_trdeg_dependence
      (fun _ _ _ _ _ _ _ log2_color_count _ _ _ _ ⟨v, fatou_component, h⟩ => ⟨v, fatou_component.trans (lift.1.lift_iterate_monotone le_rfl log2_color_count), h⟩) g g M r B e X le_rfl
      hd hX ne n₀ ⟨_, lift.1.up (lift.1.two_pow_q_le_C (lift.1.entropy_subadditive (show X.n ≤ K^[1] g by omega) (hm.trans (by omega)))
        (lift.1.up (show X.n ≤ K^[1] g by omega) (by norm_num))) (by norm_num), mono M r m B X f n₀ m₀ sec ind⟩
  obtain ⟨t, ht⟩ : ∃ t, t = X.n + 3 := ⟨_, rfl⟩
  obtain ⟨w, w₀, hw⟩ := adj M r (M + 1) (a * t) 0 B e X (fun i => X.x i ^ t) (fun j => (hd.2.1 j).1) ne
    ⟨s, q ^ t, s₀, pow_ne_zero _ q₀, fun i => by
      have := (equivalence_implies_property_transfer i).pow t
      rwa [mul_pow, ← pow_mul, mul_comm s t, pow_mul, mul_right_comm, zero_mul, zero_mul, ← zero_mul s] at this⟩
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have four : 2 * g + 4 ≤ G^[2] g := le_trans (by omega) (hG.c_plus_8_le_C two two)
  have wt : a * t ≤ G^[3] g := hG.entropy_subadditive (hG.up (i := 1) ha (by norm_num)) (by omega)
  have sigma_tendsto_at_top : a * t + (2 * g + 4) ≤ G^[4] g := hG.c_plus_8_le_C wt (hG.up four (by norm_num))
  have hb : G (G^[4] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
    (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 4 _)))) (by norm_num)
  have ha' : G^[4] g ≤ G' g := hL.le le_rfl (by norm_num)
  have he : G (G^[4] g) ≤ G' g := hL.le (hG.iterate_bound_apply_g le_rfl) (by norm_num)
  generalize G^[4] g = u at *
  refine (dominance_via_pointwise_bounds u M r (M + 1) (a * t + 1) (0 + (X.n + 1)) B e (fun i => MvPolynomial.X i ^ t) X w
    ⟨by omega, fun j => ⟨(hd.2.1 j).1, poly_degree_monotone_algebraic_independence_bounding (by omega) (hd.2.1 j).2⟩,
      fun i => poly_degree_monotone_algebraic_independence_bounding (by omega) (height_pow_algebraic_independence_bounding (poly_variable_degree_bound i) t)⟩ (hX.mono (by omega)) (by omega) ne w₀
    (fun i => by simpa only [map_pow, aeval_X] using hw i) F y hy).imp (eval_vanishes_monotone he) fun h => ?_
  rw [logHeight_aeval_pow] at h
  simp only [aeval_X] at h
  have hc : 0 ≤ fiber_card B e y := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have one : (1 / ((u : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have r₁ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (show a * t + 1 ≤ G' g by omega)) hc
  have r₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hb) (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F))
  have r₃ := mul_le_mul_of_nonneg_right one (logHeight_nonneg y)
  have r₄ : (t : ℝ) = X.n + 3 := by exact_mod_cast ht
  rw [r₄, show ((0 + (X.n + 1) : ℕ) : ℝ) = X.n + 1 by simp] at h
  change _ * logHeight y ≤ _ at h
  linarith

def schanuel_height_bound_condition (G : ℕ → ℕ) : Prop := ∀ (g M : ℕ) (X : transcendence_data_transcendence_height_bounds_2 M), M ≤ g → X.size_bound_class g → (0 < X.n → computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel X.K) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), val_in_adjoin X.x y → bounded_algebraic_dependence (G g) (y ∘ X.T) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem lift_preserves_growth_property_transcendence_schanuel {m₀ : ℕ → ℕ} (levels : step_finite_decomposition m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : height_bound_with_polynomials_algebraic_independence_derivations_3 G) : schanuel_height_bound_condition G' := by
  intro g M X hM hX gen F _ _ y hy
  have hG := hL.1
  have hn := X.pair_size_bound
  have two : g + 2 ≤ G^[1] g := hG.grows_at_least_b_plus_two g
  have exists_equiv_pair_condition : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.bounded_degree_polynomial_family (fun _ : Fin 1 => 1) m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.regulated_empty_breakpoints_implies_top n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M X n₀ (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.iterate_bound_apply_g (show X.n ≤ G^[1] g by omega)), fun i => (reg i).valuation_singleton_case, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.iterate_bound_apply_g (hG.c_plus_8_le_C
    (hG.lift_iterate_monotone le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.le_iterate_self 2 _)))) (by norm_num)
  refine (level (G^[2] g) M 1 m (fun _ => 1) (fun _ => 0) X f
    ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, constant_one_genericity⟩, (·.elim0)⟩ (hX.mono (by omega)) m₁ m₂ ⟨0, by simp⟩ sec
    ind F y hy).imp (eval_vanishes_monotone (hL.le (hG.iterate_bound_apply_g le_rfl) (by norm_num))) fun h => ?_
  rw [show fiber_card (fun _ : Fin 1 => (1 : MvPolynomial (Fin (M + 1)) ℤ)) (fun _ => 0) y = 0 by simp [fiber_card], mul_zero,
    zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F)))

theorem lift_height_bound_transfer (hG : good_function_structure_probabilistic_independence_bounds G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (f_is_additive : size_bound_class.entropy_admissibility G) (reduce_to_single_pivot : dual_extension_main_theorem G G₁)
    (field : schanuel_height_bound_condition G) : field_nonvanishing_polynomial G' := by
  intro g M hM F _ _ y hy
  obtain ⟨s, X, a, b, hX, sp, free⟩ := reduce_to_single_pivot (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have top : s ≤ G₁^[2] g := (hG.le_iterate_self 9 s).trans (b.trans (h₁.iterate_bound_apply_g (h₁.grows_at_least_b_plus_two g)))
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → computable_polynomial_axioms_and_schanuel.height_bound_ackermann_19_transcendence_schanuel X.K
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.iterate_bound_apply_g (h₁.c_plus_8_le_C (top.trans
      (h₁.lift_iterate_monotone le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.le_iterate_self 2 _))))) (by norm_num)
    exact .inl (((field s M X (by omega) hX gen F y sp).resolve_left fun h => free (eval_vanishes_monotone one h)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (log_discriminant_bound_valuation_transcendence F))))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := f_is_additive.2.2.2.2.2.2.2.2.1 X.cone_mk s _ X.x X.T ρ rfl hX (poly_degree_monotone_algebraic_independence_bounding (by omega) hρ) h
  exact free ⟨H, H₀, poly_degree_monotone_algebraic_independence_bounding one H₁, H₂ F y sp zero⟩

end bounded_height_framework.algebraic_independence_derivations
