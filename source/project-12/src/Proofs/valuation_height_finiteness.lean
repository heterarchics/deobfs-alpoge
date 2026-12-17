import Proofs.height_valuation_finiteness

namespace bounded_height_framework.four_distinct_indices
open Classical bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_dichotomy_main.Field.valuation_power_bounds NumberField IsDedekindDomain Height

variable {F : Type} [Field F] [NumberField F] {c : Fin 4 → F} {N : ℕ}

theorem finite_nonunit_valuation_spectrum (hc : ∀ i, c i ≠ 0) : {v : HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite :=
  (Set.finite_iUnion fun i => (HeightOneSpectrum.Support.finite (𝓞 F) (c i)).union
    (HeightOneSpectrum.Support.finite (𝓞 F) (c i)⁻¹)).subset fun v ⟨i, h⟩ => Set.mem_iUnion.2 ⟨i, by_contra fun z =>
      h (valuation_eq_one_if_unit v _ (hc i) (fun a => z (.inl a)) fun a => z (.inr a))⟩

theorem ratio_def (hN : 7 ≤ N) {x : Fin 4 → F} {t : F} (h : ∀ i, c i * x i ^ N / t ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (boolean_component_weight : ¬ ∃ i, v.valuation F (c i) ≠ 1) {i j : Fin 4} {y : WithZero (Multiplicative ℤ)}
    (e : v.valuation F (c i * x i ^ N / t / (c j * x j ^ N / t)) = y) (h1 : y ≤ 1) :
    (y = 1 ∨ y ≤ WithZero.exp (-7 : ℤ)) ∧ (y = WithZero.exp (-8 : ℤ) → N = 8) := by
  have x0 : ∀ i, x i ≠ 0 := fun i z => h i (by rw [z, zero_pow (by omega), mul_zero, zero_div])
  have c1 : ∀ i, v.valuation F (c i) = 1 := fun i => by_contra fun z => boolean_component_weight ⟨i, z⟩
  rw [div_div_div_cancel_right₀ (div_ne_zero_iff.1 (h 0)).2, mul_div_mul_comm, ← div_pow, map_mul, map_div₀, c1, c1,
    div_one, one_mul, map_pow] at e
  subst e
  exact power_bound_in_value_group _ ((Valuation.ne_zero_iff _).2 (div_ne_zero (x0 i) (x0 j)))
    ((pow_le_one_iff_of_nonneg zero_le (by omega)).1 h1) N hN

theorem height_bound_by_nonunit_valuation (hN : 7 ≤ N) {x : Fin 4 → F} {t : F} (h : ∀ i, c i * x i ^ N / t ≠ 0) :
    four_point_valuation_sum (fun i => c i * x i ^ N / t) ≤ fiber_card fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1 :=
  have f := finite_nonunit_valuation_spectrum fun i => left_ne_zero_of_mul (div_ne_zero_iff.1 (h i)).1
  (count_scaled _ _ f fun _ ⟨_, _, _, h2, h3⟩ => by_contra fun z =>
    (ratio_def hN h z rfl h2.le).1.elim h2.ne h3.not_ge).trans_eq (finsum_mem_eq_finite_toFinset_sum _ f).symm

theorem finiteness_under_height_log_bound {A B : ℝ} (hA : 0 ≤ A) (hO : valuation_condition_finiteness) (hN : 7 ≤ N) (z_sub_x_ne_zero : N ≠ 8) (h : ∀ s : Fin 4 → F, good_four_tuple s →
      (valuation_derivation_core.eighth_power_decomposition fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ A * four_point_valuation_sum s + B) :
    {x : Fin 4 → F | x 0 = 1 ∧ good_four_tuple fun i => c i * x i ^ N}.Finite := by
  by_cases hc : ∀ i, c i ≠ 0
  swap
  · exact Set.finite_empty.subset fun x hx => hc fun i => left_ne_zero_of_mul (hx.2.2.1 i)
  refine Set.Finite.of_finite_fibers (fun x i => c i * x i ^ N / c 0) (((hO F _ 0 (finite_nonunit_valuation_spectrum hc)).union
    (Set.Finite.pi' fun _ : Fin 4 => finite_setOfPred_logHeight₁_le F (A * (fiber_card
      fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) + B))).subset ?_) fun s _ => ?_
  · rintro _ ⟨x, ⟨x0, p1, p2, two_pow_le_ack_three⟩, rfl⟩
    have n : ∀ i, c i * x i ^ N / c 0 ≠ 0 := fun i => div_ne_zero (p2 i) (hc 0)
    have s0 : c 0 * x 0 ^ N / c 0 = 1 := by rw [x0, one_pow, mul_one, div_self (hc 0)]
    have p : good_four_tuple fun i => c i * x i ^ N / c 0 := ⟨by rw [← Finset.sum_div, p1, zero_div], n,
      fun i j e => (add_div _ _ _).symm.trans_ne (div_ne_zero (two_pow_le_ack_three i j e) (hc 0))⟩
    refine (h _ p).imp (fun y => ⟨s0, p, y, fun v boolean_component_weight e => ?_⟩) fun y j => ?_
    · obtain ⟨j, -, moment_generating_function⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        fun j => v.valuation F (c j * x j ^ N / c 0)
      rw [moment_generating_function, ← div_eq_iff ((Valuation.ne_zero_iff _).2 (n j)), ← map_div₀] at e
      exact z_sub_x_ne_zero ((ratio_def hN n boolean_component_weight e (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)).2 rfl)
    · refine le_trans ?_ (y.trans (add_le_add (mul_le_mul_of_nonneg_left (height_bound_by_nonunit_valuation hN n) hA) le_rfl))
      rw [logHeight₁_eq_logHeight, show ![c j * x j ^ N / c 0, 1] = (fun i => c i * x i ^ N / c 0) ∘ ![j, 0] by
        funext k; fin_cases k; exacts [rfl, s0.symm]]
      exact logHeight_comp_le _ _
  · refine (Set.Finite.pi' fun i => (Polynomial.nthRoots N (s i * c 0 / c i)).finite_toSet).subset fun x hx i => ?_
    have := hc 0
    have := hc i
    rw [Set.mem_setOf_eq, Polynomial.mem_nthRoots (by omega), ← Set.mem_singleton_iff.1 hx.2]
    field_simp

end bounded_height_framework.four_distinct_indices
