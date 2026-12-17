import Proofs.ultrafilter_diophantine_bound
import Proofs.valuation_congruence_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.E
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter Topology
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 lattice_reindexing_linear_maps integer_matrix_properties presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation)
open matrix_quadratic_form_bounds.number_theoretic_transfer (size_bound_class int_to_complex_polynomial zero_t matrix_to_complex rename_polynomial_with_factor analytic_function_algebraic_dependence exponential_growth_rate integrated fraction_ring_embedding lift_zmod_equidistribution_approximation filter_add_step fin_succ_equiv_apply constant_function_satisfies_analytic_and_growth analytic_growth_rate_existence)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
open matrix_quadratic_form_bounds.number_theoretic_transfer.R (iff_analytic_integral mul_analytic_combinatorics pred_sub_gauss_sum_identities decay_positive_tendsto_zero imaginary_axis_tendsto_imag eventually_in_set_gauss_sum_identities comap_neBot_2 valuation_strict_bound_gauss_sum_identities)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (complex_exp_ne_zero_torus_fourier_theta_series exp_addition_formula)

section
variable {n : ℕ} {r : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} {f f' : ℂ → ℂ}
theorem multivariable_polynomial_preserves_growth {κ : Type} {F : ℂ → κ → ℂ} (h : ∀ k, analytic_function_algebraic_dependence r y (F · k)) (P : MvPolynomial κ ℤ) :
    analytic_function_algebraic_dependence r y fun u => aeval (F u) P := by
  refine iff_analytic_integral.2 ⟨?_, fun u hu => matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.aeval_in_subfield _ (fun k => (iff_analytic_integral.1 (h k)).2 u hu) P⟩
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [aeval_C] using analyticOnNhd_const
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p k a => simp only [map_mul, aeval_X]; exact a.mul (h k).1
theorem integer_shift_preserves_set (e : ℤ) {u : ℂ} (h : u ∈ bounded_coefficient_condition_bounded_growth_radical) : u + e ∈ bounded_coefficient_condition_bounded_growth_radical := by simpa [bounded_coefficient_condition_bounded_growth_radical] using h
theorem integer_shift_preserves_growth (h : analytic_function_algebraic_dependence r y f) (e : ℤ) : analytic_function_algebraic_dependence r y fun u => f (u + e) := iff_analytic_integral.2
  ⟨fun u hu => AnalyticAt.comp (g := f) (h.1 _ (integer_shift_preserves_set e hu)) (by fun_prop), fun u hu => by
    have := (iff_analytic_integral.1 h).2 _ (integer_shift_preserves_set e hu)
    rwa [show zero_t r y (u + e) = zero_t r y u by unfold zero_t; rw [matrix_quadratic_form_bounds.torus_fourier_theta_series.ex_periodic_mod_two e rfl]] at this⟩
theorem nonvanishing_eventually_automorphism_valuation_transfer {q : ℚ} (h : exponential_growth_rate f q) : ∀ᶠ u in comap im atTop, f u ≠ 0 :=
  let ⟨_, a, b⟩ := h; (b.eventually_ne a).mono fun _ k => left_ne_zero_of_mul k

variable (pu : analytic_growth_rate_existence) (o : integrated r y u₀ O) (h : analytic_function_algebraic_dependence r y f)
include pu o h
theorem chart_transfer_is_O_at_point {c : ℂ} (z : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c)) : O.valuation (f u₀) < 1 ↔ c = 0 := by
  refine ⟨fun a => ?_, fun a => valuation_strict_bound_gauss_sum_identities pu o h (a ▸ z)⟩
  by_cases h0 : f u₀ = 0
  · exact tendsto_nhds_unique_of_eventuallyEq z tendsto_const_nhds ((imaginary_axis_tendsto_imag.eventually eventually_in_set_gauss_sum_identities).mono fun _ => o.2.1 f h h0 _)
  obtain ⟨q, -, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩
  exact tendsto_nhds_unique z (decay_positive_tendsto_zero b (not_le.1 fun k => a.not_ge
    ((map_one _).ge.trans ((o.2.2 _ _ _ _ (constant_function_satisfies_analytic_and_growth r y).1 h (constant_function_satisfies_analytic_and_growth r y).2 b).2 k))))
theorem unit_eigenvalue_nonzero (h0 : f u₀ ≠ 0) : ∀ᶠ u in comap im atTop, f u ≠ 0 := let ⟨_, _, b⟩ := pu _ r y f h ⟨u₀, o.1, h0⟩; nonvanishing_eventually_automorphism_valuation_transfer b
variable (h' : analytic_function_algebraic_dependence r y f') (h0 : f' u₀ ≠ 0)
include h' h0
theorem conv (l : O.valuation (f u₀) ≤ O.valuation (f' u₀)) :
    ∃ c, Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 c) := by
  by_cases h1 : f u₀ = 0
  · exact ⟨0, tendsto_const_nhds.congr' (eventually_in_set_gauss_sum_identities.mono fun u k => by simp [o.2.1 f h h1 u k])⟩
  obtain ⟨q, -, a⟩ := pu _ r y f h ⟨u₀, o.1, h1⟩
  obtain ⟨q', -, a'⟩ := pu _ r y f' h' ⟨u₀, o.1, h0⟩
  obtain ⟨s, rfl, s0⟩ : ∃ s, q = q' + s ∧ 0 ≤ s :=
    ⟨_, (add_sub_cancel _ _).symm, sub_nonneg.2 ((o.2.2 _ _ _ _ h h' a a').1 l)⟩
  obtain ⟨c, e⟩ : ∃ c, Tendsto (fun u => matrix_quadratic_form_bounds.ex (s * u)) (comap im atTop) (𝓝 c) := by
    rcases s0.eq_or_lt with rfl | s0
    · exact ⟨matrix_quadratic_form_bounds.ex 0, by simpa only [Rat.cast_zero, zero_mul] using tendsto_const_nhds⟩
    refine ⟨0, tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_comap.const_mul_atTop (r := 2 * Real.pi * s) (by positivity))).congr fun t => ?_)⟩
    simp [matrix_quadratic_form_bounds.torus_fourier_theta_series.norm_exp_lam_k, mul_assoc]
  obtain ⟨_, -, a⟩ := a
  obtain ⟨_, b, a'⟩ := a'
  refine ⟨_, ((a.mul e).div a' b).congr fun u => ?_⟩
  rw [Pi.div_apply, Rat.cast_add, add_mul, exp_addition_formula, ← div_div, div_mul_cancel₀ _ (complex_exp_ne_zero_torus_fourier_theta_series _), div_div_div_cancel_right₀ (complex_exp_ne_zero_torus_fourier_theta_series _)]
theorem lt_of_lt_x (z : Tendsto (fun u => f u / f' u) (comap im atTop) (𝓝 0)) : O.valuation (f u₀ / f' u₀) < 1 := by
  rw [map_div₀, div_lt_one₀ (O.valuation.pos_iff.2 h0)]
  by_contra! l
  have h1 := O.valuation.pos_iff.1 ((O.valuation.pos_iff.2 h0).trans_le l)
  obtain ⟨c, a⟩ := conv pu o h' h h1 l
  have := comap_neBot_2
  exact zero_ne_one ((zero_mul c).symm.trans (tendsto_nhds_unique_of_eventuallyEq (z.mul a) tendsto_const_nhds
    (((unit_eigenvalue_nonzero pu o h h1).and (unit_eigenvalue_nonzero pu o h' h0)).mono fun u k => (div_mul_div_cancel₀ k.2).trans (div_self k.1))))
omit h0 in
theorem shift (e : ℤ) : (f u₀ = 0 ↔ f (u₀ + e) = 0) ∧
    (f u₀ / f' u₀ ∈ O → O.valuation (f (u₀ + e) / f' (u₀ + e) - f u₀ / f' u₀) < 1) := by
  have z : ∀ {f}, analytic_function_algebraic_dependence r y f → (f u₀ = 0 ↔ f (u₀ + e) = 0) := fun h => ⟨fun a => o.2.1 _ h a _ (integer_shift_preserves_set e o.1),
    fun a => by simpa using o.2.1 _ (integer_shift_preserves_growth h e) a _ (integer_shift_preserves_set (-e) o.1)⟩
  refine ⟨z h, fun a => ?_⟩
  by_cases h0 : f' u₀ = 0
  · simp [h0, (z h').1 h0]
  have h1 := mt (z h').2 h0
  obtain ⟨c, b⟩ := conv pu o h h' h0 (by rwa [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 h0)] at a)
  have := (b.comp (show Tendsto (· + (e : ℂ)) (comap im atTop) (comap im atTop) from tendsto_comap_iff.2
    (tendsto_comap.congr fun u => by simp))).sub b
  rw [sub_self c] at this
  rw [div_sub_div _ _ h1 h0]
  refine (lt_of_lt_x pu o (pred_sub_gauss_sum_identities (mul_analytic_combinatorics (integer_shift_preserves_growth h e) h') (mul_analytic_combinatorics (integer_shift_preserves_growth h' e) h)) (mul_analytic_combinatorics (integer_shift_preserves_growth h' e) h')
    (mul_ne_zero h1 h0) (this.congr' ?_) :)
  filter_upwards [unit_eigenvalue_nonzero pu o (integer_shift_preserves_growth h' e) h1, unit_eigenvalue_nonzero pu o h' h0] with u k k' using div_sub_div (f (u + e)) (f u) k k'
end

theorem teichm_ller_lift {n l : ℕ} (hl : l.Prime) {A : sq_matrix n ℤ} (h : IsNilpotent (A - 1)) : ∃ k, gamma_existence_2 l A ^ l ^ k = 1 := by
  obtain ⟨k, e⟩ := h.map (Int.castRingHom (ZMod l)).mapMatrix
  have := Fact.mk hl
  rcases n with _ | n
  · exact ⟨0, Subsingleton.elim _ _⟩
  replace e := pow_eq_zero_of_le (Nat.lt_pow_self hl.one_lt).le e
  rw [map_sub, map_one, sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at e
  exact ⟨k, e⟩

theorem main_conclusion_gauss_sum_identities (hX : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) (pu : analytic_growth_rate_existence) : nilpotent_monodromy_condition := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ Y J g R 𝒮 Γ r y β e M γ κ u₀ O m₀ l Y' Λ v v' h B o lp affine_transform nil li => ?_⟩
  have inverse_map_roundtrip := structure_map_satisfaction hX h B Λ
  rw [show (fun j => Λ.U I.c₀ (R.pt j (fiber_action_on_point γ.1 (β u₀)).1)) = _ from funext (U_transformation_for_S_elements h (B.2 _ o.1) γ.1)]
  intro U
  cases t : I.t
  · refine ⟨nofun, fun p => ?_⟩
    have k := affine_transform _ (integer_shift_preserves_set (-e) o.1)
    rw [show u₀ + (-e : ℤ) + e = u₀ by simp] at k
    obtain ⟨E, a, b⟩ := p (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) fun P Q => by
      have F := multivariable_polynomial_preserves_growth (F := fun u => Sum.elim (β u).2 (Λ.iterated_power_tower_bounded_height_finiteness (Λ.ι (R.ρ false γ))⁻¹ (Λ.U I.c₀ (R.pt false (β u).1))))
        (Sum.forall.2 ⟨componentwise_property h B, fun a => inverse_map_roundtrip _ _⟩)
      have := shift pu o (F P) (F Q) (-e)
      rwa [show (β (u₀ + _)).2 = _ from (congrArg Prod.snd k).symm, show Λ.iterated_power_tower_bounded_height_finiteness _ (Λ.U I.c₀ (R.pt false (β (u₀ + _)).1)) =
        Λ.iterated_power_tower_bounded_height_finiteness (Λ.ι (R.ρ false (γ * M * γ.1⁻¹))) (U false) from funext fun a => .symm ((congrFun ((congrArg
          (fun q : approximation_structure_probabilistic_independence_bounds g (Fin m) => Λ.U I.c₀ (R.pt false q.1)) k).trans (U_transformation_for_S_elements h (B.2 _ (integer_shift_preserves_set (-e) o.1)) M false)) _).trans
            (by simp [AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness]))] at this
    obtain ⟨k, c⟩ := teichm_ller_lift lp nil
    obtain ⟨i, c⟩ := exists_pow_eq_self_of_coprime (((lp.coprime_iff_not_dvd.2 a).symm.pow_right k).coprime_dvd_right
      (orderOf_dvd_of_pow_eq_one (x := Λ.red (Λ.ι (R.ρ false (γ * M * γ.1⁻¹)))) (by
        rw [← map_pow, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, conj_pow, map_mul, map_mul, map_pow, Λ.tag_of (R.ρ false M),
          c, mul_one, ← map_mul, mul_inv_cancel, map_one])))
    exact (congrArg (Commute · v) (c.trans (Λ.tag_of _))).mp (b.pow_left i)
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ := li t
  have lm : ∀ {j b}, structure_good_function D (fun u => R.pt j (β u).1) b → C.θ 3 b I.c₀ ≠ 0 → ∀ a, Tendsto (fun t : ℝ =>
      Λ.U I.c₀ (R.pt j (β (t * Complex.I)).1) a) atTop (𝓝 (Λ.U I.c₀ b a)) := fun k z a =>
    (tendsto_composed_path_at_boundary hX h B k (Λ.jet_implies a)).div ((tendsto_composed_path_at_boundary hX h B k ((base_three_property_automorphism_valuation_transfer C).jet_implies _)).pow _) (pow_ne_zero _ z)
  have key : ∀ g, projection_pair_data Λ U O g ↔ g = Λ.ι (R.ρ true γ * κ * (R.ρ false γ)⁻¹) := fun g => by
    refine (forall_congr' fun a => chart_transfer_is_O_at_point pu o (pred_sub_gauss_sum_identities (inverse_map_roundtrip false _) (inverse_map_roundtrip true _))
      ((lm bound_iterated index_three _).sub (lm k_leq_R_bound (action_preserves_theta_and κ bound_iterated.1 index_three).1 _))).trans ?_
    rw [U_transformation_under_action κ bound_iterated.1 index_three, map_mul, map_mul, map_inv, mul_assoc, ← inv_mul_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, eq_comm]
    exact ⟨fun k => Subtype.ext (Equiv.ext fun ω => Λ.sep b bound_iterated.1 _ _ fun a => (div_left_inj' (pow_ne_zero _ index_three)).1
      (sub_eq_zero.1 (k (a, ω)))), fun k a => sub_eq_zero.2 (congrArg (Λ.iterated_power_tower_bounded_height_finiteness · (Λ.U I.c₀ b) a) k)⟩
  exact ⟨fun _ => ⟨_, (key _).2 rfl⟩, fun ⟨g, a, b⟩ => by rwa [(key g).1 a, Λ.tag_of] at b⟩

end almost_complex_lattice_automorphic.H.E
