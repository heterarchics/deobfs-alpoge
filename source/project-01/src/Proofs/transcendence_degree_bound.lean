import Proofs.derivation_filtration
import Proofs.transcendence_degree_bounds_10

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.transcendence_degree_bounds
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set Filter Module
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
def H (n m : ℕ) : Prop := for_all_char_zero_fields fun k K _ _ _ => ∀ [Algebra dual_algebraic_closure_Q k], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → Algebra.trdeg k K = n → transcendence_basis_derivation_property k K → growth_parameters k K m
theorem extended_function_space_existence (sub : subgroup_from_local_data) (linear_combination_polynomials : box_closure_properties) (tow : degree_growth_bound_property) [CharZero k] [IsScalarTower k F K] [Algebra dual_algebraic_closure_Q k] (q : field_extension_finitely_generated dual_algebraic_closure_Q k) {z : σ → K} (f : tangent_space_structure z D)
    (epsilon_choice_satisfies_compatible : algebraic_elements_in_bottom k K) (gt : transcendence_basis_derivation_property k K) (g : algebraic_elements_in_bottom F K) {d μ m : ℕ} (m0 : 0 < m) (h : H d m) (e : Algebra.trdeg F K = d) (B : polarization_compatibility_structure F D μ) :
    growth_parameters k K (2 * μ + 2) ∨ growth_condition_transcendence_degree_bounds_6 F D d ((2 * μ + 2) * m * d + 1) := by
  obtain ⟨w, kronecker_delta_index, N, theta_nonvanishing_bound, h_integrability, B⟩ := B
  letI : Algebra dual_algebraic_closure_Q F := ((algebraMap k F).comp (algebraMap dual_algebraic_closure_Q k)).toAlgebra
  haveI : IsScalarTower dual_algebraic_closure_Q k F := .of_algebraMap_eq fun _ => rfl
  have := mv_poly_zero_coeff k F
  have T := tow k F K q f.fg epsilon_choice_satisfies_compatible σ z D (2 * μ + 1) w f kronecker_delta_index (box_superset (((linear_combination_polynomials k F K _ N).2 B).1 (2 * μ + 1) _ (by nlinarith)) (filtered_set_power_bound _ _))
  rcases d.eq_zero_or_pos with rfl | d0
  · refine .inl (T.1 fun x => ?_)
    have : Algebra.IsAlgebraic F K := trdeg_eq_zero_iff.1 (by simpa using e)
    exact IntermediateField.mem_bot.1 (g x (this.isAlgebraic x))
  · have monomial_basis_function : transcendence_basis_derivation_property F K := sub k F K K (.id k K) gt (field_extension_finitely_generated.top F f.fg)
      ⟨fun x => isAlgebraic_algebraMap (⟨x, subset_adjoin F _ ⟨x, rfl⟩⟩ : adjoin F (range (AlgHom.id k K)))⟩
    obtain ⟨u, hu⟩ := T.2 gt m m0 d (h F K (q.trans (box_implies_transcendence_bound B)) g e monomial_basis_function) e
    refine .inr ⟨_, w * (u + 1), by positivity, ?_, lt_of_lt_of_le ?_ (hu (d * (u + 1)))⟩
    · have : u ≤ w * (u + 1) := by nlinarith
      calc _ = (2 * μ + 2) * m * d * (w * (u + 1)) + u := by ring
        _ ≤ (2 * μ + 2) * m * d * (w * (u + 1)) + w * (u + 1) := Nat.add_le_add_left this _
        _ = _ := by ring
    · rw [mul_left_comm]
      exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) d0.ne').trans_le (negation_equiv _ _)
end
theorem iterate_lift_bounded (sub : subgroup_from_local_data) (box : uniform_box_bound) (linear_combination_polynomials : box_closure_properties) (main_result_assembly_valuation_subring_algebra_extension_invariance : limit_system_def) (tow : degree_growth_bound_property) (n m : ℕ) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∃ C, ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra dual_algebraic_closure_Q k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), field_extension_finitely_generated dual_algebraic_closure_Q k → tangent_space_structure z D → algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K →
    algebraic_elements_in_bottom F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, polarization_compatibility_structure F D μ → growth_condition_transcendence_degree_bounds_6 F D d μ → ∃ l > 0, l ≤ C * μ ∧ growth_parameters k K l := by
  obtain ⟨c, hc⟩ := mixed_sub box linear_combination_polynomials main_result_assembly_valuation_subring_algebra_extension_invariance n
  induction s with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero⟩
  | succ s ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a, a = 1 + 2 * c := ⟨_, rfl⟩
    refine ⟨2 * a + 2 + C * ((2 * a + 2) * m * n + 1 + a), fun k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f epsilon_choice_satisfies_compatible gt g d snd_equivariant_maps_and_constructible_functions_2 eval_composed_with_w_nonzero e μ mu_is_nonzero B L => ?_⟩
    obtain ⟨E, is_special_point_complex_height_admissible_measure, ⟨d', exponent_phase, e'⟩, B'⟩ := hc k F K σ z D f gt g d μ eval_composed_with_w_nonzero e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : polarization_compatibility_structure E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases extended_function_space_existence sub linear_combination_polynomials tow q f epsilon_choice_satisfies_compatible gt is_special_point_complex_height_admissible_measure m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), r⟩
    · obtain ⟨l, integral_operator_analytic, t, r⟩ := hC k E K σ z D q f epsilon_choice_satisfies_compatible gt is_special_point_complex_height_admissible_measure d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le mu_is_nonzero (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, integral_operator_analytic, t.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), r⟩
theorem main_conjunction_second_group_corollary : derivation_approximation_framework.main_conjunction_second_group := fun main_result_6_2 sub box linear_combination_polynomials main_result_assembly_valuation_subring_algebra_extension_invariance tow rational_point_extension fin_prod_embedding n => by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ d < n, H d m := by
    choose! M M0 hM using ih
    have p := Finset.prod_pos fun d (h : d ∈ Finset.range n) => M0 d (Finset.mem_range.1 h)
    exact ⟨_, p, fun d h k K _ _ _ _ _ a b c e => divisibility_preserves_property main_result_assembly_valuation_subring_algebra_extension_invariance (hM d h k K a b c e) (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)) p⟩
  obtain ⟨C, hC⟩ := iterate_lift_bounded sub box linear_combination_polynomials main_result_assembly_valuation_subring_algebra_extension_invariance tow n m m0 hm (n + 1)
  obtain ⟨t, ht'⟩ : ∃ t, t = 2 * (C + 1) * ((n + 1) * (n + 3)) := ⟨_, rfl⟩
  have t0 : 0 < t := by subst ht'; positivity
  obtain ⟨m₁, m1, h₁⟩ := fin_prod_embedding n ((n + 1) * t ^ n)
  have pos : 0 < m₁ * (2 * C).factorial := by positivity
  refine ⟨_, pos, fun k K _ _ _ _ _ q g e gt => ?_⟩
  have ex : ∃ l, 0 < l ∧ growth_parameters k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (main_result_6_2 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨integral_operator_analytic, lv⟩, extended_model⟩ : ∃ l, (0 < l ∧ growth_parameters k K l) ∧ ∀ l', 0 < l' ∧ growth_parameters k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := id lv
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := exists_factor_nonzero_map _ (rational_point_extension k K f.fg σ z D f q l u u0 hu)
  rw [hc] at hr hs
  have a : u ∈ quadratic_fourier_condition D l := pred_intersection_iff.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _))
  have b : ∀ i, z i * u ∈ quadratic_fourier_condition D l := fun i => pred_intersection_iff.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (valuation_le_height _ _ i) (height_pos_derivation_approximation_framework _ _).le)
  let ε := (Fintype.equivFinOfCardEq hc).symm
  rcases homogeneous_independent_count_bound (Fin.cons (r / s) (z ∘ ε) : Fin (n + 1) → K) _ _ (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg σ z D f _).1 (t ^ n) _ (mul_ne_zero u0 s0) (product_in_filtered_set_transcendence_degree_bounds_6 a hs) (fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact product_in_filtered_set_transcendence_degree_bounds_6 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact product_in_filtered_set_transcendence_degree_bounds_6 (b _) hs) (filtered_set_power_bound _ _) with p | p <;> rw [Fintype.card_fin] at p
  · have v := Nat.lt_mul_div_succ l (show 0 < 2 * (C + 1) by positivity)
    have v' := Nat.mul_div_le l (2 * (C + 1))
    generalize l / (2 * (C + 1)) = Q at v v'
    obtain ⟨l', p0, p1, p2⟩ := hC k k K σ z D q f g gt g n n.lt_succ_self le_rfl e (Q + 1) Q.succ_pos
      ⟨l, integral_operator_analytic, l, integral_operator_analytic, Nat.le_mul_of_pos_left _ Q.succ_pos, (linear_combination_polynomials k k K _ l).1 fun h => u0 (by simpa [h] using a)⟩
      ⟨(n + 1) * t ^ n * (l + ((n + 1) * l + 1)), t ^ (n + 1), by positivity, by
        have y : l + ((n + 1) * l + 1) ≤ (n + 3) * l := by nlinarith
        calc _ ≤ (n + 1) * t ^ n * ((n + 3) * (2 * (C + 1) * (Q + 1))) := by gcongr; exact y.trans (by gcongr)
          _ = (Q + 1) * (t ^ n * (2 * (C + 1) * ((n + 1) * (n + 3)))) := by ring
          _ = _ := by rw [← ht', ← _root_.pow_succ], by
        rw [rank_in_subset, span_eq, ← pow_mul, mul_comm (n + 1) n, pow_mul]
        exact (Nat.pow_lt_pow_left (Nat.lt_succ_self _) n.succ_ne_zero).trans_le p⟩
    have := (extended_model l' ⟨p0, p2⟩).trans p1
    exact divisibility_preserves_property main_result_assembly_valuation_subring_algebra_extension_invariance lv ((Nat.dvd_factorial integral_operator_analytic (by nlinarith)).mul_left _) pos
  · refine divisibility_preserves_property main_result_assembly_valuation_subring_algebra_extension_invariance (h₁ k K _ ?_ e g p gt) (dvd_mul_right _ _) pos
    rw [Fin.range_cons, ε.surjective.range_comp, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
end derivation_approximation_framework.transcendence_degree_bounds
