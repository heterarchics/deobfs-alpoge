import Proofs.approximation_height_chain
import Proofs.normalized_log_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.germ_extension_valuation
open Filter reduction_valuation_roth E291425 ENNReal Polynomial
noncomputable section

theorem valuation_bound_for_nonunit {ι : Type} [Fintype ι] (σ : ultrafilter_limit_structure_reduction_valuation_roth) (s : ι → σ.Q) (h : ∀ a ∈ ratio_in_field s, σ.choice_admissibility a) (h0 : ∀ i, s i ≠ 0)
    (i : ι) : σ.outer_measure {q | (σ.valuation_subring_from_family q).valuation (s i) ≠ value_group_of_family (σ.valuation_subring_from_family q) s} ≤ σ.norm_tuple s := by
  have h1 := σ.additive_pair_u_zero s i 1 (h0 i)
  rw [Nat.cast_one, one_mul, ← add_zero (σ.outer_measure _), ← σ.mass_zero_for_integral_elements (fun j => s i / s j) fun j => h _ ⟨i, j, rfl⟩] at h1
  refine (σ.outer_measure_monotone_ultraproduct_valuation_measure _ _ fun q hq => or_iff_not_imp_right.2 fun e => ?_).trans ((σ.outer_measure_subadditive_ultraproduct_valuation_measure _ _).trans h1)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => (σ.valuation_subring_from_family q).valuation (s i)
  have p := zero_lt_iff.2 ((map_ne_zero (σ.valuation_subring_from_family q).valuation).2 (h0 j))
  have := (σ.mk_element_valuation_properties q).2.2 (s i / s j) (not_not.1 fun e' => e ⟨j, e'⟩) (by
    rw [map_div₀, div_lt_one₀ p, ← hj]
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => (σ.valuation_subring_from_family q).valuation (s i)) (Finset.mem_univ i)) hq)
  rwa [map_div₀, div_le_iff₀ p, ← hj, ← pow_one ((σ.valuation_subring_from_family q).valuation (σ.mk_element_from_family q))] at this

theorem valuation_of_pair {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : Ω) : value_group_of_family O ![1, a] = max 1 (O.valuation a) := by
  simp [value_group_of_family, Finset.univ_fin2]

theorem exists_B_matching_F : ∃ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (T : σ.Q), σ.choice_admissibility T ∧ σ.norm_tuple ![1, T] = 1 ∧ Transcendental dual_algebraic_closure_Q T := by
  have hh : ∀ n : ℕ, weighted_sum_sieve_parameters_and_approximation ![1, ((n + 1 : ℕ) : dual_algebraic_closure_Q)] = Real.log (n + 1 : ℕ) := fun n => by
    obtain ⟨K⟩ : Nonempty number_field_data := ⟨number_field_data.gen fun _ : Unit => 1⟩
    have h1 := (norm_compatible_with_embedding K fun j => algebraMap ℚ K.F (![1, ((n + 1 : ℕ) : ℚ)] j)).trans (normalized_log_height_ring_hom_invariant (algebraMap ℚ K.F) _)
    rw [log_house, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight,
      Rat.logHeight₁_natCast] at h1
    refine Eq.trans (congrArg weighted_sum_sieve_parameters_and_approximation (funext fun j => ?_)) h1
    fin_cases j <;> simp
  obtain ⟨σ, n, left_kernel_of_one_minus_eps, hn⟩ : ∃ (σ : ultrafilter_limit_structure_reduction_valuation_roth) (n : σ.I → ℕ), (∀ i, Real.log (n i + 1 : ℕ) = σ.J i) ∧
      ∀ c, ∀ᶠ i in σ.U, c < n i := ⟨⟨ℕ, hyperfilter ℕ, fun n => Real.log (n + 1 : ℕ), (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mono_left Nat.hyperfilter_le_atTop⟩, id,
    fun _ => rfl, fun c => Nat.hyperfilter_le_atTop (eventually_gt_atTop c)⟩
  obtain ⟨T, r⟩ : ∃ T : σ.Q, ∀ᶠ i in σ.U, σ.rep T i = ((n i + 1 : ℕ) : dual_algebraic_closure_Q) :=
    ⟨_, σ.rep_of_coe_eventually_eq fun i => ((n i + 1 : ℕ) : dual_algebraic_closure_Q)⟩
  have g : σ.norm_tuple ![1, T] = 1 := (σ.upper_density_congr ((r.and σ.rep_one_eventually).mono fun i h => Eq.trans (congrArg weighted_sum_sieve_parameters_and_approximation
    (funext fun j => by fin_cases j; exacts [h.2, h.1])) ((hh (n i)).trans (left_kernel_of_one_minus_eps i)))).trans σ.upper_density_J_eq_one
  refine ⟨σ, T, ⟨⟨1, r.mono fun n h => ?_⟩, ?_, g.trans_ne one_ne_top⟩, g, fun h => ?_⟩
  · rw [h, ← map_natCast (algebraMap ℚ dual_algebraic_closure_Q), minpoly.eq_X_sub_C, natDegree_X_sub_C]
  · obtain ⟨c, hc⟩ := height_bounded_on_finite_ext ⊥
    have := σ.upper_density_comparison (f := fun i => conductor_measure (σ.rep T i)) (g := σ.J) (C := c) zero_le_one le_rfl (r.mono fun n h => by
      rw [h, one_mul, zero_mul, zero_add]; exact hc _ (natCast_mem _ _))
    rwa [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one dual_algebraic_closure_Q T
      (IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q (minpoly.irreducible h.isIntegral))
    have e := (r.and (σ.pred_comp_constant c)).mono fun _ h => h.1.symm.trans h.2
    obtain ⟨i, h1⟩ := e.exists
    obtain ⟨i', h2, h3⟩ := (e.and (hn (n i))).exists
    exact h3.ne (Nat.succ_injective (Nat.cast_injective (h1.trans h2.symm)))

section
variable {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] {O : ValuationSubring Ω} (hO : Over dual_algebraic_closure_Q O) {T : Ω}
include hO

theorem valuation_of_nonzero_algebra_map {c : dual_algebraic_closure_Q} (h : c ≠ 0) : O.valuation (algebraMap dual_algebraic_closure_Q Ω c) = 1 := hO.over_nonzero_valuation_eq_one h

theorem root_valuation_bound_monic_polynomial {a : dual_algebraic_closure_Q[X]} {m : ℕ} (h : a.natDegree ≤ m) : O.valuation (aeval T a) ≤ max 1 (O.valuation T) ^ m := by
  rw [aeval_eq_sum_range]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO _⟩)).trans ((pow_le_pow_left' (le_max_right 1 _) i).trans
    (pow_le_pow_right' (le_max_left _ _) ((Nat.le_of_lt_succ (Finset.mem_range.1 hi)).trans h)))

theorem valuation_aeval_linear_factor (P : dual_algebraic_closure_Q) : O.valuation (aeval T (X - C P)) = max 1 (O.valuation T) ∨
    O.valuation (aeval T (X - C P)) < 1 ∧ max 1 (O.valuation T) = 1 := by
  rcases le_or_gt (O.valuation T) 1 with h | h
  · have := root_valuation_bound_monic_polynomial hO (T := T) (natDegree_X_sub_C_le P)
    rw [pow_one, max_eq_left h] at this
    rw [max_eq_left h]
    exact this.eq_or_lt.imp_right fun h => ⟨h, rfl⟩
  · rw [max_eq_right h.le, map_sub, aeval_X, aeval_C]
    exact .inl (O.valuation.map_sub_eq_of_lt_left ((O.valuation_le_one ⟨_, hO P⟩).trans_lt h))

theorem valuation_aeval_nonvanishing {P : dual_algebraic_closure_Q} (h : O.valuation (aeval T (X - C P)) < 1) (h1 : max 1 (O.valuation T) = 1) {a : dual_algebraic_closure_Q[X]}
    (h0 : a.eval P ≠ 0) : O.valuation (aeval T a) = 1 := by
  obtain ⟨b, e⟩ := X_sub_C_dvd_sub_C_eval (p := a) (a := P)
  have := root_valuation_bound_monic_polynomial hO (T := T) (le_refl b.natDegree)
  rw [h1, one_pow] at this
  rw [eq_add_of_sub_eq' e, map_add, aeval_C, O.valuation.map_add_eq_of_lt_left, valuation_of_nonzero_algebra_map hO h0]
  rw [valuation_of_nonzero_algebra_map hO h0, map_mul, map_mul]
  exact (mul_le_of_le_one_right' this).trans_lt h

end

theorem valuation_sum_aeval_degree_bound {σ : ultrafilter_limit_structure_reduction_valuation_roth} {T : σ.Q} (g1 : σ.norm_tuple ![1, T] = 1) {ι : Type} [Fintype ι] (a : ι → dual_algebraic_closure_Q[X]) {d : ℕ}
    (hd : ∀ i, (a i).natDegree ≤ d) : σ.norm_tuple (fun i => aeval T (a i)) ≤ d := by
  by_cases h : (fun i => aeval T (a i)) = 0
  · rw [h]; exact (σ.constant_zero_ultraproduct_valuation_measure 0).trans_le zero_le
  have := σ.valuation_bound_by_minpoly_degree _ ![1, T] h 1 d one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, valuation_of_pair]
    exact Finset.sup_le fun i _ => root_valuation_bound_monic_polynomial hO (hd i)
  rwa [Nat.cast_one, one_mul, g1, mul_one] at this

theorem fiber_card {σ : ultrafilter_limit_structure_reduction_valuation_roth} {T : σ.Q} (hT : σ.choice_admissibility T) (g1 : σ.norm_tuple ![1, T] = 1) (tr : Transcendental dual_algebraic_closure_Q T)
    {B κ : Type} [Fintype B] [Fintype κ] {j : B → σ.Q} {u : B → κ → σ.Q} {m : ℕ} (hb : σ.bounded_approximation_def j u m)
    {x : Fin 3 → dual_algebraic_closure_Q[X]} (x0 : ∀ i, x i ≠ 0) (standard_derivative_on_ratfunc : ∀ i, (x i).natDegree ≤ m) (β₀ : B) {c : dual_algebraic_closure_Q} (c0 : c ≠ 0)
    (ring_int_embedding : j β₀ * (aeval T (x 1) / aeval T (x 0) * (aeval T (x 2) / aeval T (x 0)) * algebraMap dual_algebraic_closure_Q σ.Q c) = 1)
    (u0 : ∀ k, (∃ i, u β₀ k = aeval T (x i) / aeval T (x 0)) ∨ ∃ c ≠ 0, u β₀ k = algebraMap dual_algebraic_closure_Q σ.Q c)
    (S : Finset dual_algebraic_closure_Q) (h : ∀ P ∈ S, (∀ i, (x i).eval P ≠ 0) ∧ ∃ (β : B) (a b : dual_algebraic_closure_Q[X]), a.eval P ≠ 0 ∧
      j β * aeval T ((X - C P) ^ 2 * b) = aeval T a) : S.card ≤ 4 * m := by
  classical
  have n0 : ∀ a : dual_algebraic_closure_Q[X], a ≠ 0 → aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  obtain ⟨E, hE⟩ := σ.exists_nnreal_scaled_below
  have sum_is_type_fn : ∀ {ι : Type} (a : ι → dual_algebraic_closure_Q[X]), ∀ y ∈ ratio_in_field fun i => aeval T (a i), σ.choice_admissibility y := by
    have : ∀ a : dual_algebraic_closure_Q[X], aeval T a ∈ E := fun a => by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    rintro ι a _ ⟨i, k, rfl⟩
    exact (hE _).1 (div_mem (this _) (this _))
  have t0 : ![1, T] ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  obtain ⟨ι', _, a', a1, a2, -⟩ := σ.exists_power_family ![1, T] (S.card * 2)
  let l : S → Fin 2 → dual_algebraic_closure_Q[X] := fun P => ![1, X - C P.1]
  have integral_operator_analytic : ∀ P i, l P i ≠ 0 := fun P i => by fin_cases i; exacts [one_ne_zero, X_sub_C_ne_zero _]
  have A : ∀ O : ValuationSubring σ.Q, (∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)) →
      O.valuation (j β₀ / (∏ P ∈ S, aeval T (X - C P)) ^ 2) * value_group_of_family O a' ≤ O.valuation (j β₀) ^ 1 * value_group_of_family O a' ^ 0 :=
    fun O h => by
    rw [a1, valuation_of_pair, map_div₀, map_pow, map_prod, Finset.prod_congr rfl h, Finset.prod_const, ← pow_mul, pow_one,
      pow_zero, mul_one, div_mul_cancel₀ _ (pow_ne_zero _ (zero_lt_one.trans_le (le_max_left _ _)).ne')]
  have m1 := σ.main_inequality_mass a' (a2 t0) hb 1 0 0 (div_ne_zero (left_ne_zero_of_mul_eq_one ring_int_embedding) (pow_ne_zero 2
    (Finset.prod_ne_zero_iff.2 fun P (_ : P ∈ S) => n0 _ (X_sub_C_ne_zero P)))) ∅
    ({q | ∃ i, (σ.valuation_subring_from_family q).valuation (aeval T (x i)) ≠ value_group_of_family (σ.valuation_subring_from_family q) fun i => aeval T (x i)} ∪
      ⋃ P : S, {q | (σ.valuation_subring_from_family q).valuation (aeval T (l P 1)) ≠ value_group_of_family (σ.valuation_subring_from_family q) fun i => aeval T (l P i)})
    (fun O hO => ?_) (fun q hq => ⟨β₀, fun k => ?_, A _ fun P hP => (valuation_aeval_linear_factor (σ.valuation_subring_over_base_ultraproduct_valuation_measure q) P).resolve_right fun e => ?_⟩)
    fun _ h => h.elim
  · have rho_inv_mul_eq_one := σ.valuation_bound_by_minpoly_degree ![1, T] a' t0 (S.card * 2) 1 one_ne_zero fun O _ => by rw [map_one, one_mul, pow_one, a1]
    have implication_chain_14 := (σ.mass_nonunit_bound _ (sum_is_type_fn x) fun i => n0 _ (x0 i)).trans (mul_le_mul' le_rfl (valuation_sum_aeval_degree_bound g1 x standard_derivative_on_ratfunc))
    have galois_division_valuation := σ.mass_union_finite_bound _ _ fun P : S => (valuation_bound_for_nonunit σ _ (sum_is_type_fn (l P)) (fun i => n0 _ (integral_operator_analytic P i)) 1).trans
      (valuation_sum_aeval_degree_bound g1 (l P) (d := 1) fun i => by
        fin_cases i; exacts [natDegree_one.trans_le zero_le_one, natDegree_X_sub_C_le _])
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,    mul_one, g1, Fintype.card_coe,
      Fintype.card_fin] at m1 rho_inv_mul_eq_one implication_chain_14 galois_division_valuation
    have transfer_integral_closure := rho_inv_mul_eq_one.trans (m1.trans (add_le_add le_rfl ((σ.outer_measure_subadditive_ultraproduct_valuation_measure _ _).trans (add_le_add implication_chain_14 galois_division_valuation))))
    have : S.card * 2 ≤ m + (3 * m + S.card) := by exact_mod_cast transfer_integral_closure
    omega
  · by_cases e : ∀ P ∈ S, O.valuation (aeval T (X - C P)) = max 1 (O.valuation T)
    · exact ⟨β₀, A O e⟩
    push Not at e
    obtain ⟨P, hP, e⟩ := e
    obtain ⟨e1, e2⟩ := (valuation_aeval_linear_factor hO P).resolve_left e
    obtain ⟨h1, β, a, b, h2, h3⟩ := h P hP
    have nat_index_eq := congrArg O.valuation ring_int_embedding
    have pair_two_eq_add := congrArg O.valuation h3
    have pair_three_eq_mul := root_valuation_bound_monic_polynomial hO (T := T) (le_refl b.natDegree)
    simp only [map_mul, map_div₀, map_one, valuation_aeval_nonvanishing hO e1 e2 (h1 _), valuation_of_nonzero_algebra_map hO c0, div_one, mul_one] at nat_index_eq
    rw [valuation_aeval_nonvanishing hO e1 e2 h2, map_mul, map_mul, map_mul, map_pow, map_pow, ← mul_assoc] at pair_two_eq_add
    rw [e2, one_pow] at pair_three_eq_mul
    refine ⟨β, ?_⟩
    rw [a1, valuation_of_pair, e2, one_pow, one_pow, mul_one, mul_one, pow_one, map_div₀, nat_index_eq, map_pow, map_prod,
      Finset.prod_eq_single_of_mem P hP fun P' _ n => valuation_aeval_nonvanishing hO e1 e2 (by simpa [sub_eq_zero] using n.symm),
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((_root_.map_ne_zero _).2 (n0 _ (X_sub_C_ne_zero P)))))]
    exact pair_two_eq_add.ge.trans (mul_le_of_le_one_right' pair_three_eq_mul)
  · rcases u0 k with ⟨i, e⟩ | ⟨c, c0, e⟩
    · have v : ∀ i, (σ.valuation_subring_from_family q).valuation (aeval T (x i)) = _ := fun i => not_not.1 fun e => hq (.inl ⟨i, e⟩)
      rw [e, map_div₀, (v i).trans (v 0).symm, div_self ((_root_.map_ne_zero _).2 (n0 _ (x0 0)))]
    · rw [e, valuation_of_nonzero_algebra_map (σ.valuation_subring_over_base_ultraproduct_valuation_measure q) c0]
  · refine hq (.inr (Set.mem_iUnion.2 ⟨⟨P, hP⟩, (e.1.trans_le (le_trans (le_of_eq ?_) (Finset.le_sup
      (f := fun i => (σ.valuation_subring_from_family q).valuation (aeval T (l ⟨P, hP⟩ i))) (Finset.mem_univ 0)))).ne⟩))
    simp [l]

end
end height_chain_conjectures.germ_extension_valuation
