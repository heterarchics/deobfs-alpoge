import Proofs.ultrapower_poly_evaluation
set_option autoImplicit false

namespace transcendence_bounded_freeness.asymptotic_height_bound
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal
noncomputable section
variable {σ : ultrafilter_limit_structure_reduction_valuation_roth}

theorem valuation_ne_top_on_adjoin {S : Set σ.Q} (h : ∀ a ∈ S, σ.norm_tuple ![1, a] ≠ ⊤) {a : σ.Q} (ha : a ∈ adjoin ℚ S) : σ.norm_tuple ![1, a] ≠ ⊤ := by
  have k : ∀ {a b c g : σ.Q}, σ.norm_tuple ![1, a] ≠ ⊤ → σ.norm_tuple ![1, b] ≠ ⊤ → g ≠ 0 → (∀ O : ValuationSubring σ.Q,
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) → σ.norm_tuple ![1, c] ≠ ⊤ :=
    fun p q g_at_base e => ne_top_of_le_ne_top (add_ne_top.2 ⟨p, q⟩) (σ.valuation_subring_measure_bound g_at_base fun O _ => e O)
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap q => simpa only [map_ratCast, eq_ratCast] using (σ.algebra_map_preserves_valuation (q : dual_algebraic_closure_Q)).2.2
  | add a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add a b).trans (max_le
        (le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)) (le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))))
  | inv a _ p =>
    rcases eq_or_ne a 0 with rfl | a0
    · rwa [_root_.inv_zero]
    exact k p p a0 fun O => by
      rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ ((map_ne_zero _).2 a0), max_comm]
      exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _)
  | mul a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul, O.valuation.map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
theorem valuation_ne_top_on_integral_closure (D : full_data_transcendence_bounded_freeness σ) {a : σ.Q} (ha : a ∈ D.E) : σ.norm_tuple ![1, a] ≠ ⊤ := valuation_ne_top_on_adjoin (by
  rintro _ ⟨p, rfl⟩
  exact ne_top_of_le_ne_top (D.one.trans_ne one_ne_top) (σ.measure_monotonicity_subset
    (fun e => one_ne_zero (congrFun e 0)) (Fin.forall_fin_two.2 ⟨⟨(p.1, 0), (D.mem p.1).2.symm⟩, p, rfl⟩))) ha
theorem valuation_span_power_bound_generic_point_valuation {Ω ι : Type} [Field Ω] [Fintype ι] (O : ValuationSubring Ω) {G : MvPolynomial ι Ω} {t : ℕ} (h : G.IsHomogeneous t)
    (z : ι → Ω) (w : Ω) {d} (hd : ∀ α ∈ G.support, O.valuation (G.coeff α * w) ≤ d) :
    O.valuation (aeval z G * w) ≤ value_group_of_family O z ^ t * d := by
  rw [show aeval z G = eval z G from rfl, eval_eq', Finset.sum_mul]
  refine O.valuation.map_sum_le fun α a => ?_
  rw [mul_right_comm, mul_comm, map_mul, map_prod]
  refine mul_le_mul' ?_ (hd α a)
  have e : ∑ j, α j = t := (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O z j) _)
theorem valuation_bound_from_polynomial_system {Ω τ : Type} [Field Ω] [Fintype τ] {M δ t : ℕ} {I : Ideal (tangent_space_structure M Ω)} {F : Fin (M + 1) → tangent_space_structure M Ω}
    {G : Fin (M + 1) → Fin (M + 1) → tangent_space_structure M Ω} (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t)
    (c : τ → Ω) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {z : Fin (M + 1) → Ω} (z0 : z ≠ 0) (zero_mem_I : I ≤ witt_ideal Ω z)
    (O : ValuationSubring Ω) : value_group_of_family O z ^ δ ≤ value_group_of_family O fun p : τ × Fin (M + 1) => c p.1 * primrec_fst_of_tuple F z p.2 := by
  obtain ⟨k, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
  obtain ⟨l, integral_operator_analytic⟩ := Function.ne_iff.1 z0
  have v0 : 0 < value_group_of_family O z := (zero_lt_iff.2 ((map_ne_zero _).2 integral_operator_analytic)).trans_le (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O z l)
  have e1 : z k ^ (t + δ) = ∑ j, aeval z (G k j) * primrec_fst_of_tuple F z j := by
    have : aeval z _ = 0 := zero_mem_I (hG k).1
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, primrec_fst_of_tuple] using this
  refine le_of_mul_le_mul_left ?_ (pow_pos v0 t)
  rw [← pow_add, show value_group_of_family O z ^ (t + δ) = O.valuation (z k ^ (t + δ)) from (congrArg (· ^ _) e).trans (map_pow _ _ _).symm, e1]
  exact O.valuation.map_sum_le fun j _ => valuation_span_power_bound_generic_point_valuation O ((hG k).2 j) z _ fun α a => let ⟨u, hu⟩ := hc k j α a
    hu ▸ ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun p : τ × Fin (M + 1) => c p.1 * primrec_fst_of_tuple F z p.2) (u, j)
theorem valuation_le_coefficient_from_system (D : exterior_clifford_module_structure σ) {t : ℕ} {G : Fin (D.M + 1) → Fin (D.M + 1) → tangent_space_structure D.M σ.Q}
    (hG : ∀ i, X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t) {τ : Type} [Fintype τ] {c : τ → σ.Q}
    (c0 : c ≠ 0) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {x} (hx : x ∈ D.P) : σ.norm_tuple x ≤ σ.norm_tuple c := by
  obtain ⟨z, z0, zero_mem_I, hz⟩ := exists_dominating_element_for_scale_invariant_function D hx (fun _ => weighted_sum_sieve_parameters_and_approximation) fun _ _ z => height_smul_invariant_reduction_valuation_roth z
  obtain ⟨C, hC⟩ := σ.valuation_inequality_to_logarithmic_bound z (fun p : τ × Fin (D.M + 1) => c p.1 * primrec_fst_of_tuple D.F z p.2) z0 D.δ 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one]
    exact valuation_bound_from_polynomial_system hG c hc z0 zero_mem_I O
  have := σ.upper_density_comparison (f := fun i => weighted_sum_sieve_parameters_and_approximation fun j => σ.rep (x j) i) (g := fun i => weighted_sum_sieve_parameters_and_approximation fun j => σ.rep (c j) i) (C := C)
    zero_le_one zero_le_one (by
      filter_upwards [hC, hz, eventually_all.2 fun p : τ × Fin (D.M + 1) => σ.ultraproduct_rep_mul (c p.1) (primrec_fst_of_tuple D.F z p.2), σ.nonzero_family_nonzero_ae c0,
        σ.nonzero_family_nonzero_ae (mt (D.nd z zero_mem_I) z0)] with i h1 h2 h3 h4 h5
      rw [funext h3, height_mul_additive h4 h5, Nat.cast_one] at h1
      linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D.δ by exact_mod_cast D.two) (abs_log_height_nonneg fun j => σ.rep (z j) i),
        h2.1, h2.2])
  rwa [ofReal_one, one_mul, one_mul] at this

theorem hb : bounded_value_group_property := fun σ D => by
  obtain ⟨t, G, h⟩ := (main_result_5_2 σ D.toexterior_clifford_module_structure).2.2 D.E D.rel_iff_char_equiv
  exact ⟨_, σ.option_measure_finite (fun u : Σ p : Fin (D.M + 1) × Fin (D.M + 1), (G p.1 p.2).support =>
    (G u.1.1 u.1.2).coeff u.2) fun u => valuation_ne_top_on_integral_closure D (((h _).2 _).2 _), fun x => valuation_le_coefficient_from_system D.toexterior_clifford_module_structure (fun i => ⟨(h i).1, fun j => ((h i).2 j).1⟩)
      (fun e => one_ne_zero (congrFun e none)) fun i j α a => ⟨some ⟨(i, j), α, a⟩, rfl⟩⟩

end
end transcendence_bounded_freeness.asymptotic_height_bound
