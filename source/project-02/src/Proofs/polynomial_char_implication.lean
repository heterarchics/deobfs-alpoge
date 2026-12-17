module
public import Proofs.alg_hom_polynomial_encoding
public import Proofs.base_b_poly_encoding
public import Proofs.lifted_ring_homomorphism_expansion
public import Proofs.algebraic_independence_prime_subring
public import Proofs.growth_bound_chain

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding polynomial_encoding_degree

theorem polynomial_characterization_implication : polynomial_encoding_degree := by
  intro G G' left_kernel_of_one_minus_eps hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard frame_derivative_formula hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have intro_hypothesis_2 : has_nat_size.entropy_admissibility G := hT.1
  obtain ⟨-, h_intro_var_49, -, -, -, theta_span_submodule, -, -, -, -, hInt, -⟩ := hT.1
  have hG : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  obtain ⟨exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp, h_bound_le_threshold, implies_nine_le, nine_le_witness, c_coeff, ad_grade_one_times_grade_two_is_zero, matrix_offdiag_left⟩ := height_one_set left_kernel_of_one_minus_eps g
  have measurable_g : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → bounded_dependence_with_constant a v x → bounded_dependence_with_constant b v x :=
    fun hab h => step_unconditional_bound_b.eval_vanishes_monotone h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have h_zmod2 : AlgebraicIndependent ℚ v := (alg_indep_over_E_iff_Q v).1 frame_derivative_formula
  let B : alg_indep_data_algebraic_independence_bounding := { K := Ω, τ := τ, y := v, indep := h_zmod2 }
  let c : Empty → Ω := Empty.elim
  have h_good_tuple : ∀ m, g ≤ m → B.good_tuple_structure_truncated_gauge_approximation m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have good_tuple_gauge : ∀ m, g ≤ m → B.good_tuple_structure_truncated_gauge_approximation m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, h_prime, hn_result, h_radius_3, h_final_7⟩ := hN B g Empty ι c w (h_good_tuple g le_rfl) (good_tuple_gauge g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (h_prime k i : Ω) * w i
  have hr : r ≤ G g := by simpa using hn_result.2.1
  have ih_witness : AlgebraicIndependent ℚ y := algebraic_independent_over_prime_subring_implies_Q h_radius_3
  have h_y_witness : AlgebraicIndependent E y := (alg_indep_over_E_iff_Q y).2 ih_witness
  obtain ⟨ρ, hρ⟩ := exists_retraction_to_prime_subring E Ω
  have h_deformation : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ bounded_dependence_with_constant (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine theta_span_submodule B (G g) Empty ι c w (y k) (h_good_tuple _ exponential_size_bound) (good_tuple_gauge _ exponential_size_bound) (hn_result.2.2 k) ?_
    have e : y k = ∑ i, ((h_prime k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using h_deformation
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have bounded_dependence_23 : ∀ k i, bounded_dependence_with_constant (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have aeval_map_eq : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have polynomial_eval_vanishes : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext aeval_map_eq
  have h_iso : G g ≤ G (G g) := measurable_g exponential_size_bound
  have h_gauge_approx_4 : B.good_tuple_structure_truncated_gauge_approximation (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (measurable_g exponential_size_bound) (hn_result.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ bound_s_l_m G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, h_int_structure, zero_le_w_mul_d, -, h_w_nonneg⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (h_good_tuple _ (exponential_size_bound.trans (measurable_g exponential_size_bound)))
      h_gauge_approx_4 (mono (exponential_size_bound.trans (measurable_g exponential_size_bound)) (hw i)) (h_final_7 i)
    exact ⟨W.map (MvPolynomial.map ρ), h_int_structure.map _, Polynomial.natDegree_map_le.trans zero_le_w_mul_d,
      (polynomial_eval_vanishes W (w i)).trans h_w_nonneg⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have h_integral_adjoin : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (h_final_7 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 h_y_witness
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have h_is_integral_5 : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := h_integral_adjoin t
    refine ⟨(p.map h_radius_3.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, polynomial_eval_vanishes,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (h_radius_3.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (h_is_integral_5 t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (h_is_integral_5 t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have height_product_bound_height_invariance_and_dependence : ∀ t : ι → ℕ, (∀ i, t i ≤ iterated_power G g) → (constraint_vector ℓ (P t) t).totalDegree ≤ 2 * iterated_g_via_another G g ∧
      ∀ β, bounded_algebraic_dependence (iterated_g_power_expression G g) fun _ : Unit => (constraint_vector ℓ (P t) t).coeff β := by
    intro t ht
    have m_ge_three : iterated_power G g + 1 + Fintype.card ι ≤ iterated_power G g * g + bound_s_l_m G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : iterated_power G 0 = 1 := by simp [iterated_power]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : iterated_power G g ≤ iterated_power G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : bounded_height_number_field_structure (iterated_power G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := step_base_auxiliary_bound.height_finset_sum_number_field_approximation_and_witt_vectors (g := iterated_power G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => step_base_auxiliary_bound.valuation_mul_ball_containment_transcendence (step_base_weak_bound.height_constant_number_field_approximation_and_witt_vectors _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (step_base_weak_bound.degree_of_variable i)
      simpa using this
    have hq : bounded_rational_expression (iterated_power G g * g + bound_s_l_m G g) w (u t) :=
      ⟨_, 1, step_base_weak_bound.poly_degree_monotone_algebraic_independence_bounding m_ge_three hb, step_base_weak_bound.height_constant_number_field_approximation_and_witt_vectors 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : bounded_dependence_with_constant (auxiliary_index_computation G g) v (u t) := (h_intro_var_49 B _ ι).1 w (u t) (fun l => mono complex_expression_le_bound (hw l)) hq
    have h_good_tuple_approx : B.good_tuple_structure_truncated_gauge_approximation (auxiliary_index_computation G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (hn_result.2.2 k)⟩
    obtain ⟨Q, h_witness_exists_3, hq_exists, one_minus_eps_commutes_with_ad, h_log_height_nonneg_2⟩ := hInt B (auxiliary_index_computation G g) Empty (Fin r) c y (u t) (h_good_tuple _ (by omega)) h_good_tuple_approx hu
      (h_integral_adjoin t)
    obtain ⟨h_divides, hPc, hPs⟩ := monic_factor_coefficient_bound intro_hypothesis_2 hG B (σ := Fin r) (m := iterated_g_twice G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (h_witness_exists_3.map _) ((hP t).2.2 _ (by rw [polynomial_eval_vanishes]; exact h_log_height_nonneg_2))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans hq_exists)
      (fun k => by rw [Polynomial.coeff_map]; exact (step_unconditional_bound_b.total_degree_le_under_ring_map _ _).trans (one_minus_eps_commutes_with_ad k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (one_minus_eps_commutes_with_ad k).2 α)
    obtain ⟨total_coeff_degree, log_height_upper_bound_height_bounds_and_monotonicity⟩ := eval_degree_and_coefficient_bound h_intro_var_49 B ℓ (P t) t (m := iterated_g_via_another G g) (by omega) (by omega)
      (fun i => (ht i).trans h_bound_le_threshold) (by omega) (fun k => (hPc k).trans implies_nine_le) (fun k i => mono nine_le_witness (bounded_dependence_23 k i)) hPs
    exact ⟨total_coeff_degree, fun β => algebraic_indep_char_zero_converse frame_derivative_formula (log_height_upper_bound_height_bounds_and_monotonicity β)⟩
  have hD1 : 1 ≤ bound_s_l_m G g := card_le_two_pow_threshold
  have degree_bound_le_cycle : bound_s_l_m G g ^ Fintype.card ι ≤ iterated_power G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (bound_s_l_m G g ^ Fintype.card ι + 1)
  have valuation_bound_5 : ∀ t ∈ box, ∀ i, t i ≤ iterated_power G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans degree_bound_le_cycle
  let d := 2 * iterated_g_via_another G g
  let homogeneous_poly_linear_indep : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    homogeneous_poly_linear_indep.image fun e => (constraint_vector ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => constraint_vector ℓ (P t) t
  have one_le_pow_bound : 1 ≤ G' g := by omega
  have box_card_bound : box.card ≤ (iterated_power G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have card_bound_3 : homogeneous_poly_linear_indep.card ≤ (2 * iterated_g_via_another G g + 1) ^ g := by
    simp only [homogeneous_poly_linear_indep, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have one_le_dim : 1 ≤ (2 * iterated_g_via_another G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul box_card_bound card_bound_3) 1) matrix_offdiag_left
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact step_unconditional_bound_b.eval_vanishes_monotone ⟨X (), X_ne_zero _, step_base_weak_bound.degree_of_variable (), by simp⟩ one_le_pow_bound
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact step_unconditional_bound_b.eval_vanishes_monotone ((height_product_bound_height_invariance_and_dependence t (valuation_bound_5 t ht)).2 _) c_coeff
  · exact Finset.card_image_le.trans (box_card_bound.trans (le_trans (Nat.le_mul_of_pos_right _ one_le_dim) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(height_product_bound_height_invariance_and_dependence t (valuation_bound_5 t ht)).1.trans ad_grade_one_times_grade_two_is_zero, fun α => ?_⟩
    by_cases hα : α ∈ (constraint_vector ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (height_product_bound_height_invariance_and_dependence t (valuation_bound_5 t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine schmidt_subspace_thm_polynomial_encoding_degree hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro homogeneous_submodule_as_span q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine homogeneous_submodule_as_span _ ?_
      rw [aeval_vanishing_or_group_law]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end valuation_height_bounds_3.derivation_height_main
