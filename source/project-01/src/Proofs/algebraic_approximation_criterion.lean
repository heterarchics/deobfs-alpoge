import Proofs.computable_gaussian_approx
import Proofs.galois_stable_product_condition
import Proofs.computable_choice_limit

namespace number_field_discriminant_height_bounds

open Complex number_field_discriminant_height_bounds.prime_ideal_containment_set number_field_discriminant_height_bounds.recursively_enumerable_predicates_2 Polynomial Filter Topology

def algebraic_approximation_criterion (u : algebraic_closure_Q_galois_stabilizer_arithmetic) (ρ : ℂ) (n : ℕ) : Prop :=
  ∃ f : List ℤ, (∃ a ∈ f, a ≠ 0) ∧
    (∀ y : algebraic_closure_Q_galois_stabilizer_arithmetic, ev (f.map fun a : ℤ => (a : algebraic_closure_Q_galois_stabilizer_arithmetic)) y = 0 → ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, g u = y) ∧
    ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ < ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖

theorem aeval_list_eval_eq_sum (f : List ℤ) (ρ : ℂ) :
    aeval ρ (recursively_enumerable_predicates_2.map_aeval_2 f) = ∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i := by
  simp [recursively_enumerable_predicates_2.map_aeval_2, aeval_monomial]

theorem ring_hom_commutes_with_polynomial_evaluation (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g : ℤ[X]) (z : algebraic_closure_Q_galois_stabilizer_arithmetic) : e (aeval z g) = aeval (e z) g := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem root_lifting_through_ring_hom (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {g : ℤ[X]} (h0 : g ≠ 0) {w : ℂ} (h : aeval w g = 0) :
    ∃ z : algebraic_closure_Q_galois_stabilizer_arithmetic, aeval z g = 0 ∧ e z = w := by
  have h1 : g.map (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic).injective_int).2 h0
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (algebraMap ℤ algebraic_closure_Q_galois_stabilizer_arithmetic))).mem_range_of_isRoot h1
    (i := e) (x := w) (by
      rw [IsRoot, Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), eval_map,
        ← aeval_def, h])
  exact ⟨z, e.injective (by rw [ring_hom_commutes_with_polynomial_evaluation, hz, h, map_zero]), hz⟩

theorem ring_hom_to_complex_exists : Nonempty (algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) :=
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ).toRingHom⟩

theorem ring_homs_differ_by_automorphism (e e' : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) : ∃ σ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ z, e' z = e (σ z) := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  let _ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := e.toAlgebra
  have : IsScalarTower ℚ algebraic_closure_Q_galois_stabilizer_arithmetic ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' algebraic_closure_Q_galois_stabilizer_arithmetic).toRingEquiv, fun z => (φ.restrictNormal_commutes algebraic_closure_Q_galois_stabilizer_arithmetic z).symm⟩

theorem algebraic_approximation_criterion.sound {u : algebraic_closure_Q_galois_stabilizer_arithmetic} {ρ : ℂ} {n : ℕ} (h : algebraic_approximation_criterion u ρ n) :
    ∃ e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ, ‖e u - ρ‖ < 1 / 2 ^ n := by
  obtain ⟨f, h0, h1, h2⟩ := h
  obtain ⟨e⟩ := ring_hom_to_complex_exists
  by_contra hc
  push Not at hc
  have g_at_base := eval_ne_zero_of_ne_zero.2 h0
  have g1 : (recursively_enumerable_predicates_2.map_aeval_2 f).map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 g_at_base
  rw [← aeval_list_eval_eq_sum, ← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int] at h2
  have a1 : (1 : ℝ) ≤ ‖algebraMap ℤ ℂ (recursively_enumerable_predicates_2.map_aeval_2 f).leadingCoeff‖ := by
    rw [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 g_at_base)
  have a2 : ∀ s : Multiset ℂ, (∀ w ∈ s, 1 / 2 ^ n ≤ ‖ρ - w‖) →
      (1 / 2 ^ n : ℝ) ^ s.card ≤ ‖(s.map (ρ - ·)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs w (by simp)) (ih fun x hx => hs x (by simp [hx])) (by positivity)
        (norm_nonneg _)
  have a3 := a2 ((recursively_enumerable_predicates_2.map_aeval_2 f).map (algebraMap ℤ ℂ)).roots fun w hw => by
    have := (mem_roots g1).1 hw
    rw [IsRoot, eval_map_algebraMap] at this
    obtain ⟨y, parameter_y_at_least_one, y2⟩ := root_lifting_through_ring_hom e g_at_base this
    obtain ⟨σ, hσ⟩ := h1 y ((aeval_poly_from_int_list_eq_ev f y).symm.trans parameter_y_at_least_one)
    have := hc (e.comp (σ : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic))
    rw [norm_sub_rev, ← y2, ← hσ]
    exact this
  have a_le_t_minus_invR_times_J_with_Q : ((recursively_enumerable_predicates_2.map_aeval_2 f).map (algebraMap ℤ ℂ)).roots.card ≤ f.length :=
    (card_roots' _).trans (natDegree_map_le.trans ((nat_degree_le_length_sub_one f).trans (by omega)))
  have iterated_double_bound_ackermann_five : (1 / 2 ^ n : ℝ) ^ f.length ≤ (1 / 2 ^ n : ℝ) ^ _ :=
    pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) a_le_t_minus_invR_times_J_with_Q
  have iterate_ack_four_le_ack_six : ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ = (1 / 2 ^ n : ℝ) ^ f.length := by simp
  rw [iterate_ack_four_le_ack_six] at h2
  nlinarith [norm_nonneg (Multiset.map (ρ - ·) ((recursively_enumerable_predicates_2.map_aeval_2 f).map (algebraMap ℤ ℂ)).roots).prod]

theorem algebraic_approximation_criterion.of_target (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (u : algebraic_closure_Q_galois_stabilizer_arithmetic) (n : ℕ) : ∀ᶠ ρ in 𝓝 (e u), algebraic_approximation_criterion u ρ n := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  have hu : IsAlgebraic ℚ u := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic u
  obtain ⟨g, g_at_base, hg⟩ : ∃ g : ℤ[X], g ≠ 0 ∧ ∀ y : algebraic_closure_Q_galois_stabilizer_arithmetic, aeval y g = 0 ↔ aeval y (minpoly ℚ u) = 0 := by
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ u),
      fun h => minpoly.ne_zero hu.isIntegral (IsFractionRing.integerNormalization_eq_zero_iff.1 h),
      fun y => ?_⟩
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ u)
    rw [← aeval_map_algebraMap ℚ, h]
    have := nonZeroDivisors.ne_zero hb
    simp [this]
  obtain ⟨f, rfl⟩ : ∃ f, recursively_enumerable_predicates_2.map_aeval_2 f = g := by
    refine ⟨(List.range (g.natDegree + 1)).map g.coeff, ?_⟩
    ext i
    rw [dual_finsupp_coeff_eq_phi]
    by_cases hi : i < g.natDegree + 1
    · simp [hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc : Continuous fun ρ : ℂ =>
      ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ := by fun_prop
  have h0 : ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * e u ^ i‖ <
      ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ := by
    rw [← aeval_list_eval_eq_sum, ← ring_hom_commutes_with_polynomial_evaluation, (hg u).2 (minpoly.aeval ℚ u), map_zero, norm_zero]
    simp
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with ρ hρ
  refine ⟨f, eval_ne_zero_of_ne_zero.1 g_at_base, fun y hy => ?_, hρ⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hu ((hg y).1 ((aeval_poly_from_int_list_eq_ev f y).trans hy))
  exact ⟨σ.toRingEquiv, hσ⟩

theorem inverse_power_of_two_is_summable {A : Type} [Primcodable A] {n : A → ℕ} (hn : Computable n) :
    low_rank_decomposition_circuit_complexity_encoding_3 fun a => (2 : ℂ)⁻¹ ^ n a :=
  low_rank_decomposition_circuit_complexity_encoding_3.pow (f := fun _ => (2 : ℂ)⁻¹)
    (((low_rank_decomposition_circuit_complexity_encoding_3.padic_alg_cl_nat_cast (Computable.const 2)).inv_2 fun _ => by norm_num).computable_rep_preserved_under_eq fun _ => by simp) hn

theorem algebraic_approximation_criterion.replace_form [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] {A : Type} [Primcodable A] {u : A → algebraic_closure_Q_galois_stabilizer_arithmetic} {ρ : A → ℂ}
    {n : A → ℕ} (hu : Computable u) (hρ : low_rank_decomposition_circuit_complexity_encoding_3 ρ) (hn : Computable n) :
    REPred fun a => algebraic_approximation_criterion (u a) (ρ a) (n a) := by
  obtain ⟨R, r1, r2⟩ := exists_computable_root_finder
  have h1 : ComputablePred fun x : A × List ℤ => (∃ a ∈ x.2, a ≠ 0) ∧
      ∀ y ∈ R (x.2.map fun a : ℤ => (a : algebraic_closure_Q_galois_stabilizer_arithmetic)), ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, [u x.1].map g = [y] :=
    computable_pred_and_computable_function_closure_5 (computable_pred_exists_mem_list_computable_function_closure_5 (r := fun _ (a : ℤ) => a ≠ 0) (computable_pred_eq_computable_function_closure_5 (by fun_prop) (by fun_prop)).not (by fun_prop))
      (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (x : A × List ℤ) y => ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, [u x.1].map g = [y])
        (galois_stable_sets_ring_automorphisms.computable_ring_aut_equiv_of_lists list_aut_equiv_computable_pred_main (by fun_prop) (by fun_prop)) (by fun_prop))
  have h2 : low_rank_decomposition_circuit_complexity_encoding_3 fun x : A × List ℤ =>
      ∑ i ∈ Finset.range x.2.length, ((x.2.getD i 0 : ℤ) : ℂ) * ρ x.1 ^ i :=
    low_rank_decomposition_circuit_complexity_encoding_3.finsum_x (s := fun y : (A × List ℤ) × ℕ => ((y.1.2.getD y.2 0 : ℤ) : ℂ) * ρ y.1.1 ^ y.2)
      ((low_rank_decomposition_circuit_complexity_encoding_3.int (by fun_prop)).mul ((hρ.comp (by fun_prop)).pow Computable.snd)) (by fun_prop)
  have h3 : low_rank_decomposition_circuit_complexity_encoding_3 fun x : A × List ℤ => ((2 : ℂ)⁻¹ ^ n x.1) ^ x.2.length :=
    (inverse_power_of_two_is_summable (by fun_prop)).pow (by fun_prop)
  refine (recursively_enumerable_predicates_2.redpred_exists_snd (recursively_enumerable_predicates_2.repred_and_recursively_enumerable_predicates_3 h1.to_re (h2.B_lt_C h3))).of_eq fun a => exists_congr fun f => ?_
  rw [and_assoc]
  refine and_congr_right fun ⟨c, hc, c0⟩ => and_congr_left' (forall_congr' fun y => ?_)
  rw [r2 _ ⟨c, List.mem_map.2 ⟨c, hc, rfl⟩, by simpa using c0⟩]
  simp

theorem uniform_small_norm_from_linear_combination {k : ℕ} {T : Type} (L : List T) (v : T → Fin k → ℂ) {ε : ℝ}
    (h : ∀ l : Fin k → Fin (L.length + 1), ∃ t ∈ L, ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2) :
    ∃ t ∈ L, ∀ j, ‖v t j‖ < ε := by
  classical
  by_contra hc
  push Not at hc
  let B : T → Finset (Fin k → Fin (L.length + 1)) := fun t =>
    Finset.univ.filter fun l => ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2
  have h1 : ∀ t ∈ L.toFinset, (B t).card * (L.length + 1) ≤
      Fintype.card (Fin k → Fin (L.length + 1)) := by
    intro t ht
    obtain ⟨j, hj⟩ := hc t (List.mem_toFinset.1 ht)
    have : Function.Injective fun x : B t × Fin (L.length + 1) => Function.update x.1.1 j x.2 := by
      rintro ⟨⟨l, hl⟩, m⟩ ⟨⟨l', hl'⟩, m'⟩ hh
      have e1 : m = m' := by simpa using congrFun hh j
      have e2 : ∀ i, i ≠ j → l i = l' i := fun i hi => by simpa [hi] using congrFun hh i
      have phi_preserves_sum_condition : l j = l' j := by
        by_contra phi_preserves_sum_condition
        have a1 := (Finset.mem_filter.1 hl).2
        have a2 := (Finset.mem_filter.1 hl').2
        have a3 : ∑ i, (l i : ℂ) * v t i - ∑ i, (l' i : ℂ) * v t i =
            (((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) * v t j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun i _ hi => by rw [e2 i hi, sub_self]) (by simp)]
          push_cast; ring
        have a_le_t_minus_invR_times_J_with_Q := norm_sub_le (∑ i, (l i : ℂ) * v t i) (∑ i, (l' i : ℂ) * v t i)
        rw [a3, norm_mul, Complex.norm_intCast] at a_le_t_minus_invR_times_J_with_Q
        have iterated_double_bound_ackermann_five : (1 : ℝ) ≤ |((((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) : ℝ)| := by
          have : ((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) ≠ 0 := fun h0 => phi_preserves_sum_condition (Fin.ext (by omega))
          exact_mod_cast Int.one_le_abs this
        nlinarith [norm_nonneg (v t j)]
      have : l = l' := funext fun i => by
        by_cases hi : i = j
        · rw [hi, phi_preserves_sum_condition]
        · exact e2 i hi
      subst this e1
      rfl
    simpa using Fintype.card_le_of_injective _ this
  have h2 : (Finset.univ : Finset (Fin k → Fin (L.length + 1))) ⊆ L.toFinset.biUnion B :=
    fun l _ => by
      obtain ⟨t, ht, h3⟩ := h l
      exact Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, by simpa [B] using h3⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h4 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [← Finset.sum_mul, smul_eq_mul] at h4
  rw [Finset.card_univ] at h3
  have h5 := List.toFinset_card_le L
  have reduction_coordinate_height_dichotomy : 0 < Fintype.card (Fin k → Fin (L.length + 1)) := Fintype.card_pos
  nlinarith

end number_field_discriminant_height_bounds
