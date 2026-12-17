import Proofs.eigenvalue_integer_bound
import Proofs.galois_valuation_approximation
import Proofs.valuation_height_bounds_3
import Proofs.bilinear_form_shift_operator
import Proofs.lie_ideal_theta_series
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.prime_ideal_covering_property
open Module IntermediateField NumberField
open frobenius_lift_framework (rule_entry)
open expressible_by_small_shifted_circuit (One fixed_weight_structure)
open Top (filtration_structure_filtration_weight_decomposition)
variable {Y : Set ℂ} {M : ℕ}

theorem ext' (K : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ K] (ι : K →ₐ[ℚ] ℂ) : ∃ σ : fixed_weight_structure, ∀ a : K, σ a = ι a :=
  (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main K.toSubfield (finBasis ℚ K).equivFun.injective.countable).1 ι.toRingHom
def ad_invariant_submodule_filtration_weight_decomposition (Y : Set ℂ) : Prop := ∀ σ : fixed_weight_structure, ∀ a ∈ Y, σ a ∈ Y
def ramification_controlled_set (Y : Set ℂ) (M : ℕ) : Prop := 0 < M ∧ ∀ (l : ℕ) (O : ValuationSubring ℂ) σ, l.Prime → O.valuation l < 1 → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction O σ →
  ¬ l ∣ M → ∀ a ∈ Y, σ a = a
theorem iterated_f_final_property {O σ} (h : matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction O σ) {a : ℂ} (i : IsIntegral ℤ a) : O.valuation (σ a - a) < 1 :=
  h a (i.tower_top (A := ℚ)).isAlgebraic (valuation_ring_preserves_integrality_valuation_integral_closure_galois O i)
theorem galois_descent_valuation_2 (f : Y.Finite) (s : ad_invariant_submodule_filtration_weight_decomposition Y) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M, ramification_controlled_set Y M :=
  (posdef_separated_set_is_finite f h).imp fun M e => ⟨e.1, fun l O σ p v i d a m => ((e.2 a m).2 _ (s σ a m) O (by
    simpa using iterated_f_final_property i (e.2 a m).1)).resolve_left fun t => d (p.dvd_of_dvd_pow (Int.natCast_dvd_natCast.1 (val_phi_one O p v t)))⟩
theorem M_of (f1 : bilinear_form_shift_operator.solve_linear_system) (combine_tori : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (multiplicative_theta_operator_algebra : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (ch : E.arc_relation_property) (pl : diophantine_valuation_approximation.arith_frob_at_existence) (m : ℕ) : ∃ c : ℕ, ∀ Y M, Y.Finite →
    Y.ncard ≤ m → ad_invariant_submodule_filtration_weight_decomposition Y → ramification_controlled_set Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ r, 0 < r → ∃ p,
      (¬ p ∣ M ∧ ∃ v : rule_entry p, One v (adjoin ℚ Y)) ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (Real.log M + Real.log r + 2) ^ c := by
  classical
  obtain ⟨c, ch⟩ := ch
  obtain ⟨c', combine_tori⟩ := combine_tori
  refine ⟨((m + 1) ^ m + ((m + 1) ^ m) ^ c' + 1 + 1) * c, fun Y M f hm s ⟨M0, u⟩ => ?_⟩
  have := f.fintype
  obtain ⟨k, _, -, matrix_right_inverse, matrix_left_inverse⟩ := f1 ⊥ Y Subtype.val (Fintype.piFinset fun _ => Y.toFinset) fun σ _ =>
    Fintype.mem_piFinset.2 fun a => Set.mem_toFinset.2 (s σ a a.2)
  have le : adjoin ℚ Y ≤ k := adjoin_le_iff.2 fun a m => matrix_left_inverse ⟨a, m⟩
  have : FiniteDimensional ℚ (adjoin ℚ Y) := .of_injective (inclusion le).toLinearMap (inclusion_injective le)
  have dg : (finrank ℚ (adjoin ℚ Y) : ℝ) ≤ ((m + 1) ^ m : ℕ) := Nat.cast_le.2 ((finrank_le_of_le_right le).trans (matrix_right_inverse.trans (by
    rw [IntermediateField.finrank_bot, one_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Set.toFinset_card,
      Set.fintypeCard_eq_ncard]
    exact (Nat.pow_le_pow_left (Nat.le_succ_of_le hm) _).trans (Nat.pow_le_pow_right m.succ_pos hm))))
  refine ⟨this, galois_criterion_via_embeddings _ fun ι a => ?_, fun r height_zero_real => ?_⟩
  · obtain ⟨σ, e⟩ := ext' _ ι
    exact e a ▸ adjoin_le_iff (T := (adjoin ℚ Y).comap σ.toRingHom.toRatAlgHom).2 (fun b m => subset_adjoin ℚ Y (s σ b m)) a.2
  have : NumberField (adjoin ℚ Y) := {}
  have dvd_map : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ discr (adjoin ℚ Y) → l ∣ M := fun l p d => by_contra fun z =>
    let ⟨O, σ, a, b, x, x1, c0_prime_bound⟩ := multiplicative_theta_operator_algebra _ l p d
    c0_prime_bound (adjoin_le_iff (T := ((σ.toRingHom.eqLocusField (RingHom.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
      (u l O σ p a b z) x1)
  generalize adjoin ℚ Y = L at *
  obtain ⟨p, Q, p1, p2, q_bracket_bound, pm_identity, ev_negation_identity, two_pow_le_ack_three⟩ := ch L L 1 (M * r) (mul_pos M0 height_zero_real)
  obtain ⟨v, v1, -, -, v2⟩ := pl L L (algebraMap L ℂ) 1 p Q p1 (fun z => p2 ((dvd_map p p1 z).mul_right r)) q_bracket_bound pm_identity ev_negation_identity
  refine ⟨p, ⟨fun z => p2 (z.mul_right r), v, v1, fun a m => v2 ⟨a, m⟩⟩, p1.pos, fun z => p2 (z.mul_left M), two_pow_le_ack_three.trans ?_⟩
  have d1 := combine_tori L
  rw [← Real.log_prod fun l a => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors a).ne', ← Nat.cast_prod] at d1
  have d2 := d1.trans (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) dg c') (Real.log_le_log (Nat.cast_pos.2 (Finset.prod_pos
    fun l a => Nat.pos_of_mem_primeFactors a)) (Nat.cast_le.2 (Nat.le_of_dvd M0 (Finset.prod_primes_dvd M
      (fun l a => (Nat.prime_of_mem_primeFactors a).prime) fun l a => dvd_map l (Nat.prime_of_mem_primeFactors a)
        (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors a)))))) (Real.log_natCast_nonneg _) (by positivity))
  have d3 : 0 ≤ Real.log |(discr L : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have l1 := Real.log_natCast_nonneg M
  have choice_q_H_pi_bound := Real.log_natCast_nonneg r
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 height_zero_real.ne'), pow_mul, pow_succ _ (_ + 1)]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ (mul_le_mul_of_nonneg_right (nat_cast_le_pow_of_ge_two (by linarith) _) (by linarith))) c
  generalize (m + 1) ^ m = e at *
  push_cast
  have : (0 : ℝ) ≤ e := e.cast_nonneg
  have : (0 : ℝ) ≤ e ^ c' := by positivity
  nlinarith
theorem iterate_R_ge_two (esymm_small_valuation_identity_gaussian_sum_period_domain : matrix_quadratic_form_bounds.gaussian_sum_period_domain.degree_bound_and_log_growth) (f1 : bilinear_form_shift_operator.solve_linear_system) (combine_tori : matrix_quadratic_form_bounds.number_theoretic_transfer.subfield_integral_element) (multiplicative_theta_operator_algebra : matrix_quadratic_form_bounds.number_theoretic_transfer.existence_of_c_n) (ch : E.arc_relation_property) (pl : diophantine_valuation_approximation.arith_frob_at_existence) (m : ℕ) : ∃ c : ℕ, ∀ Y M,
    Y.Finite → Y.ncard ≤ m → ad_invariant_submodule_filtration_weight_decomposition Y → ramification_controlled_set Y M → FiniteDimensional ℚ (adjoin ℚ Y) ∧ IsGalois ℚ (adjoin ℚ Y) ∧ ∀ k : filtration_structure_filtration_weight_decomposition,
      FiniteDimensional ℚ k → ∃ (p p' : ℕ) (v : rule_entry p) (v' : rule_entry p'), p ≠ p' ∧ (¬ p ∣ M ∧ One v (adjoin ℚ Y)) ∧
        (¬ p' ∣ M ∧ One v' (adjoin ℚ Y)) ∧ (∀ a ∈ k, v.σ a = v'.σ a) ∧ p * p' ≤ (⌈Real.log M⌉₊ + finrank ℚ k + 2) ^ c := by
  obtain ⟨c, h⟩ := M_of f1 combine_tori multiplicative_theta_operator_algebra ch pl m
  obtain ⟨b, g⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain.2 c
  refine ⟨b + b, fun Y M f hm s u => (h Y M f hm s u).imp_right (.imp_right fun h k _ => ?_)⟩
  obtain ⟨t, t1, t2⟩ := cone_module_from_family g (Real.log_natCast_nonneg M) h _ (le_refl (finrank ℚ k + 1))
  choose v boolean_component_weight using fun p : t => (t2 p p.2).1.2
  obtain ⟨p, p', d, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun p : t => (v p).σ.toRingHom.toRatAlgHom.comp k.val)
    (by rw [AlgHom.card, Fintype.card_coe, t1]; exact Nat.lt_succ_self _)
  exact ⟨p, p', v p, v p', Subtype.coe_ne_coe.2 d, ⟨(t2 p p.2).1.1, boolean_component_weight p⟩, ⟨(t2 p' p'.2).1.1, boolean_component_weight p'⟩,
    fun a m => AlgHom.congr_fun e ⟨a, m⟩, (Nat.mul_le_mul (t2 p p.2).2.2 (t2 p' p'.2).2.2).trans_eq (pow_add _ _ _).symm⟩
end almost_complex_lattice_automorphic.prime_ideal_covering_property
