import Proofs.integral_closure_adjoin
import Proofs.polynomial_growth_valuation_injectivity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.U
open Matrix Complex matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open MvPolynomial (aeval eval monomial)
open matrix_quadratic_form_bounds.F (proportional_entries_from)
open matrix_quadratic_form_bounds.number_theoretic_transfer (bounded_prime_ideal valuation_ring_contraction filter_add_step)
open scoped IntermediateField
open NumberField

def bounded_integral_element_diophantine_approximation_valuation_3 (η : ℝ) (z : ℂ) : Prop := IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ Real.exp η
theorem bounded_integral_element_diophantine_approximation_valuation_3.mono {η η' : ℝ} {z : ℂ} (h : bounded_integral_element_diophantine_approximation_valuation_3 η z) (e : η ≤ η') : bounded_integral_element_diophantine_approximation_valuation_3 η' z := ⟨h.1, fun σ => (h.2 σ).trans (Real.exp_le_exp.2 e)⟩
theorem bounded_integral_element_diophantine_approximation_valuation_3.mul {η η' : ℝ} {z z' : ℂ} (h : bounded_integral_element_diophantine_approximation_valuation_3 η z) (h' : bounded_integral_element_diophantine_approximation_valuation_3 η' z') : bounded_integral_element_diophantine_approximation_valuation_3 (η + η') (z * z') := ⟨h.1.mul h'.1, fun σ => by
  rw [map_mul, norm_mul, Real.exp_add]; exact mul_le_mul (h.2 σ) (h'.2 σ) (norm_nonneg _) (Real.exp_pos _).le⟩
theorem bounded_integral_element_diophantine_approximation_valuation_3.map {η : ℝ} {z : ℂ} (h : bounded_integral_element_diophantine_approximation_valuation_3 η z) (s : ℂ ≃+* ℂ) : bounded_integral_element_diophantine_approximation_valuation_3 η (s z) :=
  ⟨h.1.map (s : ℂ →+* ℂ).toIntAlgHom, fun σ => h.2 (s.trans σ)⟩
theorem one_bounded_integral_diophantine_approximation_valuation_3 : bounded_integral_element_diophantine_approximation_valuation_3 0 1 := ⟨isIntegral_one, fun σ => by simp⟩
theorem main_theorem_17 {k : vector_field_and_frame_conditions} [NumberField k] {s : ℂ} (a : k) {η : ℝ} (sk : s ∈ k) (s0 : s ≠ 0) (h : bounded_integral_element_diophantine_approximation_valuation_3 η s) (h' : bounded_integral_element_diophantine_approximation_valuation_3 η (s * a)) :
    Height.logHeight₁ a ≤ Module.finrank ℚ k * η := by
  lift s to k using sk
  replace s0 : s ≠ 0 := fun e => s0 (congrArg Subtype.val e)
  have hs : ∀ i, bounded_integral_element_diophantine_approximation_valuation_3 η (![s * a, s] i : k) := Fin.forall_fin_two.2 ⟨h', h⟩
  have x0 : ![s * a, s] ≠ 0 := Function.ne_iff.2 ⟨1, s0⟩
  rw [← mul_div_cancel_left₀ a s0, Height.logHeight₁_div_eq_logHeight]
  generalize ![s * a, s] = x at hs x0
  have := (Module.finBasis ℚ k).equivFun.injective.countable
  rw [Height.logHeight_eq_log_mulHeight, Real.log_le_iff_le_exp (Height.mulHeight_pos _), NumberField.mulHeight_eq x0,
    Real.exp_nat_mul, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have f := finprod_induction (f := fun v : FinitePlace k => ⨆ i, v (x i)) (fun t : ℝ => 0 ≤ t ∧ t ≤ 1)
    ⟨zero_le_one, le_rfl⟩ (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩) fun v =>
    ⟨Real.iSup_nonneg fun i => apply_nonneg v _, ciSup_le fun i => by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k v.maximalIdeal
        ⟨_, (isIntegral_algHom_iff (k.val.restrictScalars ℤ) Subtype.val_injective).1 (hs i).1⟩⟩
  have a : ∀ v : InfinitePlace k, 0 ≤ ⨆ i, v (x i) := fun v => Real.iSup_nonneg fun i => apply_nonneg v _
  refine (mul_le_of_le_one_right (Finset.prod_nonneg fun v _ => pow_nonneg (a v) _) f.2).trans
    (Finset.prod_le_prod₀ (fun v _ => pow_nonneg (a v) _) fun v _ => pow_le_pow_left₀ (a v) (ciSup_le fun i => ?_) _)
  obtain ⟨σ, e⟩ := matrix_quadratic_form_bounds.symplectic_congruence_valuation.automorphism_conjugacy matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main (algebraMap k ℂ) v.embedding
  rw [← InfinitePlace.norm_embedding_eq, ← e]
  exact (hs i).2 σ
theorem eval_ring_hom_commute_diophantine_approximation_valuation_3 {κ E F : Type} [Field E] [Field F] (φ : E →+* F) {p : Polynomial (MvPolynomial κ ℤ)} {u : κ → E} {a : E} :
    p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun i => φ (u i)) (φ a) = φ (p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) a) := by
  rw [Polynomial.hom_eval₂]; congr 1
  exact MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simp [eval_ring_hom_transcendence_valuation_bounds_3]
theorem bounded_integral_power_and_root {κ : Type} [Fintype κ] {p : Polynomial (MvPolynomial κ ℤ)} {Y : ℕ} (hp : monic_bounded_coeff_condition p Y) {u : κ → ℂ} {a s : ℂ} {η : ℝ}
    (eta_pos : 0 ≤ η) (s0 : s ≠ 0) (e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) a = 0) (hs : bounded_integral_element_diophantine_approximation_valuation_3 η s) (hu : ∀ i, bounded_integral_element_diophantine_approximation_valuation_3 η (s * u i)) :
    bounded_integral_element_diophantine_approximation_valuation_3 ((Y + 1 : ℕ) * (η + 1)) (s ^ Y) ∧ bounded_integral_element_diophantine_approximation_valuation_3 ((Y + 1 : ℕ) * (η + 1)) (s ^ Y * a) := by
  have A_succ2_E1 := Real.one_le_exp eta_pos
  have b : 2 ^ Y * Real.exp η ^ Y + Real.exp η ^ Y ≤ Real.exp ((Y + 1 : ℕ) * (η + 1)) := by
    have a1 : 2 * Real.exp η ≤ Real.exp (η + 1) := by rw [Real.exp_add]; nlinarith [Real.add_one_le_exp 1]
    have a2 : Real.exp η ^ Y ≤ 2 ^ Y * Real.exp η ^ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    have a3 : 0 ≤ 2 ^ Y * Real.exp η ^ Y := by positivity
    rw [Real.exp_nat_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) a1 _)
    rw [pow_succ, mul_pow]; nlinarith
  have t : ∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ^ Y ≤ Real.exp η ^ Y := fun σ => pow_le_pow_left₀ (norm_nonneg _) (hs.2 σ) Y
  refine ⟨⟨hs.1.pow Y, fun σ => by rw [map_pow, norm_pow]; exact ((t σ).trans (le_add_of_nonneg_left (by positivity))).trans b⟩,
    (den_one_iff_int_mul (algebraMap ℤ ℂ)).2 fun O _ => ?_, fun σ => ?_⟩
  · obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := monic_poly_scaling_root hp.1 e (s ^ Y)
    have m := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O hs.1
    refine monic_poly_root_in_valuation_subring_transcendence_valuation_bounds O q_bracket_bound (fun k => ?_) ev_negation_identity
    rcases lt_trichotomy k q.natDegree with c | rfl | c
    · rw [four_arg_typed_product k c, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
      refine mul_mem (sum_mem fun μ hμ => ?_) (pow_mem (pow_mem m _) _)
      obtain ⟨r, f⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans (form_preservation_diophantine.poly_q_is _ _ _ _ (hp.2.2 k)).1)
      rw [f, pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact mul_mem (mul_mem (pow_mem m _) (intCast_mem _ _)) (prod_mem fun i _ => mul_pow s _ _ ▸ pow_mem (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O (hu i).1) _)
    · rw [q_bracket_bound.coeff_natDegree]; exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
  have t0 : 0 < ‖σ s‖ := norm_pos_iff.2 ((map_ne_zero σ).2 s0)
  have q := hp.1.map (eval_ring_hom_transcendence_valuation_bounds_3 fun i => σ (u i))
  have r := Polynomial.IsRoot.norm_lt_cauchyBound q.ne_zero (a := σ a) (by
    rw [Polynomial.IsRoot, Polynomial.eval_map]; exact (eval_ring_hom_commute_diophantine_approximation_valuation_3 (σ : ℂ →+* ℂ)).trans (by rw [e, map_zero]))
  rw [Polynomial.cauchyBound, q.leadingCoeff, nnnorm_one, div_one] at r
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ Y * (Real.exp η / ‖σ s‖) ^ Y := ⟨⟨_, by positivity⟩, rfl⟩
  have r' := NNReal.coe_le_coe.2 (r.le.trans (add_le_add (Finset.sup_le (a := B) fun k _ => NNReal.coe_le_coe.1 (by
    rw [Polynomial.coeff_map, hB]
    exact hp.2.2 k _ _ ((one_le_div t0).2 (hs.2 σ)) fun i => (le_div_iff₀' t0).2 (by
      rw [← norm_mul, ← map_mul]; exact (hu i).2 σ))) le_rfl))
  rw [coe_nnnorm, NNReal.coe_add, hB, NNReal.coe_one] at r'
  rw [map_mul, map_pow, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left r' (by positivity)).trans (le_trans ?_ b)
  rw [mul_add, mul_one, mul_left_comm, ← mul_pow ‖σ s‖, mul_div_cancel₀ _ t0.ne']
  exact add_le_add le_rfl (t σ)
theorem root_extension_degree_bound {κ ι : Type} [Fintype ι] (k : vector_field_and_frame_conditions) [NumberField k] {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic)
    {u : κ → ℂ} (hu : ∀ i, u i ∈ k) {a : ι → ℂ} (e : ∀ i, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 u) (a i) = 0) : ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'),
      k ≤ k' ∧ (∀ i, a i ∈ k') ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * p.natDegree ^ Fintype.card ι := by
  classical
  let K := IntermediateField.adjoin k (Set.range a)
  have fd : FiniteDimensional k K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (den_one_iff_int_mul (algebraMap k ℂ)).2 fun O h => mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨p, hp, e i⟩) O fun c => h ⟨_, hu c⟩)
  have m : ∀ i, a i ∈ K := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have rk := matrix_quadratic_form_bounds.symplectic_congruence_valuation.unit_submodule_dim_le (D := ι → (p.map (eval_ring_hom_transcendence_valuation_bounds_3 u)).roots.toFinset) K (fun φ d => ∀ i, φ ⟨a i, m i⟩ = d i)
    (fun φ => ⟨fun i => ⟨φ ⟨a i, m i⟩, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hp.map _).ne_zero).2 (by
      have b := eval_ring_hom_commute_diophantine_approximation_valuation_3 (p := p) (u := fun c => algebraMap k K ⟨_, hu c⟩) (a := ⟨a i, m i⟩) K.val.toRingHom
      have b' := eval_ring_hom_commute_diophantine_approximation_valuation_3 (p := p) (u := fun c => algebraMap k K ⟨_, hu c⟩) (a := ⟨a i, m i⟩) φ.toRingHom
      rw [(map_eq_zero _).1 (b.symm.trans (e i)), map_zero] at b'
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← b']
      congr 2
      exact funext fun c => (φ.commutes ⟨_, hu c⟩).symm))⟩, fun _ => rfl⟩)
    fun φ φ' d h h' => IntermediateField.algHom_ext_of_eq_adjoin k rfl (by rintro _ ⟨i, rfl⟩; exact (h i).trans (h' i).symm)
  rw [Fintype.card_fun, Fintype.card_coe] at rk
  have f : FiniteDimensional ℚ (K.restrictScalars ℚ) := FiniteDimensional.trans ℚ k K
  exact ⟨K.restrictScalars ℚ, NumberField.of_module_finite ℚ _, fun x h => K.algebraMap_mem ⟨x, h⟩, m,
    (Module.finrank_mul_finrank ℚ k K).ge.trans (Nat.mul_le_mul_left _ (rk.trans (Nat.pow_le_pow_left
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)) _)))⟩
theorem zeta {ζ : ℂ} (h : IsIntegral ℤ ζ) : ∃ c : ℕ, 0 < c ∧ bounded_integral_element_diophantine_approximation_valuation_3 c ζ ∧ (∀ O σ, O.valuation (c : ℂ) = 1 → valuation_ring_contraction O σ → σ ζ = ζ) ∧
    ∀ (k : vector_field_and_frame_conditions) [NumberField k], ∃ (k' : vector_field_and_frame_conditions) (_ : NumberField k'), k ≤ k' ∧ ζ ∈ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * c := by
  obtain ⟨p, Y, hp, e⟩ := countability_and_automorphisms.exists_b_matching_v (T := (Empty.elim : Empty → ℂ)) (a := fun _ : Unit => ζ) fun _ =>
    mem_iff_valuation_subring_transcendence_valuation_bounds_2.2 fun O _ => matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O h
  have al : IsAlgebraic ℚ ζ := (h.tower_top (A := ℚ)).isAlgebraic
  obtain ⟨M, M0, hM⟩ := countability_and_automorphisms.uniform_denominator_clearing_integral_closure_denominator_clearing (ι := (minpoly ℚ ζ).rootSet ℂ) Finset.univ (over_element_in_subring (Empty.elim : Empty → ℂ))
    (a := fun b => (b.1 - ζ)⁻¹) fun b => countability_and_automorphisms.integral_element_has_integer_multiple (mem_iff_valuation_subring_transcendence_valuation_bounds_3.2 fun O _ q => (den_one_iff_int_mul (algebraMap ℚ ℂ)).1
      ((isAlgebraic_of_mem_rootSet b.2).sub al).inv.isIntegral O q)
  have l := Nat.le_mul_of_pos_left (Y + 1) M0
  refine ⟨M * (Y + 1), by omega, ?_, fun O σ v i => by_contra fun n => ?_, fun k _ => ?_⟩
  · have := (bounded_integral_power_and_root hp le_rfl one_ne_zero (e ()) one_bounded_integral_diophantine_approximation_valuation_3 (·.elim)).2
    rw [one_pow, one_mul, zero_add, mul_one] at this
    exact this.mono (Nat.cast_le.2 l)
  · have b := mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (hM ⟨σ ζ, (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero al.isIntegral)).2
      ((Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom ζ _).trans (by rw [minpoly.aeval, map_zero]))⟩
      (Finset.mem_univ _)) O (·.elim)
    have c := lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (mul_mem (natCast_mem O (Y + 1)) b)))
      (i ζ al (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R O h))
    rw [← map_mul, mul_assoc, inv_mul_cancel_right₀ (sub_ne_zero.2 n), mul_comm, ← Nat.cast_mul, v] at c
    exact c.false
  · obtain ⟨k', _, a, b, c⟩ := root_extension_degree_bound k hp.1 (·.elim) e
    rw [Fintype.card_unit, pow_one] at c
    exact ⟨k', ‹_›, a, b (), c.trans (Nat.mul_le_mul_left _ (by have := hp.2.1; omega))⟩

end almost_complex_lattice_automorphic.H.U
