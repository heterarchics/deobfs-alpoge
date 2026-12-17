module
public import Proofs.transcendental_valuation

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace valuation_derivation_degree.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [transcendental_extension_class_valuation_derivation_degree k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [transcendental_extension_class_valuation_derivation_degree k'' G]
open Polynomial

omit [transcendental_extension_class_valuation_derivation_degree k F] in
theorem valuation_coefficient_bound_valuation_derivation_degree (P : place_type_measure_minkowski_constructions k F) (p : F[X]) (y : F) {γ : ℤᵐ⁰}
    (h : ∀ c : k, P.1 (p.eval (algebraMap k F c * y)) ≤ γ) (j : ℕ) : P.1 (p.coeff j * y ^ j) ≤ γ := by
  let W : Submodule k F :=
    { carrier := {z | P.1 z ≤ γ}
      add_mem' a b := P.1.map_add_le a b
      zero_mem' := by simp
      smul_mem' c z hz := by
        rcases eq_or_ne c 0 with rfl | hc
        · simp
        · simpa [Algebra.smul_def, P.2.2 c hc] using hz }
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).1 fun l hl => ?_
  have : ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (l (p.coeff i * y ^ i)) = 0 :=
    Polynomial.funext fun c => by
      rw [eval_zero, ← (Submodule.mem_dualAnnihilator l).1 hl _ (h c), eval_eq_sum_range (p := p),
        map_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_pow, map_pow,
        mul_left_comm]
  have := congrArg (coeff · j) this
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, coeff_zero] at this
  split_ifs at this with c
  · exact this
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, map_zero]

variable (m : field_extension_with_base_equiv k F k' E) {P : place_type_measure_minkowski_constructions k F}

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [IsAlgClosed k'] [transcendental_extension_class_valuation_derivation_degree k' E] in
theorem instance_inference_lemma_1 : letI := m.φ.toAlgebra; finrank F E = m.field_extension_degree := by
  let _ := m.φ.toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv m.φ.rangeRestrictFieldEquiv (RingEquiv.refl E) rfl

theorem instance_inference_lemma_2 : letI := m.φ.toAlgebra; FiniteDimensional F E := by
  let _ := m.φ.toAlgebra
  exact finite_of_finrank_pos (instance_inference_lemma_1 m ▸ m.ramification_index_positive_valuation_derivation_degree)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] [IsAlgClosed k'] [transcendental_extension_class_valuation_derivation_degree k' E] in
theorem norm_mul_valuation_derivation_degree (f g : E) : m.index_shift_fn (f * g) = m.index_shift_fn f * m.index_shift_fn g := map_mul _ f g

theorem norm_ne_zero_x {f : E} (h : f ≠ 0) : m.index_shift_fn f ≠ 0 := by
  let _ := m.φ.toAlgebra
  have := instance_inference_lemma_2 m
  exact Algebra.norm_ne_zero_iff.2 h

theorem valuation_lt_one_transfer_valuation_derivation_degree {Q : place_type_measure_minkowski_constructions k' E} {a : F} (h : Q.1 (m.φ a) < 1) : (m.project_x Q).1 a < 1 := by
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  rw [← place_type_measure_minkowski_constructions.int_valuation_of_residue_char_positive _ ((_root_.map_ne_zero _).2 a0), m.valuation_of_map_formula] at h
  exact (place_type_measure_minkowski_constructions.int_valuation_of_residue_char_positive _ a0).1 ((mul_pos_iff_of_pos_left (m.e_positive Q)).1 h)

theorem norm_le_one_and_strict {f : E} (hf : ∀ Q, m.project_x Q = P → Q.1 f ≤ 1) :
    P.1 (m.index_shift_fn f) ≤ 1 ∧ ∀ Q, m.project_x Q = P → Q.1 f < 1 → P.1 (m.index_shift_fn f) < 1 := by
  let _ := m.φ.toAlgebra
  have := instance_inference_lemma_2 m
  let O := P.1.valuationSubring
  let _ := (m.φ.comp O.subtype).toAlgebra
  have : IsScalarTower O F E := .of_algebraMap_eq fun _ => rfl
  let A : Subalgebra k' E := { (m.φ.comp O.subtype).range.toSubsemiring with
    algebraMap_mem' a := ⟨⟨algebraMap k F (m.σ.symm a), (P.nonneg_int_valuation_when_val_le_one _).1 (P.valuation_base_field_trivial _).ge⟩,
      (m.comm _).trans (by simp)⟩ }
  let _ : Algebra O A := (m.φ.comp O.subtype).rangeRestrict.toAlgebra
  have : IsScalarTower O A E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral O A :=
    Algebra.isIntegral_of_surjective (m.φ.comp O.subtype).rangeRestrict_surjective
  have hi : IsIntegral O f := isIntegral_trans f (integral_criterion_via_places A
    (fun Q h => hf Q (m.pullback_eq_of_val_le_one fun a ha => h _ ⟨⟨a, ha⟩, rfl⟩))
    ⟨m.φ P.u, ⟨⟨_, (P.nonneg_int_valuation_when_val_le_one _).1 (zero_le_one.trans P.valuation_uniformizer_properties.2.1.ge)⟩, rfl⟩, transcendental_iff_not_in_range.2 fun ⟨a, ha⟩ => by
      obtain ⟨Q, rfl⟩ := m.mmap_fiber_map_surjective P
      exact (m.e_positive Q).ne ((Q.valuation_base_field_trivial a).symm.trans (congrArg _ ha))⟩)
  have e : P.1 (m.index_shift_fn f) = P.1 ((minpoly O f).coeff 0 : F) ^ finrank F⟮f⟯ E := by
    have hi' := Algebra.IsIntegral.isIntegral (R := F) f
    rw [field_extension_with_base_equiv.index_shift_fn, Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hi',
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' F hi]
    simp
  refine ⟨e ▸ pow_le_one' ((minpoly O f).coeff 0).2 _, fun Q hQ h => ?_⟩
  rw [e]
  refine pow_lt_one' (hQ ▸ valuation_lt_one_transfer_valuation_derivation_degree m ?_) finrank_pos.ne'
  have := congrArg (aeval f) (minpoly O f).X_mul_divX_add
  rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_neg_eq] at this
  change Q.1 (algebraMap O E _) < 1
  rw [← this, Valuation.map_neg, map_mul]
  refine mul_lt_one_of_lt_of_le h ?_
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (((m.over_iff_pullback_eq Q P).2 hQ _).2 ((minpoly O f).divX.coeff i).2)
    (pow_le_one' (hf Q hQ) _)

theorem norm_eq_one_of_val_eq_one {f : E} (hf : ∀ Q, m.project_x Q = P → Q.1 f = 1) : P.1 (m.index_shift_fn f) = 1 := by
  obtain ⟨Q, hQ⟩ := m.mmap_fiber_map_surjective P
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => by simpa [e] using hf Q hQ
  have : P.1 (m.index_shift_fn f) * P.1 (m.index_shift_fn f⁻¹) = 1 := by
    rw [← map_mul, ← norm_mul_valuation_derivation_degree, mul_inv_cancel₀ pair_zero_eq_encode_decode_state, field_extension_with_base_equiv.index_shift_fn, map_one, map_one]
  exact (norm_le_one_and_strict m fun Q h => (hf Q h).le).1.antisymm (this.ge.trans
    (mul_le_of_le_one_right' (norm_le_one_and_strict m fun Q h => by simp [hf Q h]).1))

theorem ramification_index_sum_valuation_derivation_degree (P : place_type_measure_minkowski_constructions k F) : ∑ Q ∈ (m.mmap_fiber_finite P).toFinset, m.e Q = m.field_extension_degree :=
  (finsum_mem_eq_finite_toFinset_sum _ (m.mmap_fiber_finite P)).symm.trans (m.sum_multiplicities_over_fiber P)

theorem norm_as_sum_over_fibers (P : place_type_measure_minkowski_constructions k F) (f : E) :
    P.to_fin_conversion (m.index_shift_fn f) = ∑ Q ∈ (m.mmap_fiber_finite P).toFinset, Q.to_fin_conversion f := by
  classical
  let _ := m.φ.toAlgebra
  have := instance_inference_lemma_2 m
  rcases eq_or_ne f 0 with rfl | pair_zero_eq_encode_decode_state
  · simp [field_extension_with_base_equiv.index_shift_fn, place_type_measure_minkowski_constructions.to_fin_conversion]
  set S := (m.mmap_fiber_finite P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.project_x Q = P := (m.mmap_fiber_finite P).mem_toFinset
  choose t ht using fun Q => approx S 0 fun Q' => if Q = Q' then -1 else 0
  simp only [Pi.zero_apply, sub_zero] at ht
  have t0 : ∀ Q ∈ S, t Q ≠ 0 := fun Q h e =>
    WithZero.exp_ne_zero ((ht Q Q h).symm.trans (by rw [e, map_zero]))
  have pr : ∀ (a : place_type_measure_minkowski_constructions k' E → ℤ), ∀ T ⊆ S, ∏ Q ∈ T, t Q ^ a Q ≠ 0 ∧
      P.to_fin_conversion (m.index_shift_fn (∏ Q ∈ T, t Q ^ a Q)) = ∑ Q ∈ T, a Q * P.to_fin_conversion (m.index_shift_fn (t Q)) ∧
      ∀ Q' ∈ S, Q'.to_fin_conversion (∏ Q ∈ T, t Q ^ a Q) = ∑ Q ∈ T, if Q = Q' then a Q else 0 := fun a T hT => by
    induction T using Finset.induction_on with
    | empty => simp [field_extension_with_base_equiv.index_shift_fn, place_type_measure_minkowski_constructions.to_fin_conversion]
    | insert Q T h ih =>
      obtain ⟨i0, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have n := zpow_ne_zero (a Q) (t0 Q (hT (Finset.mem_insert_self _ _)))
      simp only [Finset.prod_insert h, Finset.sum_insert h]
      refine ⟨mul_ne_zero n i0, ?_, fun Q' h' => ?_⟩
      · rw [norm_mul_valuation_derivation_degree, P.valuation_mul_valuation_padic_decomposition (norm_ne_zero_x m n) (norm_ne_zero_x m i0), choice_I2_lower_bound, ← P.valuation_pow_additive_valuation_derivation_degree]
        exact congrArg (P.to_fin_conversion · + _) (map_zpow' (Algebra.norm F) Algebra.norm_inv _ _)
      · rw [Q'.valuation_mul_valuation_padic_decomposition n i0, choice_alpha_exponential_bound Q' h', Q'.valuation_pow_additive_valuation_derivation_degree, place_type_measure_minkowski_constructions.to_fin_conversion, ht Q Q' h']
        split_ifs <;> simp
  have key : ∀ f ≠ 0, P.to_fin_conversion (m.index_shift_fn f) = ∑ Q ∈ S, Q.to_fin_conversion f * P.to_fin_conversion (m.index_shift_fn (t Q)) := fun f pair_zero_eq_encode_decode_state => by
    obtain ⟨i0, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := pr (·.to_fin_conversion f) S subset_rfl
    have := norm_eq_one_of_val_eq_one m (P := P) (f := f / ∏ Q ∈ S, t Q ^ Q.to_fin_conversion f) fun Q h => by
      rw [map_div₀, Q.v_as_polynomial_in_V pair_zero_eq_encode_decode_state, Q.v_as_polynomial_in_V i0, choice_alpha_exponential_bound Q (hS.2 h), Finset.sum_ite_eq', if_pos (hS.2 h),
        div_self WithZero.exp_ne_zero]
    rw [← div_mul_cancel₀ f i0, norm_mul_valuation_derivation_degree, P.valuation_mul_valuation_padic_decomposition (norm_ne_zero_x m (div_ne_zero pair_zero_eq_encode_decode_state i0)) (norm_ne_zero_x m i0), choice_I2_lower_bound,
      place_type_measure_minkowski_constructions.to_fin_conversion, this, div_mul_cancel₀ f i0]
    simp
  have k := key _ ((_root_.map_ne_zero m.φ).2 P.valuation_uniformizer_properties.2.2)
  rw [show m.index_shift_fn (m.φ P.u) = _ from Algebra.norm_algebraMap P.u, instance_inference_lemma_1, ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree,
    P.valuation_uniformizer_properties.2.1, mul_one, ← ramification_index_sum_valuation_derivation_degree m P, Finset.sum_congr rfl fun Q h =>
      show Q.to_fin_conversion (m.φ P.u) * _ = m.e Q * P.to_fin_conversion (m.index_shift_fn (t Q)) by
        rw [field_extension_with_base_equiv.e, hS.1 h]] at k
  have one : ∀ Q ∈ S, 1 ≤ P.to_fin_conversion (m.index_shift_fn (t Q)) := fun Q h =>
    (P.int_valuation_of_residue_char_positive (norm_ne_zero_x m (t0 Q h))).2 ((norm_le_one_and_strict m fun Q' h' => by
      rw [ht Q Q' (hS.2 h'), ← WithZero.exp_zero, WithZero.exp_le_exp]
      split_ifs <;> simp).2 Q (hS.1 h) (by
      rw [ht Q Q h, if_pos rfl, ← WithZero.exp_zero, WithZero.exp_lt_exp]; simp))
  have := (Finset.sum_eq_sum_iff_of_le fun Q h =>
    le_mul_of_one_le_right (m.e_positive Q).le (one Q h)).1 k
  rw [key f pair_zero_eq_encode_decode_state]
  exact Finset.sum_congr rfl fun Q h => by
    rw [mul_left_cancel₀ (m.e_positive Q).ne' ((this Q h).symm.trans (mul_one _).symm), mul_one]

theorem existence_of_char_poly {f : E} (hf : ∀ Q, m.project_x Q = P → Q.1 f ≤ 1) : ∃ χ : k[X], χ.Monic ∧
    χ.natDegree = m.field_extension_degree ∧ (∀ c, χ.eval c = P.ev (m.index_shift_fn (m.φ (algebraMap k F c) - f))) ∧
    ∀ c (n : ℕ), (∀ c', P.1 (m.index_shift_fn (m.φ (algebraMap k F c' * P.u + algebraMap k F c) - f)) ≤
      WithZero.exp (-n : ℤ)) → (X - C c) ^ n ∣ χ := by
  let _ := m.φ.toAlgebra
  have := instance_inference_lemma_2 m
  let p := (Algebra.lmul F E f).charpoly
  have ev : ∀ x, p.eval x = m.index_shift_fn (m.φ x - f) := fun x => by
    rw [LinearMap.eval_charpoly, ← (Algebra.lmul F E).commutes, ← map_sub]
    rfl
  have card_le_pow_self : ∀ c, P.1 (algebraMap k F c) ≤ 1 := fun c => (P.nonneg_int_valuation_when_val_le_one _).1 (P.valuation_base_field_trivial _).ge
  obtain ⟨q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := lifts_and_natDegree_eq_and_monic
    (f := P.1.valuationSubring.subtype) ((lifts_iff_coeff_lifts p).2 fun j => ⟨⟨_, show P.1 (p.coeff j) ≤ 1 by
      simpa only [one_pow, mul_one] using valuation_coefficient_bound_valuation_derivation_degree P p 1 (fun c => by
        rw [ev, mul_one, m.comm]
        exact (norm_le_one_and_strict m fun Q h => Q.1.map_sub_le ((Q.nonneg_int_valuation_when_val_le_one _).1 (Q.valuation_base_field_trivial _).ge)
          (hf Q h)).1) j⟩, rfl⟩) (LinearMap.charpoly_monic _)
  obtain ⟨ρ, hρ⟩ := P.ev_factors_through_ring_hom
  have r : ∀ c, ρ ⟨_, card_le_pow_self c⟩ = c := fun c => (hρ _).trans (P.valuation_residue_unique (by simp))
  refine ⟨q.map ρ, ev_negation_identity.map ρ, by rw [ev_negation_identity.natDegree_map, pm_identity, LinearMap.charpoly_natDegree, instance_inference_lemma_1],
    fun c => ?_, fun c n h => X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 fun j hj => ?_)⟩
  · rw [← ev, ← q_bracket_bound]
    conv_lhs => rw [← r c, eval_map_apply, hρ]
    exact congrArg _ (eval_map_apply P.1.valuationSubring.subtype ⟨_, card_le_pow_self c⟩).symm
  · have := valuation_coefficient_bound_valuation_derivation_degree P (p.comp (X + C (algebraMap k F c))) P.u (fun c' => by simpa [ev] using h c') j
    have e : p.comp (X + C (algebraMap k F c)) =
        (q.comp (X + C ⟨_, card_le_pow_self c⟩)).map P.1.valuationSubring.subtype := by simp [map_comp, q_bracket_bound]
    have e' : (q.map ρ).comp (X + C c) = (q.comp (X + C ⟨_, card_le_pow_self c⟩)).map ρ := by simp [map_comp, r]
    rw [e, coeff_map, map_mul, map_pow, P.valuation_uniformizer_properties.1, ← WithZero.exp_nsmul,
      ← le_div_iff₀ WithZero.exp_pos, ← WithZero.exp_sub] at this
    rw [e', coeff_map, hρ]
    refine P.valuation_residue_unique (((congrArg P.1 (by rw [map_zero, sub_zero]; rfl)).trans_le this).trans_lt ?_)
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp
    omega

theorem sigma_ev_product_formula {f : E} (hf : ∀ Q, m.project_x Q = P → Q.1 f ≤ 1)
    (h : ∀ Q, m.project_x Q = P → Q.1 (f - algebraMap k' E (Q.ev f)) ≤ WithZero.exp (-m.e Q)) :
    m.σ (P.ev (m.index_shift_fn f)) = ∏ Q ∈ (m.mmap_fiber_finite P).toFinset, Q.ev f ^ m.e Q := by
  classical
  obtain ⟨χ, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := existence_of_char_poly m (P := P) (f := -f) (by simpa using hf)
  set S := (m.mmap_fiber_finite P).toFinset
  have hS : ∀ {Q}, Q ∈ S ↔ m.project_x Q = P := (m.mmap_fiber_finite P).mem_toFinset
  have partial_diag_product : ∀ Q, ((m.e Q).toNat : ℤ) = m.e Q := fun Q => Int.toNat_of_nonneg (m.e_positive Q).le
  let c := fun Q : place_type_measure_minkowski_constructions k' E => -m.σ.symm (Q.ev f)
  have d : ∏ Q ∈ S, (X - C (c Q)) ^ (m.e Q).toNat ∣ χ := by
    rw [← Finset.prod_fiberwise_of_maps_to fun Q h => Finset.mem_image_of_mem c h,
      Finset.prod_congr rfl fun a _ => (Finset.prod_congr rfl fun Q h => by
        rw [(Finset.mem_filter.1 h).2]).trans (Finset.prod_pow_eq_pow_sum ..)]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ n => (pairwise_coprime_X_sub_C
      Function.injective_id n).pow) fun a _ => four_element_fin_vector a _ fun c' => ?_
    set g := m.φ (algebraMap k F c' * P.u + algebraMap k F a) - -f with hg
    rcases eq_or_ne g 0 with z | g_at_base
    · let _ := m.φ.toAlgebra
      have := instance_inference_lemma_2 m
      simp [z, field_extension_with_base_equiv.index_shift_fn]
    have card_le_pow_self : ∀ (Q : place_type_measure_minkowski_constructions k' E) a, Q.1 (algebraMap k' E a) ≤ 1 := fun Q a =>
      (Q.nonneg_int_valuation_when_val_le_one _).1 (Q.valuation_base_field_trivial _).ge
    have u : ∀ Q ∈ S, Q.1 (m.φ (algebraMap k F c' * P.u)) ≤ WithZero.exp (-m.e Q) := fun Q k => by
      rw [map_mul, map_mul, m.comm, Q.v_as_polynomial_in_V ((_root_.map_ne_zero m.φ).2 P.valuation_uniformizer_properties.2.2), ← hS.1 k]
      exact mul_le_of_le_one_left' (card_le_pow_self Q _)
    rw [P.v_as_polynomial_in_V (norm_ne_zero_x m g_at_base), WithZero.exp_le_exp, neg_le_neg_iff, norm_as_sum_over_fibers, Nat.cast_sum,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun Q k => ?_
    split_ifs with e
    · rw [partial_diag_product, ← neg_le_neg_iff (α := ℤ), ← WithZero.exp_le_exp, ← Q.v_as_polynomial_in_V g_at_base, hg, map_add, ← e, m.comm (c Q),
        map_neg, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add, add_assoc, neg_add_eq_sub]
      exact Q.1.map_add_le (u Q k) (h Q (hS.1 k))
    · rw [Q.nonneg_int_valuation_when_val_le_one, hg, map_add, m.comm a]
      refine Q.1.map_sub_le (Q.1.map_add_le ((u Q k).trans ?_) (card_le_pow_self Q _)) (by simpa using hf Q (hS.1 k))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]
      exact (m.e_positive Q).le
  have := congrArg (eval 0) (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _) c1 d (by
      rw [c2, natDegree_prod_of_monic _ _ fun Q _ => (monic_X_sub_C _).pow _]
      simp only [natDegree_pow, natDegree_X_sub_C, mul_one]
      exact_mod_cast ((ramification_index_sum_valuation_derivation_degree m P).symm.trans (Finset.sum_congr rfl fun Q _ => (partial_diag_product Q).symm)).le))
  rw [matrix_divisibility_implies_subspace_preservation, map_zero, map_zero, zero_sub, neg_neg] at this
  rw [this, eval_prod, map_prod]
  exact Finset.prod_congr rfl fun Q _ => by simp [c, ← zpow_natCast, partial_diag_product]

theorem ev_norm_eq_one_unit {f : E} (hf : ∀ Q, m.project_x Q = P → Q.1 (f - 1) < 1) : P.ev (m.index_shift_fn f) = 1 := by
  obtain ⟨χ, c1, -, matrix_divisibility_implies_subspace_preservation, -⟩ := existence_of_char_poly m (P := P) (f := 1 - f) fun Q h =>
    (Q.1.map_sub_swap _ _).trans_le (hf Q h).le
  have := matrix_divisibility_implies_subspace_preservation 1
  rw [map_one, map_one, sub_sub_cancel, (IsAlgClosed.splits χ).eval_eq_prod_roots_of_monic c1] at this
  refine this.symm.trans (Multiset.prod_eq_one fun x hx => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  refine sub_eq_self.2 (by_contra fun a0 => ?_)
  have u := norm_eq_one_of_val_eq_one m (P := P) (f := m.φ (algebraMap k F a) - (1 - f)) fun Q h => by
    have := Q.2.2 _ ((_root_.map_ne_zero m.σ).2 a0)
    rw [m.comm, Q.1.map_sub_eq_of_lt_left (by rw [this, Q.1.map_sub_swap]; exact hf Q h), this]
  exact ((P.ev_eq_zero_iff_val_lt_one u.le).1 ((matrix_divisibility_implies_subspace_preservation a).symm.trans (isRoot_of_mem_roots ha))).ne u

theorem field_extension_with_base_equiv.push_commutes_with_norm (m : field_extension_with_base_equiv k F k' E) (f : E) : m.push (monomial_weight k' f) = monomial_weight k (m.index_shift_fn f) := by
  classical
  ext P
  rw [valuation_of_element, norm_as_sum_over_fibers, field_extension_with_base_equiv.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply,
    Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter, ← valuation_of_element]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

theorem field_extension_with_base_equiv.norm_bound_and_sigma_product (m : field_extension_with_base_equiv k F k' E) (P : place_type_measure_minkowski_constructions k F) {f : E} (hf : ∀ Q, m.project_x Q = P → Q.1 f ≤ 1) :
    P.1 (m.index_shift_fn f) ≤ 1 ∧ m.σ (P.ev (m.index_shift_fn f)) = ∏ᶠ (Q) (_ : m.project_x Q = P), Q.ev f ^ m.e Q := by
  refine ⟨(norm_le_one_and_strict m hf).1, Eq.trans ?_ (finprod_mem_eq_finite_toFinset_prod _ (m.mmap_fiber_finite P)).symm⟩
  have hS : ∀ {Q}, Q ∈ (m.mmap_fiber_finite P).toFinset ↔ m.project_x Q = P := (m.mmap_fiber_finite P).mem_toFinset
  by_cases z : ∃ Q, m.project_x Q = P ∧ Q.ev f = 0
  · obtain ⟨Q, a, b⟩ := z
    rw [(P.ev_eq_zero_iff_val_lt_one (norm_le_one_and_strict m hf).1).2 ((norm_le_one_and_strict m hf).2 Q a ((Q.ev_eq_zero_iff_val_lt_one (hf Q a)).1 b)),
      map_zero, Finset.prod_eq_zero (hS.2 a) (by rw [b, zero_zpow _ (m.e_positive Q).ne'])]
  push Not at z
  obtain ⟨g, hg⟩ := approx (m.mmap_fiber_finite P).toFinset (fun Q => algebraMap k' E (Q.ev f))
    fun Q => -m.e Q
  have g1 : ∀ Q, m.project_x Q = P → Q.1 (g - algebraMap k' E (Q.ev f)) < 1 := fun Q h => by
    rw [hg Q (hS.2 h), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]
    exact m.e_positive Q
  have g2 : ∀ Q, m.project_x Q = P → Q.1 g = 1 := fun Q h => by
    have := Q.2.2 _ (z Q h)
    rw [← sub_add_cancel g, Q.1.map_add_eq_of_lt_right ((g1 Q h).trans_eq this.symm), this]
  obtain ⟨Q, hQ⟩ := m.mmap_fiber_map_surjective P
  have g_at_base : g ≠ 0 := fun e => by simpa [e] using g2 Q hQ
  have eta2_over_eta3_cubed : ∀ Q, m.project_x Q = P → Q.1 (f / g - 1) < 1 := fun Q h => by
    rw [div_sub_one g_at_base, map_div₀, g2 Q h, div_one, ← sub_sub_sub_cancel_right]
    exact Q.1.map_sub_lt (Q.valuation_sub_algebra_map_lt_one (hf Q h)) (g1 Q h)
  rw [← div_mul_cancel₀ f g_at_base, norm_mul_valuation_derivation_degree, P.ev_mul_valuation_derivation_degree (norm_le_one_and_strict m fun Q h => by
      simpa [g2 Q h] using hf Q h).1 (norm_eq_one_of_val_eq_one m g2).le, ev_norm_eq_one_unit m eta2_over_eta3_cubed, one_mul,
    sigma_ev_product_formula m (fun Q h => (g2 Q h).le) fun Q h => by rw [Q.valuation_residue_unique (g1 Q h), hg Q (hS.2 h)],
    div_mul_cancel₀ f g_at_base]
  exact Finset.prod_congr rfl fun Q h => by rw [Q.valuation_residue_unique (g1 Q (hS.1 h))]

end valuation_derivation_degree.V

end
