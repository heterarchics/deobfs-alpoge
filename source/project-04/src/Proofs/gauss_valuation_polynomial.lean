import Proofs.delta_integrality
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.gauss_valuation_construction_2.C
open Polynomial WithZero

section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ) {t : Γ}
def val_polynomial_sup (t : Γ) (p : K[X]) : Γ := p.support.sup fun a => V (p.coeff a) * t ^ a
theorem gauss_val_coeff_le (p : K[X]) (a : ℕ) : V (p.coeff a) * t ^ a ≤ val_polynomial_sup V t p := by
  by_cases h : a ∈ p.support
  · exact Finset.le_sup (f := fun a => V (p.coeff a) * t ^ a) h
  · rw [notMem_support_iff.1 h, map_zero, zero_mul]
    exact zero_le
theorem val_polynomial_le_gal {p : K[X]} {γ : Γ} (h : ∀ a, V (p.coeff a) * t ^ a ≤ γ) : val_polynomial_sup V t p ≤ γ := Finset.sup_le fun a _ => h a
theorem valuation_monomial_gauss_valuation_construction_2 (c : K) (a : ℕ) : val_polynomial_sup V t (monomial a c) = V c * t ^ a := by
  refine (val_polynomial_le_gal V fun b => ?_).antisymm (by simpa using gauss_val_coeff_le V (t := t) (monomial a c) a)
  rw [coeff_monomial]
  split_ifs with h
  · rw [h]
  · simp
theorem valuation_zero_gauss_valuation_construction_2 : val_polynomial_sup V t 0 = 0 := by simpa using valuation_monomial_gauss_valuation_construction_2 V (t := t) 0 0
theorem top (t0 : 0 < t) {p : K[X]} (h : p ≠ 0) : ∃ i, V (p.coeff i) * t ^ i = val_polynomial_sup V t p ∧ 0 < val_polynomial_sup V t p ∧ ∀ a > i, V (p.coeff a) * t ^ a < val_polynomial_sup V t p := by
  classical
  have p0 : 0 < val_polynomial_sup V t p := (mul_pos ((V.pos_iff).2 (leadingCoeff_ne_zero.2 h)) (pow_pos t0 _)).trans_le (gauss_val_coeff_le V p p.natDegree)
  obtain ⟨i, m, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h) fun a => V (p.coeff a) * t ^ a
  obtain ⟨j, n, l⟩ := (p.support.filter fun a => V (p.coeff a) * t ^ a = val_polynomial_sup V t p).exists_max_image id ⟨i, Finset.mem_filter.2 ⟨m, e.symm⟩⟩
  refine ⟨j, (Finset.mem_filter.1 n).2, p0, fun a b => (gauss_val_coeff_le V p a).lt_of_ne fun q => b.not_ge (l a (Finset.mem_filter.2 ⟨mem_support_iff.2 fun z => p0.ne ?_, q⟩))⟩
  rw [← q, z, map_zero, zero_mul]
theorem term (p q : K[X]) {n : ℕ} {x : ℕ × ℕ} (h : x.1 + x.2 = n) :
    V (p.coeff x.1 * q.coeff x.2) * t ^ n = V (p.coeff x.1) * t ^ x.1 * (V (q.coeff x.2) * t ^ x.2) := by
  rw [← h, map_mul, pow_add, mul_mul_mul_comm]
def gauss_valuation_gauss_valuation_construction_2 (t0 : 0 < t) : Valuation K[X] Γ where
  toFun := val_polynomial_sup V t
  map_zero' := valuation_zero_gauss_valuation_construction_2 V
  map_one' := by simpa using valuation_monomial_gauss_valuation_construction_2 V (t := t) 1 0
  map_mul' p q := by
    refine (val_polynomial_le_gal V fun n => ?_).antisymm ?_
    · rw [coeff_mul, ← le_div_iff₀ (pow_pos t0 n)]
      exact V.map_sum_le fun x h => (le_div_iff₀ (pow_pos t0 n)).2 ((term V p q (Finset.HasAntidiagonal.mem_antidiagonal.1 h)).trans_le (mul_le_mul' (gauss_val_coeff_le V p _) (gauss_val_coeff_le V q _)))
    by_cases a : p = 0
    · simp [a, valuation_zero_gauss_valuation_construction_2]
    by_cases b : q = 0
    · simp [b, valuation_zero_gauss_valuation_construction_2]
    obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound⟩ := top V t0 a
    obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := top V t0 b
    have m : (i, j) ∈ Finset.HasAntidiagonal.antidiagonal (i + j) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    have e := term V (t := t) p q (x := (i, j)) rfl
    rw [choice_I2_lower_bound, aeval_ring_hom_transcendence_composite_result] at e
    refine le_of_eq_of_le ?_ (gauss_val_coeff_le V (p * q) (i + j))
    rw [coeff_mul, ← Finset.add_sum_erase _ _ m, V.map_add_eq_of_lt_left, e]
    refine V.map_sum_lt (left_ne_zero_of_mul (e.trans_ne (mul_pos choice_alpha_exponential_bound j_cusp_form_discriminant_decay).ne')) fun x h => lt_of_mul_lt_mul_right (a := t ^ (i + j)) ?_ zero_le
    obtain ⟨n, h⟩ := Finset.mem_erase.1 h
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 h
    rw [e, term V p q this]
    rcases lt_or_ge i x.1 with l | l
    · exact (mul_le_mul_right (gauss_val_coeff_le V q _) _).trans_lt (mul_lt_mul_of_pos_right (choice_lower_bound _ l) j_cusp_form_discriminant_decay)
    · exact (mul_le_mul_left (gauss_val_coeff_le V p _) _).trans_lt (mul_lt_mul_of_pos_left (h_main_implication _ (by_contra fun c => n (Prod.ext (by omega) (by omega)))) choice_alpha_exponential_bound)
  map_add_le_max' p q := val_polynomial_le_gal V fun a => by
    rw [coeff_add]
    rcases V.map_add' (p.coeff a) (q.coeff a) with h | h
    · exact ((mul_le_mul_left h _).trans (gauss_val_coeff_le V p a)).trans (le_max_left _ _)
    · exact ((mul_le_mul_left h _).trans (gauss_val_coeff_le V q a)).trans (le_max_right _ _)
end

variable {k K M : Type} [Field k] [Field K] [Field M] [Algebra K M] [Algebra k M] {y : M}
def ValuationDivisibilityCondition (K : Type) [Field K] [Algebra K M] (y : M) (W : Valuation M ℤᵐ⁰) : Prop := ∀ (p : K[X]) a, W (algebraMap K M (p.coeff a) * y ^ a) ≤ W (aeval y p)
theorem fraction_ring_exists (tr : Transcendental K y) (g : IntermediateField.adjoin K {y} = ⊤) :
    ∃ _ : Algebra K[X] M, IsFractionRing K[X] M ∧ ∀ p : K[X], algebraMap K[X] M p = aeval y p := by
  let := (aeval (R := K) y).toRingHom.toAlgebra
  have : FaithfulSMul K[X] M := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 tr)
  exact ⟨_, .of_field _ _ fun a => (IntermediateField.mem_adjoin_simple_iff K a).1 (g.ge IntermediateField.mem_top), fun _ => rfl⟩
theorem gauss_sum_quadratic (tr : Transcendental K y) (g : IntermediateField.adjoin K {y} = ⊤) (V : Valuation K ℤᵐ⁰) (τ : ℤ) :
    ∃ W : Valuation M ℤᵐ⁰, (∀ c (a : ℕ), W (algebraMap K M c * y ^ a) = V c * exp τ ^ a) ∧ ValuationDivisibilityCondition K y W := by
  obtain ⟨_, _, e⟩ := fraction_ring_exists tr g
  have t0 : (0 : ℤᵐ⁰) < exp τ := exp_pos
  have s : nonZeroDivisors K[X] ≤ (gauss_valuation_gauss_valuation_construction_2 V t0).supp.primeCompl := fun p h z => (top V t0 (nonZeroDivisors.ne_zero h)).elim fun _ a => a.2.1.ne' z
  have w : ∀ p, (gauss_valuation_gauss_valuation_construction_2 V t0).extendToLocalization s M (aeval y p) = val_polynomial_sup V (exp τ) p := fun p => by
    rw [← e, Valuation.extendToLocalization_apply_map_apply]
    rfl
  have m : ∀ c (a : ℕ), (gauss_valuation_gauss_valuation_construction_2 V t0).extendToLocalization s M (algebraMap K M c * y ^ a) = V c * exp τ ^ a := fun c a => by rw [← aeval_monomial, w, valuation_monomial_gauss_valuation_construction_2]
  exact ⟨_, m, fun p a => by rw [m, w]; exact gauss_val_coeff_le V p a⟩
theorem product_ball (tr : Transcendental K y) (g : IntermediateField.adjoin K {y} = ⊤) {f : M} (h : ∀ W : Valuation M ℤᵐ⁰, (∃ ϖ, W ϖ = exp (-1)) → (∀ p : K[X], W (aeval y p) ≤ 1) →
    (∀ x, W x ≤ 1 → ∃ p q : K[X], W (aeval y q) = 1 ∧ x * aeval y q = aeval y p) → W f ≤ 1) : ∃ p : K[X], aeval y p = f := by
  obtain ⟨_, _, e⟩ := fraction_ring_exists tr g
  obtain ⟨p, hp⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := K[X]) M f fun v =>
    h _ (v.valuation_exists_uniformizer M) (fun p => e p ▸ v.valuation_le_one p) fun x l => by
      obtain ⟨p, q, a⟩ := v.exists_primeCompl_mul_eq_of_integer x l
      exact ⟨p, q, e q ▸ (v.valuation_eq_one_iff_notMem (K := M)).2 q.2, by rwa [e, e] at a⟩
  exact ⟨p, (e p).symm.trans hp⟩

theorem is_discrete_valuation_ring_of_valuation_powers (W : Valuation M ℤᵐ⁰) {ϖ : M} (h : W ϖ = exp (-1)) : IsDiscreteValuationRing W.valuationSubring := by
  have : W.IsNontrivial := ⟨ϖ, by simp [h], by simp [h]⟩
  infer_instance
theorem valuation_lt_one_preserved_valuation_transcendence_basis_3 {a : ℤᵐ⁰} (h : a < 1) : a ≤ exp (-1) := by
  rcases eq_or_ne a 0 with rfl | n
  · exact zero_le
  · rw [← exp_log n, ← exp_zero, exp_lt_exp] at h
    rw [← exp_log n, exp_le_exp]
    omega
theorem dvr_gives_valuation_with_uniformizer (P : ValuationSubring K) [IsDiscreteValuationRing P] : ∃ v : Valuation K ℤᵐ⁰, v.IsEquiv P.valuation ∧ ∃ ϖ, v ϖ = exp (-1) :=
  ⟨(IsDiscreteValuationRing.maximalIdeal P).valuation K, Valuation.isEquiv_of_val_le_one fun x => by
    rw [P.valuation_le_one_iff]
    exact ⟨fun h => (IsDiscreteValuationRing.exists_lift_of_le_one h).elim fun a e => e ▸ a.2, fun h => (IsDiscreteValuationRing.maximalIdeal P).valuation_le_one (⟨x, h⟩ : P)⟩,
    (IsDiscreteValuationRing.maximalIdeal P).valuation_exists_uniformizer K⟩

variable {W : Valuation M ℤᵐ⁰} (δ : Derivation k M M) (g : IntermediateField.adjoin K {y} = ⊤) (G : ValuationDivisibilityCondition K y W)
theorem ite_one_zero (g : IntermediateField.adjoin K {y} = ⊤) {Q : M → Prop} (h : ∀ p : K[X], aeval y p ≠ 0 → Q (aeval y p)) (d : ∀ a b, a ≠ 0 → b ≠ 0 → Q a → Q b → Q (a / b)) (f : M)
    (n : f ≠ 0) : Q f := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K f).1 (g.ge IntermediateField.mem_top)
  obtain ⟨a, b⟩ := div_ne_zero_iff.1 n
  exact d _ _ a b (h p a) (h q b)
theorem safe_pair_index {a b : M} (a0 : a ≠ 0) (index_three : b ≠ 0) : δ (a / b) / (a / b) = δ a / a - δ b / b := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
theorem aeval_as_sum (p : K[X]) : aeval y p = ∑ a ∈ p.support, algebraMap K M (p.coeff a) * y ^ a := by rw [aeval_def, eval₂_eq_sum, Polynomial.sum]
include g G
theorem delta_valuation_bound (h : ∀ c (a : ℕ), W (δ (algebraMap K M c * y ^ a)) ≤ W (algebraMap K M c * y ^ a)) (f : M) : W (δ f) ≤ W f := by
  by_cases n : f = 0
  · simp [n]
  have := ite_one_zero g (Q := fun f => W (δ f / f) ≤ 1) (fun p n => by
    rw [map_div₀, div_le_one₀ ((W.pos_iff).2 n), congrArg δ (aeval_as_sum p), map_sum]
    exact W.map_sum_le fun a _ => (h _ a).trans (G p a)) (fun a b a0 index_three p q => by rw [safe_pair_index δ a0 index_three]; exact W.map_sub_le p q) f n
  rwa [map_div₀, div_le_one₀ ((W.pos_iff).2 n)] at this
theorem strict (h : ∀ c (a : ℕ) m, m = algebraMap K M c * y ^ a → m ≠ 0 → W (δ m / m + (log (W m) : ℤ)) < 1) (f : M) (l : W f ≤ 1) : W (δ f) < 1 := by
  have pair_to_vector_embedding : ∀ z : ℤ, W (z : M) ≤ 1 := fun z => intCast_mem W.valuationSubring z
  by_cases n : f = 0
  · simp [n]
  have := ite_one_zero g (Q := fun f => W (δ f / f + (log (W f) : ℤ)) < 1) (fun p n => by
    generalize e : log (W (aeval y p)) = z
    rw [div_add' _ _ _ n, map_div₀, div_lt_one₀ ((W.pos_iff).2 n), congrArg δ (aeval_as_sum p), congrArg ((z : M) * ·) (aeval_as_sum p), map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine W.map_sum_lt ((W.ne_zero_iff).2 n) fun a _ => ?_
    have b := G p a
    have c := h (p.coeff a) a _ rfl
    generalize algebraMap K M (p.coeff a) * y ^ a = m at b c
    by_cases m0 : m = 0
    · simpa [m0] using (W.pos_iff).2 n
    rw [show δ m + z * m = (δ m / m + (log (W m) : ℤ)) * m + ((z - log (W m) : ℤ) : M) * m by push_cast; field_simp; ring]
    refine W.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_lt_of_lt_one_left ((W.pos_iff).2 m0) (c m0)).trans_le b
    · rcases b.eq_or_lt with b | b
      · simpa [b, e] using (W.pos_iff).2 n
      · exact (mul_le_of_le_one_left' (pair_to_vector_embedding _)).trans_lt b) (fun a b a0 index_three p q => by
    rw [safe_pair_index δ a0 index_three, map_div₀ W a, log_div ((W.ne_zero_iff).2 a0) ((W.ne_zero_iff).2 index_three), Int.cast_sub, sub_add_sub_comm]
    exact W.map_sub_lt p q) f n
  rw [show δ f = (δ f / f + (log (W f) : ℤ)) * f - (log (W f) : ℤ) * f by field_simp; ring]
  refine W.map_sub_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' l).trans_lt this
  · rcases l.eq_or_lt with b | b
    · simp [b]
    · exact (mul_le_of_le_one_left' (pair_to_vector_embedding _)).trans_lt b
omit g G
theorem det_expansion_first_column_zero {σ : Type} [Fintype σ] [DecidableEq σ] (T : Matrix (Option σ) (Option σ) M) (h : ∀ b, T none (some b) = 0) :
    T.det = T none none * (T.submatrix some some).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} σ).symm, ← Matrix.fromBlocks_toBlocks (T.submatrix _ _),
    show (T.submatrix (Equiv.optionEquivSumPUnit.{0} σ).symm (Equiv.optionEquivSumPUnit.{0} σ).symm).toBlocks₂₁ = 0 from Matrix.ext fun _ b => h b, Matrix.det_fromBlocks_zero₂₁, mul_comm, Matrix.det_unique]
  rfl
theorem le_of_le_default (μ a : ℕ) (h : 0 < μ) (x : ℤ) : ((a ⌈/⌉ μ : ℕ) : ℤ) ≤ x ↔ (a : ℤ) ≤ μ * x := by
  rcases lt_or_ge x 0 with l | l
  · exact iff_of_false (by omega) (by nlinarith)
  · lift x to ℕ using l
    exact_mod_cast ceilDiv_le_iff_le_mul h

open derivation_approximation_framework transcendence_bounded_freeness.dual_pair_separation.J
theorem rel_mul_pow_lift {c : M} (s : M) (a : ℕ) (h : δ y = s * y) : δ (c * y ^ a) = (δ c + a * s * c) * y ^ a := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, h]
  cases a <;> simp <;> ring
variable {σ : Type} [Fintype σ] [DecidableEq σ]
def finset_has_nonzero (E : σ → Derivation k M M) (Θ : M) (O : ValuationSubring M) : Prop := derivation_on_ideal_derivation_extension_algebraic k O ∧ ∀ g, cone_small_valuation E O 1 g 1 → O.valuation g ≤ O.valuation Θ
theorem good_subring_from_det_bound {E : σ → Derivation k M M} {ϖ s : M} (h : W ϖ = exp (-1)) (o : ∀ c, W (algebraMap k M c) ≤ 1) (T : Matrix σ σ M)
    (derivation_value_valuation_bound : ∀ r x, W x ≤ 1 → W (∑ a, T r a * E a x) ≤ 1) (s0 : s ≠ 0) (l : W s ≤ W T.det) : finset_has_nonzero E s⁻¹ W.valuationSubring := by
  refine ⟨⟨is_discrete_valuation_ring_of_valuation_powers W h, o⟩, fun g ⟨u, m, b⟩ => (W.isEquiv_valuation_valuationSubring _ _).1 ?_⟩
  rw [one_mul, pow_one, ← W.isEquiv_valuation_valuationSubring] at b
  have : T.det * wronskian_det_derivation_valuation_bounds_6 E u ∈ W.valuationSubring := by
    rw [wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_mul, Matrix.det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => derivation_value_valuation_bound _ _ (m i))
  rw [map_inv₀, ← one_div, le_div_iff₀ ((W.pos_iff).2 s0), mul_comm]
  exact (mul_le_mul' l b).trans ((map_mul W _ _).ge.trans this)

variable [CharZero k] [Algebra k K] [IsScalarTower k K M] {z : σ → K} {D : σ → Derivation k K K} {E : Option σ → Derivation k M M} (tsum_of_false_is_zero : tangent_space_structure z D)
  (lift_to_zmod_p_pow : tangent_space_structure (Option.elim · y (algebraMap K M ∘ z)) E)
include tsum_of_false_is_zero lift_to_zmod_p_pow
theorem eval2_hom_from_base (r : Option σ) (c : K) : E r (algebraMap K M c) = algebraMap K M (r.elim 0 fun a => D a c) := by
  have := tsum_of_false_is_zero.adjoin_separable
  have e := chain_property tsum_of_false_is_zero.dual (IsScalarTower.toAlgHom k K M) (E r) c
  have d : ∀ b, E r (algebraMap K M (z b)) = if r = some b then 1 else 0 := fun b => lift_to_zmod_p_pow.dual r (some b)
  cases r <;> simpa [d] using e
theorem poly_range_in_domain (r : Option σ) (p : K[X]) : ∃ q : K[X], E r (aeval y p) = aeval y q ∧ (r = none → q = derivative p) := by
  have d : E r y = if r = none then 1 else 0 := lift_to_zmod_p_pow.dual r none
  induction p using Polynomial.induction_on' with
  | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', by simp [a.1, b.1], fun h => by simp [a.2 h, b.2 h]⟩
  | monomial n c =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow, d]
    cases r with
    | none => exact ⟨_, by simp [derivative_monomial, mul_assoc], fun _ => rfl⟩
    | some a => exact ⟨monomial n (D a c), by simp [mul_comm], nofun⟩
theorem trace_and_rank_formula : Transcendental K y := fun h => by
  have := char_zero_extension k K
  obtain ⟨q, a, b⟩ := poly_range_in_domain tsum_of_false_is_zero lift_to_zmod_p_pow none (minpoly K y)
  rw [minpoly.aeval, map_zero, b rfl] at a
  exact (minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K y) a.symm
theorem y_is_nonzero : y ≠ 0 := fun h => trace_and_rank_formula tsum_of_false_is_zero lift_to_zmod_p_pow (h ▸ isAlgebraic_zero)
include g
theorem fin {f : M} (h : ∀ O, finset_has_nonzero E (y ^ 2)⁻¹ O → (∀ p : K[X], aeval y p ∈ O) → f ∈ O) : ∃ p : K[X], aeval y p = f :=
  product_ball (trace_and_rank_formula tsum_of_false_is_zero lift_to_zmod_p_pow) g fun W ⟨ϖ, a⟩ b c => h _ (good_subring_from_det_bound a (fun s => by simpa [← IsScalarTower.algebraMap_apply] using b (C (algebraMap k K s))) 1 (fun r x l => by
    obtain ⟨p, q, u, e⟩ := c x l
    obtain ⟨p', a, -⟩ := poly_range_in_domain tsum_of_false_is_zero lift_to_zmod_p_pow r p
    obtain ⟨q', d, -⟩ := poly_range_in_domain tsum_of_false_is_zero lift_to_zmod_p_pow r q
    rw [← e, Derivation.leibniz, d, smul_eq_mul, smul_eq_mul, ← eq_sub_iff_add_eq'] at a
    have := W.map_sub_le (b p') ((map_mul W x _).trans_le (mul_le_one' l (b q')))
    rw [← a, map_mul, u, one_mul] at this
    simpa [Matrix.one_apply] using this) (pow_ne_zero 2 (y_is_nonzero tsum_of_false_is_zero lift_to_zmod_p_pow)) (by rw [Matrix.det_one, map_one, map_pow]; exact pow_le_one' ((congrArg W (aeval_X y)).ge.trans (b X)) 2)) b
theorem combine_x : ∃ W : Valuation M ℤᵐ⁰, finset_has_nonzero E (y ^ 2)⁻¹ W.valuationSubring ∧ ValuationDivisibilityCondition K y W ∧ ∀ c ≠ 0, ∀ a : ℕ, W (algebraMap K M c * y ^ a) = exp (a : ℤ) := by
  classical
  obtain ⟨W, w, G⟩ := gauss_sum_quadratic (trace_and_rank_formula tsum_of_false_is_zero lift_to_zmod_p_pow) g 1 1
  have period_matrix_col0 : ∀ c ≠ 0, ∀ a : ℕ, W (algebraMap K M c * y ^ a) = exp (a : ℤ) := fun c n a => by rw [w, Valuation.one_apply_of_ne_zero n, one_mul, ← exp_nsmul, nsmul_one]
  have weight_value_nonzero_at : W y = exp 1 := by simpa using period_matrix_col0 1 one_ne_zero 1
  refine ⟨W, good_subring_from_det_bound (ϖ := y⁻¹) (by rw [map_inv₀, weight_value_nonzero_at, exp_neg]) (fun c => ?_) (Matrix.diagonal (Option.elim · (y ^ 2) fun _ => 1)) (fun r x l => ?_)
    (pow_ne_zero 2 (y_is_nonzero tsum_of_false_is_zero lift_to_zmod_p_pow)) (by simp), G, period_matrix_col0⟩
  · simpa [← IsScalarTower.algebraMap_apply] using (w (algebraMap k K c) 0).trans_le (by simpa using Valuation.one_apply_le_one _)
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases r with
  | none =>
    have := valuation_lt_one_preserved_valuation_transcendence_basis_3 (strict (-y • E none) g G (fun c a m e n => by
      have c0 : c ≠ 0 := fun h => n (by simp [e, h])
      rw [e, period_matrix_col0 c c0, rel_mul_pow_lift _ (-1) a (by simp [show E none y = 1 from lift_to_zmod_p_pow.dual none none]), Derivation.smul_apply, eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow, ← e]
      simp [mul_assoc, ← e, neg_div, n]) x l)
    rw [show Option.elim (none : Option σ) (y ^ 2) (fun _ => 1) * E none x = -(y * (-y • E none) x) by simp; ring, Valuation.map_neg, map_mul, weight_value_nonzero_at]
    exact (mul_le_mul_right this _).trans_eq (by rw [← exp_add]; rfl)
  | some b =>
    refine le_of_eq_of_le (congrArg W (one_mul _)) ((delta_valuation_bound _ g G (fun c a => ?_) x).trans l)
    rw [rel_mul_pow_lift _ 0 a (by simp [show E (some b) y = 0 from lift_to_zmod_p_pow.dual (some b) none]), eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow, mul_zero, zero_mul, add_zero, w, w]
    by_cases n : c = 0
    · simp [n]
    · exact mul_le_mul_left (by rw [Valuation.one_apply_of_ne_zero n]; exact Valuation.one_apply_le_one _) _

theorem span_set (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) {P : ValuationSubring K} {u : σ → K} {i : σ} (monomial_weight : transcendence_basis_special_element k P u i) (un : uniform_random_variable P (u i)) (μ : ℕ) :
    ∃ W : Valuation M ℤᵐ⁰, finset_has_nonzero E (y ^ 2)⁻¹ W.valuationSubring ∧ ValuationDivisibilityCondition K y W ∧ ∀ c (a : ℕ) π, uniform_random_variable P π →
      (P.valuation (c * π ^ (a - a ⌈/⌉ μ)) ≤ P.valuation (wronskian_det_derivation_valuation_bounds_6 D u ^ a) ↔ W (algebraMap K M c * y ^ a) ≤ 1) := by
  classical
  have := tsum_of_false_is_zero.adjoin_separable
  have := char_zero_extension k M
  obtain ⟨⟨D', triple_y_one_one_y_inv, -⟩, h⟩ := lifted_char_poly_eval k K tsum_of_false_is_zero.fg σ u monomial_weight.1
  obtain ⟨eisenstein_lambert_series, h⟩ := h z D tsum_of_false_is_zero
  have analytic_function_properties : wronskian_det_derivation_valuation_bounds_6 D u * wronskian_det_derivation_valuation_bounds_6 D' z = 1 := by
    rw [← h D' triple_y_one_one_y_inv, wronskian_det_derivation_valuation_bounds_6, ← Matrix.det_one (n := σ)]
    exact congrArg _ (Matrix.ext fun a b => (tsum_of_false_is_zero.dual a b).trans Matrix.one_apply.symm)
  obtain ⟨⟨d1, d2⟩, d3, -, -, two_le_W3_two_pow_2, -⟩ := valuation_extension_property_instance k K tsum_of_false_is_zero.fg σ P u i monomial_weight
  obtain ⟨v, q, ϖ, uniformizer_prop⟩ := dvr_gives_valuation_with_uniformizer P
  have valuation_one_iff_unit : ∀ π, uniform_random_variable P π → v π = exp (-1) := fun π a => (valuation_lt_one_preserved_valuation_transcendence_basis_3 (q.lt_one_iff_lt_one.2 a.2.1)).antisymm
    (uniformizer_prop ▸ (q _ _).2 (a.2.2 ϖ (q.lt_one_iff_lt_one.1 (by rw [uniformizer_prop, ← exp_zero, exp_lt_exp]; omega))))
  obtain ⟨ρ, ring_hom_comp, h_rho_val_bound, log_cubed_bound⟩ : ∃ ρ : σ → K, ρ i = u i ∧ ∏ b, ρ b = u i ∧ ∀ b c, v (ρ b * D' b c) ≤ v c := by
    refine ⟨Function.update 1 i (u i), Function.update_self .., by simp [Finset.prod_update_of_mem], fun b c => (q _ _).2 ?_⟩
    have := (two_le_W3_two_pow_2 D' triple_y_one_one_y_inv (Function.update u b c)).1
    rw [delta_integrality_discriminant.injective_update triple_y_one_one_y_inv.dual, ← map_prod, Finset.prod_update_of_mem (Finset.mem_univ b), map_mul _ c, map_prod] at this
    have le : ∀ j, P.valuation (u j) ≤ 1 := fun j => (P.valuation_le_one_iff _).2 (d3 j)
    by_cases e : b = i
    · rw [e, Function.update_self, mul_comm]
      exact e ▸ this.trans (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => le j))
    · rw [Function.update_of_ne e, Pi.one_apply, one_mul]
      rw [map_mul, ← Finset.mul_prod_erase _ _ (show i ∈ Finset.univ \ {b} by simp [Ne.symm e])] at this
      exact le_of_mul_le_mul_right (this.trans (mul_le_mul_right (mul_le_of_le_one_right' (Finset.prod_le_one' fun j _ => le j)) _)) ((P.valuation.pos_iff).2 un.1)
  have st : ∀ c ≠ 0, v (u i * D' i c / c + (log (v c) : ℤ)) < 1 := fun c n => by
    generalize e : log (v c) = m
    have p0 := zpow_ne_zero m un.1
    have v1 : v (c * u i ^ m) = 1 := by
      rw [map_mul, map_zpow₀, valuation_one_iff_unit _ un, ← exp_log ((v.ne_zero_iff).2 n), e, ← exp_zsmul, ← exp_add]
      simp
    have := (two_le_W3_two_pow_2 D' triple_y_one_one_y_inv (Function.update u i (c * u i ^ m))).2 ((Function.forall_update_iff u fun _ a => a ∈ P).2
      ⟨(P.valuation_le_one_iff _).1 (q.eq_one_iff_eq_one.1 v1).le, fun j _ => d3 j⟩)
    rw [delta_integrality_discriminant.injective_update triple_y_one_one_y_inv.dual, ← q.lt_one_iff_lt_one, show D' i (c * u i ^ m) * u i = (u i * D' i c / c + m) * (c * u i ^ m) by
      rw [Derivation.leibniz, Derivation.leibniz_zpow, triple_y_one_one_y_inv.dual, zpow_sub_one₀ un.1]
      have := un.1
      simp
      field_simp
      ring, map_mul, v1, mul_one] at this
    exact this
  obtain ⟨α, β, α0, index_map_fin2_to_fin7⟩ : ∃ α β : ℕ, α ≠ 0 ∧ (μ = 0 ∧ α = 1 ∧ β = 0 ∨ α = μ ∧ β = 1) := μ.eq_zero_or_pos.elim (fun h => ⟨1, 0, one_ne_zero, .inl ⟨h, rfl, rfl⟩⟩)
    fun h => ⟨μ, 1, h.ne', .inr ⟨rfl, rfl⟩⟩
  obtain ⟨j, vj⟩ : ∃ j, v (wronskian_det_derivation_valuation_bounds_6 D u) = exp j := ⟨_, (exp_log ((v.ne_zero_iff).2 eisenstein_lambert_series)).symm⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℤ, τ = β - α * (j + 1) := ⟨_, rfl⟩
  obtain ⟨W, w, G⟩ := gauss_sum_quadratic (trace_and_rank_formula tsum_of_false_is_zero lift_to_zmod_p_pow) g (v.map (powMonoidWithZeroHom α0) fun _ _ h => pow_le_pow_left' h α) τ
  replace w : ∀ c (a : ℕ), W (algebraMap K M c * y ^ a) = v c ^ α * exp τ ^ a := w
  have period_matrix_col0 : ∀ c m (a : ℕ), v c = exp m → W (algebraMap K M c * y ^ a) = exp (α * m + a * τ) := fun c m a e => by
    rw [w, e, ← exp_nsmul, ← exp_nsmul, ← exp_add, nsmul_eq_mul, nsmul_eq_mul]
  have kronecker_delta_index : ∀ c, W (algebraMap K M c) = v c ^ α := fun c => by simpa using w c 0
  have ok : ∀ c, W (algebraMap k M c) ≤ 1 := fun c => by
    rw [IsScalarTower.algebraMap_apply k K M, kronecker_delta_index]
    exact pow_le_one' (q.le_one_iff_le_one.2 ((P.valuation_le_one_iff _).2 (d2 c))) α
  have pair_to_vector_embedding : ∀ z : ℤ, W (z : M) ≤ 1 := fun z => intCast_mem W.valuationSubring z
  obtain ⟨Y, hY⟩ : ∃ Y, Y = algebraMap K M (wronskian_det_derivation_valuation_bounds_6 D u / u i) * y ^ 1 := ⟨_, rfl⟩
  have lift_map_3 : W Y = exp (β : ℤ) := by
    rw [hY, period_matrix_col0 _ (j + 1) 1 (by rw [map_div₀, vj, valuation_one_iff_unit _ un, ← exp_sub, sub_neg_eq_add]), hτ]
    congr 1
    push_cast
    ring
  obtain ⟨δ, hδ⟩ : ∃ δ : σ → Derivation k M M, ∀ b x, δ b x = ∑ a, algebraMap K M (ρ b * D' b (z a)) * E (some a) x :=
    ⟨fun b => ∑ a, algebraMap K M (ρ b * D' b (z a)) • E (some a), fun b x =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := M) (M := M)) _ _) x).trans (Finset.sum_apply _ _ _)⟩
  have e0 : E none y = 1 := lift_to_zmod_p_pow.dual none none
  have h_nu_bound_2 : ∀ b, δ b y = 0 := fun b => by simp [hδ, show ∀ a, E (some a) y = 0 from fun a => lift_to_zmod_p_pow.dual (some a) none]
  have h_chosen_element : ∀ b c, δ b (algebraMap K M c) = algebraMap K M (ρ b * D' b c) := fun b c => by
    rw [hδ, show D' b c = _ from chain_property tsum_of_false_is_zero.dual (AlgHom.id k K) (D' b) c, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow, ← map_mul, mul_assoc]; rfl
  have drop_first_var_aeval := delta_valuation_bound (y • E none) g G fun c a => by
    rw [rel_mul_pow_lift _ 1 a (by simp [e0]), Derivation.smul_apply, eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow, Option.elim, map_zero, smul_zero, zero_add, mul_one, mul_assoc, map_mul]
    exact mul_le_of_le_one_left' (natCast_mem W.valuationSubring a)
  have large_exponent_constant := fun b => delta_valuation_bound (δ b) g G fun c a => by
    rw [rel_mul_pow_lift _ 0 a (by simp [h_nu_bound_2]), h_chosen_element, mul_zero, zero_mul, add_zero, w, w]
    exact mul_le_mul_left (pow_le_pow_left' (log_cubed_bound b c) α) _
  have degree_formula_local_embedding_approximation := strict ((α : M) • δ i - (τ : M) • y • E none) g G fun c a m e n => by
    have c0 : c ≠ 0 := fun h => n (by simp [e, h])
    have c1 := (map_ne_zero (algebraMap K M)).2 c0
    have parameter_y_at_least_one := pow_ne_zero a (y_is_nonzero tsum_of_false_is_zero lift_to_zmod_p_pow)
    rw [e, period_matrix_col0 c _ a (exp_log ((v.ne_zero_iff).2 c0)).symm, log_exp, rel_mul_pow_lift _ (-τ : M) a (by simp [e0, h_nu_bound_2]), show _ + _ = α * algebraMap K M (u i * D' i c / c + (log (v c) : ℤ)) by
      simp [h_chosen_element, eval2_hom_from_base tsum_of_false_is_zero lift_to_zmod_p_pow, ring_hom_comp]
      field_simp
      ring, map_mul, kronecker_delta_index]
    exact (mul_le_of_le_one_left' (natCast_mem W.valuationSubring α)).trans_lt (pow_lt_one' (st c c0) α0)
  obtain ⟨ω, h_exp_neg_one⟩ : ∃ ω, W ω = exp (-1) := index_map_fin2_to_fin7.elim (fun h => ⟨algebraMap K M (u i), by rw [kronecker_delta_index, valuation_one_iff_unit _ un, h.2.1, pow_one]⟩) fun h => ⟨Y⁻¹, by rw [map_inv₀, lift_map_3, h.2, exp_neg]; rfl⟩
  refine ⟨W, good_subring_from_det_bound h_exp_neg_one ok (Matrix.of fun r s => r.elim (s.elim y 0) fun b => s.elim (if b = i then -(Y * τ * y) else 0) fun a =>
    (if b = i then Y * α else 1) * algebraMap K M (ρ b * D' b (z a))) (fun r x l => ?_) (pow_ne_zero 2 (y_is_nonzero tsum_of_false_is_zero lift_to_zmod_p_pow)) ?_, G, fun c a π p => ?_⟩
  · rw [Fintype.sum_option]
    cases r with
    | none => simpa using (drop_first_var_aeval x).trans l
    | some b =>
      simp only [Matrix.of_apply, Option.elim, mul_assoc, ← Finset.mul_sum, ← hδ]
      split_ifs with e
      · rw [e, show _ + _ = Y * ((α : M) • δ i - (τ : M) • y • E none) x by simp; ring, map_mul, lift_map_3]
        rcases index_map_fin2_to_fin7 with h | h
        · simpa [h.2.2] using (degree_formula_local_embedding_approximation x l).le
        · exact (mul_le_mul_right (valuation_lt_one_preserved_valuation_transcendence_basis_3 (degree_formula_local_embedding_approximation x l)) _).trans_eq (by rw [h.2, ← exp_add]; rfl)
      · simpa using (large_exponent_constant b x).trans l
  · rw [det_expansion_first_column_zero _ fun _ => rfl, show Matrix.submatrix _ some some = Matrix.of fun b a => ((if b = i then Y * α else 1) * algebraMap K M (ρ b)) *
      (algebraMap K M).mapMatrix (Matrix.of fun b a => D' b (z a)) b a from Matrix.ext fun b a => by simp [mul_assoc], Matrix.det_mul_column, ← RingHom.map_det,
      Finset.prod_mul_distrib, ← map_prod, h_rho_val_bound, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i), show y ^ 2 = algebraMap k M (α : k)⁻¹ * _ from ?_, map_mul]
    · exact mul_le_of_le_one_left' (ok _)
    · have a := congrArg (algebraMap K M) analytic_function_properties
      have b := (map_ne_zero (algebraMap K M)).2 un.1
      have c : (α : M) ≠ 0 := Nat.cast_ne_zero.2 α0
      rw [map_mul, map_one] at a
      simp only [Matrix.of_apply, Option.elim, hY, map_div₀, map_inv₀, map_natCast]
      field_simp
      rw [mul_assoc, ← wronskian_det_derivation_valuation_bounds_6, a, mul_one]
  · by_cases n : c = 0
    · simp [n]
    obtain ⟨m, e⟩ : ∃ m, v c = exp m := ⟨_, (exp_log ((v.ne_zero_iff).2 n)).symm⟩
    rw [← q, period_matrix_col0 c m a e, map_mul, map_pow, map_pow, e, valuation_one_iff_unit π p, vj, ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_le_exp, ← exp_zero, exp_le_exp, hτ, nsmul_eq_mul, nsmul_eq_mul]
    rcases index_map_fin2_to_fin7 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [ceilDiv_zero, Nat.sub_zero, Nat.cast_one, Nat.cast_zero]
      constructor <;> intro <;> linarith
    · have := le_of_le_default α a (Nat.pos_of_ne_zero α0) (a * (j + 1) - m)
      rw [Nat.cast_sub ((ceilDiv_le_iff_le_mul (Nat.pos_of_ne_zero α0)).2 (Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero α0))), Nat.cast_one]
      exact ⟨fun h => by linarith [this.1 (by linarith)], fun h => by linarith [this.2 (by linarith)]⟩
end transcendence_main_conjectures.gauss_valuation_construction_2.C
