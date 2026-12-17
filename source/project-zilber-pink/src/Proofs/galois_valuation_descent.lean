import Proofs.valuation_subring_galois_descent
import Proofs.galois_descent_etale
import Proofs.gauss_sum_transcendence_2
import Proofs.complex_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.cell_lifting_data.T
open NumberField matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
section
variable {L : Type} [Field L] (O : ValuationSubring L)
theorem valuation_of_sum_near_one {ι : Type} (s : Finset ι) (f : ι → L) {y : L} (y0_in_domain_X : y ≠ 0) (h : ∀ i ∈ s, O.valuation (f i / y - 1) < 1)
    (n : O.valuation (s.card : L) = 1) : O.valuation (∑ i ∈ s, f i) = O.valuation y := by
  have : ∑ i ∈ s, f i = y * (s.card + ∑ i ∈ s, (f i / y - 1)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]; simp [mul_div_cancel₀ _ y0_in_domain_X]
  rw [this, map_mul, Valuation.map_add_eq_of_lt_left _ (n ▸ Valuation.map_sum_lt _ one_ne_zero h), n, mul_one]
theorem coprime_val_eq_one {a : L} (h : O.valuation (a - 1) < 1) : O.valuation a = 1 := by
  simpa using Valuation.map_one_add_of_lt _ h
theorem valuation_product_near_one_valuation_galois_descent {a b : L} (h : O.valuation (a - 1) < 1) (h' : O.valuation (b - 1) < 1) : O.valuation (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact Valuation.map_add_lt _ (by rwa [map_mul, coprime_val_eq_one O h, one_mul]) h
theorem valuation_quotient_near_one {a b : L} (u : O.valuation b = 1) (h : O.valuation (a - b) < 1) : O.valuation (a / b - 1) < 1 := by
  rwa [div_sub_one fun z => by simp [z] at u, map_div₀, u, div_one]
theorem valuation_of_coprime_natural_number_valuation_galois_descent {p n : ℕ} (hp : p.Prime) (lt : O.valuation p < 1) (h : ¬ p ∣ n) : O.valuation n = 1 :=
  (unit_mul_mem_iff O (natCast_mem O n)).2 fun z => by
    obtain ⟨P, i, k⟩ := sequence_term (Int.castRingHom L) O fun a => by simp
    obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 h)
    exact i.ne_top ((Ideal.eq_top_iff_one P).2 (s ▸ P.add_mem (P.mul_mem_left _ ((k _).2 (by simpa using lt)))
      (P.mul_mem_left _ ((k _).2 (by simpa using z)))))
variable {K : Type} [Field K] [Algebra K L] [FiniteDimensional K L]
theorem galois_equiv_preserves_valuation (g : L ≃ₐ[K] L) (h : ∀ b, O.valuation b < 1 → O.valuation (g b) < 1) (x : L) :
    O.valuation (g x) = O.valuation x := by
  have k : ∀ x, ¬ O.valuation (g x) < O.valuation x := fun x l => by
    have : StrictAnti fun i : ℕ => O.valuation ((g ^ i) x) := strictAnti_nat_of_succ_lt fun i => by
      induction i with
      | zero => simpa using l
      | succ i a =>
        have z := zero_le.trans_lt a
        have := h _ ((map_div₀ _ _ _).trans_lt ((div_lt_one₀ z).2 a))
        rwa [map_div₀, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using z), ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply,
          ← pow_succ', ← pow_succ'] at this
    simpa using this (orderOf_pos g)
  refine le_antisymm (not_lt.1 fun l => k x⁻¹ ?_) (not_lt.1 (k x))
  have x0 : x ≠ 0 := fun z => by simp [z] at l
  rwa [map_inv₀, map_inv₀, map_inv₀, inv_lt_inv₀ (zero_le.trans_lt l) (by simpa [zero_lt_iff] using x0)]
theorem galois_elem_is_identity (g : L ≃ₐ[K] L) (n : O.valuation (orderOf g : L) = 1) (h : ∀ x, x ≠ 0 → O.valuation (g x / x - 1) < 1) : g = 1 :=
  AlgEquiv.ext fun x => by_contra fun ne => by
    have y0_in_domain_X : g x - x ≠ 0 := sub_ne_zero.2 ne
    have := valuation_of_sum_near_one O (Finset.range (orderOf g)) (fun i => (g ^ (i + 1)) x - (g ^ i) x) y0_in_domain_X (fun i m => by
      clear m
      rw [pow_succ, AlgEquiv.mul_apply, ← map_sub]
      induction i with
      | zero => simp [y0_in_domain_X]
      | succ i a =>
        have z := (map_ne_zero (g ^ i)).2 y0_in_domain_X
        have := valuation_product_near_one_valuation_galois_descent O (h _ z) a
        rwa [div_mul_div_cancel₀ z, ← AlgEquiv.mul_apply, ← pow_succ'] at this) (by simpa using n)
    rw [Finset.sum_range_sub fun i => (g ^ i) x] at this
    exact y0_in_domain_X ((map_eq_zero O.valuation).1 (by simpa using this.symm))
end

variable {p : ℕ} (hp : p.Prime)
include hp
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (O : ValuationSubring L)
  (lt : O.valuation p < 1)
include lt
theorem integral_element_fraction_decomposition {a : L} (h : a ∈ O) : ∃ n d : 𝓞 L, a * d = n ∧ O.valuation d = 1 := by
  obtain ⟨u, e⟩ := exists_equiv_height_one_spectrum O hp.ne_zero lt
  obtain ⟨n, d, a1, a2, -⟩ := val_scalar_mul_invariant (1 : L ≃ₐ[L] L) u u (fun x => by simp) a (e.le_one_iff_le_one.1 ((O.valuation_le_one_iff a).2 h))
  exact ⟨n, d, a1, e.eq_one_iff_eq_one.2 a2⟩
theorem lift_zmod_equidistribution_approximation : ∃ f : ℕ, 0 < f ∧ ∀ a : 𝓞 L, O.valuation ((a : L) ^ p ^ f - a) < 1 := by
  obtain ⟨P, _, k⟩ := sequence_term (algebraMap (𝓞 L) L) O fun a => integral_implies_mem_R O a.isIntegral_coe
  have m : (p : 𝓞 L) ∈ P := (k _).2 (by simpa using lt)
  have n : P ≠ ⊥ := fun z => hp.ne_zero (by simpa [z] using m)
  haveI := Ring.DimensionLEOne.maximalOfPrime n inferInstance
  letI := Ideal.Quotient.field P
  haveI := Ideal.finiteQuotientOfFreeOfNeBot P n
  haveI := Fintype.ofFinite (𝓞 L ⧸ P)
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  obtain ⟨f, -, e⟩ := FiniteField.card (𝓞 L ⧸ P) p
  exact ⟨f, f.2, fun a => by simpa using (k _).1 (Ideal.Quotient.eq.1 (by rw [map_pow, ← e, FiniteField.pow_card]) : a ^ p ^ (f : ℕ) - a ∈ P)⟩
theorem galois_descent_valuation_power [IsGalois K L] (f : ℕ) (hf : ∀ a : 𝓞 K, O.valuation (algebraMap K L (a ^ p ^ f - a)) < 1)
    (c : ∀ g g' : L ≃ₐ[K] L, g * g' = g' * g) (n : ¬ p ∣ Nat.card (L ≃ₐ[K] L)) (x : L) :
    ∃ b : K, O.valuation (algebraMap K L b) = O.valuation x ^ (p ^ f - 1) := by
  classical
  by_cases x0 : x = 0
  · exact ⟨0 ^ (p ^ f - 1), by simp [x0]⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue O) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 (by simpa using lt))))
  let r := (IsLocalRing.residue O).comp ((algebraMap (𝓞 L) L).codRestrict O fun a => integral_implies_mem_R O a.isIntegral_coe)
  have k : ∀ a b, r a = r b ↔ O.valuation ((a : L) - b) < 1 := fun a b => Ideal.Quotient.eq.trans (O.valuation_lt_one_iff _)
  obtain ⟨φ, e⟩ := conj (G := L ≃ₐ[K] L) (.id _) r ((iterateFrobenius _ p f).comp r) (by rintro _ rfl; simp) fun b h => by
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 K) b h
    exact ⟨_, rfl, (map_pow r _ _).symm.trans ((k _ _).2 (by have := hf a; rw [map_sub, map_pow] at this; exact this))⟩
  replace e : ∀ a : 𝓞 L, O.valuation (φ a - a ^ p ^ f) < 1 := fun a => (k _ _).1 (((map_pow r a _).trans (e a)).symm)
  have e1 : ∀ a ∈ O, O.valuation (φ a - a ^ p ^ f) < 1 := fun a h => by
    obtain ⟨u, d, q, v⟩ := integral_element_fraction_decomposition hp O lt h
    have v' : O.valuation (φ d) = 1 := by
      simpa [v] using Valuation.map_add_eq_of_lt_right O.valuation (y := (d : L) ^ p ^ f) ((e d).trans_eq (by simp [v]))
    rw [← mul_one (O.valuation _), ← congrArg (_ * ·) v', ← map_mul, show (φ a - a ^ p ^ f) * φ d = φ u - u ^ p ^ f - a ^ p ^ f * (φ d - d ^ p ^ f) by
      rw [← q, map_mul]; ring]
    exact Valuation.map_sub_lt _ (e u) ((map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
      ((O.valuation_le_one_iff _).2 (pow_mem h _)) zero_le (e d)))
  have q0 := pow_pos hp.pos f
  have galois_preserves_val := galois_equiv_preserves_valuation O φ fun b l => by
    simpa using Valuation.map_add_lt _ (e1 b ((O.valuation_le_one_iff b).1 l.le)) ((map_pow _ b _).trans_lt (pow_lt_one₀ zero_le l q0.ne'))
  have common_zero_exists_for_analytic_family := fun (g : L ≃ₐ[K] L) (h : ∀ b ∈ O, O.valuation (g b - b) < 1) => galois_equiv_preserves_valuation O g fun b l => by
    simpa using Valuation.map_add_lt _ (h b ((O.valuation_le_one_iff b).1 l.le)) l
  let H : Subgroup (L ≃ₐ[K] L) := ⟨⟨⟨{g | ∀ b ∈ O, O.valuation (g b - b) < 1}, fun {g g'} h h' b m => by
    simpa using Valuation.map_add_lt _ ((common_zero_exists_for_analytic_family g h _).trans_lt (h' b m)) (h b m)⟩, by simp⟩, fun {g} h b m => by
    rw [← common_zero_exists_for_analytic_family g h, map_sub, Valuation.map_sub_swap]; simpa using h b m⟩
  obtain ⟨b, hb⟩ := galois_descent_valuation_2 (K := K) O hp.ne_zero lt (∑ g : H, g.1 (x ^ (p ^ f - 1))) fun σ h => by
    rw [map_sum]; exact Fintype.sum_equiv (Equiv.mulLeft (⟨σ, h⟩ : H)) _ _ fun _ => rfl
  refine ⟨b, hb.trans ((valuation_of_sum_near_one O _ _ (pow_ne_zero _ x0) (fun ⟨g, h⟩ _ => ?_) (valuation_of_coprime_natural_number_valuation_galois_descent O hp lt fun d =>
    n (d.trans (by simpa using H.card_subgroup_dvd_card)))).trans (map_pow _ _ _))⟩
  have v0 := (map_ne_zero O.valuation).2 x0
  have u1 : O.valuation (g x / x) = 1 := by rw [map_div₀, common_zero_exists_for_analytic_family g h, div_self v0]
  have double_submodule_via_product : O.valuation (φ x / x) = 1 := by rw [map_div₀, galois_preserves_val, div_self v0]
  have a1 := valuation_quotient_near_one O ((galois_preserves_val _).trans u1) ((Valuation.map_sub_swap _ _ _).trans_lt (e1 _ ((O.valuation_le_one_iff _).1 u1.le)))
  have := valuation_product_near_one_valuation_galois_descent O a1 (valuation_quotient_near_one O double_submodule_via_product (h _ ((O.valuation_le_one_iff _).1 double_submodule_via_product.le)))
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero q0.ne'
  rw [map_div₀, map_div₀, ← AlgEquiv.mul_apply, c, AlgEquiv.mul_apply, hj] at this
  rw [hj, Nat.add_sub_cancel, map_pow]
  convert this using 3
  have := (map_ne_zero g).2 x0
  have := (map_ne_zero φ).2 x0
  have := (map_ne_zero g).2 this
  rw [div_pow, pow_succ, pow_succ]; field_simp
theorem exists_uniformizer_with_discrete_valuation : ∃ π : L, π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ b, b ≠ 0 → ∃ j : ℤ, O.valuation b = O.valuation (π ^ j) := by
  obtain ⟨u, e⟩ := exists_equiv_height_one_spectrum O hp.ne_zero lt
  obtain ⟨π, h⟩ := u.valuation_exists_uniformizer L
  refine ⟨π, fun z => WithZero.exp_ne_zero (h.symm.trans (by rw [z, map_zero])), e.lt_one_iff_lt_one.2 (by rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide),
    fun b n => ⟨-WithZero.log (u.valuation L b), e.eq_iff.2 ?_⟩⟩
  rw [map_zpow₀, h, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log ((u.valuation L).ne_zero_iff.2 n)]
end

variable (V : ValuationSubring ℂ) (lt : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k]
include lt
theorem equiv_extension_preserves_injectivity : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ b ∈ k, b ≠ 0 → ∃ j : ℤ, V.valuation b = V.valuation π ^ j := by
  obtain ⟨π, a, b, c⟩ := exists_uniformizer_with_discrete_valuation hp (V.comap (algebraMap k ℂ)) (by rw [valuation_lt_one_comap_iff]; simpa using lt)
  exact ⟨π, π.2, by simpa using a, (valuation_lt_one_comap_iff _ _ _).1 b, fun x m n => (c ⟨x, m⟩ fun z => n (congrArg Subtype.val z)).imp fun j e => by
    simpa using (comap_valuation_eq_iff_valuation_gauss_sum_transcendence _ _ _ _).1 e⟩
omit hp lt in
theorem product_sum_eval (s : Set ℂ) [Finite s] (h : ∀ a ∈ s, IsAlgebraic ℚ a) : NumberField (k ⊔ .adjoin ℚ s : IntermediateField ℚ ℂ) :=
  haveI := IntermediateField.finiteDimensional_adjoin fun a m => (h a m).isIntegral
  {}
omit k in
theorem valuation_power_decay {a c : ℂ} (ha : IsAlgebraic ℚ a) (hc : IsAlgebraic ℚ c) (a0 : a ≠ 0) (l : V.valuation c < 1) :
    ∃ n : ℕ, V.valuation c ^ n < V.valuation a := by
  haveI : NumberField (⊥ : IntermediateField ℚ ℂ) := {}
  haveI := product_sum_eval ⊥ {a, c} (by simp [ha, hc])
  obtain ⟨π, -, p0, p1, e⟩ := equiv_extension_preserves_injectivity hp V lt (⊥ ⊔ .adjoin ℚ {a, c})
  have m := fun x (h : x ∈ ({a, c} : Set ℂ)) => e x (le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.subset_adjoin ℚ _ h))
  by_cases c0 : c = 0
  · exact ⟨1, by simpa [c0, zero_lt_iff] using a0⟩
  obtain ⟨i, e1⟩ := m a (by simp) a0
  obtain ⟨j, e2⟩ := m c (by simp) c0
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  rw [e2, zpow_lt_one_iff_right_of_lt_one₀ z p1] at l
  refine ⟨i.natAbs + 1, ?_⟩
  rw [e1, e2, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right_of_lt_one₀ z p1]
  push_cast; nlinarith [le_abs_self i, abs_nonneg i]
omit hp lt in
theorem coeff_is_integral (N : Subgroup (ℂ ≃ₐ[k] ℂ)) [N.Normal] (s : Finset ℂ) (h : ∀ g : ℂ ≃ₐ[k] ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → g ∈ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (_ : IsGalois k L) (j : L →+* ℂ) (r : (ℂ ≃ₐ[k] ℂ) →* (L ≃ₐ[k] L)),
      (∀ a : k, j (algebraMap k L a) = a) ∧ Function.Surjective r ∧ r.ker = N ∧ ∀ g x, j (r g x) = g (j x) := by
  obtain ⟨E, _, _, hE⟩ := finite_galois_containing_finset k s
  have trace_zero_sl2_subalgebra : Function.Surjective (AlgEquiv.restrictNormalHom (F := k) (K₁ := ℂ) E) := fun g => by
    obtain ⟨ρ, e⟩ := flat_ring_hom_lifts_to_tensor k (unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) E ((algebraMap E ℂ).comp g)
    exact ⟨.ofRingEquiv (f := ρ) fun a => (e (algebraMap k E a)).trans (congrArg (algebraMap E ℂ) (g.commutes a)), AlgEquiv.ext fun x =>
      Subtype.ext ((AlgEquiv.restrictNormalHom_apply E _ x).trans (e x))⟩
  haveI := Subgroup.Normal.map ‹N.Normal› _ trace_zero_sl2_subalgebra
  let L := IntermediateField.fixedField (N.map (AlgEquiv.restrictNormalHom E))
  refine ⟨L, inferInstance, .of_module_finite k L, inferInstance, inferInstance, (algebraMap E ℂ).comp (algebraMap L E),
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictNormalHom E), fun _ => rfl, (AlgEquiv.restrictNormalHom_surjective E).comp trace_zero_sl2_subalgebra,
    ?_, fun g x => (congrArg Subtype.val (AlgEquiv.restrictNormalHom_apply L _ x)).trans (AlgEquiv.restrictNormalHom_apply E g _)⟩
  rw [← MonoidHom.comap_ker, IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  exact Subgroup.comap_map_eq_self fun g m => h g fun a i j =>
    (AlgEquiv.restrictNormalHom_apply E g ⟨a, hE a i j⟩).symm.trans (by rw [MonoidHom.mem_ker.1 m]; rfl)
theorem exists_transcendental_element_fixed_by_subgroup : ∃ t, IsAlgebraic ℚ t ∧ ∀ (N : Subgroup (ℂ ≃ₐ[k] ℂ)) (s : Finset ℂ), (∀ σ : ℂ ≃ₐ[k] ℂ,
    ((∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → σ ∈ N) ∧ (∃ n, ¬ p ∣ n ∧ σ ^ n ∈ N) ∧ ∀ τ, σ * τ * σ⁻¹ * τ⁻¹ ∈ N) →
    ∀ σ : ℂ ≃ₐ[k] ℂ, σ t = t → matrix_quadratic_form_bounds.number_theoretic_transfer.valuation_ring_contraction V σ.toRingEquiv → σ ∈ N := by
  obtain ⟨π, conditional_select, p0, -, un⟩ := equiv_extension_preserves_injectivity hp V lt k
  obtain ⟨f, f_i_nonzero, hf⟩ := lift_zmod_equidistribution_approximation hp (V.comap (algebraMap k ℂ)) (by rw [valuation_lt_one_comap_iff]; simpa using lt)
  have q0 : 0 < p ^ f - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow f_i_nonzero.ne' hp.one_lt)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq π q0
  have ta : IsAlgebraic ℚ t := (ht ▸ elements_of_k_are_algebraic k conditional_select).of_pow q0
  refine ⟨t, ta, fun N s h g amf_construction iterated_f_final_property => ?_⟩
  haveI : N.Normal := ⟨fun n m g => by simpa using N.mul_mem ((h g).2.2 n) m⟩
  obtain ⟨L, _, _, _, _, ι, r, i0, real_span_lie, rfl, i_two_ge_one⟩ := coeff_is_integral k N s fun g => (h g).1
  have first_coord_increases : ∀ g : L ≃ₐ[k] L, ¬ p ∣ orderOf g := real_span_lie.forall.2 fun g d => let ⟨n, a, b⟩ := (h g).2.1
    a (d.trans (orderOf_dvd_of_pow_eq_one ((map_pow r g n).symm.trans b)))
  haveI := Fact.mk hp
  have valuation_lt_of_unit_mul : (V.comap ι).valuation p < 1 := by rw [valuation_lt_one_comap_iff]; simpa using lt
  refine galois_elem_is_identity _ _ (valuation_of_coprime_natural_number_valuation_galois_descent _ hp valuation_lt_of_unit_mul (first_coord_increases _)) fun x x0 => ?_
  obtain ⟨b, e⟩ := galois_descent_valuation_power (K := k) hp _ valuation_lt_of_unit_mul f (fun a => by rw [valuation_lt_one_comap_iff, i0]; exact (valuation_lt_one_comap_iff _ _ _).1 (hf a))
    (real_span_lie.forall₂.2 fun g g' => by simpa [mul_inv_eq_iff_eq_mul] using (h g).2.2 g')
    (fun d => let ⟨g, o⟩ := exists_prime_orderOf_dvd_card' p d; first_coord_increases g o.symm.dvd) x
  rw [← map_pow, comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow, i0] at e
  have x1 := (map_ne_zero V.valuation).2 ((map_ne_zero ι).2 x0)
  obtain ⟨j, successor_index_selector⟩ := un b b.2 ((map_ne_zero V.valuation).1 (e.trans_ne (pow_ne_zero _ x1)))
  have u : V.valuation (ι x) = V.valuation (t ^ j) := (pow_left_inj₀ zero_le zero_le q0.ne').1 (by
    rw [← e, map_zpow₀, ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow, ht]; exact successor_index_selector)
  have u' : V.valuation (ι x / t ^ j) = 1 := by rw [map_div₀, ← u, div_self x1]
  have := valuation_quotient_near_one V u' (iterated_f_final_property _ (mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom
    ι.toRatAlgHom)) (zpow_mem (mem_algebraicClosure_iff.2 ta) j))) ((V.valuation_le_one_iff _).1 u'.le))
  rw [map_div₀, map_zpow₀, show g.toRingEquiv t = t from amf_construction, div_div_div_cancel_right₀ ((map_ne_zero _).1 (u ▸ x1))] at this
  rwa [valuation_lt_one_comap_iff, map_sub, map_div₀, map_one, i_two_ge_one]

end almost_complex_lattice_automorphic.cell_lifting_data.T
