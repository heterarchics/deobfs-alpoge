import Proofs.valuation_comap_galois
import Proofs.valuation_height_bounds_7

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds.number_theoretic_transfer NumberField IsDedekindDomain WithZero
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations)
variable {g : ℕ}

lemma eventual_algebraicity_of_field_extension (h : F.structural_axioms) : is_good_transform := fun L c => (h L c).1

lemma ex_additive_law (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, Complex.exp_add]
lemma exp_int_one (n : ℤ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul]; congr 1; ring
lemma primitive_root_exp_one_over_n {n : ℕ} (h : n ≠ 0) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h
  rw [ex]; convert this using 2; ring
lemma gauss_sum_exp_power_identity {l : ℕ} (h : l ≠ 0) (n : ℤ) : complex_exponential_at_rational (2 * l) (32 * l * n) = ex (1 / l) ^ n := by
  rw [← exp_int_one, complex_exponential_at_rational]; congr 1
  have : (l : ℂ) ≠ 0 := by exact_mod_cast h
  push_cast; field_simp; ring
lemma gauss_sum_nonvanishing_at_2l {l : ℕ} (h : l ≠ 0) : is_primitive_matrix l (complex_exponential_at_rational (2 * l)) := fun n e => by
  rw [gauss_sum_exp_power_identity h] at e
  exact ((primitive_root_exp_one_over_n h).zpow_eq_one_iff_dvd n).1 e
lemma scaled_gauss_sum_two_properties (H : transcendence_basis_derivation_transfer) {l : ℕ} (h : l ≠ 0) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) {s : ℂ} (hs : s ≠ 0) :
    graded_system (2 * l) (complex_exponential_at_rational (2 * l)) (fun x => s * theta_function_evaluation_at_scaled_point (2 * l) τ x) ∧ injective_family_def (2 * l) (fun x => s * theta_function_evaluation_at_scaled_point (2 * l) τ x) := by
  have := H g (2 * l) (by omega) τ hτ
  rw [show ((2 * l : ℕ) : ℤ) = 2 * l by push_cast; rfl] at this
  exact ⟨structure_scale_u this.1 s, fun a => (this.2 a).imp fun m hm => mul_ne_zero hs hm⟩
lemma gauss_sum_multiplicative_property (H : transcendence_basis_derivation_transfer) {M l : ℕ} (h : l ≠ 0) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M} (hs : rational_theta_series M τ c₀ ≠ 0) :
    graded_system (2 * l) (complex_exponential_at_rational (2 * l)) (unit_is_type_fn l c₀ τ) ∧ injective_family_def (2 * l) (unit_is_type_fn l c₀ τ) := by
  have e : unit_is_type_fn l c₀ τ = fun x => (rational_theta_series M τ c₀)⁻¹ * theta_function_evaluation_at_scaled_point (2 * l) τ x := by
    ext x; rw [unit_is_type_fn, div_eq_inv_mul]
  rw [e]; exact scaled_gauss_sum_two_properties H h hτ (inv_ne_zero hs)
lemma valuation_power_ratio_eq_one {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {a b : F}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (h : v (a * b) = 1) : v a = 1 ∧ v b = 1 := by
  rw [map_mul] at h
  exact ⟨le_antisymm ha (h ▸ mul_le_of_le_one_right' hb), le_antisymm hb (h ▸ mul_le_of_le_one_left' ha)⟩
lemma coprime_lift_to_multiple {l : ℕ} (hl : Odd l) {A B : real_matrix g ℤ} (hA : approx_mod_integer 32 A 1) (hB : approx_mod_integer 32 B 1) (h : approx_mod_integer l A B) :
    approx_mod_integer (32 * l) A B := fun i j => by
  obtain ⟨k, hk⟩ := hl
  have c2 : IsCoprime (l : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_is_coprime : IsCoprime (l : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  have := dvd_sub (hA i j) (hB i j)
  simp only [Matrix.sub_apply, sub_sub_sub_cancel_right] at this
  push_cast
  exact h_is_coprime.symm.mul_dvd this (h i j)

theorem fderiv_re_eq_mul_re (H : transcendence_basis_derivation_transfer) : odd_prime_quadratic_form_condition := by
  intro g l hl ho τ hτ s κ O a b h2 hκ G ha hb _ _ e
  have s0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := (G 0).2
    simp at hm
  obtain ⟨S, N⟩ := scaled_gauss_sum_two_properties H hl.ne_zero hτ s0
  obtain ⟨v2, family_restrict_to_inl⟩ := valuation_power_ratio_eq_one O.valuation (by simpa using valuation_of_natural_le_one_valuation_gauss_sum_transcendence O.valuation 2) (valuation_of_natural_le_one_valuation_gauss_sum_transcendence O.valuation l) h2
  have k : ∀ {A B : real_matrix g ℤ}, approx_mod_integer 32 A 1 → approx_mod_integer 32 B 1 →
      (∀ x, O.valuation (s * theta_function_evaluation_at_scaled_point (2 * l) τ (A *ᵥ x) - κ * (s * theta_function_evaluation_at_scaled_point (2 * l) τ (B *ᵥ x))) < 1) → approx_mod_integer (32 * l) A B :=
    fun hA hB e => coprime_lift_to_multiple ho hA hB (approximation_implies_relation O.valuation l ho S N v2 family_restrict_to_inl (gauss_sum_nonvanishing_at_2l hl.ne_zero) G hA hB hκ.le e)
  have n : ∀ (A : real_matrix g ℤ) x, s * theta_function_evaluation_at_scaled_point (2 * l) τ (-A *ᵥ x) = s * theta_function_evaluation_at_scaled_point (2 * l) τ (A *ᵥ x) := fun A x => by
    rw [neg_mulVec]; exact S.even _
  rcases ha with hA | hA <;> rcases hb with hB | hB
  · exact .inl (k hA hB e)
  · exact .inr (k hA (equiv_neg_diag_neg_one_conjugation hB) fun x => by rw [n]; exact e x)
  · exact .inr (relation_negation_symmetry_reverse (k (equiv_neg_diag_neg_one_conjugation hA) hB fun x => by rw [n]; exact e x))
  · exact .inl (by simpa using relation_negation_symmetry_reverse (k (equiv_neg_diag_neg_one_conjugation hA) (equiv_neg_diag_neg_one_conjugation hB) fun x => by rw [n, n]; exact e x))

lemma valuation_lt_one_implies_natural_lt_one {L : Type} [Field L] [CharZero L] (O : ValuationSubring L) {a : L} (ha : IsAlgebraic ℚ a) (a0 : a ≠ 0)
    (h : O.valuation a < 1) : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : L) < 1 := by
  obtain ⟨n, n0, hn⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 ha.inv).exists_integral_multiple
  refine ⟨n.natAbs, Int.natAbs_ne_zero.2 n0, ?_⟩
  have := (O.valuation_le_one_iff _).2 (integral_closure_shift_cone O hn)
  have e : O.valuation ((n.natAbs : ℕ) : L) = O.valuation (n • a⁻¹) * O.valuation a := by
    rw [← map_mul, zsmul_eq_mul, inv_mul_cancel_right₀ a0, ← Int.cast_natCast]
    rcases Int.natAbs_eq n with e | e
    · rw [← e]
    · rw [← Valuation.map_neg, ← Int.cast_neg, ← e]
  rw [e]
  exact (mul_le_of_le_one_left' this).trans_lt h

theorem mul_cancel_right_of_inv (A : F.structural_axioms) : existence_of_theta_decomposition := by
  intro k _ O O' σ h hσ
  by_cases c : ∃ p : ℕ, p ≠ 0 ∧ O.valuation (p : ℂ) < 1
  · obtain ⟨p, p0, hp⟩ := c
    obtain ⟨ρ, h1, h2⟩ := sqrt_eight_lambda_eta k (eventual_algebraicity_of_field_extension A) O O' p0 hp h
    refine ⟨(ρ.symm.trans σ).trans ρ, fun a ha hO => ?_, fun a ha hs => ?_⟩
    · have hb := lattice_map_image_in_span ρ.symm.toRingHom ha
      have := hσ _ hb ((h2 _ hb).2 (by simpa using hO))
      have hc := (lattice_map_image_in_span σ.toRingHom hb).sub hb
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      have e : (ρ.symm.trans σ).trans ρ a - a = ρ (σ (ρ.symm a) - ρ.symm a) := by simp
      rw [e, ← map_inv₀, map_eq_zero]
      exact this.imp id fun n m => n ((h2 _ hc.inv).2 m)
    · have : ρ.symm a = a := ρ.symm_apply_eq.2 (h1 a ha).symm
      simp only [RingEquiv.trans_apply, this, h1 _ hs]
  · refine ⟨RingEquiv.refl ℂ, fun a _ _ => by simp, fun a ha _ => ?_⟩
    have al := elements_of_k_are_algebraic k ha
    have m : a ∈ O := by
      by_contra n
      have a0 : a ≠ 0 := by rintro rfl; exact n O.zero_mem
      exact c (valuation_lt_one_implies_natural_lt_one O al.inv (inv_ne_zero a0) (O.inv_mem_nonunits_iff.2 (.inr n)))
    by_contra n
    exact c (valuation_lt_one_implies_natural_lt_one O ((lattice_map_image_in_span σ.toRingHom al).sub al) (sub_ne_zero.2 fun e => n e.symm) (hσ a al m))

lemma valuation_subring_comap_exists_valuation_gauss_sum_transcendence {K L : Type} [Field K] [Field L] (f : K →+* L) (w : ValuationSubring K) :
    ∃ O : ValuationSubring L, O.comap f = w := by
  obtain ⟨O, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (f.comp w.subtype)
  refine ⟨O, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  by_contra n
  have x0 : x ≠ 0 := by rintro rfl; exact n w.zero_mem
  have i := (w.mem_or_inv_mem x).resolve_left n
  have : IsUnit (⟨x⁻¹, i⟩ : w) := hl.1 _ (IsUnit.of_mul_eq_one ⟨f x, hx⟩ (Subtype.ext (by
    change f x⁻¹ * f x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))
  rw [ValuationSubring.valuation_eq_one_iff] at this
  exact (w.inv_mem_nonunits_iff.2 (.inr n)).ne this

theorem abs_val (A : F.structural_axioms) : ramified_prime_nontrivial_automorphism := by
  intro k _ p hp hd
  have pp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have := (not_dvd_discr_iff_forall_liesOver k (𝓞 k) pp).not.1 (not_not.2 hd)
  push Not at this
  obtain ⟨P, hP, hl, hu⟩ := this
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime pp.ne_zero).2 pp,
    Ideal.span_singleton_eq_bot.not.2 pp.ne_zero⟩
  let u : HeightOneSpectrum (𝓞 k) := ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩
  have : u.asIdeal.LiesOver v.asIdeal := hl
  have := v.isPrime
  have e1 : v.asIdeal.ramificationIdx' u.asIdeal ≠ 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal u.asIdeal v.ne_bot]
    exact fun e => hu (Ideal.ramificationIdx_eq_one_iff.1 e)
  obtain ⟨O, hO⟩ := valuation_subring_comap_exists_valuation_gauss_sum_transcendence (algebraMap k ℂ) (u.valuation k).valuationSubring
  have E : (u.valuation k).IsEquiv (O.comap (algebraMap k ℂ)).valuation := hO ▸ Valuation.isEquiv_valuation_valuationSubring _
  have vp : O.valuation (p : ℂ) < 1 := by
    have : u.valuation k (algebraMap (𝓞 k) k p) < 1 := (u.valuation_lt_one_iff_mem _).2 (by
      have := hl.1.le (Ideal.mem_span_singleton_self (p : ℤ))
      simpa [Ideal.under] using this)
    rw [E.lt_one_iff_lt_one, valuation_lt_one_comap_iff] at this
    simpa using this
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨σ, -, h2, h3⟩ := galois_fixed_matrix_entries ⊥ (eventual_algebraicity_of_field_extension A) O hp.ne_zero vp (elements_of_k_are_algebraic k π.2) fun b hb e => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
    have : u.valuation k (algebraMap ℚ k q) = u.valuation k π := E.eq_iff.2 ((comap_valuation_eq_iff_valuation_gauss_sum_transcendence O _ _ _).2 e)
    rw [← HeightOneSpectrum.valuation_liesOver k v u q, hπ] at this
    have l := congrArg log this
    rw [log_pow, log_exp, nsmul_eq_mul] at l
    exact e1 (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg _) ⟨-_, by rw [mul_neg, l, neg_neg]⟩)
  exact ⟨O, σ, vp, h2, π, π.2, h3⟩

lemma scalar_multiple_decomposition_lemma {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (integral_operator_analytic : l ≠ 0) (c : finite_index_full_lattice g) : ∃ (c' : extended_index_type_sieve_bilinear_intersection_axioms g M) (c₁ n : finite_index_full_lattice g),
    (l : ℤ) • c = (l : ℤ) • c₁ + (2 * (2 * l) : ℤ) • n ∧ ∀ τ : valuation_ring_structure g, theta_function_evaluation_at_scaled_point (2 * l) τ ((l : ℤ) • c₁) = rational_theta_series M τ c' := by
  obtain ⟨r, rfl⟩ := hM
  refine ⟨fun i => ⟨(c i % 4).toNat * r, ?_⟩, fun i => c i % 4, fun i => c i / 4, ?_, fun τ => ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(l : ℤ)) * Int.emod_add_mul_ediv (c i) 4
  · rw [theta_function_evaluation_at_scaled_point, rational_theta_series]; congr 1; ext i
    have h1 : (l : ℚ) ≠ 0 := by exact_mod_cast integral_operator_analytic
    have h2 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have h3 : (((c i % 4).toNat : ℕ) : ℚ) = ((c i % 4 : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, h3, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    field_simp; ring
lemma ratio_formula_for_scalar_action (H : transcendence_basis_derivation_transfer) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (integral_operator_analytic : l ≠ 0) (c : finite_index_full_lattice g) : ∃ (c' : extended_index_type_sieve_bilinear_intersection_axioms g M) (e : ℤ),
    ∀ τ ∈ symm_implies g, ∀ c₀, rational_theta_series M τ c₀ ≠ 0 → unit_is_type_fn l c₀ τ ((l : ℤ) • c) = complex_exponential_at_rational (2 * l) e * boltzmann_factor M c₀ τ c' := by
  obtain ⟨c', c₁, n, e1, e2⟩ := scalar_multiple_decomposition_lemma hM M0 integral_operator_analytic c
  refine ⟨c', 4 * (2 * l) ^ 2 * sign_of_bool n + 2 * (2 * l) * card_product_bound_T n ((l : ℤ) • c₁), fun τ hτ c₀ h0 => ?_⟩
  rw [e1, (gauss_sum_multiplicative_property H integral_operator_analytic hτ h0).1.affine_transform, unit_is_type_fn, e2, boltzmann_factor]
lemma algebraicity_preserved_under_scalar_action (H : transcendence_basis_derivation_transfer) {M l : ℕ} (hM : 4 ∣ M) (M0 : 0 < M) (integral_operator_analytic : l ≠ 0) {τ : valuation_ring_structure g} (hτ : τ ∈ symm_implies g) {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M}
    (h0 : rational_theta_series M τ c₀ ≠ 0) (ha : ∀ c, IsAlgebraic ℚ (boltzmann_factor M c₀ τ c)) (a : finite_index_full_lattice g) : IsAlgebraic ℚ (unit_is_type_fn l c₀ τ a) := by
  have S := (gauss_sum_multiplicative_property H integral_operator_analytic hτ h0).1
  have i := to_function_integral S (by omega) (algebraicClosure ℚ ℂ).toSubring (fun m => by
    obtain ⟨c', e, he⟩ := ratio_formula_for_scalar_action H hM M0 integral_operator_analytic ((2 : ℤ) • m)
    have : (2 * l : ℤ) • m = (l : ℤ) • (2 : ℤ) • m := by module
    rw [this, he τ hτ c₀ h0]
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.mul (IsAlgebraic.of_pow (n := 8 * (2 * l : ℤ).natAbs ^ 2) ?_ ?_) (ha c'))
    · have : 0 < (2 * l : ℤ).natAbs := by omega
      positivity
    · rw [power_eight_h_sq_is_one S]; exact isAlgebraic_one) a
  have i' : IsIntegral (algebraicClosure ℚ ℂ) (2 ^ g * unit_is_type_fn l c₀ τ a) := i
  have := i'.isAlgebraic.restrictScalars ℚ
  have t : IsAlgebraic ℚ ((2 : ℂ) ^ g)⁻¹ := ((isAlgebraic_nat 2).pow g).inv
  simpa using t.mul this

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
