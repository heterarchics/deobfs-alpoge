import Proofs.derivation_valuation_bound_2
import Proofs.derivation_approximation
import Proofs.transcendence_basis_transfer_2
import Proofs.trans_basis_derivations
import Proofs.dvr_transcendence_basis
import Proofs.derivation_valuation_dvr
import Proofs.uniformizer_valuation_factorization
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.dvr_extension_valuation_powers.P
open derivation_approximation_framework derivation_approximation_framework.valuation_transcendence_basis transcendence_bounded_freeness.dual_pair_separation.J reduction_valuation_roth Set IsDedekindDomain
variable {k K N σ : Type} [Field k] [Field K] [Field N] [Algebra k K] [Algebra K N] [Algebra k N] [IsScalarTower k K N]

theorem dvr_extension_dedekind (h_valuation_subring_5 : ValuationSubring K) [IsDiscreteValuationRing h_valuation_subring_5] {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B N] [IsFractionRing B N] (φ : h_valuation_subring_5 →+* B)
    (e : ∀ a, algebraMap B N (φ a) = algebraMap K N a) (P : Ideal B) (m : P.IsPrime) (h : P.comap φ = IsLocalRing.maximalIdeal h_valuation_subring_5) :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_valuation_subring_5 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible h_valuation_subring_5
  have p : φ π ∈ P := h.ge hπ.not_isUnit
  have p0 : algebraMap K N π ≠ 0 := (map_ne_zero _).2 fun z => hπ.ne_zero (Subtype.ext z)
  obtain ⟨v, rfl⟩ : ∃ v : HeightOneSpectrum B, v.asIdeal = P := ⟨⟨P, m, fun z => p0 (by rw [← e, Ideal.mem_bot.1 (z.le p), map_zero])⟩, rfl⟩
  have l : h_valuation_subring_5 ≤ (v.valuation N).valuationSubring.comap (algebraMap K N) := fun a u => (congrArg _ (e ⟨a, u⟩)).ge.trans (v.valuation_le_one (φ ⟨a, u⟩))
  refine ⟨(v.valuation N).valuationSubring, inferInstance, (h_valuation_subring_5.eq_of_le_of_ne_top l fun z => ?_).symm⟩
  have a : v.valuation N (algebraMap K N (π : K)⁻¹) ≤ 1 := z.ge (ValuationSubring.mem_top (π : K)⁻¹)
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0), ← e] at a
  exact a.not_gt ((v.valuation_lt_one_iff_mem _).2 p)

theorem gen_set_at_j [FiniteDimensional K N] [Algebra.IsSeparable K N] (h_valuation_subring_5 : ValuationSubring K) [IsDiscreteValuationRing h_valuation_subring_5] :
    ∃ O : ValuationSubring N, IsDiscreteValuationRing O ∧ O.comap (algebraMap K N) = h_valuation_subring_5 := by
  have := IsIntegralClosure.isDedekindDomain h_valuation_subring_5 K N (integralClosure h_valuation_subring_5 N)
  have := IsIntegralClosure.isFractionRing_of_finite_extension h_valuation_subring_5 K N (integralClosure h_valuation_subring_5 N)
  obtain ⟨P, m, h⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := integralClosure h_valuation_subring_5 N) (IsLocalRing.maximalIdeal h_valuation_subring_5) (IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _))
  exact dvr_extension_dedekind h_valuation_subring_5 (algebraMap h_valuation_subring_5 (integralClosure h_valuation_subring_5 N)) (fun a => rfl) P m.isPrime h

theorem derivative_region [Algebra.IsAlgebraic K N] {O : ValuationSubring N} (h : derivation_on_ideal_derivation_extension_algebraic k O) : derivation_on_ideal_derivation_extension_algebraic k (O.comap (algebraMap K N)) := by
  refine ⟨(wronskian_resultant_transcendence_invariance.valuation_ring_comap_dichotomy O h.1 _).resolve_left fun q => ?_, fun c => (IsScalarTower.algebraMap_apply k K N c ▸ h.2 c : algebraMap K N (algebraMap k K c) ∈ O)⟩
  obtain ⟨π, p0, p1, -⟩ := valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization.pair_AD_satisfies h.1
  let _ := ((algebraMap K N).codRestrict O q).toAlgebra
  have : IsScalarTower K O N := .of_algebraMap_eq fun _ => rfl
  obtain ⟨y, e⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ((Algebra.IsIntegral.isIntegral (R := K) π⁻¹).tower_top (A := O))
  have a := O.valuation_le_one y
  rw [show (y : N) = π⁻¹ from e, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 p0)] at a
  exact a.not_gt p1

theorem valuation_power_of_uniformizer {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : uniform_random_variable O π) (x0 : x ≠ 0) (x1 : O.valuation x < 1) : ∃ e : ℕ, 0 < e ∧ O.valuation x = O.valuation π ^ e := by
  obtain ⟨e, ε, a, b⟩ := wronskian_resultant_transcendence_invariance.factorial_2 O h u.2.1 u.2.2 x0 x1
  exact ⟨e + 1, e.succ_pos, by rw [b, map_mul, a, one_mul, map_pow]⟩
theorem mvPoly_from_coeff_function {O : ValuationSubring K} (h : IsDiscreteValuationRing O) {π x : K} (u : uniform_random_variable O π) (x0 : x ≠ 0) : ∃ n : ℤ, O.valuation x = O.valuation (π ^ n) := by
  rcases lt_trichotomy (O.valuation x) 1 with l | l | l
  · exact (valuation_power_of_uniformizer h u x0 l).elim fun e q => ⟨e, by rw [q.2, zpow_natCast, map_pow]⟩
  · exact ⟨0, by rw [l, zpow_zero, map_one]⟩
  · refine (valuation_power_of_uniformizer h u (inv_ne_zero x0) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)).elim fun e q => ⟨-e, ?_⟩
    rw [zpow_neg, zpow_natCast, map_inv₀, map_pow, ← q.2, map_inv₀, inv_inv]
theorem norm_tuple {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {p J : Γ} (p0 : 0 < p) (p1 : p < 1) (eisenstein_lambert_series : 0 < J) (m : ℕ) (a b : ℤ) : J ^ m * p ^ a ≤ 1 * (J * p ^ b) ^ m ↔ b * m ≤ a := by
  rw [one_mul, mul_pow, mul_le_mul_iff_right₀ (pow_pos eisenstein_lambert_series m), ← zpow_natCast (p ^ b), ← zpow_mul, zpow_le_zpow_iff_right_of_lt_one₀ p0 p1]
theorem integer_inequality_ceiling_equiv {e : ℕ} (e0 : 0 < e) (m : ℕ) (n : ℤ) : (1 - e : ℤ) * m ≤ e * n ↔ (0 : ℤ) * m ≤ n + (m - m ⌈/⌉ e : ℕ) := by
  have a : ∀ t, m ⌈/⌉ e ≤ t ↔ m ≤ e * t := fun t => ceilDiv_le_iff_le_mul e0
  have b := (a m).2 (Nat.le_mul_of_pos_left m e0)
  have c := (a _).1 le_rfl
  rw [Nat.cast_sub b]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n + m from le_of_mul_le_mul_left (a := (e : ℤ)) (by linarith [Int.natCast_nonneg m]) (Int.natCast_pos.2 e0))
    have := (a t).2 (by zify; nlinarith)
    omega
  · intro h
    zify at c e0
    nlinarith

variable [Fintype σ] [DecidableEq σ]
theorem property_scaling_step {D : σ → Derivation k K K} {O : ValuationSubring K} {m : ℕ} {g b : K} (index_three : b ≠ 0) : cone_small_valuation D O m g (O.valuation b) ↔ cone_small_valuation D O m (b⁻¹ * g) 1 :=
  ⟨fun h => h.smul (by rw [← map_mul, inv_mul_cancel₀ index_three, map_one]), fun h => mul_inv_cancel_left₀ index_three g ▸ h.smul (mul_one _).le⟩

variable [CharZero k] [Algebra.IsAlgebraic K N] {z : σ → K} {D₀ : σ → Derivation k K K} {D : σ → Derivation k N N}
theorem implies_loc (lifted_char_poly_eval : implies_full_data) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (log_cubed_bound : godel_class_exists) (f₀ : tangent_space_structure z D₀) (f : tangent_space_structure (algebraMap K N ∘ z) D) {O : ValuationSubring N} {h_valuation_subring_5 : ValuationSubring K}
    (o : O.comap (algebraMap K N) = h_valuation_subring_5) (d : derivation_on_ideal_derivation_extension_algebraic k O) {π : N} {π₀ : K} (u : uniform_random_variable O π) (u₀ : uniform_random_variable h_valuation_subring_5 π₀) {e : ℕ} (e0 : 0 < e) (he : O.valuation (algebraMap K N π₀) = O.valuation π ^ e)
    (m : ℕ) (g : K) : cone_small_valuation D O m (algebraMap K N g) 1 ↔ cone_small_valuation D₀ h_valuation_subring_5 m (g * π₀ ^ (m - m ⌈/⌉ e)) 1 := by
  have d₀ : derivation_on_ideal_derivation_extension_algebraic k h_valuation_subring_5 := o ▸ derivative_region d
  have pair_element : ∀ w, wronskian_det_derivation_valuation_bounds_6 D (algebraMap K N ∘ w) = algebraMap K N (wronskian_det_derivation_valuation_bounds_6 D₀ w) := fun w => by
    rw [wronskian_det_derivation_valuation_bounds_6, wronskian_det_derivation_valuation_bounds_6, RingHom.map_det]
    exact congrArg _ (Matrix.ext fun a b => project_2 f₀.tb f₀.dual D f.dual a (w b))
  rcases derivation_valuation_dichotomy k K f₀.fg σ z D₀ f₀ h_valuation_subring_5 d₀ with h | ⟨w, i, s₀, w₀⟩
  · cases m with
    | zero =>
      rw [pred_zero_iff, pred_zero_iff, Nat.zero_sub, pow_zero, mul_one]
      exact (box_eqv o).le_one_iff_le_one
    | succ m =>
      have a : ∀ g, cone_small_valuation D₀ h_valuation_subring_5 (m + 1) g 1 := fun g => by simpa using ((h 1).pow m).mul (h g)
      obtain ⟨w, period_matrix_col0, period_matrix_col1⟩ := a g
      refine iff_of_true ⟨algebraMap K N ∘ w, fun i => (mem_2 o).2 (period_matrix_col0 i), ?_⟩ (a _)
      rw [one_mul, ← map_pow] at period_matrix_col1
      rw [one_mul, pair_element, ← map_pow, ← map_pow]
      exact (box_eqv o _ _).2 period_matrix_col1
  have s : transcendence_basis_special_element k O (algebraMap K N ∘ w) i := ⟨up s₀.1, valuation_lt_one_preserved_valuation_transcendence_basis_3 o s₀.2.1, fun P a b => aeval_valuation_one_preserved o (s₀.2.2 P a b)⟩
  have s' := (valuation_extension_property_instance k N f.fg σ O _ i s).2.2.2.1 π u
  obtain ⟨D₁, f₁, -⟩ := (lifted_char_poly_eval k N f.fg σ _ s.1).1
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k N f.fg σ _ s'.1).1
  obtain ⟨c, c0, hc⟩ := (log_cubed_bound k N f.fg σ _ D₁ f₁ O i π D' s u f').1
  have c1 : O.valuation (c : N) = 1 := by
    have n : (c : k) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    have a := (O.valuation_le_one_iff _).2 (d.2 (c : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n)), map_natCast] at a
    exact le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O c)) a
  have p0 := (Valuation.pos_iff O.valuation).2 u.1
  have ring_int_embedding := ((lifted_char_poly_eval k K f₀.fg σ w s₀.1).2 z D₀ f₀).1
  have v1 := (O.valuation.map_eq_of_sub_lt (hc.trans_eq c1.symm)).trans c1
  have v2 : O.valuation ((algebraMap K N ∘ w) i) = O.valuation π ^ e := ((box_eqv o).eq_iff.2 (le_antisymm (u₀.2.2 _ w₀.2.1) (w₀.2.2 _ u₀.2.1))).trans he
  rw [map_div₀, map_mul, v2, div_eq_one_iff_eq (pow_pos p0 e).ne'] at v1
  have v3 : O.valuation (wronskian_det_derivation_valuation_bounds_6 D (Function.update (algebraMap K N ∘ w) i π)) = O.valuation (algebraMap K N (wronskian_det_derivation_valuation_bounds_6 D₀ w)) * O.valuation π ^ (1 - e : ℤ) := by
    rw [← pair_element, ((lifted_char_poly_eval k N f.fg σ _ s'.1).2 _ D f).2 D' f' (algebraMap K N ∘ w), map_mul, zpow_sub₀ p0.ne', zpow_one, zpow_natCast, mul_assoc, ← mul_div_assoc, v1,
      div_self (pow_pos p0 e).ne', mul_one]
  rw [(height_function_diameter_properties_from_analyticity k N f.fg σ _ D f O d).2.1 _ i m _ _ s' (by rwa [Function.update_self]), (height_function_diameter_properties_from_analyticity k K f₀.fg σ z D₀ f₀ h_valuation_subring_5 d₀).2.1 w i m _ _ s₀ w₀, v3]
  rcases eq_or_ne g 0 with rfl | degree_bound_s
  · simp
  obtain ⟨n, hn⟩ := mvPoly_from_coeff_function d₀.1 u₀ (mul_ne_zero (inv_ne_zero (pow_ne_zero m ring_int_embedding)) degree_bound_s)
  have g1 : h_valuation_subring_5.valuation g = h_valuation_subring_5.valuation (wronskian_det_derivation_valuation_bounds_6 D₀ w ^ m * π₀ ^ n) := by rw [map_mul, ← hn, ← map_mul, mul_inv_cancel_left₀ (pow_ne_zero m ring_int_embedding)]
  have g2 : O.valuation (algebraMap K N g) = O.valuation (algebraMap K N (wronskian_det_derivation_valuation_bounds_6 D₀ w ^ m * π₀ ^ n)) := (box_eqv o).eq_iff.2 g1
  have q0 := (Valuation.pos_iff h_valuation_subring_5.valuation).2 u₀.1
  rw [g2, map_mul, map_mul, map_pow, map_pow, map_zpow₀, map_zpow₀, he, ← zpow_natCast _ e, ← zpow_mul, norm_tuple p0 u.2.1 ((Valuation.pos_iff _).2 ((map_ne_zero _).2 ring_int_embedding)), integer_inequality_ceiling_equiv e0,
    ← norm_tuple q0 u₀.2.1 ((Valuation.pos_iff _).2 ring_int_embedding), zpow_zero, mul_one, map_mul, g1, map_mul, map_pow, map_pow, map_zpow₀, zpow_add₀ q0.ne', zpow_natCast, mul_assoc]

theorem rank_bound_induction (lifted_char_poly_eval : implies_full_data) (derivation_valuation_dichotomy : derivation_valuation_dichotomy_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (log_cubed_bound : godel_class_exists) (f : tangent_space_structure (algebraMap K N ∘ z) D) : ∃ D₀ μ, tangent_space_structure (k := k) z D₀ ∧ (∀ O, 0 < μ O) ∧
    ∀ (ι : Type) [Fintype ι] (x : ι → K) (c : ℤ) m g, type_g D₀ μ m (fun O => ht x O ^ c) g ↔ full_diophantine_data D m (fun O => ht (algebraMap K N ∘ x) O ^ c) (algebraMap K N g) := by
  have tb : IsTranscendenceBasis k z := IsTranscendenceBasis.of_comp_algebraMap f.tb
  have := tb.isAlgebraic_field
  obtain ⟨D₀, f₀, -⟩ := (lifted_char_poly_eval k K (top_is_fg_of_algebraic_extension z f.fg) σ z tb).1
  have := char_zero_extension k K
  have : FiniteDimensional K N := field_extension_finitely_generated.fin (field_extension_finitely_generated.top K f.fg)
  let E : ValuationSubring K → Set ℕ := fun h_valuation_subring_5 => {e | 0 < e ∧ ∃ O π π₀, O.comap (algebraMap K N) = h_valuation_subring_5 ∧ derivation_on_ideal_derivation_extension_algebraic k O ∧ uniform_random_variable O π ∧ uniform_random_variable h_valuation_subring_5 π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e}
  have ex : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∃ e π π₀, 0 < e ∧ uniform_random_variable O π ∧ uniform_random_variable (O.comap (algebraMap K N)) π₀ ∧ O.valuation (algebraMap K N π₀) = O.valuation π ^ e := fun O d => by
    obtain ⟨π, u⟩ := valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization.pair_AD_satisfies d.1
    obtain ⟨π₀, u₀⟩ := valuation_subring_algebra_extension_invariance.uniformizer_valuation_bound_factorization.pair_AD_satisfies (derivative_region (K := K) d).1
    obtain ⟨e, e0, he⟩ := valuation_power_of_uniformizer d.1 u ((map_ne_zero (algebraMap K N)).2 u₀.1) (valuation_lt_one_preserved_valuation_transcendence_basis_3 rfl u₀.2.1)
    exact ⟨e, π, π₀, e0, u, u₀, he⟩
  refine ⟨D₀, fun h_valuation_subring_5 => max 1 (sInf (E h_valuation_subring_5)), f₀, fun _ => lt_max_of_lt_left one_pos, fun ι _ x c m g => ?_⟩
  have lc : ∀ {O h_valuation_subring_5 π π₀ e}, O.comap (algebraMap K N) = h_valuation_subring_5 → derivation_on_ideal_derivation_extension_algebraic k O → uniform_random_variable O π → uniform_random_variable h_valuation_subring_5 π₀ → 0 < e → O.valuation (algebraMap K N π₀) = O.valuation π ^ e →
      (cone_small_valuation D O m (algebraMap K N g) (ht (algebraMap K N ∘ x) O ^ c) ↔ cone_small_valuation D₀ h_valuation_subring_5 m (g * π₀ ^ (m - m ⌈/⌉ e)) (ht x h_valuation_subring_5 ^ c)) := fun {O h_valuation_subring_5 π π₀ e} o d u u₀ e0 he => by
    obtain ⟨b, index_three, box_power, box_scalar_multiple⟩ := top N h_valuation_subring_5 x
    have card_le_two_pow_threshold : O.valuation (algebraMap K N b) = ht (algebraMap K N ∘ x) O := (box_scalar_multiple O).antisymm (ht_monotone_in_diameter
      (by simpa using (box_eqv o 1 b).2 ((map_one _).trans_le ((height_one_le_derivation_approximation_framework x h_valuation_subring_5).trans_eq box_power.symm))) fun i => (box_eqv o (x i) b).2 ((valuation_le_height x h_valuation_subring_5 i).trans_eq box_power.symm))
    rw [← card_le_two_pow_threshold, show ht x h_valuation_subring_5 = _ from box_power.symm, ← map_zpow₀, ← map_zpow₀, ← map_zpow₀, property_scaling_step ((map_ne_zero _).2 (zpow_ne_zero c index_three)), property_scaling_step (zpow_ne_zero c index_three), ← map_inv₀, ← map_mul, ← mul_assoc]
    exact implies_loc lifted_char_poly_eval derivation_valuation_dichotomy valuation_extension_property_instance height_function_diameter_properties_from_analyticity log_cubed_bound f₀ f o d u u₀ e0 he m _
  refine ⟨fun h O d => ?_, fun h h_valuation_subring_5 d₀ π₁ u₁ => ?_⟩
  · obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O d
    have l : max 1 (sInf (E (O.comap (algebraMap K N)))) ≤ e := max_le e0 (Nat.sInf_le ⟨e0, O, π, π₀, rfl, d, u, u₀, he⟩)
    have a := h _ (derivative_region d) π₀ u₀
    have mu_is_nonzero : 0 < max 1 (sInf (E (O.comap (algebraMap K N)))) := lt_max_of_lt_left one_pos
    beta_reduce at a
    generalize max 1 (sInf (E (O.comap (algebraMap K N)))) = μ at l a mu_is_nonzero
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.sub_le_sub_left ((ceilDiv_le_iff_le_mul e0).2 (((ceilDiv_le_iff_le_mul mu_is_nonzero).1 le_rfl).trans (Nat.mul_le_mul_right (m ⌈/⌉ μ) l))) m)
    refine (lc rfl d u u₀ e0 he).2 ?_
    rw [hr, pow_add, ← mul_assoc, mul_comm]
    exact a.smul (mul_le_of_le_one_left' (by rw [map_pow]; exact pow_le_one' u₀.2.1.le r))
  · have := d₀.1
    obtain ⟨O, d, rfl⟩ := gen_set_at_j (N := N) h_valuation_subring_5
    obtain ⟨e, π, π₀, e0, u, u₀, he⟩ := ex O ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩
    obtain ⟨e0, O', π, π₀, o, d', u, u₀, he⟩ := Nat.sInf_mem (s := E (O.comap (algebraMap K N))) ⟨e, e0, O, π, π₀, rfl, ⟨d, fun c => IsScalarTower.algebraMap_apply k K N c ▸ d₀.2 c⟩, u, u₀, he⟩
    beta_reduce
    rw [max_eq_right e0]
    exact (lc o d' u u₁ e0 (((box_eqv o).eq_iff.2 (le_antisymm (u₀.2.2 _ u₁.2.1) (u₁.2.2 _ u₀.2.1))).trans he)).1 (h O' d')
end transcendence_main_conjectures.dvr_extension_valuation_powers.P
