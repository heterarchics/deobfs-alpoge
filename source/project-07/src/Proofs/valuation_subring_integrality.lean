module
public import Proofs.iterated_derivation_integrality
import Proofs.integral_valuation_subring_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.valuation_subring_derivations
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem aeval_in_valuation_subring_valuation_linear_independence_2 {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (hc a) (pow_mem ht _)

private theorem integral_iff_valuation_membership {t x : K} :
    IsIntegral (Algebra.adjoin F {t}) x ↔ ∀ O : ValuationSubring K,
      (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O := by
  constructor
  · intro hx O hc ht
    refine bounded_height_framework.V.derivation_logarithmic_matrix.submodule_power_decomposition.integral_element_in_valuation_ring_order_ge_submodule
      (P := (Algebra.adjoin F {t}).toSubring) ?_ hx
    intro z hz
    have hz' : z ∈ Algebra.adjoin F {t} := hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨p, rfl⟩ := hz'
    exact aeval_in_valuation_subring_valuation_linear_independence_2 hc ht p
  · intro h
    by_contra hx
    obtain ⟨O, h_prime_ideal, h_x_ne_zero⟩ := bounded_height_framework.V.derivation_logarithmic_matrix.submodule_power_decomposition.exists_valuation_subring_with_small_valuation
      (P := (Algebra.adjoin F {t}).toSubring) (x := x) (fun h' => hx h')
    exact h_x_ne_zero (h O (fun c => h_prime_ideal (Subalgebra.algebraMap_mem _ c))
      (h_prime_ideal (Algebra.subset_adjoin rfl)))

private theorem unit_valuation_is_one_valuation_subring_derivations {O : ValuationSubring K} {x : K} (hx : x ∈ O)
    (hx' : x⁻¹ ∈ O) (h0 : x ≠ 0) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 hx)
  have h1 : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h1.symm
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hx') _
    _ = O.valuation x := mul_one _

private theorem algebra_map_valuation_is_one {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {c : F} (h : c ≠ 0) :
    O.valuation (algebraMap F K c) = 1 :=
  unit_valuation_is_one_valuation_subring_derivations (hc c) (by rw [← map_inv₀]; exact hc _) ((_root_.map_ne_zero _).2 h)

private theorem valuation_product_less_than_one {O : ValuationSubring K} {a b : K} (ha : a ∈ O)
    (hb : O.valuation b < 1) : O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 ha) _
    _ = O.valuation b := one_mul _
    _ < 1 := hb

private theorem derivative_valuation_one_for_squarefree [CharZero F] {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) : O.valuation (aeval t (derivative r)) = 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime r (derivative r) := PerfectField.separable_iff_squarefree.2 hr
  have h1 := congrArg (aeval t) hab
  simp only [map_add, map_mul, map_one] at h1
  apply le_antisymm ((O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht _))
  refine not_lt.1 fun hlt' => ?_
  have : O.valuation (aeval t a * aeval t r + aeval t b * aeval t (derivative r)) < 1 :=
    Valuation.map_add_lt _ (valuation_product_less_than_one (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht a) hlt)
      (valuation_product_less_than_one (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht b) hlt')
  rw [h1, map_one] at this
  exact lt_irrefl _ this

private theorem divisor_valuation_one {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r Δ : F[X]} {k : ℕ} (hk : Δ ∣ r ^ k)
    (h1 : O.valuation (aeval t r) = 1) : O.valuation (aeval t Δ) = 1 := by
  obtain ⟨s, hs⟩ := hk
  have h2 := congrArg (fun p => O.valuation (aeval t p)) hs
  simp only [map_pow, map_mul, h1, one_pow] at h2
  apply le_antisymm ((O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht _))
  calc (1 : O.ValueGroup) = O.valuation (aeval t Δ) * O.valuation (aeval t s) := h2
    _ ≤ O.valuation (aeval t Δ) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht _)) _
    _ = O.valuation (aeval t Δ) := mul_one _

private theorem iterated_derivation_preserves_valuation_subring {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (e i : ℕ) {f : K} (hf : f ∈ O) : modified_derivation_step D t r e i f ∈ O :=
  add_mem (mul_mem (natCast_mem _ _) (mul_mem (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht r) (hD f hf)))
    (mul_mem (natCast_mem _ _) (mul_mem (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht _) hf))

private theorem double_iteration_closure {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (n M : ℕ) {f : K} (hf : f ∈ O) : double_iterated_derivation D t r n M f ∈ O := by
  have subadditivity_result : ∀ i m, ∀ g ∈ O, iterated_derivation_composition_heights_valuations_kahler D t r i m g ∈ O := by
    intro i m
    induction m with
    | zero => intro g hg; exact hg
    | succ m ih =>
      intro g hg
      exact iterated_derivation_preserves_valuation_subring hc ht hD _ _ (ih g hg)
  induction M generalizing f with
  | zero => exact hf
  | succ M ih => exact ih (subadditivity_result _ _ _ hf)

private theorem valuation_preserved_under_iterated_derivation [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (pi_ne_zero_2 : π ≠ 0) (hπ : O.valuation π < 1)
    (add_order_eq_n : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (h_poly_exists : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    {e i : ℕ} (hi : 0 < i) {f : K} (hf : f ∈ O) :
    O.valuation (modified_derivation_step D t r e i f) = O.valuation f := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rcases eq_or_ne f 0 with rfl | h0
  · simp [modified_derivation_step]
  obtain ⟨m, hm⟩ := add_order_eq_n f h0
  have hm0 : 0 ≤ m := by
    have h1 : O.valuation π ^ m ≤ 1 := hm ▸ (O.valuation_le_one_iff f).2 hf
    have s_val_pos : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 pi_ne_zero_2)
    exact (zpow_le_one_iff_right_of_lt_one₀ s_val_pos hπ).1 h1
  have hu := h_poly_exists f m h0 hm
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have hc0 : ((e : F) * m' / e₀ + i) ≠ 0 := by
    have he0 : (e₀ : F) ≠ 0 := by exact_mod_cast he₀.ne'
    have : ((e : F) * m' / e₀ + i) = ((e * m' + i * e₀ : ℕ) : F) / e₀ := by
      field_simp
      push_cast
      ring
    rw [this]
    refine div_ne_zero ?_ he0
    have : 0 < e * m' + i * e₀ := by positivity
    exact_mod_cast this.ne'
  have v_le_bound_expr : modified_derivation_step D t r e i f = (e : K) * (aeval t r * D f -
      ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) +
      algebraMap F K ((e : F) * m' / e₀ + i) * (aeval t (derivative r) * f) := by
    simp only [modified_derivation_step, map_add, map_div₀, map_mul, map_natCast]
    push_cast
    ring
  have boolean_component_weight : O.valuation (algebraMap F K ((e : F) * m' / e₀ + i) *
      (aeval t (derivative r) * f)) = O.valuation f := by
    rw [map_mul, map_mul, algebra_map_valuation_is_one hc hc0, derivative_valuation_one_for_squarefree hc ht hr hlt,
      one_mul, one_mul]
  rw [v_le_bound_expr, Valuation.map_add_eq_of_lt_right, boolean_component_weight]
  rw [boolean_component_weight, map_mul]
  calc O.valuation (e : K) * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f))
      ≤ 1 * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (natCast_mem _ _)) _
    _ < O.valuation f := by rw [one_mul]; exact hu

private theorem valuation_preserved_under_nested_derivation [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (pi_ne_zero_2 : π ≠ 0) (hπ : O.valuation π < 1)
    (add_order_eq_n : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (h_poly_exists : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    (n M : ℕ) {f : K} (hf : f ∈ O) :
    O.valuation (double_iterated_derivation D t r n M f) = O.valuation f := by
  have subadditivity_result : ∀ i, 0 < i → ∀ m, ∀ g ∈ O, O.valuation (iterated_derivation_composition_heights_valuations_kahler D t r i m g) =
      O.valuation g := by
    intro i hi m
    induction m with
    | zero => intro g _; rfl
    | succ m ih =>
      intro g hg
      have h := ih g hg
      have hmem : iterated_derivation_composition_heights_valuations_kahler D t r i m g ∈ O :=
        (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hg)
      simp only [iterated_derivation_composition_heights_valuations_kahler, Function.comp_apply]
      rw [valuation_preserved_under_iterated_derivation hc ht hr hlt he₀ pi_ne_zero_2 hπ add_order_eq_n h_poly_exists hi hmem, h]
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    have h := subadditivity_result (M + 1) (Nat.succ_pos M) n f hf
    have hmem : iterated_derivation_composition_heights_valuations_kahler D t r (M + 1) n f ∈ O :=
      (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hf)
    simp only [double_iterated_derivation, Function.comp_apply]
    rw [ih hmem, h]

private theorem derivation_expression_and_discriminant_divisibility [CharZero F] (hL : valuation_ring_derivation_property) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (hP : entropy_axioms_full P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ)
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {f : K}
    (hf : f ∈ O) : double_iterated_derivation D t r n M f ∈ O ∧
      (double_iterated_derivation D t r n M f / aeval t P.discr ∈ O ↔ f / aeval t P.discr ∈ O) := by
  obtain ⟨cone_satisfaction, ht_result⟩ := hL F K P t y r D k O hC hP hm hD hr hk hc ht
  rcases eq_or_lt_of_le ((O.valuation_le_one_iff _).2 (aeval_in_valuation_subring_valuation_linear_independence_2 hc ht r)) with h1 | hlt
  · have h_support_finite_4 := double_iteration_closure (r := r) hc ht (cone_satisfaction h1) n M hf
    have hΔ := divisor_valuation_one hc ht hk h1
    have log_height_division_bound : ∀ g ∈ O, g / aeval t P.discr ∈ O := fun g hg => by
      rw [← O.valuation_le_one_iff, map_div₀, hΔ, div_one, O.valuation_le_one_iff]
      exact hg
    exact ⟨h_support_finite_4, ⟨fun _ => log_height_division_bound f hf, fun _ => log_height_division_bound _ h_support_finite_4⟩⟩
  · obtain ⟨e₀, π, he₀, -, pi_ne_zero_2, hπ, add_order_eq_n, -, h_poly_exists⟩ := ht_result hlt
    have boolean_component_weight := valuation_preserved_under_nested_derivation hc ht hr hlt he₀ pi_ne_zero_2 hπ add_order_eq_n h_poly_exists n M hf
    refine ⟨(O.valuation_le_one_iff _).1 (boolean_component_weight ▸ (O.valuation_le_one_iff _).2 hf), ?_⟩
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_div₀, map_div₀, boolean_component_weight]

theorem derivation_expression_preserves_integrality [CharZero F] (hL : valuation_ring_derivation_property) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (hP : entropy_axioms_full P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ) {f : K}
    (hf : IsIntegral (Algebra.adjoin F {t}) f) :
    IsIntegral (Algebra.adjoin F {t}) (double_iterated_derivation D t r n M f) ∧
      (IsIntegral (Algebra.adjoin F {t}) (double_iterated_derivation D t r n M f / aeval t P.discr) ↔
        IsIntegral (Algebra.adjoin F {t}) (f / aeval t P.discr)) := by
  have hf' := integral_iff_valuation_membership.1 hf
  refine ⟨integral_iff_valuation_membership.2 fun O hc ht =>
    (derivation_expression_and_discriminant_divisibility hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).1, ?_⟩
  rw [integral_iff_valuation_membership, integral_iff_valuation_membership]
  exact forall_congr' fun O => imp_congr_right fun hc => imp_congr_right fun ht =>
    (derivation_expression_and_discriminant_divisibility hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).2

end valuation_height_bounds_4.heights_valuations_kahler.valuation_subring_derivations
