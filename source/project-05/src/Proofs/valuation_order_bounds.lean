module
public import Proofs.local_galois_implications
public import Proofs.local_valuation_identities
public import Proofs.valuation_triangle_inequality
public import Proofs.galois_coeff_valuation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial NumberField IsDedekindDomain bounded_height_framework.height_bound_implications.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem le_of_mul_le_mul_right_of_pos {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem pow_anti_mono_of_le_one {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem pow_strict_anti_mono_of_lt_one {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := pow_anti_mono_of_le_one hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (le_of_mul_le_mul_right_of_pos (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem valuation_add_eq_max_of_neq {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm (v.map_add_le le_rfl h.le)
  by_contra hc
  push_neg at hc
  have : v x ≤ max (v (x + y)) (v y) := by
    have e : x = x + y - y := by abel
    calc v x = v (x + y - y) := by rw [← e]
      _ ≤ max (v (x + y)) (v y) := v.map_sub _ _
  rcases le_max_iff.1 this with h' | h'
  · exact absurd h' (not_le.2 hc)
  · exact absurd h' (not_le.2 h)
end Val

variable {L : Type} [Field L] [NumberField L]

theorem over_nat_cast_valuation_ne_zero {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem prime_valuation_lt_one {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem valuation_bound_iff_local_embedding_approximation {w : well_typed_assignment L} {q : ℕ} {N : ℤ} {y : L} : valuation_le_power_local_embedding_approximation w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold valuation_le_power_local_embedding_approximation
  rw [map_zpow₀]

theorem valuation_le_power_local_embedding_approximation.mul {w : well_typed_assignment L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : valuation_le_power_local_embedding_approximation w q N x) (hy : valuation_le_power_local_embedding_approximation w q M y) :
    valuation_le_power_local_embedding_approximation w q (N + M) (x * y) := by
  rw [valuation_bound_iff_local_embedding_approximation] at *
  rw [map_mul, zpow_add₀ (over_nat_cast_valuation_ne_zero hq)]
  exact mul_le_mul' hx hy

theorem valuation_le_power_local_embedding_approximation.add {w : well_typed_assignment L} {q : ℕ} {N : ℤ} {x y : L} (hx : valuation_le_power_local_embedding_approximation w q N x) (hy : valuation_le_power_local_embedding_approximation w q N y) :
    valuation_le_power_local_embedding_approximation w q N (x + y) := by
  rw [valuation_bound_iff_local_embedding_approximation] at *
  exact (w.valuation L).map_add_le hx hy

theorem valuation_le_power_local_embedding_approximation.tag_negate {w : well_typed_assignment L} {q : ℕ} {N : ℤ} {x : L} (hx : valuation_le_power_local_embedding_approximation w q N x) : valuation_le_power_local_embedding_approximation w q N (-x) := by
  rw [valuation_bound_iff_local_embedding_approximation] at *
  rwa [Valuation.map_neg]

theorem valuation_le_power_local_embedding_approximation.sub_2 {w : well_typed_assignment L} {q : ℕ} {N : ℤ} {x y : L} (hx : valuation_le_power_local_embedding_approximation w q N x) (hy : valuation_le_power_local_embedding_approximation w q N y) :
    valuation_le_power_local_embedding_approximation w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.tag_negate

theorem valuation_le_power_local_embedding_approximation.mono {w : well_typed_assignment L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : valuation_le_power_local_embedding_approximation w q N x) :
    valuation_le_power_local_embedding_approximation w q M x := by
  rw [valuation_bound_iff_local_embedding_approximation] at *
  exact hx.trans (pow_anti_mono_of_le_one (over_nat_cast_valuation_ne_zero hq) (prime_valuation_lt_one hq).le h)

theorem valuation_le_power_local_embedding_approximation.finsum_x {w : well_typed_assignment L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, valuation_le_power_local_embedding_approximation w q N (f i)) :
    valuation_le_power_local_embedding_approximation w q N (∑ i ∈ s, f i) := by
  rw [valuation_bound_iff_local_embedding_approximation]
  exact (w.valuation L).map_sum_le fun i hi => valuation_bound_iff_local_embedding_approximation.1 (h i hi)

theorem valuation_bound_zero_local_embedding_approximation {w : well_typed_assignment L} {q : ℕ} (N : ℤ) : valuation_le_power_local_embedding_approximation w q N 0 := by
  rw [valuation_bound_iff_local_embedding_approximation, Valuation.map_zero]
  exact zero_le'

theorem valuation_bound_zero_exponent_iff {w : well_typed_assignment L} {q : ℕ} {y : L} : valuation_le_power_local_embedding_approximation w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [valuation_bound_iff_local_embedding_approximation, zpow_zero]

theorem valuation_le_power_local_embedding_approximation.map {w : well_typed_assignment L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : is_orthogonal_all_levels w γ) {y : L} :
    valuation_le_power_local_embedding_approximation w q N (γ y) ↔ valuation_le_power_local_embedding_approximation w q N y := by
  rw [valuation_bound_iff_local_embedding_approximation, valuation_bound_iff_local_embedding_approximation, hγ]

theorem valuation_add_dominant_term {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : valuation_le_power_local_embedding_approximation w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  valuation_add_eq_max_of_neq _ ((valuation_bound_iff_local_embedding_approximation.1 hy).trans_lt
    ((pow_strict_anti_mono_of_lt_one (over_nat_cast_valuation_ne_zero hq) (prime_valuation_lt_one hq) hMN).trans_le hx))

theorem valuation_le_floor_bound {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊normalized_valuation_ratio_core_diophantine_approximation w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := over_nat_cast_valuation_ne_zero hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have nonvanishing_log_representation : WithZero.log u < 0 := by
    have := prime_valuation_lt_one hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have h_order_ge_one : (0 : ℝ) < (to_fin_conversion w (q : L) : ℝ) := by
    unfold to_fin_conversion
    exact_mod_cast neg_pos.2 nonvanishing_log_representation
  have hfl : (⌊normalized_valuation_ratio_core_diophantine_approximation w q y⌋ : ℝ) * (to_fin_conversion w (q : L) : ℝ) ≤ (to_fin_conversion w y : ℝ) := by
    have := Int.floor_le (normalized_valuation_ratio_core_diophantine_approximation w q y)
    unfold normalized_valuation_ratio_core_diophantine_approximation at this
    exact (le_div_iff₀ h_order_ge_one).1 this
  have hint : ⌊normalized_valuation_ratio_core_diophantine_approximation w q y⌋ * to_fin_conversion w (q : L) ≤ to_fin_conversion w y := by exact_mod_cast hfl
  unfold to_fin_conversion at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊normalized_valuation_ratio_core_diophantine_approximation w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem aeval_galois_commutes (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem galois_div_rational (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem galois_permutes_roots_local_embedding_approximation {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [aeval_galois_commutes, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section specialization_data_local_embedding_approximation
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : local_data_structure_local_embedding_approximation_2 ℚ η ζ}
  (S : 𝒞.specialization_data_local_embedding_approximation (algebraMap ℚ L) A E)

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.galois_action_def (a₀ : A) : approximation_structure_probabilistic_independence_bounds L A :=
  ⟨S.Θ, S.inj.1, fun γ a => galois_permutes_roots_local_embedding_approximation _ _ S.transfer_solution.1 γ a, a₀⟩

def local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.construct_local_element (i : ζ) (σ₀ : E i) : approximation_structure_probabilistic_independence_bounds L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => galois_permutes_roots_local_embedding_approximation _ _ (S.transfer_solution.2 i) γ σ, σ₀⟩

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.rho_s_eq_aeval (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.sc_nnreal i) := by
  rw [← S.sc_nnreal i a, aeval_def]

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.rho_s_galois_equivariance {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.rho_s_eq_aeval, S.rho_s_eq_aeval, ← h, aeval_galois_commutes]

theorem local_data_structure_local_embedding_approximation_2.specialization_data_local_embedding_approximation.specialization_preserved_under_section {w : well_typed_assignment L} {a₀ a : A} (h : (S.galois_action_def a₀).witt_congruence_pair w a) (i : ζ) :
    (S.construct_local_element i (S.s i a₀)).witt_congruence_pair w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.rho_s_galois_equivariance hΘ i).symm⟩
end specialization_data_local_embedding_approximation

theorem valuation_product_bound_local_embedding_approximation (w : well_typed_assignment L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply le_of_mul_le_mul_right_of_pos hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem valuation_finset_product_lower_bound (w : well_typed_assignment L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem valuation_le_power_local_embedding_approximation.congruence_power_minus_one {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : valuation_le_power_local_embedding_approximation w q 0 x) (h : valuation_le_power_local_embedding_approximation w q N (x - 1))
    (k : ℕ) : valuation_le_power_local_embedding_approximation w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : valuation_le_power_local_embedding_approximation w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply valuation_le_power_local_embedding_approximation.finsum_x
    intro i _
    rw [valuation_bound_zero_exponent_iff] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem congruence_implies_floor_bound {w : well_typed_assignment L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : valuation_le_power_local_embedding_approximation w q N y) :
    N ≤ ⌊normalized_valuation_ratio_core_diophantine_approximation w q y⌋ := by
  rw [valuation_bound_iff_local_embedding_approximation] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := over_nat_cast_valuation_ne_zero hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have nonvanishing_log_representation : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (prime_valuation_lt_one hq)
  have h_order_ge_one : (0 : ℝ) < (to_fin_conversion w (q : L) : ℝ) := by
    unfold to_fin_conversion
    exact_mod_cast neg_pos.2 nonvanishing_log_representation
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * to_fin_conversion w (q : L) ≤ to_fin_conversion w y := by
    unfold to_fin_conversion
    linarith
  apply Int.le_floor.2
  unfold normalized_valuation_ratio_core_diophantine_approximation
  rw [le_div_iff₀ h_order_ge_one]
  exact_mod_cast hint

theorem local_data_structure_local_embedding_approximation_3.tree_valuation_bounded {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : local_data_structure_local_embedding_approximation_3 L η ζ A E) (w : well_typed_assignment L)
    (h_log_height_bound_3 : ∀ i σ, w.valuation L (T.sc_nnreal i σ) ≤ 1) (h_valuation_2 : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (h_eval_pair : ∀ j a, w.valuation L (T.indexed_scalar_family j a) ≤ 1)
    (norm_sq_le_bound : w.valuation L T.fin_function_fin_equiv_combinatorics ≤ 1) : ∀ t ∈ T.triple_from_pair, w.valuation L t ≤ 1 := by
  have height_bound_5 : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.lagrange_basis_polynomial_lagrange_interp_polynomials i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold local_data_structure_local_embedding_approximation_3.lagrange_basis_polynomial_lagrange_interp_polynomials
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (product_poly_coefficients_valuation_le_one (w.valuation L) _ _ (fun σ' => h_log_height_bound_3 i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact norm_sq_le_bound
  · exact product_poly_coefficients_valuation_le_one (w.valuation L) _ _ (h_log_height_bound_3 i) k
  · exact height_bound_5 i _ (h_valuation_2 i) k
  · exact height_bound_5 i _ (fun σ => by simpa using hz i σ) k
  · exact product_poly_coefficients_valuation_le_one (w.valuation L) _ _ (h_eval_pair j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (h_eval_pair j a) _)

theorem logHeight_int_eq_abs (z : ℤ) : Height.logHeight₁ (z : ℚ) = negation_vector z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, negation_vector]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := logHeight_int_eq_abs (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, negation_vector, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem coeff_logHeight_bound_local_embedding_approximation {a : ℚ[X]} {h : ℝ} (ha : entropy_height_bounds a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, h_log_nonneg_2, hz⟩ := ha
  obtain ⟨z, null_space_span_bound_bounded_integral_element, ring_equiv_mul_div_identity⟩ := hz k
  rw [null_space_span_bound_bounded_integral_element, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = negation_vector z + Real.log M := by rw [Height.logHeight₁_inv, logHeight_int_eq_abs, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def prime_part_ideal (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem prime_power_product_nonzero {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : prime_part_ideal s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem padicVal_prime_power_product {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (prime_part_ideal s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have height_one_spectrum_of_maximal : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have map_4 : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a map_4).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from prime_power_product_nonzero (fun q hq => (hs q (height_one_spectrum_of_maximal hq)).ne_zero) n),
        hz, ih height_one_spectrum_of_maximal]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a map_4⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [prime_part_ideal, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem logHeight_prime_power_product_bound {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (prime_part_ideal s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold prime_part_ideal
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have house_pow_le_pow_house : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self _ _))
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
      · rw [hm, zpow_natCast, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
      · rw [hm, zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
    calc Height.logHeight₁ ((a : ℚ) ^ n a * ∏ q ∈ t, (q : ℚ) ^ n q)
        ≤ Height.logHeight₁ ((a : ℚ) ^ n a) + Height.logHeight₁ (∏ q ∈ t, (q : ℚ) ^ n q) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ _ := by
          rw [house_pow_le_pow_house]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def aux_expression_delta_B (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def aux_expression_delta_B_linear (δ B : ℕ) : ℕ := δ * aux_expression_delta_B δ B + 2 * B + δ + 2

def aux_degree_bound_delta_k (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem bound_aux_linear_by_fifth_power (δ B : ℕ) : aux_expression_delta_B_linear δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold aux_expression_delta_B_linear aux_expression_delta_B
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have reduction_coordinate_height_dichotomy : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section main_conjunction_of_seven_results
variable [IsGalois ℚ L]

def add_subgroup_vanishing_polys {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact valuation_bound_zero_local_embedding_approximation 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).tag_negate⟩

def difference_evaluation_homomorphism {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q : ℕ) (σ σ' : ι) : add_subgroup_vanishing_polys Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem q_pow_congruent_zero_mod_q {w : well_typed_assignment L} {q : ℕ} (B : ℕ) : valuation_le_power_local_embedding_approximation w q (B : ℤ) ((q : L) ^ B) := by
  rw [valuation_bound_iff_local_embedding_approximation, map_pow, zpow_natCast]

theorem separating_polynomial_existence_local_embedding_approximation (h_last_3 : interpolation_polynomial_existence_local_embedding_approximation) (term_lhsvpr : step_approximation_condition) {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.bounded_by_m w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, valuation_approximately_fixed w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ valuation_le_power_local_embedding_approximation w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, h_witness_40, h_a0, a_zero_exists⟩ := h_last_3 L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := over_nat_cast_valuation_ne_zero hq
  have hu1 : w.valuation L (q : L) < 1 := prime_valuation_lt_one hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → add_subgroup_vanishing_polys Φ w q →+ L := fun j => difference_evaluation_homomorphism Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : add_subgroup_vanishing_polys Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have rational_in_zmultiples_implies_zero : ∀ j g, valuation_le_power_local_embedding_approximation w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).sub_2 (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ valuation_le_power_local_embedding_approximation w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have kernel_nonzero : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, kernel_nonzero⟩
    have complex_sign_to_zmod2 : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ add_subgroup_vanishing_polys Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [complex_sign_to_zmod2]
      have := (q_pow_congruent_zero_mod_q (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ valuation_le_power_local_embedding_approximation w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2, ← mul_sub]
    intro independent_on_Z
    rw [valuation_bound_iff_local_embedding_approximation, map_mul] at independent_on_Z
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ kernel_nonzero
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := pow_strict_anti_mono_of_lt_one hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (independent_on_Z.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := term_lhsvpr L (add_subgroup_vanishing_polys Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, h_witness_40, h_a0⟩ (C + 1)
    hq rational_in_zmultiples_implies_zero hfC
  let x : add_subgroup_vanishing_polys Φ w q := ⟨a₀, h_witness_40, h_a0⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij independent_on_Z => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine independent_on_Z.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := a_zero_exists i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have h_j_bound_5 : valuation_le_power_local_embedding_approximation w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (q_pow_congruent_zero_mod_q (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).sub_2 (g.2.2 _))
    rw [heq, valuation_add_dominant_term hq (M := (C : ℤ)) (by push_cast; omega) _ h_j_bound_5]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem unit_separating_polynomial_existence (h_param_17 : selective_vanishing_polynomial) {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι) (w : well_typed_assignment L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, valuation_le_power_local_embedding_approximation w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.witt_congruence_pair w i → valuation_le_power_local_embedding_approximation w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.witt_congruence_pair w i → valuation_le_power_local_embedding_approximation w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, total_coeff_degree, ha₀⟩ := h_param_17 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have complex_sign_to_zmod2 : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have integral_valued_implies_bounded_denominator : valuation_le_power_local_embedding_approximation w q 1 ((q : L) ^ (B + 1)) := (q_pow_congruent_zero_mod_q (B + 1)).mono hq (by omega)
  have zero_character_bounded_denominator : valuation_le_power_local_embedding_approximation w q 0 ((q : L) ^ (B + 1)) := (q_pow_congruent_zero_mod_q (B + 1)).mono hq (by omega)
  have house_one_le_one_house_function_and_theta_polynomials : valuation_le_power_local_embedding_approximation w q 0 (1 : L) := valuation_bound_zero_exponent_iff.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt total_coeff_degree (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [complex_sign_to_zmod2]
    by_cases hi : Φ.witt_congruence_pair w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add house_one_le_one_house_function_and_theta_polynomials).add zero_character_bounded_denominator
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add zero_character_bounded_denominator
  · rw [complex_sign_to_zmod2, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add integral_valued_implies_bounded_denominator
  · rw [complex_sign_to_zmod2, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end main_conjunction_of_seven_results

section Approx
variable [IsGalois ℚ L]

theorem simultaneous_separating_polynomial_existence (h_last_3 : interpolation_polynomial_existence_local_embedding_approximation) (term_lhsvpr : step_approximation_condition) (h_main_goal_2 : simultaneous_approximation_polynomial) {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι)
    (Ps : Finset ℕ) (w : ℕ → well_typed_assignment L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.bounded_by_m (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, valuation_approximately_fixed (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      entropy_height_bounds b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, valuation_le_power_local_embedding_approximation (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ valuation_le_power_local_embedding_approximation (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    separating_polynomial_existence_local_embedding_approximation h_last_3 term_lhsvpr Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, total_coeff_degree, h_def_eq, happ, kernel_nonzero, hinj⟩ := h_main_goal_2 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, total_coeff_degree, h_def_eq, kernel_nonzero, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have mem_finset : ∀ i, valuation_le_power_local_embedding_approximation (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, h_lift_preserves_pair, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij independent_on_Z => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((mem_finset i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, valuation_bound_iff_local_embedding_approximation] at independent_on_Z
    exact valuation_one_near_one.valuation_strict_triangle_inequality _ (valuation_bound_iff_local_embedding_approximation.1 ((mem_finset i).sub_2 (mem_finset j)))
      (fun h' => h_lift_preserves_pair i j hij (valuation_bound_iff_local_embedding_approximation.2 h')) independent_on_Z
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuation_add_dominant_term hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((mem_finset Φ.i₀).sub_2 (mem_finset i))]
    exact hbase i hi

theorem unit_valuation_polynomial_existence (h_param_17 : selective_vanishing_polynomial) (h_main_goal_2 : simultaneous_approximation_polynomial) {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι)
    (Ps : Finset ℕ) (w : ℕ → well_typed_assignment L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.bounded_by_m (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      entropy_height_bounds b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.witt_congruence_pair (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.witt_congruence_pair (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => unit_separating_polynomial_existence h_param_17 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, total_coeff_degree, h_def_eq, happ, kernel_nonzero, -⟩ := h_main_goal_2 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, total_coeff_degree, h_def_eq, kernel_nonzero, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have mem_finset : valuation_le_power_local_embedding_approximation (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, box_extension_bound, h_integrable_5⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuation_add_dominant_term hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((box_extension_bound i hi).add (mem_finset.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, valuation_add_dominant_term hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((h_integrable_5 i hi).add mem_finset), map_pow]

theorem congruence_controlled_polynomial_existence (h_param_17 : selective_vanishing_polynomial) (h_main_goal_2 : simultaneous_approximation_polynomial) {ι : Type} [Fintype ι] (Φ : approximation_structure_probabilistic_independence_bounds L ι)
    (Ps : Finset ℕ) (w : ℕ → well_typed_assignment L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.bounded_by_m (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      entropy_height_bounds b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, valuation_le_power_local_embedding_approximation (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.witt_congruence_pair (w q) i → valuation_le_power_local_embedding_approximation (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.witt_congruence_pair (w q) i → valuation_le_power_local_embedding_approximation (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => h_param_17 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have house_one_le_one_house_function_and_theta_polynomials : ∀ q, valuation_le_power_local_embedding_approximation (w q) q 0 (1 : L) := fun q => valuation_bound_zero_exponent_iff.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, valuation_le_power_local_embedding_approximation (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.witt_congruence_pair (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (house_one_le_one_house_function_and_theta_polynomials q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, total_coeff_degree, h_def_eq, happ, -, -⟩ := h_main_goal_2 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, total_coeff_degree, h_def_eq, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have mem_finset : valuation_le_power_local_embedding_approximation (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (mem_finset.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact mem_finset.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact mem_finset.add (((ha q hq).2 i).2 hi)
end Approx

end bounded_height_framework.height_bound_implications.Loc
