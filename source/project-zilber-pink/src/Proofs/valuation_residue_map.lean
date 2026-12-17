import Mathlib
import Proofs.sl3_derivation_taylor_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def main_hypotheses_bundle_automorphic_transfer_framework_2 : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def truncated_composition_in_kernel (x : K) : main_hypotheses_bundle_automorphic_transfer_framework_2 v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem equiv_transfer {x : K} (h : 0 ≤ v x) : truncated_composition_in_kernel v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem nonneg_valuation_additive {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem rep_mul_integrable {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem nonneg_valuation_negation {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem reduction_additive {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    truncated_composition_in_kernel v (x + y) = truncated_composition_in_kernel v x + truncated_composition_in_kernel v y := by
  rw [equiv_transfer hx, equiv_transfer hy, equiv_transfer (nonneg_valuation_additive hx hy), ← map_add]; rfl

theorem residue_map_multiplicative_valuation_subring_residue_4 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    truncated_composition_in_kernel v (x * y) = truncated_composition_in_kernel v x * truncated_composition_in_kernel v y := by
  rw [equiv_transfer hx, equiv_transfer hy, equiv_transfer (rep_mul_integrable hx hy), ← map_mul]; rfl

theorem residue_map_negation_valuation_subring_residue_4 {x : K} (hx : 0 ≤ v x) : truncated_composition_in_kernel v (-x) = -truncated_composition_in_kernel v x := by
  rw [equiv_transfer hx, equiv_transfer (nonneg_valuation_negation hx), ← map_neg]; rfl

theorem residue_map_preserves_one : truncated_composition_in_kernel v (1 : K) = 1 := by
  rw [equiv_transfer (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem valuation_zero_iff_ge_one {x : K} (hx : 0 ≤ v x) : truncated_composition_in_kernel v x = 0 ↔ 1 ≤ v x := by
  rw [equiv_transfer hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem valuation_zero_of_ge_one {x : K} (hx : 1 ≤ v x) : truncated_composition_in_kernel v x = 0 :=
  (valuation_zero_iff_ge_one (le_trans zero_le_one hx)).2 hx

theorem valuation_equal_if_diff_large {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    truncated_composition_in_kernel v x = truncated_composition_in_kernel v y := by
  have : truncated_composition_in_kernel v (x - y) = 0 := valuation_zero_of_ge_one h
  rw [sub_eq_add_neg, reduction_additive hx (nonneg_valuation_negation hy), residue_map_negation_valuation_subring_residue_4 hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def matrix_nonneg_entries (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem map_mul_of_nonneg_entries {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B) :
    (A * B).map (truncated_composition_in_kernel v) = A.map (truncated_composition_in_kernel v) * B.map (truncated_composition_in_kernel v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := rep_mul_integrable (hA i 0) (hB 0 j)
  have h1 := rep_mul_integrable (hA i 1) (hB 1 j)
  have h2 := rep_mul_integrable (hA i 2) (hB 2 j)
  rw [reduction_additive (nonneg_valuation_additive h0 h1) h2, reduction_additive h0 h1, residue_map_multiplicative_valuation_subring_residue_4 (hA i 0) (hB 0 j),
    residue_map_multiplicative_valuation_subring_residue_4 (hA i 1) (hB 1 j), residue_map_multiplicative_valuation_subring_residue_4 (hA i 2) (hB 2 j)]

theorem product_preserves_nonneg_entries {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B) :
    matrix_nonneg_entries (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact nonneg_valuation_additive (nonneg_valuation_additive (rep_mul_integrable (hA i 0) (hB 0 j)) (rep_mul_integrable (hA i 1) (hB 1 j)))
    (rep_mul_integrable (hA i 2) (hB 2 j))

end Val

theorem sylvester_nilpotent_zero {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have house_one_le_one_house_function_and_theta_polynomials : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [house_one_le_one_house_function_and_theta_polynomials, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Matrix

section is_derivation_subring_filter_adjoin

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem map_add_of_nonneg_entries {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B) :
    (A + B).map (truncated_composition_in_kernel v) = A.map (truncated_composition_in_kernel v) + B.map (truncated_composition_in_kernel v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact reduction_additive (hA i j) (hB i j)

theorem map_sub_of_nonneg_entries {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B) :
    (A - B).map (truncated_composition_in_kernel v) = A.map (truncated_composition_in_kernel v) - B.map (truncated_composition_in_kernel v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, reduction_additive (hA i j) (nonneg_valuation_negation (hB i j)), residue_map_negation_valuation_subring_residue_4 (hB i j), ← sub_eq_add_neg]

theorem map_smul_of_nonneg_entries {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) :
    (c • A).map (truncated_composition_in_kernel v) = truncated_composition_in_kernel v c • A.map (truncated_composition_in_kernel v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact residue_map_multiplicative_valuation_subring_residue_4 hc (hA i j)

theorem add_preserves_nonneg_entries {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B) :
    matrix_nonneg_entries (v := v) (A + B) := fun i j => nonneg_valuation_additive (hA i j) (hB i j)

theorem sub_preserves_nonneg_entries {A B : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B) :
    matrix_nonneg_entries (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact nonneg_valuation_additive (hA i j) (nonneg_valuation_negation (hB i j))

theorem smul_preserves_nonneg_entries {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : matrix_nonneg_entries (v := v) A) :
    matrix_nonneg_entries (v := v) (c • A) := fun i j => rep_mul_integrable hc (hA i j)

variable (θ : Derivation R K K)

theorem derivation_product_rule_valuation_subring_residue_4 (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem pi_nonzero (h_val_lt_one : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at h_val_lt_one

theorem quotient_rule_derivative (hπ : θ π = π) (h_val_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have pi_ne_zero_2 := pi_nonzero h_val_lt_one
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, h_val_lt_one, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact nonneg_valuation_additive h2 (by simp)
  have kernel_nonzero : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 kernel_nonzero
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem nilpotent_intertwining_preserves_property (hπ : θ π = π) (h_val_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : matrix_nonneg_entries (v := v) A) (hB : matrix_nonneg_entries (v := v) B)
    (coeff_map_3 : (A.map (truncated_composition_in_kernel v)) ^ 3 = 0) (p_adic_instances : (B.map (truncated_composition_in_kernel v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : matrix_nonneg_entries (v := v) Y := by
  have pi_ne_zero_2 := pi_nonzero h_val_lt_one
  have val_pi_pow : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, h_val_lt_one]; simp
  have step : ∀ k : ℕ, matrix_nonneg_entries (v := v) (π ^ (k + 1) • Y) → matrix_nonneg_entries (v := v) (π ^ k • Y) := by
    intro k one_point_weighted_sum_probabilistic_independence_bounds
    set Z := π ^ (k + 1) • Y with z_def_3
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have h_free_eval : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, z_def_3, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have h_map_eq_3 : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [h_free_eval]
      ext i j
      simp only [z_def_3, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have h_main_bound_2 : ((Z.map θ).map (truncated_composition_in_kernel v)) = 0 := by
      ext i j; exact valuation_zero_of_ge_one (hO _ (one_point_weighted_sum_probabilistic_independence_bounds i j))
    rw [h_map_eq_3, map_add_of_nonneg_entries (smul_preserves_nonneg_entries hc0 one_point_weighted_sum_probabilistic_independence_bounds) (sub_preserves_nonneg_entries (product_preserves_nonneg_entries hA one_point_weighted_sum_probabilistic_independence_bounds) (product_preserves_nonneg_entries one_point_weighted_sum_probabilistic_independence_bounds hB)),
      map_sub_of_nonneg_entries (product_preserves_nonneg_entries hA one_point_weighted_sum_probabilistic_independence_bounds) (product_preserves_nonneg_entries one_point_weighted_sum_probabilistic_independence_bounds hB), map_mul_of_nonneg_entries hA one_point_weighted_sum_probabilistic_independence_bounds, map_mul_of_nonneg_entries one_point_weighted_sum_probabilistic_independence_bounds hB,
      map_smul_of_nonneg_entries hc0 one_point_weighted_sum_probabilistic_independence_bounds] at h_main_bound_2
    have hu : IsUnit (truncated_composition_in_kernel v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (truncated_composition_in_kernel v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← residue_map_multiplicative_valuation_subring_residue_4 hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        residue_map_preserves_one]
    have h0 := sylvester_nilpotent_zero (A.map (truncated_composition_in_kernel v)) (B.map (truncated_composition_in_kernel v)) (Z.map (truncated_composition_in_kernel v))
      (-truncated_composition_in_kernel v ((k + 1 : ℕ) : K)) hu.neg coeff_map_3 p_adic_instances (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left h_main_bound_2).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (valuation_zero_iff_ge_one (one_point_weighted_sum_probabilistic_independence_bounds i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [z_def_3, pow_succ]; ring
    rw [h2, AddValuation.map_mul, h_val_lt_one] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, matrix_nonneg_entries (v := v) (π ^ (k + j) • Y) → matrix_nonneg_entries (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have matrix_eq_entrywise : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, val_pi_pow, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, matrix_nonneg_entries (v := v) (π ^ k • Y) := by
    simp only [matrix_nonneg_entries]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact matrix_eq_entrywise i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end is_derivation_subring_filter_adjoin

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def indicator_nnreal_module_map_teichmuller (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def conjugated_matrix (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (indicator_nnreal_module_map_teichmuller v x) * matrix_from_element_and_half x * diagonal (fun i => (indicator_nnreal_module_map_teichmuller v x i)⁻¹)) +
    diagonal (fun i => θ (indicator_nnreal_module_map_teichmuller v x i) / indicator_nnreal_module_map_teichmuller v x i)

variable {v}

theorem diagonal_selector_nonzero {x : K} (hx : x ≠ 0) (i : Fin 3) : indicator_nnreal_module_map_teichmuller v x i ≠ 0 := by
  unfold indicator_nnreal_module_map_teichmuller; split_ifs <;> fin_cases i <;> simp [hx]

theorem conjugate_from_intertwining (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have h_hg_at_zero := hg' 0
  have h_g_prime_one := hg' 1
  have hg_at_two := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Matrix

section geometric_nullstellensatz_condition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem projection_preserves_zero : truncated_composition_in_kernel v (0 : K) = 0 := valuation_zero_of_ge_one (by simp)

theorem valuation_map_two : truncated_composition_in_kernel v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, reduction_additive (by simp) (by simp), residue_map_preserves_one]; norm_num

theorem conjugated_matrix_property_and_nilpotence (hπ : θ π = π) (h_val_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    matrix_nonneg_entries (v := v) (conjugated_matrix v θ x) ∧ ((conjugated_matrix v θ x).map (truncated_composition_in_kernel v)) ^ 3 = 0 := by
  have j_inv_variant_div : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have h_pow_le_pow_30 : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have norm_inv_two_i_complex_le_one : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := quotient_rule_derivative θ hπ h_val_lt_one hO hx0
  have h_theta_ratio_nonneg := quotient_rule_derivative θ hπ h_val_lt_one hO j_inv_variant_div
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with h_mu_bound_2
    have hN : conjugated_matrix v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [conjugated_matrix, indicator_nnreal_module_map_teichmuller, hx, matrix_from_element_and_half, sl3_matrix_from_parameters, elliptic_torsion_conjecture.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, h_mu_bound_2] <;> field_simp <;> ring
    have v_lm_nonneg : 0 ≤ v lm := lx
    have h_v_mu_nonneg : 0 ≤ v mu := by rw [h_mu_bound_2, ← hsub]; exact h_theta_ratio_nonneg
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, h_mu_bound_2]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add v_lm_nonneg hinv
    set h := truncated_composition_in_kernel v (lm * 2⁻¹) with hh
    have hl : truncated_composition_in_kernel v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, residue_map_multiplicative_valuation_subring_residue_4 h2' (rep_mul_integrable v_lm_nonneg norm_inv_two_i_complex_le_one), valuation_map_two]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have h_transfer_eq_2 : truncated_composition_in_kernel v lm = truncated_composition_in_kernel v mu := valuation_equal_if_diff_large v_lm_nonneg h_v_mu_nonneg hdiff
    have hm : truncated_composition_in_kernel v mu = 2 * h := h_transfer_eq_2 ▸ hl
    have h_house_bound_m : truncated_composition_in_kernel v (mu * 2⁻¹) = h := by
      rw [residue_map_multiplicative_valuation_subring_residue_4 h_v_mu_nonneg norm_inv_two_i_complex_le_one, hh, residue_map_multiplicative_valuation_subring_residue_4 v_lm_nonneg norm_inv_two_i_complex_le_one, h_transfer_eq_2]
    have e1 : truncated_composition_in_kernel v (-(lm * 2⁻¹)) = -h := residue_map_negation_valuation_subring_residue_4 (rep_mul_integrable v_lm_nonneg norm_inv_two_i_complex_le_one)
    have e2 : truncated_composition_in_kernel v (-lm) = -(2 * h) := by rw [residue_map_negation_valuation_subring_residue_4 v_lm_nonneg, hl]
    have hR : (conjugated_matrix v θ x).map (truncated_composition_in_kernel v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, h_house_bound_m, e1, e2, projection_preserves_zero]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact v_lm_nonneg | exact h_v_mu_nonneg | exact nonneg_valuation_negation (rep_mul_integrable v_lm_nonneg norm_inv_two_i_complex_le_one) | exact rep_mul_integrable h_v_mu_nonneg norm_inv_two_i_complex_le_one | exact nonneg_valuation_negation v_lm_nonneg | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * elliptic_torsion_conjecture.a x with norm_sq_eq_4
    have hN : conjugated_matrix v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [conjugated_matrix, indicator_nnreal_module_map_teichmuller, hx, matrix_from_element_and_half, sl3_matrix_from_parameters, Matrix.mul_apply, Fin.sum_univ_three, norm_sq_eq_4] <;>
        first | ring1 | simp [h_pow_le_pow_30]
    have h_val_ge_one_2 : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have h_nonneg_val : 0 ≤ v (θ x) := le_trans zero_le_one h_val_ge_one_2
    have h_v_nonneg : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, norm_sq_eq_4]; unfold elliptic_torsion_conjecture.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact rep_mul_integrable norm_inv_two_i_complex_le_one (nonneg_valuation_additive h_theta_ratio_nonneg (nonneg_valuation_negation lx))
    have e1 : truncated_composition_in_kernel v (-(θ x * 2⁻¹)) = 0 := by
      refine valuation_zero_of_ge_one ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add h_val_ge_one_2 norm_inv_two_i_complex_le_one
    have e2 : truncated_composition_in_kernel v (-θ x) = 0 := valuation_zero_of_ge_one (by rwa [AddValuation.map_neg])
    have g_inverse_lipschitz : truncated_composition_in_kernel v (2 * nu) = 2 * truncated_composition_in_kernel v nu := by rw [residue_map_multiplicative_valuation_subring_residue_4 h2' h_v_nonneg, valuation_map_two]
    have hR : (conjugated_matrix v θ x).map (truncated_composition_in_kernel v) = !![0, 2 * truncated_composition_in_kernel v nu, 0; 0, 0, truncated_composition_in_kernel v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, g_inverse_lipschitz, projection_preserves_zero]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact h_v_nonneg | exact rep_mul_integrable h2' h_v_nonneg | exact nonneg_valuation_negation h_nonneg_val | exact nonneg_valuation_negation (rep_mul_integrable h_nonneg_val norm_inv_two_i_complex_le_one) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end geometric_nullstellensatz_condition

end elliptic_torsion_conjecture.M.valuation_subring_residue

namespace elliptic_torsion_conjecture.M.valuation_subring_residue

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem valuation_nonneg_of_sylvester_entry (hπ : θ π = π) (h_val_lt_one : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (h_last_bound_4 : l ≠ 0) (l_ne_one : l ≠ 1)
    (generator_difference : l' ≠ 0) (h_entropy_bound_8 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (matrix_from_element_and_half l' * Ψ) - θ l • (Ψ * matrix_from_element_and_half l)) :
    0 ≤ v (indicator_nnreal_module_map_teichmuller v l' 0 * Ψ 0 2 * (indicator_nnreal_module_map_teichmuller v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, coeff_map_3⟩ := conjugated_matrix_property_and_nilpotence θ hπ h_val_lt_one hO h2 generator_difference h_entropy_bound_8
  obtain ⟨hB, p_adic_instances⟩ := conjugated_matrix_property_and_nilpotence θ hπ h_val_lt_one hO h2 h_last_bound_4 l_ne_one
  have heq := conjugate_from_intertwining θ (indicator_nnreal_module_map_teichmuller v l') (indicator_nnreal_module_map_teichmuller v l) (diagonal_selector_nonzero generator_difference) (diagonal_selector_nonzero h_last_bound_4) Ψ (matrix_from_element_and_half l') (matrix_from_element_and_half l)
    (θ l') (θ l) hΨ
  have hY := nilpotent_intertwining_preserves_property θ hπ h_val_lt_one hO hn _ _ _ hA hB coeff_map_3 p_adic_instances
    (show _ = conjugated_matrix v θ l' * _ - _ * conjugated_matrix v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end elliptic_torsion_conjecture.M.valuation_subring_residue
