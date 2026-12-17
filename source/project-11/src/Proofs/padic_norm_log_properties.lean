import Proofs.diophantine_elimination
import Proofs.nonarchimedean_det_bound

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.padic_norm_log_properties
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy NumberField Matrix

theorem log_padic_norm_formula_padic_norm_log_properties (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    Real.log ((padicNorm (q : ℕ) x : ℚ) : ℝ) =
        -(padicValRat (q : ℕ) x : ℝ) * Real.log ((q : ℕ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero hx, Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow]
  push_cast
  ring

theorem log_prime_positive_hensel_lift_main_2 (q : Nat.Primes) : 0 < Real.log ((q : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast q.2.one_lt)

theorem padic_norm_positive (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    (0 : ℝ) < ((padicNorm (q : ℕ) x : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero hx]
  push_cast
  exact zpow_pos (by exact_mod_cast q.2.pos) _

theorem padic_norm_eq_one_iff_val_zero (q : Nat.Primes) {x : ℚ} (hx : x ≠ 0) :
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) = 1 ↔ padicValRat (q : ℕ) x = 0 := by
  constructor
  · intro h
    have h1 := log_padic_norm_formula_padic_norm_log_properties q hx
    rw [h, Real.log_one] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact_mod_cast neg_eq_zero.mp h2
    · exact absurd h2 (log_prime_positive_hensel_lift_main_2 q).ne'
  · intro h
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    rw [padicNorm.eq_zpow_of_nonzero hx, h]
    simp

theorem padic_norm_le_one_of_nonneg_val_valuation_properties_2 (q : Nat.Primes) {x : ℚ} (hx : 0 ≤ padicValRat (q : ℕ) x) :
    padicNorm (q : ℕ) x ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  rw [padicNorm.eq_zpow_of_nonzero h0]
  exact zpow_le_one_of_nonpos₀ (by exact_mod_cast q.2.one_lt.le) (neg_nonpos.mpr hx)

theorem padic_norm_mul_prime_bound (q : Nat.Primes) {c : ℚ}
    (h : 0 ≤ padicValRat (q : ℕ) ((q : ℕ) * c)) :
    padicNorm (q : ℕ) c ≤ (q : ℕ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 := padic_norm_le_one_of_nonneg_val_valuation_properties_2 q h
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime] at h1
  have hq : (0 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.pos
  rwa [inv_mul_le_iff₀ hq, mul_one] at h1

theorem finite_primes_nonzero_val (x : ℚ) : {q : Nat.Primes | padicValRat (q : ℕ) x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact Set.finite_empty.subset fun q hq => hq (by simp)
  refine ((x.num.natAbs * x.den).primeFactors.finite_toSet.preimage
      Subtype.val_injective.injOn).subset ?_
  intro q hq
  refine Nat.mem_primeFactors.mpr ⟨q.2, ?_,
      mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) x.den_nz⟩
  by_contra hd
  apply hq
  have h1 : ¬ (q : ℕ) ∣ x.num.natAbs := fun h => hd (dvd_mul_of_dvd_left h _)
  have h2 : ¬ (q : ℕ) ∣ x.den := fun h => hd (dvd_mul_of_dvd_right h _)
  simp [padicValRat, padicValInt, padicValNat.eq_zero_of_not_dvd h1,
      padicValNat.eq_zero_of_not_dvd h2]

theorem log_factorial_le_quadratic (s : ℕ) : Real.log (s.factorial : ℝ) ≤ (s : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have h1 : (s.factorial : ℝ) ≤ (s : ℝ) ^ s := by exact_mod_cast Nat.factorial_le_pow s
  have hpos : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  calc Real.log s.factorial ≤ Real.log ((s : ℝ) ^ s) := Real.log_le_log hpos h1
    _ = s * Real.log s := Real.log_pow _ _
    _ ≤ s * (s - 1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs') hs'.le
    _ ≤ (s : ℝ) ^ 2 := by nlinarith

theorem det_bound_by_factorial {s : ℕ} (N : Matrix (Fin s) (Fin s) ℚ) (h : ∀ a k, |N a k| ≤ 1) :
    |N.det| ≤ s.factorial := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (x := (1 : ℚ)) fun a k => by simpa using h a k
  simpa using this

theorem det_column_ratio_identity {s : ℕ} {Φ : Type} (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ)
    (I : Fin s → Φ) :
    C.det * matrix_det_of_places (fun i a => V a i / f i) I =
        (Matrix.of fun a k => (C * V) a (I k) / f (I k)).det := by
  rw [matrix_det_of_places, ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

theorem product_formula_log_padic_norm_log_properties (g : InfinitePlace ℚ → ℚ) :
    ∑ v : InfinitePlace ℚ, (v.mult : ℝ) * Real.log (v (g v)) =
        Real.log |((g default : ℚ) : ℝ)| := by
  rw [Fintype.sum_unique]
  have h : (default : InfinitePlace ℚ).mult = 1 := by
    rw [InfinitePlace.mult, ite_eq_left]
    rw [Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace]
    exact Rat.isReal_infinitePlace
  rw [h, Rat.infinitePlace_apply]
  simp

theorem finite_support_log_sum (e : FinitePlace ℚ ≃ Nat.Primes) (F : FinitePlace ℚ → ℝ) (o : Nat.Primes → ℝ)
    (S : Finset Nat.Primes) (h : ∀ q, F (e.symm q) = o q * Real.log ((q : ℕ) : ℝ))
    (hS : ∀ q ∉ S, o q = 0) :
    ∑ᶠ w, F w = ∑ q ∈ S, o q * Real.log ((q : ℕ) : ℝ) := by
  rw [← finsum_comp_equiv e.symm]
  simp only [h]
  apply finsum_eq_sum_of_support_subset
  intro q hq
  by_contra q_in_set
  exact hq (by simp [hS q q_in_set])

theorem padic_val_det_ratio_bound {s : ℕ} {Φ : Type} (f : Φ → ℚ) (V : Matrix (Fin s) Φ ℚ)
    (C : Matrix (Fin s) (Fin s) ℚ) (I : Fin s → Φ) (q : Nat.Primes) (w : FinitePlace ℚ)
    (hw : ∀ x, w x = ((padicNorm (q : ℕ) x : ℚ) : ℝ)) (hf : ∀ i, f i ≠ 0)
    (hC : ∀ a, witt_vector_height_assembly.hensel_lift_transcendence.padic_valuation_condition (q : ℕ) f ((C * V) a)) :
    w (C.det * matrix_det_of_places (fun i a => V a i / f i) I) ≤ if ∃ k,
        w (f (I k)) ≠ 1 then ((q : ℕ) : ℝ) else 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hw' : ∀ x, w.1 x = ((padicNorm (q : ℕ) x : ℚ) : ℝ) := hw
  choose c cq_ne_zero hc using hC
  have hna : IsNonarchimedean w.1 := fun x y => by
    rw [hw', hw', hw']
    have h := padicNorm.nonarchimedean (p := (q : ℕ)) (q := x) (r := y)
    calc ((padicNorm (q : ℕ) (x + y) : ℚ) : ℝ) ≤
          ((max (padicNorm (q : ℕ) x) (padicNorm (q : ℕ) y) : ℚ) : ℝ) := by
          exact_mod_cast h
      _ = _ := Rat.cast_max _ _
  let g : Fin s → ℚ := fun k => (padicValRat (q : ℕ) (f (I k)) : ℚ)
  let A : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (C * V) a (I k) / f (I k) - c a * g k
  have hsplit : (Matrix.of fun a k => (C * V) a (I k) / f (I k)) = A + vecMulVec c g := by
    ext a k
    simp [A, vecMulVec_apply]
  have hA : ∀ a k, w.1 (A a k) ≤ 1 := fun a k => by
    rw [hw']
    exact_mod_cast padic_norm_le_one_of_nonneg_val_valuation_properties_2 q (hc a (I k))
  have hcb : ∀ a, w.1 (c a) ≤ ((q : ℕ) : ℝ) := fun a => by
    rw [hw']
    exact_mod_cast padic_norm_mul_prime_bound q (cq_ne_zero a)
  have hgb : ∀ k, w.1 (g k) ≤ 1 := fun k => by
    rw [hw']
    exact_mod_cast padicNorm.of_int (p := (q : ℕ)) (padicValRat (q : ℕ) (f (I k)))
  rw [det_column_ratio_identity, hsplit]
  by_cases hε : ∃ k, w (f (I k)) ≠ 1
  · rw [ite_eq_left hε]
    refine seminorm_approximation_pairings.weighted_family.witt_vector_namespace_exists_transcendence_basis_derivations_3 ℚ w.1 s A c g _ hna
        (by exact_mod_cast q.2.one_lt.le) hA fun a k => ?_
    rw [map_mul]
    calc w.1 (c a) * w.1 (g k) ≤ ((q : ℕ) : ℝ) * 1 :=
          mul_le_mul (hcb a) (hgb k) (w.1.nonneg _) (by positivity)
      _ = _ := mul_one _
  · rw [ite_eq_right hε]
    have hg0 : ∀ k, g k = 0 := fun k => by
      have h1 : w (f (I k)) = 1 := by
        by_contra h2
        exact hε ⟨k, h2⟩
      rw [hw] at h1
      simp [g, (padic_norm_eq_one_iff_val_zero q (hf _)).mp h1]
    refine seminorm_approximation_pairings.weighted_family.witt_vector_namespace_exists_transcendence_basis_derivations_3 ℚ w.1 s A c g 1 hna le_rfl hA fun a k => ?_
    simp [hg0]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.padic_norm_log_properties

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy NumberField Matrix minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.padic_norm_log_properties

theorem main_theorem_13 : padic_norm_log_properties := by
  rintro ⟨e, he⟩ s Φ _ f V W hf hW
  classical
  simp only [bounded_by_V, not_forall, not_le, exists_prop] at hW
  obtain ⟨aI, vanishing_ideal_sum, ha, hb, hsum⟩ := hW
  have complex_sign_to_zmod2 : ∀ (q : Nat.Primes) (x : ℚ), (e.symm q) x = ((padicNorm (q : ℕ) x : ℚ) : ℝ) :=
      fun q x => by
    rw [(he _).2, Equiv.apply_symm_apply]
    rfl
  have hnorm : ∀ q : Nat.Primes,
      ((Ideal.absNorm (e.symm q).maximalIdeal.asIdeal : ℕ) : ℝ) = ((q : ℕ) : ℝ) := fun q => by
    rw [(he _).1, Equiv.apply_symm_apply]
  set μ : Φ → Fin s → ℚ := fun i a => V a i / f i
  let o : Nat.Primes → ℝ := fun q => -(padicValRat (q : ℕ) (matrix_det_of_places μ (vanishing_ideal_sum (e.symm q))) : ℝ) -
    if ∃ k, (e.symm q) (f (vanishing_ideal_sum (e.symm q) k)) ≠ 1 then 1 else 0
  have hfin : (Function.support o).Finite := by
    refine ((Set.finite_iUnion fun I : Fin s → Φ => finite_primes_nonzero_val (matrix_det_of_places μ I)).union
      (Set.finite_iUnion fun φ : Φ => finite_primes_nonzero_val (f φ))).subset ?_
    intro q hq
    rw [Function.mem_support] at hq
    by_cases h1 : padicValRat (q : ℕ) (matrix_det_of_places μ (vanishing_ideal_sum (e.symm q))) = 0
    · right
      have hε : ∃ k, (e.symm q) (f (vanishing_ideal_sum (e.symm q) k)) ≠ 1 := by
        by_contra hn
        exact hq (by simp only [o, h1, ite_eq_right hn]; simp)
      obtain ⟨k, hk⟩ := hε
      refine Set.mem_iUnion.mpr ⟨vanishing_ideal_sum (e.symm q) k, ?_⟩
      intro h0
      exact hk ((complex_sign_to_zmod2 q _).trans ((padic_norm_eq_one_iff_val_zero q (hf _)).mpr h0))
    · left
      exact Set.mem_iUnion.mpr ⟨vanishing_ideal_sum (e.symm q), h1⟩
  set S := hfin.toFinset with hS
  have hSo : ∀ q ∉ S, o q = 0 := fun q hq => by
    rw [hS, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hq
    exact hq
  simp only [bounded_height_framework.V.weighted_log_height] at hsum
  rw [product_formula_log_padic_norm_log_properties, finite_support_log_sum e _ o S ?log_height_bound hSo] at hsum
  case log_height_bound =>
    intro q
    rw [complex_sign_to_zmod2 q (matrix_det_of_places μ _), log_padic_norm_formula_padic_norm_log_properties q (hb _), hnorm q]
    simp only [o]
    split_ifs <;> ring
  refine ⟨S, o, Real.log |((matrix_det_of_places μ (aI default) : ℚ) : ℝ)| - Real.log s.factorial, hSo, ?_,
    fun C det_bound_divisibility => ⟨fun q hL => ?_, fun spectrum_map_comp => ?_⟩⟩
  · have := log_factorial_le_quadratic s
    linarith
  · have h := padic_val_det_ratio_bound f V C (vanishing_ideal_sum (e.symm q)) q (e.symm q) (complex_sign_to_zmod2 q) hf hL
    have hdm : C.det * matrix_det_of_places μ (vanishing_ideal_sum (e.symm q)) ≠ 0 := mul_ne_zero det_bound_divisibility (hb _)
    rw [complex_sign_to_zmod2 q (C.det * _)] at h
    have hl := padic_norm_log_properties.log_prime_positive_hensel_lift_main_2 q
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have boolean_component_weight := padicValRat.mul (p := (q : ℕ)) det_bound_divisibility (hb (e.symm q))
    simp only [o]
    split_ifs at h ⊢ with hε
    · have h1 := Real.log_le_log (padic_norm_positive q hdm) h
      rw [log_padic_norm_formula_padic_norm_log_properties q hdm, boolean_component_weight] at h1
      push_cast at h1
      have h2 : (-((padicValRat (q : ℕ) C.det : ℝ) +
          (padicValRat (q : ℕ) (matrix_det_of_places μ (vanishing_ideal_sum (e.symm q))) : ℝ))) *
          Real.log ((q : ℕ) : ℝ) ≤ 1 * Real.log ((q : ℕ) : ℝ) := by linarith
      have := le_of_mul_le_mul_right h2 hl
      linarith
    · have h1 := Real.log_le_log (padic_norm_positive q hdm) h
      rw [log_padic_norm_formula_padic_norm_log_properties q hdm, boolean_component_weight, Real.log_one] at h1
      push_cast at h1
      have h2 : (-((padicValRat (q : ℕ) C.det : ℝ) +
          (padicValRat (q : ℕ) (matrix_det_of_places μ (vanishing_ideal_sum (e.symm q))) : ℝ))) *
          Real.log ((q : ℕ) : ℝ) ≤ 0 * Real.log ((q : ℕ) : ℝ) := by linarith
      have := le_of_mul_le_mul_right h2 hl
      linarith
  · have h := det_bound_by_factorial (Matrix.of fun a k =>
        (C * V) a (aI default k) / f (aI default k))
      fun x k => by simpa using spectrum_map_comp x (aI default k)
    rw [← det_column_ratio_identity] at h
    have hh : |(C.det : ℝ)| * |((matrix_det_of_places μ (aI default) : ℚ) : ℝ)| ≤ (s.factorial : ℝ) := by
      rw [← abs_mul]
      exact_mod_cast h
    have hp1 : 0 < |(C.det : ℝ)| := abs_pos.mpr (by exact_mod_cast det_bound_divisibility)
    have hp2 : 0 < |((matrix_det_of_places μ (aI default) : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast ha default)
    have := Real.log_le_log (mul_pos hp1 hp2) hh
    rw [Real.log_mul hp1.ne' hp2.ne'] at this
    linarith

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
