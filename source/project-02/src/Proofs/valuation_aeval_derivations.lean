import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.cone_valuation_extension

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms

namespace cone_derivation_valuation_result

variable {K : Type} [Field K] [CharZero K]

theorem fin_succ_equiv_rename_succ_valuation_aeval_algebraic_independence {R : Type} [CommRing R] {m : ℕ} (c : MvPolynomial (Fin m) R) :
    finSuccEquiv R m (rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_apply]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, map_mul]

theorem mv_poly_decompose_const_and_var0 {R : Type} [CommRing R] {m : ℕ} (P : MvPolynomial (Fin (m + 1)) R) :
    ∃ r, P = rename Fin.succ ((finSuccEquiv R m P).coeff 0) + X 0 * r := by
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := finSuccEquiv R m P)
  refine ⟨(finSuccEquiv R m).symm q, ?_⟩
  apply (finSuccEquiv R m).injective
  rw [map_add, map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, fin_succ_equiv_rename_succ_valuation_aeval_algebraic_independence]
  linear_combination hq

theorem not_div_X0_implies_nonzero_coeff0 {R : Type} [CommRing R] {m : ℕ} (c : MvPolynomial (Fin (m + 1)) R)
    (h : ¬ X 0 ∣ c) : (finSuccEquiv R m c).coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  apply h
  refine ⟨(finSuccEquiv R m).symm q, (finSuccEquiv R m).injective ?_⟩
  rw [map_mul, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply, hq]

omit [CharZero K] in
theorem aeval_fin_bot_in_adjoin {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {ι : Type}
    (z : ι → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hz : ∀ i, z i ∈ O)
    (r : MvPolynomial ι R) : aeval z r ∈ O := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hR a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit [CharZero K] in
theorem valuation_aeval_eq_one_valuation_aeval_algebraic_independence {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {m : ℕ}
    (π : K) (w : Fin m → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hπ : O.valuation π < 1)
    (pi_in_ring : π ∈ O) (h_w_bound : ∀ i, w i ∈ O)
    (hw : ∀ c : MvPolynomial (Fin m) R, c ≠ 0 → O.valuation (aeval w c) = 1)
    (P : MvPolynomial (Fin (m + 1)) R) (hP : (finSuccEquiv R m P).coeff 0 ≠ 0) :
    O.valuation (aeval (Fin.cons π w : Fin (m + 1) → K) P) = 1 := by
  have h_xj_in_o : ∀ i, (Fin.cons π w : Fin (m + 1) → K) i ∈ O := fun i =>
    Fin.cases (motive := fun i => (Fin.cons π w : Fin (m + 1) → K) i ∈ O)
      (by simpa using pi_in_ring) (fun j => by simpa using h_w_bound j) i
  obtain ⟨r, hr⟩ := mv_poly_decompose_const_and_var0 P
  have h_inv_two_real_le_one := aeval_fin_bot_in_adjoin O _ hR h_xj_in_o r
  have hcomp : (Fin.cons π w : Fin (m + 1) → K) ∘ Fin.succ = w :=
    funext fun i => Fin.cons_succ _ _ _
  have h1 := hw _ hP
  rw [hr, map_add, map_mul, aeval_rename, hcomp, aeval_X, Fin.cons_zero,
    Valuation.map_add_eq_of_lt_left, h1]
  rw [h1, map_mul]
  calc O.valuation π * O.valuation (aeval (Fin.cons π w : Fin (m + 1) → K) r)
      ≤ O.valuation π := mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr h_inv_two_real_le_one)
    _ < 1 := hπ

theorem algebraic_independent_cons (O : ValuationSubring K) {m : ℕ} (π : K) (w : Fin m → K)
    (hq : ∀ a : ℚ, algebraMap ℚ K a ∈ O) (pi_ne_zero_2 : π ≠ 0) (hπ : O.valuation π < 1) (pi_in_ring : π ∈ O)
    (h_w_bound : ∀ i, w i ∈ O)
    (hw : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval w P) = 1) :
    AlgebraicIndependent ℚ (Fin.cons π w : Fin (m + 1) → K) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra kernel_nonzero
  have hp : finSuccEquiv ℚ m P ≠ 0 := fun h => kernel_nonzero ((finSuccEquiv ℚ m).injective (by
    rw [h, map_zero]))
  obtain ⟨q, hpq, hq'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp 0
  simp only [map_zero, sub_zero] at hpq hq'
  have hP' : P = X 0 ^ Polynomial.rootMultiplicity 0 (finSuccEquiv ℚ m P) *
      (finSuccEquiv ℚ m).symm q := by
    apply (finSuccEquiv ℚ m).injective
    rw [map_mul, map_pow, finSuccEquiv_X_zero, AlgEquiv.apply_symm_apply]
    exact hpq
  have hu := valuation_aeval_eq_one_valuation_aeval_algebraic_independence (R := ℚ) O π w hq hπ pi_in_ring h_w_bound hw ((finSuccEquiv ℚ m).symm q)
    (by rw [AlgEquiv.apply_symm_apply]; exact fun h => hq' (Polynomial.X_dvd_iff.mpr h))
  rw [hP', map_mul, map_pow, aeval_X, Fin.cons_zero] at hP
  rcases mul_eq_zero.mp hP with h | h
  · exact pi_ne_zero_2 (pow_eq_zero_iff'.mp h).1
  · rw [h, map_zero] at hu
    exact zero_ne_one hu

theorem h_vanishes_on_U (h_valuation_framework : derivation_valuation_transfer_lift_preservation_main_theorems) (h_d_mul_d_inv : derivation_logarithmic_matrix.existence_dual_derivations) {m : ℕ}
    (τ : Fin (m + 1) → K) (hb : IsTranscendenceBasis ℚ τ) (O : ValuationSubring K)
    (gauss_valuation_on_polynomials : n_residue_valuation_subring (m + 1) O) (π : K) (pi_ne_zero_2 : π ≠ 0) (hπ : O.valuation π < 1)
    (h_val_lt_one_div : ∀ x, O.valuation x < 1 → x / π ∈ O) :
    (∃ (E : Fin (m + 1) → Derivation ℚ K K) (u : Fin (m + 1) → K), log_sum_over_places E u = 1 ∧
      ∀ j x, E j x / x ∈ O) ∧
    ∃ (E : Fin (m + 1) → Derivation ℚ K K) (u : Fin (m + 1) → K), log_sum_over_places E u = 1 ∧
      (∀ i, O.valuation (u i) = 1) ∧ ∀ j, ∀ x ∈ O, E j x ∈ O := by
  obtain ⟨hq, -, w, h_w_bound, hw⟩ := gauss_valuation_on_polynomials
  have pi_in_ring : π ∈ O := (O.valuation_le_one_iff π).mp hπ.le
  set z : Fin (m + 1) → K := Fin.cons π w with hz
  have h_xj_in_o : ∀ i, z i ∈ O := fun i =>
    Fin.cases (motive := fun i => z i ∈ O) (by simpa [hz] using pi_in_ring)
      (fun j => by simpa [hz] using h_w_bound j) i
  have hind : AlgebraicIndependent ℚ z := algebraic_independent_cons O π w hq pi_ne_zero_2 hπ pi_in_ring h_w_bound hw
  have hbasis : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hb.lift_cardinalMk_eq_trdeg.symm.le
  have : Algebra.IsIntegral ℚ (⊥ : IntermediateField ℚ K) := Algebra.IsIntegral.of_finite ℚ _
  have dual_tangent_schmidt : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) z :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).mp hbasis
  obtain ⟨D', -, h_matrix_identity_2⟩ := h_d_mul_d_inv K ⊥ (Fin (m + 1)) z dual_tangent_schmidt
  have morphism_evaluation_at_points : ∀ a : ℤ, algebraMap ℤ K a ∈ O := fun a => by
    rw [eq_intCast]; exact intCast_mem O a
  have aeval_eq_3 : ∀ c : MvPolynomial (Fin m) ℤ, c ≠ 0 → O.valuation (aeval w c) = 1 := fun c hc => by
    have h := hw (map (algebraMap ℤ ℚ) c) (fun h => hc (map_injective _
      (algebraMap ℤ ℚ).injective_int (by rw [h, map_zero])))
    rwa [aeval_map_algebraMap] at h
  have h_second_10 : uniformly_small_element_all O z 0 := fun h =>
    ⟨⟨fun a => by have h' := hq a; rwa [eq_ratCast] at h', h_xj_in_o⟩, by simpa [hz] using hπ,
      fun c _ hc => valuation_aeval_eq_one_valuation_aeval_algebraic_independence (R := ℤ) O π w morphism_evaluation_at_points hπ pi_in_ring h_w_bound aeval_eq_3 c (not_div_X0_implies_nonzero_coeff0 c hc)⟩
  have nonvanishing_log_representation := h_valuation_framework K O (m + 1) z D' 0 hbasis h_matrix_identity_2 h_second_10
  have norm_nonneg_z : ∀ i, z i ≠ 0 := by
    intro i
    refine Fin.cases (motive := fun i => z i ≠ 0) ?_ (fun j => ?_) i
    · simpa [hz] using pi_ne_zero_2
    · have kernel_nonzero : (X j : MvPolynomial (Fin m) ℚ) ≠ 0 := X_ne_zero j
      have h := hw _ kernel_nonzero
      rw [aeval_X] at h
      intro h0
      rw [hz, Fin.cons_succ] at h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
  have h_u0_le_u : ∀ i, O.valuation (1 + z i) = 1 := by
    intro i
    refine Fin.cases (motive := fun i => O.valuation (1 + z i) = 1) ?_ (fun j => ?_) i
    · rw [hz, Fin.cons_zero, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
    · have kernel_nonzero : (X j + 1 : MvPolynomial (Fin m) ℚ) ≠ 0 := fun h => by
        simpa using congrArg (MvPolynomial.eval (0 : Fin m → ℚ)) h
      have h := hw _ kernel_nonzero
      rw [map_add, aeval_X, map_one] at h
      rw [hz, Fin.cons_succ, add_comm]
      exact h
  have hD0 : ∀ y, O.valuation y = 1 → D' 0 y ∈ O := by
    intro y hy
    have hy0 : y ≠ 0 := fun h => by rw [h, map_zero] at hy; exact zero_ne_one hy
    have h2 := h_val_lt_one_div _ ((nonvanishing_log_representation y).1.2 trivial hy)
    have e : (z 0 • D' 0) y / y / π * y = D' 0 y := by
      rw [Derivation.smul_apply, smul_eq_mul]
      simp only [hz, Fin.cons_zero]
      field_simp
    rw [← e]
    exact mul_mem h2 ((O.valuation_le_one_iff y).mp hy.le)
  have h_eval_in_a_3 : ∀ j, ∀ x ∈ O, D' j x ∈ O := by
    intro j x hx
    by_cases hj : j = 0
    · subst hj
      by_cases hxu : O.valuation x = 1
      · exact hD0 x hxu
      · have hlt : O.valuation x < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff x).mpr hx) hxu
        have h1 : O.valuation (1 + x) = 1 := by
          rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
        have h2 := hD0 _ h1
        rwa [map_add, Derivation.map_one_eq_zero, zero_add] at h2
    · by_cases hx0 : x = 0
      · rw [hx0, map_zero]; exact zero_mem O
      · have h := ((nonvanishing_log_representation x).2 j hj).1
        rw [O.valuation_le_one_iff] at h
        rw [← div_mul_cancel₀ (D' j x) hx0]
        exact mul_mem h hx
  refine ⟨⟨fun j => z j • D' j, z, ?_, fun j x => ?_⟩,
    ⟨fun j => (1 + z j) • D' j, fun i => 1 + z i, ?_, h_u0_le_u, fun j x hx => ?_⟩⟩
  · unfold log_sum_over_places
    have e : (Matrix.of fun a i => (z a • D' a) (z i) / z i) = 1 := by
      ext a i
      simp only [Matrix.of_apply, Derivation.smul_apply, smul_eq_mul, h_matrix_identity_2, Matrix.one_apply]
      split_ifs with h
      · subst h; rw [mul_one, div_self (norm_nonneg_z a)]
      · rw [mul_zero, zero_div]
    rw [e, Matrix.det_one]
  · by_cases hj : j = 0
    · subst hj
      exact (O.valuation_le_one_iff _).mp (nonvanishing_log_representation x).1.1
    · have h := (O.valuation_le_one_iff _).mp ((nonvanishing_log_representation x).2 j hj).1
      simp only [Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
      exact mul_mem (h_xj_in_o j) h
  · unfold log_sum_over_places
    have e : (Matrix.of fun a i => ((1 + z a) • D' a) (1 + z i) / (1 + z i)) = 1 := by
      ext a i
      simp only [Matrix.of_apply, Derivation.smul_apply, smul_eq_mul, map_add,
        Derivation.map_one_eq_zero, zero_add, h_matrix_identity_2, Matrix.one_apply]
      split_ifs with h
      · subst h
        have h0 : (1 + z a) ≠ 0 := fun h0 => by
          have := h_u0_le_u a; rw [h0, map_zero] at this; exact zero_ne_one this
        rw [mul_one, div_self h0]
      · rw [mul_zero, zero_div]
    rw [e, Matrix.det_one]
  · simp only [Derivation.smul_apply, smul_eq_mul]
    exact mul_mem (add_mem (one_mem O) (h_xj_in_o j)) (h_eval_in_a_3 j x hx)

end cone_derivation_valuation_result

theorem cone_derivation_valuation_result : implies_derivation_valuation := by
  intro h_valuation_framework h_d_mul_d_inv hU n
  cases n with
  | zero =>
    intro X O _
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, ?_, fun j => j.elim0⟩,
      ⟨fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0, fun j => j.elim0⟩⟩ <;>
    · unfold log_sum_over_places; exact Matrix.det_isEmpty
  | succ m =>
    intro X O gauss_valuation_on_polynomials
    obtain ⟨π, pi_ne_zero_2, hπ, h_val_lt_one_div⟩ := hU (m + 1) X O gauss_valuation_on_polynomials
    exact cone_derivation_valuation_result.h_vanishes_on_U h_valuation_framework h_d_mul_d_inv X.τ X.basis O gauss_valuation_on_polynomials π pi_ne_zero_2 hπ h_val_lt_one_div

end bounded_height_framework.height_bound_conjectures_2.Cone
