import Proofs.fast_growing_iterate_bounds
import Proofs.poly_coefficient_norms
import Proofs.monomial_adjoin_degree
import Proofs.trace_valuation_adjoin
import Proofs.algebraic_independence_inversion
import Proofs.transcendence_valuation_subring

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

namespace main_theorem_26

variable {K : Type} [Field K] [CharZero K]

theorem sum_derivations_apply_cone_valuation_derivations {ι : Type} (s : Finset ι) (f : ι → Derivation ℚ K K) (x : K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  have h := map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) f s
  simp only [Derivation.coeFnAddMonoidHom_apply] at h
  rw [h, Finset.sum_apply]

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
theorem aeval_t_in_adjoin_t {R : Type} [CommRing R] [Algebra R K] (O : ValuationSubring K) {ι : Type}
    (z : ι → K) (hR : ∀ a : R, algebraMap R K a ∈ O) (hz : ∀ i, z i ∈ O)
    (r : MvPolynomial ι R) : aeval z r ∈ O := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hR a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz i)

omit [CharZero K] in
theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra (O : ValuationSubring K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ a i, M a i ∈ O) : M.det ∈ O := by
  have e := RingHom.map_det O.subtype (Matrix.of fun a i => (⟨M a i, h a i⟩ : O))
  have e' : O.subtype.mapMatrix (Matrix.of fun a i => (⟨M a i, h a i⟩ : O)) = M := by
    ext a i; rfl
  rw [e'] at e
  rw [← e]
  exact SetLike.coe_mem _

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
  have h_inv_two_real_le_one := aeval_t_in_adjoin_t O _ hR h_xj_in_o r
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

theorem rank_bound_induction (h_valuation_framework : derivation_valuation_transfer_lift_preservation_main_theorems) (h_d_mul_d_inv : derivation_logarithmic_matrix.existence_dual_derivations)
    (hDE : derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3) {m : ℕ} (t : Fin (m + 1) → K) (hb : IsTranscendenceBasis ℚ t)
    (D : Fin (m + 1) → Derivation ℚ K K) (O : ValuationSubring K) (π : K)
    (log_height_division_bound : n_residue_valuation_subring (m + 1) O) (pi_ne_zero_2 : π ≠ 0) (hπ : O.valuation π < 1) :
    ∃ u₀ : Fin (m + 1) → K, (∀ i, O.valuation (u₀ i) = 1) ∧
      ∀ u, O.valuation (π * multiplicity_limsup D u) ≤ O.valuation (multiplicity_limsup D u₀) ^ 1 := by
  obtain ⟨hq, -, w, h_w_bound, hw⟩ := log_height_division_bound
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
  have h_second_8 : uniformly_small_element_all O z 0 := fun h =>
    ⟨⟨fun a => by have h' := hq a; rwa [eq_ratCast] at h', h_xj_in_o⟩, by simpa [hz] using hπ,
      fun c _ hc => valuation_aeval_eq_one_valuation_aeval_algebraic_independence (R := ℤ) O π w morphism_evaluation_at_points hπ pi_in_ring h_w_bound aeval_eq_3 c (not_div_X0_implies_nonzero_coeff0 c hc)⟩
  have nonvanishing_log_representation := h_valuation_framework K O (m + 1) z D' 0 hbasis h_matrix_identity_2 h_second_8
  have hbound : ∀ u : Fin (m + 1) → K, O.valuation (π * multiplicity_limsup D' u) ≤ 1 := by
    intro u
    rw [O.valuation_le_one_iff]
    have h1 : π * multiplicity_limsup D' u = ((Matrix.of fun a i => D' a (u i) / u i).updateRow 0
        (π • (Matrix.of fun a i => D' a (u i) / u i) 0)).det := by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]; rfl
    rw [h1]
    apply det_mem_valuation_subring_intermediate_field_integral_subalgebra
    intro a i
    by_cases ha : a = 0
    · subst ha
      simp only [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, Matrix.of_apply]
      have h := (nonvanishing_log_representation (u i)).1.1
      rw [O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul] at h
      simpa [hz, mul_div_assoc] using h
    · rw [Matrix.updateRow_ne ha, Matrix.of_apply]
      exact (O.valuation_le_one_iff _).mp ((nonvanishing_log_representation (u i)).2 a ha).1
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
  have hvol : O.valuation (multiplicity_limsup D' fun i => 1 + z i) = 1 := by
    have e : multiplicity_limsup D' (fun i => 1 + z i) = ∏ i, (1 + z i)⁻¹ := by
      unfold multiplicity_limsup
      rw [← Matrix.det_diagonal]
      congr 1
      ext a i
      simp only [Matrix.of_apply, Matrix.diagonal_apply, map_add, Derivation.map_one_eq_zero,
        zero_add, h_matrix_identity_2]
      split_ifs with h
      · subst h; rw [one_div]
      · rw [zero_div]
    rw [e, map_prod]
    exact Finset.prod_eq_one fun i _ => by rw [map_inv₀, h_u0_le_u i, inv_one]
  have hD : ∀ a, D a = ∑ b, D a (z b) • D' b := by
    intro a
    have h := hDE K ⊥ K (Fin (m + 1)) z dual_tangent_schmidt (D a - ∑ b, D a (z b) • D' b) ?_ ?_
    · exact sub_eq_zero.mp h
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
      rw [Derivation.sub_apply, Derivation.map_algebraMap, Derivation.map_algebraMap, sub_zero]
    · intro i
      rw [Derivation.sub_apply, sum_derivations_apply_cone_valuation_derivations]
      simp [Derivation.smul_apply, h_matrix_identity_2]
  have h_intro_var_5 : ∀ u, multiplicity_limsup D u =
      (Matrix.of fun a b => D a (z b)).det * multiplicity_limsup D' u := by
    intro u
    unfold multiplicity_limsup
    rw [← Matrix.det_mul]
    congr 1
    ext a i
    rw [Matrix.mul_apply, Matrix.of_apply]
    conv_lhs => rw [hD a]
    rw [sum_derivations_apply_cone_valuation_derivations, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.of_apply, mul_div_assoc]
  refine ⟨fun i => 1 + z i, h_u0_le_u, fun u => ?_⟩
  rw [pow_one, h_intro_var_5, h_intro_var_5, mul_left_comm]
  simp only [map_mul] at hvol ⊢
  rw [hvol, mul_one]
  exact mul_le_of_le_one_right' (by simpa only [map_mul] using hbound u)

end main_theorem_26

theorem main_theorem_26 : triple_implication_lift_preservation_main_theorems := by
  intro h_valuation_framework h_d_mul_d_inv hDE d X
  cases X with
  | mk K n y T D injective zero one top basis dual =>
  intro O π log_height_division_bound pi_ne_zero_2 hπ
  cases n with
  | zero =>
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun u => ?_⟩
    simp only [transcendence_basis_structure.Le, multiplicity_limsup, Matrix.det_isEmpty, mul_one, map_one, one_pow]
    exact hπ.le
  | succ m => exact main_theorem_26.rank_bound_induction h_valuation_framework h_d_mul_d_inv hDE _ basis _ O π log_height_division_bound pi_ne_zero_2 hπ

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
