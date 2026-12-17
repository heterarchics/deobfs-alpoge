import Mathlib
import Proofs.spectral_valuation_conditions

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open Matrix

section section_name_57
variable {n : ℕ} (L : structure_alt_jac n)

theorem lie_bracket_expansion (R : Type) [CommRing R] (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
      (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
      ∑ k, ((L.c i k j : ℤ) : R) • (L.c k).map (Int.cast : ℤ → R) := by
  have h := congrArg (fun M => (Int.castRingHom R).mapMatrix M) (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]

theorem ad_linear_combination (R : Type) [CommRing R] (x : Fin n → R) :
    ad L R x = ∑ i, x i • (L.c i).map (Int.cast : ℤ → R) := rfl

theorem ad_additive_derivations_valuations_frobenius (R : Type) [CommRing R] (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp only [ad_linear_combination, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_smul_derivations_valuations_frobenius (R : Type) [CommRing R] (c : R) (x : Fin n → R) : ad L R (c • x) = c • ad L R x := by
  simp only [ad_linear_combination, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_mulVec_antisym (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have e1 : ad L R x * ad L R y - ad L R y * ad L R x =
      ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    simp only [ad_linear_combination, Finset.sum_mul_sum, smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
  rw [e1]
  simp only [lie_bracket_expansion, Finset.smul_sum, smul_smul]
  rw [ad_linear_combination]
  have e2 : ∀ k, (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, ad_linear_combination, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [e2, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem ad_mulVec_self_zero (K : Type) [Field K] [CharZero K] (x : Fin n → K) : ad L K x *ᵥ x = 0 := by
  funext k
  have e : (ad L K x *ᵥ x) k = ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    simp only [Matrix.mulVec, dotProduct, ad_linear_combination, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS : (∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K)) = -∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := congrArg (fun t : ℤ => (t : K)) (L.alt j i k)
    simp only [Int.cast_neg] at h
    simp only [h]
    ring
  rw [e, Pi.zero_apply]
  have h2 : (2 : K) * ∑ i, ∑ j, x i * x j * ((L.c i k j : ℤ) : K) = 0 := by linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

def lieAlgebraCarrier (_L : structure_alt_jac n) (K : Type) : Type := Fin n → K

variable (K : Type) [Field K] [CharZero K]

instance lieAlgebraCarrier.addCommGroup_2 : AddCommGroup (lieAlgebraCarrier L K) := inferInstanceAs (AddCommGroup (Fin n → K))
instance lieAlgebraCarrier.module_2 : Module K (lieAlgebraCarrier L K) := inferInstanceAs (Module K (Fin n → K))
instance lieAlgebraCarrier.finiteDimensional_2 : FiniteDimensional K (lieAlgebraCarrier L K) := inferInstanceAs (FiniteDimensional K (Fin n → K))

def linearEquiv_2 : (Fin n → K) ≃ₗ[K] lieAlgebraCarrier L K := LinearEquiv.refl K _

theorem ad_mulVec_add_left (a b c : Fin n → K) : ad L K (a + b) *ᵥ c = ad L K a *ᵥ c + ad L K b *ᵥ c := by
  rw [ad_additive_derivations_valuations_frobenius, Matrix.add_mulVec]

theorem ad_mulVec_leibniz (a b c : Fin n → K) :
    ad L K a *ᵥ (ad L K b *ᵥ c) = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ (ad L K a *ᵥ c) := by
  rw [ad_mulVec_antisym, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

instance lieAlgebraCarrier.lieRing_x : LieRing (lieAlgebraCarrier L K) where
  bracket x y := (linearEquiv_2 L K) (ad L K ((linearEquiv_2 L K).symm x) *ᵥ (linearEquiv_2 L K).symm y)
  add_lie x y z := ad_mulVec_add_left L K x y z
  lie_add x y z := Matrix.mulVec_add (ad L K x) y z
  lie_self x := ad_mulVec_self_zero L K x
  leibniz_lie x y z := ad_mulVec_leibniz L K x y z

instance lieAlgebraCarrier.lieAlgebra_x : LieAlgebra K (lieAlgebraCarrier L K) where
  lie_smul c x y := Matrix.mulVec_smul (ad L K x) c y

theorem lieBracket_eq_ad_mulVec (x y : lieAlgebraCarrier L K) :
    ⁅x, y⁆ = linearEquiv_2 L K (ad L K ((linearEquiv_2 L K).symm x) *ᵥ (linearEquiv_2 L K).symm y) := rfl

end section_name_57

section h_section_42
variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]

theorem killingForm_eq_trace_ad (x y : lieAlgebraCarrier L K) :
    killingForm K (lieAlgebraCarrier L K) x y =
      Matrix.trace (ad L K ((linearEquiv_2 L K).symm x) * ad L K ((linearEquiv_2 L K).symm y)) := by
  rw [killingForm_apply_apply]
  have h : LieAlgebra.ad K (lieAlgebraCarrier L K) x ∘ₗ LieAlgebra.ad K (lieAlgebraCarrier L K) y =
      (linearEquiv_2 L K).conj (Matrix.toLin' (ad L K ((linearEquiv_2 L K).symm x) * ad L K ((linearEquiv_2 L K).symm y))) := by
    refine LinearMap.ext fun v => ?_
    exact (Matrix.mulVec_mulVec ((linearEquiv_2 L K).symm v) (ad L K ((linearEquiv_2 L K).symm x)) (ad L K ((linearEquiv_2 L K).symm y)))
  rw [h, LinearMap.trace_conj', LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (Fin n)),
    LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']

theorem trace_ad_eq_dot_mulVec (x y : Fin n → K) :
    Matrix.trace (ad L K x * ad L K y) = x ⬝ᵥ (transpose_relation L K *ᵥ y) := by
  have pred_trace : ∀ i j, ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map (Int.cast : ℤ → K)).trace =
      (((L.c i * L.c j).trace : ℤ) : K) := by
    intro i j
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  rw [ad_linear_combination, ad_linear_combination, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [smul_mul_smul_comm, Matrix.trace_sum, Matrix.trace_smul, pred_trace, smul_eq_mul, dotProduct, Matrix.mulVec,
    transpose_relation, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem killingForm_eq_dot_mulVec (x y : lieAlgebraCarrier L K) :
    killingForm K (lieAlgebraCarrier L K) x y = ((linearEquiv_2 L K).symm x) ⬝ᵥ (transpose_relation L K *ᵥ (linearEquiv_2 L K).symm y) := by
  rw [killingForm_eq_trace_ad]; exact trace_ad_eq_dot_mulVec L K _ _

theorem matrix_int_cast_commutes (R : Type) [CommRing R] : transpose_relation L R = (Int.castRingHom R).mapMatrix (transpose_relation L ℤ) := by
  ext i j; simp [transpose_relation]

theorem det_nonzero_over_int {J : Fin n → ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) : (transpose_relation L ℤ).det ≠ 0 := by
  intro h0
  have hp := left_kernel_of_one_minus_eps.2.det_pos
  rw [Matrix.det_neg, Matrix.det_mul, matrix_int_cast_commutes, ← RingHom.map_det, h0] at hp
  simp at hp

theorem det_nonzero_over_field {J : Fin n → ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) : (transpose_relation L K).det ≠ 0 := by
  rw [matrix_int_cast_commutes, ← RingHom.map_det]
  exact (Int.cast_ne_zero).mpr (det_nonzero_over_int L left_kernel_of_one_minus_eps)

theorem killing_form_is_killing_derivations_valuations_frobenius {J : Fin n → ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) : LieAlgebra.IsKilling K (lieAlgebraCarrier L K) := by
  have differentiability_of_matrix_determinant := det_nonzero_over_field L K left_kernel_of_one_minus_eps
  refine ⟨?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [LieIdeal.mem_killingCompl] at hx
  have h1 : transpose_relation L K *ᵥ ((linearEquiv_2 L K).symm x) = 0 := by
    funext i
    have := hx (linearEquiv_2 L K (Pi.single i 1)) (LieSubmodule.mem_top _)
    rw [killingForm_eq_dot_mulVec, LinearEquiv.symm_apply_apply, single_dotProduct, one_mul] at this
    exact this
  have h2 := Matrix.eq_zero_of_mulVec_eq_zero differentiability_of_matrix_determinant h1
  rw [LieSubmodule.mem_bot]
  simpa using h2

end h_section_42


section section_x_3
open Polynomial

theorem matrix_vec_dot_adj {m : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin m) (Fin m) R) (a b : Fin m → R) :
    (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

theorem transpose_pow_P_eq_P_neg_pow {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (k : ℕ) :
    Aᵀ ^ k * P = P * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hA, pow_succ', ← mul_assoc, mul_neg]

theorem transpose_aeval_P_eq_P_aeval_neg {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hA : Aᵀ * P = -(P * A)) (q : ℝ[X]) :
    (aeval A q)ᵀ * P = P * aeval (-A) q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow, smul_mul_assoc, transpose_pow_P_eq_P_neg_pow P A hA, mul_smul_comm]

theorem injective_aeval_posdef {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) (hA : Aᵀ * P = -(P * A))
    (q : ℝ[X]) (x : Fin m → ℝ) (hx : aeval A q *ᵥ (aeval A q *ᵥ x) = 0) : aeval A q *ᵥ x = 0 := by
  have hA' : (-A)ᵀ * P = -(P * -A) := by
    rw [Matrix.transpose_neg, neg_mul, hA, mul_neg]
  have h1 : (aeval A q)ᵀ * P = P * aeval (-A) q := transpose_aeval_P_eq_P_aeval_neg P A hA q
  have h2 : (aeval (-A) q)ᵀ * P = P * aeval A q := by
    have := transpose_aeval_P_eq_P_aeval_neg P (-A) hA' q
    rwa [neg_neg] at this
  have hc : aeval A q * aeval (-A) q = aeval (-A) q * aeval A q := by
    have e : aeval (-A) q = aeval A (q.comp (-X)) := by
      rw [aeval_comp, map_neg, aeval_X]
    rw [e, ← map_mul, ← map_mul, mul_comm]
  have key : ∀ w : Fin m → ℝ, w ⬝ᵥ (P *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra kernel_nonzero
    have := hP.dotProduct_mulVec_pos kernel_nonzero
    simp only [star_trivial] at this
    linarith
  generalize aeval A q = T at h1 h2 hc hx ⊢
  generalize aeval (-A) q = T' at h1 h2 hc
  generalize hu : T *ᵥ x = u at hx ⊢
  have boolean_component_weight : T' *ᵥ u = 0 := by
    apply key
    have e1 : (T' *ᵥ u) ⬝ᵥ (P *ᵥ (T' *ᵥ u)) = u ⬝ᵥ ((T'ᵀ * P * T') *ᵥ u) := by
      rw [matrix_vec_dot_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc]
    rw [e1, h2, mul_assoc, hc, ← mul_assoc, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, dotProduct_zero]
  apply key
  calc u ⬝ᵥ (P *ᵥ u) = (T *ᵥ x) ⬝ᵥ (P *ᵥ u) := by rw [hu]
    _ = x ⬝ᵥ ((Tᵀ * P) *ᵥ u) := by rw [matrix_vec_dot_adj,    Matrix.mulVec_mulVec]
    _ = 0 := by rw [h1, ← Matrix.mulVec_mulVec, boolean_component_weight, Matrix.mulVec_zero, dotProduct_zero]

theorem aeval_map_commutes_derivations_valuations_frobenius {m : ℕ} (K : Type) [Field K] [CharZero K] (A : Matrix (Fin m) (Fin m) ℚ) (p : ℚ[X]) :
    (aeval A p).map (algebraMap ℚ K) = aeval (A.map (algebraMap ℚ K)) (p.map (algebraMap ℚ K)) := by
  rw [aeval_map_algebraMap]
  exact (aeval_algHom_apply ((Algebra.ofId ℚ K).mapMatrix) A p).symm

theorem minpoly_squarefree_from_posdef {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef)
    (hA : (A.map (algebraMap ℚ ℝ))ᵀ * P = -(P * A.map (algebraMap ℚ ℝ))) : Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  intro q hq
  obtain ⟨r, hr⟩ := hq
  by_contra q_le_u
  have hμ : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  have zero_character_bounded_denominator : q ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hr0 : r ≠ 0 := by rintro rfl; apply hμ; rw [hr]; ring
  have hT : aeval A (q * r) = 0 := by
    have h_indep_family_2 : aeval A (q * r) * aeval A (q * r) = 0 := by
      rw [← map_mul, show q * r * (q * r) = (q * q * r) * r by ring, ← hr, map_mul, minpoly.aeval, zero_mul]
    have hR : ∀ x : Fin m → ℝ, (aeval A (q * r)).map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
      intro x
      rw [aeval_map_commutes_derivations_valuations_frobenius]
      apply injective_aeval_posdef P _ hP hA
      rw [← aeval_map_commutes_derivations_valuations_frobenius, Matrix.mulVec_mulVec, ← Matrix.map_mul, h_indep_family_2, Matrix.map_zero _ (map_zero _),
        Matrix.zero_mulVec]
    have h0 : (aeval A (q * r)).map (algebraMap ℚ ℝ) = 0 := by
      have : Matrix.toLin' ((aeval A (q * r)).map (algebraMap ℚ ℝ)) = 0 := LinearMap.ext fun x => by
        rw [Matrix.toLin'_apply]; exact hR x
      exact Matrix.toLin'.map_eq_zero_iff.mp this
    exact Matrix.map_injective (algebraMap ℚ ℝ).injective (h0.trans (Matrix.map_zero _ (map_zero _)).symm)
  have hd := minpoly.dvd ℚ A hT
  have hle := Polynomial.natDegree_le_of_dvd hd (mul_ne_zero zero_character_bounded_denominator hr0)
  rw [hr, Polynomial.natDegree_mul (mul_ne_zero zero_character_bounded_denominator zero_character_bounded_denominator) hr0, Polynomial.natDegree_mul zero_character_bounded_denominator zero_character_bounded_denominator,
    Polynomial.natDegree_mul zero_character_bounded_denominator hr0] at hle
  apply q_le_u
  have integral_valued_implies_bounded_denominator : q.natDegree = 0 := by omega
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree zero_character_bounded_denominator, integral_valued_implies_bounded_denominator]
  rfl

theorem semisimple_from_squarefree_minpoly {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (h : Squarefree (minpoly ℚ A)) (K : Type) [Field K]
    [CharZero K] : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' (A.map (algebraMap ℚ K))) := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    ((PerfectField.separable_iff_squarefree.mpr h).map (f := algebraMap ℚ K)).squarefree
  rw [aeval_algHom_apply, ← aeval_map_commutes_derivations_valuations_frobenius, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero]

theorem semisimple_kernel_one {m : ℕ} (K : Type) [Field K] (M : Matrix (Fin m) (Fin m) K)
    (hM : Module.End.IsSemisimple (Matrix.toLinAlgEquiv' M)) (k : ℕ) (v : Fin m → K) (boolean_component_weight : (M ^ k) *ᵥ v = 0) :
    M *ᵥ v = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at boolean_component_weight; simp [boolean_component_weight]
  have hmem : v ∈ Module.End.genEigenspace (Matrix.toLinAlgEquiv' M) 0 k := by
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, ← map_pow,
      Matrix.toLinAlgEquiv'_apply]
    exact boolean_component_weight
  rw [(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr hM).genEigenspace_eq_eigenspace 0
    (by exact_mod_cast hk), Module.End.mem_eigenspace_iff, zero_smul, Matrix.toLinAlgEquiv'_apply] at hmem
  exact hmem

end section_x_3


section section_name_18
variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]

def embed_rat_to_K {ι : Type} (x : ι → ℚ) : ι → K := fun i => algebraMap ℚ K (x i)

theorem embed_rat_zero {ι : Type} : embed_rat_to_K K (0 : ι → ℚ) = 0 := by funext i; simp [embed_rat_to_K]

theorem ad_map_commutes_embed (x : Fin n → ℚ) : ad L K (embed_rat_to_K K x) = (ad L ℚ x).map (algebraMap ℚ K) := by
  ext a b
  simp [ad_linear_combination, embed_rat_to_K, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

theorem ad_vec_embed_commutes (x y : Fin n → ℚ) :
    ad L K (embed_rat_to_K K x) *ᵥ embed_rat_to_K K y = embed_rat_to_K K (ad L ℚ x *ᵥ y) := by
  rw [ad_map_commutes_embed]; funext i
  simp [embed_rat_to_K, Matrix.mulVec, dotProduct, map_sum, map_mul]

def ad_linear_map_derivations_valuations_frobenius (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun := ad L R
  map_add' := ad_additive_derivations_valuations_frobenius L R
  map_smul' := ad_smul_derivations_valuations_frobenius L R

theorem ad_finite_sum_derivations_valuations_frobenius {ι : Type} (s : Finset ι) (f : ι → Fin n → K) :
    ad L K (∑ i ∈ s, f i) = ∑ i ∈ s, ad L K (f i) :=
  map_sum (ad_linear_map_derivations_valuations_frobenius L K) f s

theorem ad_antisymmetry_derivations_valuations_frobenius (x y : Fin n → K) : ad L K x *ᵥ y = -(ad L K y *ᵥ x) := by
  have h := ad_mulVec_self_zero L K (x + y)
  rw [ad_additive_derivations_valuations_frobenius, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec, ad_mulVec_self_zero, ad_mulVec_self_zero] at h
  linear_combination h

theorem rational_decomposition_exists {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → ℚ),
    LinearIndependent ℚ l ∧ x = ∑ k, l k • embed_rat_to_K K (v k) := by
  let W := Submodule.span ℚ (Set.range x)
  haveI : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank ℚ W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, embed_rat_to_K, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem rational_decomposition_unique {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent ℚ l) (w : Fin d → ι → ℚ)
    (h : ∑ k, l k • embed_rat_to_K K (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, embed_rat_to_K] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem preserves_linear_independence_derivations_valuations_frobenius {m : ℕ} (b : Fin m → Fin n → ℚ) (hb : LinearIndependent ℚ b) :
    LinearIndependent K (fun j => embed_rat_to_K K (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := rational_decomposition_exists K μ
  have h1 : ∑ k, l k • embed_rat_to_K K (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embed_rat_to_K, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := rational_decomposition_unique K l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [embed_rat_to_K, h3]

variable (𝔱 : Submodule ℚ (Fin n → ℚ))

theorem mem_span_from_orthogonality (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (x : Fin n → K) (hx : ∀ b ∈ 𝔱, ad L K x *ᵥ embed_rat_to_K K b = 0) :
    x ∈ Submodule.span K (embed_rat_to_K K '' (𝔱 : Set (Fin n → ℚ))) := by
  obtain ⟨d, l, v, hl, rfl⟩ := rational_decomposition_exists K x
  have boolean_component_weight : ∀ k, v k ∈ 𝔱 := by
    intro k
    rw [hc]
    intro b hb
    have h' : ∑ k, l k • embed_rat_to_K K (ad L ℚ (v k) *ᵥ b) = 0 := by
      rw [← hx b hb, ad_finite_sum_derivations_valuations_frobenius, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ad_smul_derivations_valuations_frobenius, Matrix.smul_mulVec, ad_vec_embed_commutes]
    exact rational_decomposition_unique K l hl (fun k => ad L ℚ (v k) *ᵥ b) h' k
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, boolean_component_weight k, rfl⟩)

def lie_emb (x : Fin n → ℚ) : lieAlgebraCarrier L K := linearEquiv_2 L K (embed_rat_to_K K x)

def abelian_submodule : Submodule K (lieAlgebraCarrier L K) := Submodule.span K (lie_emb L K '' (𝔱 : Set (Fin n → ℚ)))

theorem lie_emb_bracket (x y : Fin n → ℚ) : ⁅lie_emb L K x, lie_emb L K y⁆ = lie_emb L K (ad L ℚ x *ᵥ y) :=
  ad_vec_embed_commutes L K x y

theorem lie_emb_zero : lie_emb L K (0 : Fin n → ℚ) = 0 := by
  show linearEquiv_2 L K (embed_rat_to_K K 0) = 0
  rw [embed_rat_zero, map_zero]


theorem abelian_submodule_bracket_zero (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (x y : lieAlgebraCarrier L K) (hx : x ∈ abelian_submodule L K 𝔱) (hy : y ∈ abelian_submodule L K 𝔱) :
    ⁅x, y⁆ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [lie_emb_bracket, hab a ha b hb, lie_emb_zero]
    | zero => exact lie_zero _
    | add y z _ _ h1 h2 => rw [lie_add, h1, h2, add_zero]
    | smul c y _ h => rw [lie_smul, h, smul_zero]
  | zero => exact zero_lie _
  | add x z _ _ h1 h2 => rw [add_lie, h1, h2, add_zero]
  | smul c x _ h => rw [smul_lie, h, smul_zero]

def abelian_lie_subalgebra (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : LieSubalgebra K (lieAlgebraCarrier L K) :=
  { abelian_submodule L K 𝔱 with
    lie_mem' := fun {x y} hx hy => by rw [abelian_submodule_bracket_zero L K 𝔱 hab x y hx hy]; exact (abelian_submodule L K 𝔱).zero_mem }

theorem abelian_lie_subalgebra_is_lie_abelian (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) : IsLieAbelian (abelian_lie_subalgebra L K 𝔱 hab) :=
  ⟨fun x y => by
    ext
    rw [LieSubalgebra.coe_bracket]
    exact abelian_submodule_bracket_zero L K 𝔱 hab x y x.2 y.2⟩

theorem lie_module_end_power (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (b : Fin n → ℚ) (hb : lie_emb L K b ∈ abelian_lie_subalgebra L K 𝔱 hab) (j : ℕ) (v : lieAlgebraCarrier L K) :
    ((LieModule.toEnd K (abelian_lie_subalgebra L K 𝔱 hab) (lieAlgebraCarrier L K) ⟨lie_emb L K b, hb⟩) ^ j) v =
      linearEquiv_2 L K (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (linearEquiv_2 L K).symm v) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show linearEquiv_2 L K (ad L K (embed_rat_to_K K b) *ᵥ (((ad L ℚ b).map (algebraMap ℚ K)) ^ j *ᵥ (linearEquiv_2 L K).symm v)) = _
    rw [ad_map_commutes_embed, Matrix.mulVec_mulVec, ← pow_succ']

theorem is_cartan_subalgebra (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) (hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hss : ∀ b ∈ 𝔱, Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K)))) :
    (abelian_lie_subalgebra L K 𝔱 hab).IsCartanSubalgebra := by
  have := abelian_lie_subalgebra_is_lie_abelian L K 𝔱 hab
  apply LieAlgebra.is_cartan_of_zeroRootSubalgebra_eq
  refine le_antisymm ?_ (LieAlgebra.le_zeroRootSubalgebra K (lieAlgebraCarrier L K) (abelian_lie_subalgebra L K 𝔱 hab))
  intro x hx
  rw [LieAlgebra.mem_zeroRootSubalgebra] at hx
  have commute_bound : ∀ b ∈ 𝔱, ad L K ((linearEquiv_2 L K).symm x) *ᵥ embed_rat_to_K K b = 0 := by
    intro b hb
    have h_b_dvd_h : lie_emb L K b ∈ abelian_lie_subalgebra L K 𝔱 hab := Submodule.subset_span ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := hx ⟨lie_emb L K b, h_b_dvd_h⟩
    rw [lie_module_end_power L K 𝔱 hab b h_b_dvd_h] at hk
    have hk' := (LinearEquiv.map_eq_zero_iff (linearEquiv_2 L K)).mp hk
    have h1 := semisimple_kernel_one K _ (hss b hb) k _ hk'
    rw [← ad_map_commutes_embed] at h1
    rw [ad_antisymmetry_derivations_valuations_frobenius, h1, neg_zero]
  have hx' := mem_span_from_orthogonality L K 𝔱 hc _ commute_bound
  have h2 := Submodule.apply_mem_span_image_of_mem_span (linearEquiv_2 L K).toLinearMap hx'
  simp only [LinearEquiv.coe_coe, Set.image_image, LinearEquiv.apply_symm_apply] at h2
  exact h2

end section_name_18


section section_name_90
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_single_eq_map_int_cast_derivations_valuations_frobenius (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  rw [ad_linear_combination]
  simp [Pi.single_apply]

theorem ad_transpose_anticommutes_w (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * transpose_relation L R = -(transpose_relation L R * ad L R x) := by
  have hC : ∀ i, ∑ k, (ad L R x) k i • (L.c k).map (Int.cast : ℤ → R) =
      ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x := by
    intro i
    rw [← ad_single_eq_map_int_cast_derivations_valuations_frobenius L R i, ← ad_mulVec_antisym, ad_linear_combination]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_single_one]
    rfl
  have hk : ∀ i j, transpose_relation L R i j =
      ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
    intro i j
    simp only [transpose_relation, Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Int.cast_sum,
      Int.cast_mul]
  ext i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, hk]
  have e1 : ∑ k, (ad L R x) k i * ((L.c k).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      ((ad L R x * (L.c i).map (Int.cast : ℤ → R) - (L.c i).map (Int.cast : ℤ → R) * ad L R x) *
        (L.c j).map (Int.cast : ℤ → R)).trace := by
    rw [← hC i, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have e2 : ∑ k, ((L.c i).map (Int.cast : ℤ → R) * (L.c k).map (Int.cast : ℤ → R)).trace * (ad L R x) k j =
      ((L.c i).map (Int.cast : ℤ → R) * (ad L R x * (L.c j).map (Int.cast : ℤ → R) -
        (L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [← hC j, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rw [e1, e2]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  have hcyc : (ad L R x * ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R))).trace =
      ((L.c i).map (Int.cast : ℤ → R) * ((L.c j).map (Int.cast : ℤ → R) * ad L R x)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  linear_combination hcyc

theorem ad_quadratic_anticommutation (J : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hk : Aᵀ * transpose_relation L ℝ = -(transpose_relation L ℝ * A))
    (hcomm : A * ad L ℝ J = ad L ℝ J * A) :
    Aᵀ * (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) = -((-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * A) := by
  have hc : Commute A (ad L ℝ J) := hcomm
  have norm_inv_two_complex_le_one : Commute A (1 + (2 : ℝ) • ad L ℝ J ^ 2) :=
    (Commute.one_right A).add_right ((hc.pow_right 2).smul_right 2)
  rw [Matrix.mul_neg, ← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.neg_mul, neg_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_assoc, norm_inv_two_complex_le_one.eq]

theorem ad_semisimple_from_isotropic (J : Fin n → ℝ) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0)
    (hJt : J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (𝔱 : Set (Fin n → ℚ))))
    (K : Type) [Field K] [CharZero K] (b : Fin n → ℚ) (hb : b ∈ 𝔱) :
    Module.End.IsSemisimple (Matrix.toLinAlgEquiv' ((ad L ℚ b).map (algebraMap ℚ K))) := by
  apply semisimple_from_squarefree_minpoly _ _ K
  apply minpoly_squarefree_from_posdef _ _ left_kernel_of_one_minus_eps.2
  have hz : ad L ℝ (embed_rat_to_K ℝ b) *ᵥ J = 0 := by
    clear left_kernel_of_one_minus_eps
    induction hJt using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      have e : (fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) a = embed_rat_to_K ℝ a := by funext i; simp [embed_rat_to_K]
      rw [e, ad_vec_embed_commutes, hab b hb a ha, embed_rat_zero]
    | zero => exact Matrix.mulVec_zero _
    | add x y _ _ h1 h2 => rw [Matrix.mulVec_add, h1, h2, add_zero]
    | smul c x _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have hcomm : ad L ℝ (embed_rat_to_K ℝ b) * ad L ℝ J = ad L ℝ J * ad L ℝ (embed_rat_to_K ℝ b) := by
    have := ad_mulVec_antisym L ℝ (embed_rat_to_K ℝ b) J
    rw [hz] at this
    have h0 : ad L ℝ (0 : Fin n → ℝ) = 0 := by simp [ad_linear_combination]
    rw [h0] at this
    exact (sub_eq_zero.mp this.symm)
  have := ad_quadratic_anticommutation L J _ (ad_transpose_anticommutes_w L ℝ _) hcomm
  rwa [ad_map_commutes_embed] at this

end section_name_90


section finrank_nonzero_weight_count
open LieModule LieAlgebra Module

variable {K : Type} [Field K] [CharZero K] {bracket_scaled : Type} [LieRing bracket_scaled] [LieAlgebra K bracket_scaled] [LieAlgebra.IsKilling K bracket_scaled]
  [FiniteDimensional K bracket_scaled] (H : LieSubalgebra K bracket_scaled) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H bracket_scaled]

theorem finrank_weight_decomposition :
    finrank K bracket_scaled = ∑ χ : Weight K H bracket_scaled, finrank K ((genWeightSpace bracket_scaled χ : LieSubmodule K H bracket_scaled) : Submodule K bracket_scaled) := by
  classical
  have hint : DirectSum.IsInternal
      (fun χ : Weight K H bracket_scaled => ((genWeightSpace bracket_scaled χ : LieSubmodule K H bracket_scaled) : Submodule K bracket_scaled)) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace' K H bracket_scaled), ?_⟩
    rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top', LieSubmodule.top_toSubmodule]
  let b := hint.collectedBasis
    (fun χ => Module.finBasis K ((genWeightSpace bracket_scaled χ : LieSubmodule K H bracket_scaled) : Submodule K bracket_scaled))
  rw [Module.finrank_eq_card_basis b, Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem finrank_nonzero_weight_count [Nontrivial H] :
    finrank K bracket_scaled = finrank K H.toSubmodule + (Finset.univ.filter (fun χ : Weight K H bracket_scaled => χ.IsNonZero)).card := by
  classical
  have h0 : genWeightSpace bracket_scaled (0 : H → K) = H.toLieSubmodule := rootSpace_zero_eq K bracket_scaled H
  haveI : Nontrivial (genWeightSpace bracket_scaled (0 : H → K)) := by
    rw [h0]
    exact (inferInstance : Nontrivial H)
  rw [finrank_weight_decomposition H, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ (0 : Weight K H bracket_scaled))]
  congr 1
  · show finrank K ((genWeightSpace bracket_scaled (0 : H → K) : LieSubmodule K H bracket_scaled) : Submodule K bracket_scaled) = _
    rw [h0]
    rfl
  · have hs : (Finset.univ \ {(0 : Weight K H bracket_scaled)}) = Finset.univ.filter (fun χ : Weight K H bracket_scaled => χ.IsNonZero) := by
      ext χ
      simp [Weight.isNonZero_iff_ne_zero]
    rw [hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun χ hχ => ?_
    have := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2
    exact this

end finrank_nonzero_weight_count


section section_name_31
open LieModule LieAlgebra Module LieAlgebra.IsKilling

variable {K : Type} [Field K] [CharZero K] {bracket_scaled : Type} [LieRing bracket_scaled] [LieAlgebra K bracket_scaled] [LieAlgebra.IsKilling K bracket_scaled]
  [FiniteDimensional K bracket_scaled] (H : LieSubalgebra K bracket_scaled) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H bracket_scaled]

def positive_weights : Finset (Weight K H bracket_scaled) :=
  Finset.univ.filter (fun χ => χ.IsNonZero ∧
    Fintype.equivFin (Weight K H bracket_scaled) χ < Fintype.equivFin (Weight K H bracket_scaled) (-χ))

theorem nonzero_weight_neg_neq (χ : Weight K H bracket_scaled) (h : χ.IsNonZero) : -χ ≠ χ := by
  intro e
  apply h
  have e2 := congrArg (fun w : Weight K H bracket_scaled => (w : H → K)) e
  simp only [Weight.coe_neg] at e2
  show (χ : H → K) = 0
  funext x
  have hx := congrFun e2 x
  simp only [Pi.neg_apply] at hx
  have h2 : (2 : K) * χ x = 0 := by linear_combination -hx
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem positive_weight_is_nonzero (χ : Weight K H bracket_scaled) (h : χ ∈ positive_weights H) : χ.IsNonZero := by
  simp only [positive_weights, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.1

theorem nonzero_weight_in_positive_or_neg (χ : Weight K H bracket_scaled) (h : χ.IsNonZero) : χ ∈ positive_weights H ∨ -χ ∈ positive_weights H := by
  have kernel_nonzero := nonzero_weight_neg_neq H χ h
  rcases lt_or_gt_of_ne (fun e => kernel_nonzero ((Fintype.equivFin _).injective e).symm) with hl | hl
  · left
    simp only [positive_weights, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, hl⟩
  · right
    simp only [positive_weights, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg]
    exact ⟨h.neg, hl⟩

theorem positive_weight_exclusive (χ : Weight K H bracket_scaled) (h1 : χ ∈ positive_weights H) (h2 : -χ ∈ positive_weights H) : False := by
  simp only [positive_weights, Finset.mem_filter, Finset.mem_univ, true_and, neg_neg] at h1 h2
  exact absurd (h1.2.trans h2.2) (lt_irrefl _)

theorem nonzero_weight_count_double_positive :
    (Finset.univ.filter (fun χ : Weight K H bracket_scaled => χ.IsNonZero)).card = 2 * (positive_weights H).card := by
  classical
  have hu : Finset.univ.filter (fun χ : Weight K H bracket_scaled => χ.IsNonZero) =
      positive_weights H ∪ (positive_weights H).image (fun χ => -χ) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      rcases nonzero_weight_in_positive_or_neg H χ h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨-χ, h', neg_neg χ⟩
    · rintro (h' | ⟨ψ, hψ, rfl⟩)
      · exact positive_weight_is_nonzero H χ h'
      · exact (positive_weight_is_nonzero H ψ hψ).neg
  have hd : Disjoint (positive_weights H) ((positive_weights H).image (fun χ => -χ)) := by
    rw [Finset.disjoint_left]
    intro χ h1 h2
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h2
    exact positive_weight_exclusive H ψ hψ h1
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, two_mul]

theorem positive_weight_card_equals_rank [Nontrivial H] (hn : finrank K bracket_scaled = 3 * finrank K H.toSubmodule) :
    (positive_weights H).card = finrank K H.toSubmodule := by
  have := finrank_nonzero_weight_count H
  rw [nonzero_weight_count_double_positive] at this
  omega

theorem positive_weights_span_top :
    ⊤ ≤ Submodule.span K (Set.range (fun σ : positive_weights H => Weight.toLinear K H bracket_scaled (σ : Weight K H bracket_scaled))) := by
  rw [← LieAlgebra.IsKilling.span_weight_isNonZero_eq_top (K := K) (L := bracket_scaled) (H := H)]
  apply Submodule.span_le.mpr
  rintro _ ⟨χ, hχ, rfl⟩
  rcases nonzero_weight_in_positive_or_neg H χ hχ with h | h
  · exact Submodule.subset_span ⟨⟨χ, h⟩, rfl⟩
  · have e : Weight.toLinear K H bracket_scaled χ = -(Weight.toLinear K H bracket_scaled (-χ)) := by
      ext x; simp
    rw [e]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨-χ, h⟩, rfl⟩)

theorem positive_weights_linear_independent [Nontrivial H] (hn : finrank K bracket_scaled = 3 * finrank K H.toSubmodule) :
    LinearIndependent K (fun σ : positive_weights H => Weight.toLinear K H bracket_scaled (σ : Weight K H bracket_scaled)) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank (positive_weights_span_top H)
  rw [Fintype.card_coe, positive_weight_card_equals_rank H hn, Subspace.dual_finrank_eq]
  rfl

theorem weight_not_sum_of_positive [Nontrivial H] (hn : finrank K bracket_scaled = 3 * finrank K H.toSubmodule) (σ τ : Weight K H bracket_scaled)
    (hσ : σ ∈ positive_weights H) (hτ : τ ∈ positive_weights H) (kernel_nonzero : σ ≠ τ) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (γ : Weight K H bracket_scaled) : (γ : H → K) ≠ ε • (σ : H → K) + τ := by
  classical
  intro hγ
  have hcard : Fintype.card (positive_weights H) = finrank K (Module.Dual K H) := by
    rw [Fintype.card_coe, positive_weight_card_equals_rank H hn, Subspace.dual_finrank_eq]
    rfl
  have : Nonempty (positive_weights H) := ⟨⟨σ, hσ⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (positive_weights_linear_independent H hn) hcard
  have hb : ∀ κ, b κ = Weight.toLinear K H bracket_scaled (κ : Weight K H bracket_scaled) := fun κ => by
    simp [b]
  have hστ : (⟨σ, hσ⟩ : positive_weights H) ≠ ⟨τ, hτ⟩ := fun e => kernel_nonzero (congrArg Subtype.val e)
  have key : ∀ (ρ : positive_weights H) (δ : K), (γ : H → K) = δ • ((ρ : Weight K H bracket_scaled) : H → K) → False := by
    intro ρ δ hρ
    have hrel : δ • b ρ = ε • b ⟨σ, hσ⟩ + b ⟨τ, hτ⟩ := by
      rw [hb, hb, hb]
      ext x
      have := congrFun (hρ.symm.trans hγ) x
      simpa using this
    have h1 := congrArg (fun y => b.repr y ⟨τ, hτ⟩) hrel
    have h2 := congrArg (fun y => b.repr y ⟨σ, hσ⟩) hrel
    simp only [map_add, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
      smul_eq_mul] at h1 h2
    by_cases algebra_map_eq_3 : ρ = ⟨τ, hτ⟩
    · subst algebra_map_eq_3
      simp only [hστ, Ne.symm hστ, if_true, if_false, mul_zero, mul_one, add_zero] at h2
      rcases hε with rfl | rfl
      · exact one_ne_zero h2.symm
      · exact neg_ne_zero.mpr one_ne_zero h2.symm
    · simp only [algebra_map_eq_3, hστ, if_true, if_false, mul_zero, zero_add] at h1
      exact one_ne_zero h1.symm
  by_cases hz : γ.IsNonZero
  · rcases nonzero_weight_in_positive_or_neg H γ hz with h | h
    · exact key ⟨γ, h⟩ 1 (by simp)
    · exact key ⟨-γ, h⟩ (-1) (by ext x; simp)
  · have h0 : ε • (σ : H → K) + τ = 0 := by rw [← hγ]; exact not_not.mp hz
    rcases hε with rfl | rfl
    · apply positive_weight_exclusive H σ hσ
      have e : τ = -σ := Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, one_smul, Pi.zero_apply] at this
        simp only [Weight.coe_neg, Pi.neg_apply]
        linear_combination this
      rw [← e]
      exact hτ
    · apply kernel_nonzero
      exact Weight.ext fun x => by
        have := congrFun h0 x
        simp only [Pi.add_apply, Pi.smul_apply, neg_smul, one_smul, Pi.neg_apply, Pi.zero_apply] at this
        linear_combination -this

theorem distinct_weights_orthogonal_coroot [Nontrivial H] (hn : finrank K bracket_scaled = 3 * finrank K H.toSubmodule) (σ τ : Weight K H bracket_scaled)
    (hσ : σ ∈ positive_weights H) (hτ : τ ∈ positive_weights H) (kernel_nonzero : σ ≠ τ) : τ (coroot σ) = 0 := by
  classical
  have h_sigma_exists_2 : (σ : H → K) ≠ 0 := positive_weight_is_nonzero H σ hσ
  have h_nonzero_eval : (-(σ : H → K)) ≠ 0 := neg_ne_zero.mpr h_sigma_exists_2
  have htop : chainTopCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (σ : H → K) τ h_sigma_exists_2
    have h2 : genWeightSpace bracket_scaled ((1 : ℕ) • (σ : H → K) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact weight_not_sum_of_positive H hn σ τ hσ hτ kernel_nonzero 1 (Or.inl rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot bracket_scaled (σ : H → K) τ h_sigma_exists_2).exists ≤ 1 :=
      Nat.find_le h2
    omega
  have hbot : chainBotCoeff (σ : H → K) τ = 0 := by
    have h1 := chainTopCoeff_add_one (-(σ : H → K)) τ h_nonzero_eval
    have h2 : genWeightSpace bracket_scaled ((1 : ℕ) • (-(σ : H → K)) + (τ : H → K)) = ⊥ := by
      by_contra hne'
      exact weight_not_sum_of_positive H hn σ τ hσ hτ kernel_nonzero (-1) (Or.inr rfl) ⟨_, hne'⟩ (by ext x; simp)
    have h3 : Nat.find (eventually_genWeightSpace_smul_add_eq_bot bracket_scaled (-(σ : H → K)) τ h_nonzero_eval).exists ≤ 1 :=
      Nat.find_le h2
    show chainTopCoeff (-(σ : H → K)) τ = 0
    omega
  have hlen := chainTopCoeff_add_chainBotCoeff σ τ
  rw [htop, hbot] at hlen
  rw [apply_coroot_eq_cast', ← hlen, htop]
  simp

end section_name_31


section h_section_11
open LieModule LieAlgebra Module LieAlgebra.IsKilling

theorem sl2_basis_linear_independence {K bracket_scaled : Type} [Field K] [CharZero K] [LieRing bracket_scaled] [LieAlgebra K bracket_scaled] {r : ℕ}
    (e : Fin r × Fin 3 → bracket_scaled)
    (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i)
    (h0 : ∀ σ, e (σ, 0) ≠ 0) (h2 : ∀ σ, e (σ, 2) ≠ 0) : LinearIndependent K e := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      ∑ i, (v i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0)) • e i := by
    intro τ v
    rw [lie_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_smul, ht, smul_smul]
  have hA : ∀ (τ : Fin r) (v : Fin r × Fin 3 → K), ⁅e (τ, 1), ∑ i, v i • e i⁆ =
      v (τ, 0) • e (τ, 0) - v (τ, 2) • e (τ, 2) := by
    intro τ v
    rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · simp only [Fin.sum_univ_three, if_true]
      simp
      module
    · intro σ _ hσ
      simp [Ne.symm hσ]
    · simp
  have e1 : ∀ τ, c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2) = 0 := fun τ => by rw [← hA, hc, lie_zero]
  have e2 : ∀ τ, c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) = 0 := by
    intro τ
    have h := hA τ (fun i => c i * (if τ = i.1 then 1 - ((i.2 : ℕ) : K) else 0))
    rw [← hsum, hc, lie_zero, lie_zero] at h
    simp at h
    calc c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2) =
        c (τ, 0) • e (τ, 0) - (c (τ, 2) * (1 - 2)) • e (τ, 2) := by module
      _ = 0 := h.symm
  have hc0 : ∀ τ, c (τ, 0) = 0 := by
    intro τ
    have h3 : (2 : K) • (c (τ, 0) • e (τ, 0)) = 0 := by
      rw [two_smul]
      calc c (τ, 0) • e (τ, 0) + c (τ, 0) • e (τ, 0) =
          (c (τ, 0) • e (τ, 0) - c (τ, 2) • e (τ, 2)) + (c (τ, 0) • e (τ, 0) + c (τ, 2) • e (τ, 2)) := by abel
        _ = 0 := by rw [e1, e2, add_zero]
    rcases smul_eq_zero.mp h3 with h | h
    · exact absurd h two_ne_zero
    · exact (smul_eq_zero.mp h).resolve_right (h0 τ)
  have norm_inv_two_complex_le_one : ∀ τ, c (τ, 2) = 0 := by
    intro τ
    have h := e1 τ
    rw [hc0 τ, zero_smul, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right (h2 τ)
  have hc1 : ∀ τ, c (τ, 1) = 0 := by
    intro τ
    have h := congrArg (fun y => ⁅y, e (τ, 0)⁆) hc
    simp only [sum_lie, zero_lie, smul_lie] at h
    rw [Fintype.sum_prod_type, Finset.sum_eq_single τ] at h
    · simp only [Fin.sum_univ_three, hc0, norm_inv_two_complex_le_one, zero_smul, zero_add, add_zero] at h
      rw [ht] at h
      simp at h
      exact h.resolve_right (h0 τ)
    · intro σ _ hσ
      simp only [Fin.sum_univ_three, hc0, norm_inv_two_complex_le_one, zero_smul, zero_add, add_zero]
      rw [ht]
      simp [hσ]
    · simp
  intro i
  obtain ⟨τ, k⟩ := i
  fin_cases k
  · exact hc0 τ
  · exact hc1 τ
  · exact norm_inv_two_complex_le_one τ

variable {K : Type} [Field K] [CharZero K] {bracket_scaled : Type} [LieRing bracket_scaled] [LieAlgebra K bracket_scaled] [LieAlgebra.IsKilling K bracket_scaled]
  [FiniteDimensional K bracket_scaled] (H : LieSubalgebra K bracket_scaled) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H bracket_scaled]

theorem sl2_triple_decomposition_exists [Nontrivial H] (hn : finrank K bracket_scaled = 3 * finrank K H.toSubmodule)
    (hab : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ (e : Module.Basis (Fin (finrank K H.toSubmodule) × Fin 3) K bracket_scaled) (α : Fin (finrank K H.toSubmodule) → H → K),
      (∀ σ, e (σ, 1) ∈ H) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i) ∧
      (∀ σ (h : H), ⁅(h : bracket_scaled), e (σ, 0)⁆ = α σ h • e (σ, 0) ∧ ⁅(h : bracket_scaled), e (σ, 2)⁆ = -(α σ h) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) := by
  classical
  have hcard := positive_weight_card_equals_rank H hn
  let eqv : Fin (finrank K H.toSubmodule) ≃ positive_weights H :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let α : Fin (finrank K H.toSubmodule) → Weight K H bracket_scaled := fun σ => (eqv σ : Weight K H bracket_scaled)
  have mem_lp_composition : ∀ σ, α σ ∈ positive_weights H := fun σ => (eqv σ).2
  have h_injective_19 : Function.Injective α := fun a b h => eqv.injective (Subtype.ext h)
  choose hT x0 c0_prime_bound group_action_jet_smoothness h_mem_filter_3 h_in_maximal_ideal using fun σ => exists_isSl2Triple_of_weight_isNonZero (positive_weight_is_nonzero H _ (mem_lp_composition σ))
  have hx0 : ∀ σ, x0 σ ∈ rootSpace H (α σ) ∧ x0 σ ≠ 0 := fun σ => ⟨h_mem_filter_3 σ, (group_action_jet_smoothness σ).e_ne_zero⟩
  have hx2 : ∀ σ, c0_prime_bound σ ∈ rootSpace H (-(α σ)) ∧ c0_prime_bound σ ≠ 0 := fun σ => ⟨h_in_maximal_ideal σ, (group_action_jet_smoothness σ).f_ne_zero⟩
  let hh : Fin (finrank K H.toSubmodule) → bracket_scaled := fun σ => (2⁻¹ : K) • ((coroot (α σ) : H) : bracket_scaled)
  have conductor_discriminant_bound_height_and_lattice_definitions : ∀ σ, hh σ ∈ H := fun σ => H.smul_mem _ (coroot (α σ)).2
  have h_lift_preserves_pair : ∀ σ τ, (α τ) (coroot (α σ)) = if σ = τ then 2 else 0 := by
    intro σ τ
    split_ifs with h
    · subst h
      exact root_apply_coroot (positive_weight_is_nonzero H _ (mem_lp_composition σ))
    · exact distinct_weights_orthogonal_coroot H hn _ _ (mem_lp_composition σ) (mem_lp_composition τ) (fun e => h (h_injective_19 e))
  have hact : ∀ σ (x : bracket_scaled) (χ : H → K), x ∈ rootSpace H χ → ⁅hh σ, x⁆ = ((2⁻¹ : K) * χ (coroot (α σ))) • x := by
    intro σ x χ hx
    have := lie_eq_smul_of_mem_rootSpace hx (coroot (α σ))
    rw [LieSubalgebra.coe_bracket_of_module] at this
    show ⁅(2⁻¹ : K) • ((coroot (α σ) : H) : bracket_scaled), x⁆ = _
    rw [smul_lie, this, smul_smul]
  let e : Fin (finrank K H.toSubmodule) × Fin 3 → bracket_scaled := fun i => ![x0 i.1, hh i.1, c0_prime_bound i.1] i.2
  have ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0) • e i := by
    intro σ i
    obtain ⟨τ, k⟩ := i
    fin_cases k
    · show ⁅hh σ, x0 τ⁆ = _
      rw [hact σ _ _ (hx0 τ).1, h_lift_preserves_pair]
      by_cases h : σ = τ <;> simp [h, e]
    · show ⁅hh σ, hh τ⁆ = _
      rw [hab _ (conductor_discriminant_bound_height_and_lattice_definitions σ) _ (conductor_discriminant_bound_height_and_lattice_definitions τ)]
      simp
    · show ⁅hh σ, c0_prime_bound τ⁆ = _
      rw [hact σ _ _ (hx2 τ).1, Pi.neg_apply, h_lift_preserves_pair]
      by_cases h : σ = τ
      · simp [h, e]
        norm_num
      · simp [h, e]
  have hli : LinearIndependent K e := sl2_basis_linear_independence e ht (fun σ => (hx0 σ).2) (fun σ => (hx2 σ).2)
  have hc : Fintype.card (Fin (finrank K H.toSubmodule) × Fin 3) = finrank K bracket_scaled := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hn, mul_comm]
  have : Nonempty (Fin (finrank K H.toSubmodule) × Fin 3) := ⟨(⟨0, Module.finrank_pos⟩, 0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli hc, fun σ => α σ, ?_, ?_, ?_, ?_⟩
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact conductor_discriminant_bound_height_and_lattice_definitions σ
  · intro σ i
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact ht σ i
  · intro σ h
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨?_, ?_⟩
    · have := lie_eq_smul_of_mem_rootSpace (hx0 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module] at this
      exact this
    · have := lie_eq_smul_of_mem_rootSpace (hx2 σ).1 h
      rw [LieSubalgebra.coe_bracket_of_module, Pi.neg_apply] at this
      exact this
  · intro σ
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    show ⁅x0 σ, c0_prime_bound σ⁆ = (2 : K) • hh σ
    rw [(group_action_jet_smoothness σ).lie_e_f, (group_action_jet_smoothness σ).h_eq_coroot (positive_weight_is_nonzero H _ (mem_lp_composition σ)) (h_mem_filter_3 σ) (h_in_maximal_ideal σ)]
    simp only [hh, smul_smul]
    norm_num

end h_section_11


section section_ctx_11
open LieModule LieAlgebra Module

theorem complex_algebraic_closure_is_alg_closed : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ

variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]

theorem weight_map_linearity {ι : Type} (s : Finset ι) (c : ι → ℚ) (v : ι → Fin n → ℚ) :
    embed_rat_to_K K (∑ j ∈ s, c j • v j) = ∑ j ∈ s, algebraMap ℚ K (c j) • embed_rat_to_K K (v j) := by
  funext i
  simp [embed_rat_to_K, map_sum, map_mul, Finset.sum_apply]

theorem weight_preserving_submodule_rank (𝔱 : Submodule ℚ (Fin n → ℚ)) (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) :
    finrank K (abelian_lie_subalgebra L K 𝔱 hab).toSubmodule = finrank ℚ 𝔱 := by
  let b := Module.finBasis ℚ 𝔱
  have hli : LinearIndependent K (fun j => lie_emb L K (b j : Fin n → ℚ)) := by
    have h1 := preserves_linear_independence_derivations_valuations_frobenius K (fun j => (b j : Fin n → ℚ))
      (b.linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype _))
    exact h1.map' (linearEquiv_2 L K).toLinearMap (LinearEquiv.ker _)
  have h_deformation : Submodule.span K (Set.range fun j => lie_emb L K (b j : Fin n → ℚ)) = abelian_submodule L K 𝔱 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨b j, (b j).2, rfl⟩
    · rw [abelian_submodule, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have hs := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
      have e : lie_emb L K x = ∑ j, algebraMap ℚ K (b.repr ⟨x, hx⟩ j) • lie_emb L K (b j : Fin n → ℚ) := by
        show linearEquiv_2 L K (embed_rat_to_K K x) = _
        conv_lhs => rw [← hs]
        rw [weight_map_linearity, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul]
        rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  show finrank K (abelian_submodule L K 𝔱) = _
  rw [← h_deformation, finrank_span_eq_card hli, Fintype.card_fin]

theorem sl2_triple_over_alg_closure (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) (algebraicClosure ℚ ℂ) (lieAlgebraCarrier D.L (algebraicClosure ℚ ℂ)))
      (α : Fin r → lieAlgebraCarrier D.L (algebraicClosure ℚ ℂ) → algebraicClosure ℚ ℂ), r = finrank ℚ 𝔱 ∧
      (∀ σ, e (σ, 1) ∈ abelian_submodule D.L (algebraicClosure ℚ ℂ) 𝔱) ∧
      (∀ σ i, ⁅e (σ, 1), e i⁆ = (if σ = i.1 then 1 - ((i.2 : ℕ) : algebraicClosure ℚ ℂ) else 0) • e i) ∧
      (∀ σ (x : lieAlgebraCarrier D.L (algebraicClosure ℚ ℂ)), x ∈ abelian_submodule D.L (algebraicClosure ℚ ℂ) 𝔱 →
        ⁅x, e (σ, 0)⁆ = α σ x • e (σ, 0) ∧ ⁅x, e (σ, 2)⁆ = -(α σ x) • e (σ, 2)) ∧
      (∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : algebraicClosure ℚ ℂ) • e (σ, 1)) := by
  classical
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hJt : D.y₀ ∈ Submodule.span ℝ ((fun (x : Fin D.n → ℚ) (i : Fin D.n) => (x i : ℝ)) '' (𝔱 : Set (Fin D.n → ℚ))) :=
    h.1.1.2.2
  have := complex_algebraic_closure_is_alg_closed
  have := killing_form_is_killing_derivations_valuations_frobenius D.L (algebraicClosure ℚ ℂ) D.mem
  have := is_cartan_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab hc
    (fun b hb => ad_semisimple_from_isotropic D.L D.y₀ D.mem 𝔱 hab hJt (algebraicClosure ℚ ℂ) b hb)
  have hfH := weight_preserving_submodule_rank D.L (algebraicClosure ℚ ℂ) 𝔱 hab
  have hnt : Nontrivial (abelian_lie_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab) :=
    Module.nontrivial_of_finrank_pos (R := algebraicClosure ℚ ℂ) (by
      show 0 < finrank (algebraicClosure ℚ ℂ) (abelian_lie_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule
      rw [hfH]; exact hpos)
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h3 := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h3
    exact h3
  have hn : finrank (algebraicClosure ℚ ℂ) (lieAlgebraCarrier D.L (algebraicClosure ℚ ℂ)) =
      3 * finrank (algebraicClosure ℚ ℂ) (abelian_lie_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab).toSubmodule := by
    rw [hfH, ← hn3]
    exact Module.finrank_fin_fun (algebraicClosure ℚ ℂ)
  obtain ⟨e, α, h1, h2, h3, h4⟩ := sl2_triple_decomposition_exists (abelian_lie_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab) hn
    (fun x hx y hy => abelian_submodule_bracket_zero D.L (algebraicClosure ℚ ℂ) 𝔱 hab x y hx hy)
  refine ⟨_, e, fun σ x => if hx : x ∈ abelian_lie_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab then α σ ⟨x, hx⟩ else 0,
    hfH, h1, h2, ?_, h4⟩
  intro σ x hx
  have hxH : x ∈ abelian_lie_subalgebra D.L (algebraicClosure ℚ ℂ) 𝔱 hab := hx
  simp only [dif_pos hxH]
  exact h3 σ ⟨x, hxH⟩

end section_ctx_11

section section_scope
open Module
variable {K : Type} [Field K] [CharZero K] {bracket_scaled : Type} [LieRing bracket_scaled] [LieAlgebra K bracket_scaled] {r : ℕ}

abbrev sl2_eigenvalue_coefficient (K : Type) [Field K] {r : ℕ} (σ : Fin r) (i : Fin r × Fin 3) : K :=
  if σ = i.1 then 1 - ((i.2 : ℕ) : K) else 0

theorem fin3_exhaustive_cases_derivations_valuations_frobenius : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem fin3_two_nat_coe : ((2 : Fin 3) : ℕ) = 2 := rfl

theorem nonzero_eigenvalue_implies_same_index {σ : Fin r} {i : Fin r × Fin 3} (h : sl2_eigenvalue_coefficient K σ i ≠ 0) : σ = i.1 := by
  unfold sl2_eigenvalue_coefficient at h
  split_ifs at h with h'
  · exact h'
  · exact absurd rfl h

theorem one_minus_nat_ne_zero_fin3 (a : Fin 3) (ha : a ≠ 1) : (1 : K) - ((a : ℕ) : K) ≠ 0 := by
  rcases fin3_exhaustive_cases_derivations_valuations_frobenius a with rfl | rfl | rfl
  · simp
  · exact absurd rfl ha
  · rw [fin3_two_nat_coe]; norm_num

theorem eigenvalue_one_implies_index_zero (s : Fin r) (i : Fin r × Fin 3) (h : sl2_eigenvalue_coefficient K s i = 1) : i = (s, 0) := by
  obtain ⟨t, k⟩ := i
  unfold sl2_eigenvalue_coefficient at h
  split_ifs at h with hst
  · subst hst
    rcases fin3_exhaustive_cases_derivations_valuations_frobenius k with rfl | rfl | rfl
    · rfl
    · simp at h
    · rw [fin3_two_nat_coe] at h; norm_num at h
  · norm_num at h

theorem eigenvalue_neg_one_implies_index_two (s : Fin r) (i : Fin r × Fin 3) (h : sl2_eigenvalue_coefficient K s i = -1) : i = (s, 2) := by
  obtain ⟨t, k⟩ := i
  unfold sl2_eigenvalue_coefficient at h
  split_ifs at h with hst
  · subst hst
    rcases fin3_exhaustive_cases_derivations_valuations_frobenius k with rfl | rfl | rfl
    · simp at h; norm_num at h
    · simp at h
    · rfl
  · norm_num at h

theorem eigenvector_component_eigenvalue (e : Basis (Fin r × Fin 3) K bracket_scaled) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (v : bracket_scaled) (l : Fin r → K) (boolean_component_weight : ∀ σ, ⁅e (σ, 1), v⁆ = l σ • v) (i : Fin r × Fin 3) (hi : e.repr v i ≠ 0)
    (σ : Fin r) : sl2_eigenvalue_coefficient K σ i = l σ := by
  have h1 : ⁅e (σ, 1), v⁆ = ∑ j, (e.repr v j * sl2_eigenvalue_coefficient K σ j) • e j := by
    conv_lhs => rw [← e.sum_repr v]
    rw [lie_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lie_smul, ht, smul_smul]
  have h2 := congrArg (fun w => e.repr w i) (boolean_component_weight σ)
  simp only [h1, Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : (sl2_eigenvalue_coefficient K σ i - l σ) * e.repr v i = 0 := by linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · linear_combination h
  · exact absurd h hi

theorem derivation_preserves_sl2_grading (e : Basis (Fin r × Fin 3) K bracket_scaled) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (h_height_bound_25 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1))
    (w : bracket_scaled →ₗ[K] bracket_scaled) (hw : ∀ x y : bracket_scaled, w ⁅x, y⁆ = ⁅x, w y⁆) (s : Fin r) :
    ∀ k, w (e (s, k)) = e.repr (w (e (s, 0))) (s, 0) • e (s, k) := by
  have house_one_le_one_house_function_and_theta_polynomials : ∀ (k : Fin 3) (c : K), sl2_eigenvalue_coefficient K s (s, k) = c → (∀ i, sl2_eigenvalue_coefficient K s i = c → i = (s, k)) →
      w (e (s, k)) = e.repr (w (e (s, k))) (s, k) • e (s, k) := by
    intro k c hc huniq
    have boolean_component_weight : ∀ σ, ⁅e (σ, 1), w (e (s, k))⁆ = sl2_eigenvalue_coefficient K σ (s, k) • w (e (s, k)) := by
      intro σ; rw [← hw, ht, map_smul]
    have hz : ∀ i, i ≠ (s, k) → e.repr (w (e (s, k))) i = 0 := by
      intro i hi
      by_contra kernel_nonzero
      exact hi (huniq i ((eigenvector_component_eigenvalue e ht _ _ boolean_component_weight i kernel_nonzero s).trans hc))
    conv_lhs => rw [← e.sum_repr (w (e (s, k)))]
    rw [Finset.sum_eq_single (s, k) (fun i _ hi => by rw [hz i hi, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
  have h0 := house_one_le_one_house_function_and_theta_polynomials 0 1 (by simp [sl2_eigenvalue_coefficient]) (fun i hi => eigenvalue_one_implies_index_zero s i hi)
  have h2 := house_one_le_one_house_function_and_theta_polynomials 2 (-1) (by simp only [sl2_eigenvalue_coefficient]; rw [fin3_two_nat_coe]; norm_num)
    (fun i hi => eigenvalue_neg_one_implies_index_two s i hi)
  set a := e.repr (w (e (s, 0))) (s, 0)
  set b := e.repr (w (e (s, 2))) (s, 2)
  have kernel_nonzero : e (s, 1) ≠ 0 := e.ne_zero _
  have hb : w (e (s, 1)) = b • e (s, 1) := by
    have h5 := hw (e (s, 0)) (e (s, 2))
    rw [h_height_bound_25, h2, lie_smul, h_height_bound_25, map_smul, smul_comm b (2 : K)] at h5
    exact smul_right_injective bracket_scaled (two_ne_zero) h5
  have hab : a = b := by
    have h1 := hw (e (s, 2)) (e (s, 0))
    have hl : ⁅e (s, 2), e (s, 0)⁆ = -((2 : K) • e (s, 1)) := by rw [← lie_skew, h_height_bound_25]
    rw [hl, h0, lie_smul, hl, map_neg, map_smul, hb, smul_neg, smul_smul, smul_smul, neg_inj] at h1
    have reduction_coordinate_height_dichotomy := smul_left_injective K kernel_nonzero h1
    linear_combination (-(1 : K) / 2) * reduction_coordinate_height_dichotomy
  intro k
  rcases fin3_exhaustive_cases_derivations_valuations_frobenius k with rfl | rfl | rfl
  · exact h0
  · rw [hb, hab]
  · rw [h2, hab]

theorem same_block_bracket_decomposition (e : Basis (Fin r × Fin 3) K bracket_scaled) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (h_height_bound_25 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (a b : Fin 3) :
    ∃ (c : K) (m : Fin 3), ⁅e (s, a), e (s, b)⁆ = c • e (s, m) := by
  rcases fin3_exhaustive_cases_derivations_valuations_frobenius a with rfl | rfl | rfl <;> rcases fin3_exhaustive_cases_derivations_valuations_frobenius b with rfl | rfl | rfl
  · exact ⟨0, 0, by simp⟩
  · exact ⟨-1, 0, by rw [← lie_skew, ht]; simp [sl2_eigenvalue_coefficient]⟩
  · exact ⟨2, 1, h_height_bound_25 s⟩
  · exact ⟨1, 0, by rw [ht]; simp [sl2_eigenvalue_coefficient]⟩
  · exact ⟨0, 1, by simp⟩
  · exact ⟨-1, 2, by rw [ht]; simp only [sl2_eigenvalue_coefficient]; rw [fin3_two_nat_coe]; norm_num⟩
  · exact ⟨-2, 1, by rw [← lie_skew, h_height_bound_25, neg_smul]⟩
  · exact ⟨1, 2, by rw [← lie_skew, ht]; simp only [sl2_eigenvalue_coefficient]; rw [fin3_two_nat_coe]; norm_num⟩
  · exact ⟨0, 2, by simp⟩

theorem cross_block_bracket_vanishes (e : Basis (Fin r × Fin 3) K bracket_scaled) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (s t : Fin r) (hst : s ≠ t) (a b : Fin 3) : ⁅e (s, a), e (t, b)⁆ = 0 := by
  by_cases ha : a = 1
  · subst ha; rw [ht]; simp [sl2_eigenvalue_coefficient, hst]
  by_cases hb : b = 1
  · subst hb; rw [← lie_skew, ht]; simp [sl2_eigenvalue_coefficient, Ne.symm hst]
  have boolean_component_weight : ∀ σ, ⁅e (σ, 1), ⁅e (s, a), e (t, b)⁆⁆ =
      (sl2_eigenvalue_coefficient K σ (s, a) + sl2_eigenvalue_coefficient K σ (t, b)) • ⁅e (s, a), e (t, b)⁆ := by
    intro σ
    rw [leibniz_lie, ht, ht, smul_lie, lie_smul, add_smul]
  apply e.repr.injective
  ext i
  simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_contra hi
  have j := eigenvector_component_eigenvalue e ht _ _ boolean_component_weight i hi
  have h1 : sl2_eigenvalue_coefficient K s i ≠ 0 := by
    rw [j s]; simp only [sl2_eigenvalue_coefficient, if_neg hst, add_zero]; exact one_minus_nat_ne_zero_fin3 a ha
  have h2 : sl2_eigenvalue_coefficient K t i ≠ 0 := by
    rw [j t]; simp only [sl2_eigenvalue_coefficient, if_neg (Ne.symm hst), zero_add]; exact one_minus_nat_ne_zero_fin3 b hb
  exact hst ((nonzero_eigenvalue_implies_same_index h1).trans (nonzero_eigenvalue_implies_same_index h2).symm)

def block_projection (e : Basis (Fin r × Fin 3) K bracket_scaled) (s : Fin r) : bracket_scaled →ₗ[K] bracket_scaled :=
  e.constr K (fun i => if i.1 = s then e i else 0)

theorem block_projection_basis_action (e : Basis (Fin r × Fin 3) K bracket_scaled) (s : Fin r) (i : Fin r × Fin 3) :
    block_projection e s (e i) = if i.1 = s then e i else 0 := by
  rw [block_projection, Basis.constr_basis]

theorem block_projection_is_derivation (e : Basis (Fin r × Fin 3) K bracket_scaled) (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (h_height_bound_25 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s : Fin r) (x y : bracket_scaled) :
    block_projection e s ⁅x, y⁆ = ⁅x, block_projection e s y⁆ := by
  have hb : ∀ i j, block_projection e s ⁅e i, e j⁆ = ⁅e i, block_projection e s (e j)⁆ := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    rw [block_projection_basis_action]
    by_cases h_norm_sq_nonneg : t = t'
    · subst h_norm_sq_nonneg
      obtain ⟨c, m, preservation⟩ := same_block_bracket_decomposition e ht h_height_bound_25 t a b
      rw [preservation, map_smul, block_projection_basis_action]
      by_cases height_one_spectrum_of_maximal : t = s
      · subst height_one_spectrum_of_maximal; simp [preservation]
      · simp [height_one_spectrum_of_maximal]
    · rw [cross_block_bracket_vanishes e ht t t' h_norm_sq_nonneg a b, map_zero]
      split_ifs <;> simp [cross_block_bracket_vanishes e ht t t' h_norm_sq_nonneg a b]
  rw [← e.sum_repr x, ← e.sum_repr y]
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul, hb]

end section_scope

section section_proof_2
open Module
variable {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] [CharZero K]

theorem ad_map_commutes_with_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Fin n → R) :
    (ad L R x).map f = ad L S (fun i => f (x i)) := by
  ext a b
  simp [ad_linear_combination, Matrix.sum_apply, Matrix.map_apply, map_sum, map_mul]

def commutant_submodule_derivations_valuations_frobenius : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) where
  carrier := {W | ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W}
  add_mem' {a b} ha hb i := by
    simp only [Set.mem_setOf_eq] at ha hb
    rw [add_mul, mul_add, ha i, hb i]
  zero_mem' i := by simp
  smul_mem' c W hW i := by
    simp only [Set.mem_setOf_eq] at hW
    rw [smul_mul_assoc, mul_smul_comm, hW i]

theorem commutant_submodule_mem_iff (W : Matrix (Fin n) (Fin n) ℚ) :
    W ∈ commutant_submodule_derivations_valuations_frobenius L ↔ ∀ i, W * (L.c i).map (Int.cast : ℤ → ℚ) = (L.c i).map (Int.cast : ℤ → ℚ) * W := Iff.rfl

theorem commuting_matrix_commutes_with_ad {R : Type} [CommRing R] (P : Matrix (Fin n) (Fin n) R)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * P) (x : Fin n → R) :
    P * ad L R x = ad L R x * P := by
  rw [ad_linear_combination, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hP i]

theorem int_cast_factors_through_rat (i : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) = ((L.c i).map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
  ext a b; simp

theorem commutant_maps_to_K (W : Matrix (Fin n) (Fin n) ℚ) (hW : W ∈ commutant_submodule_derivations_valuations_frobenius L) (i : Fin n) :
    W.map (algebraMap ℚ K) * (L.c i).map (Int.cast : ℤ → K) =
      (L.c i).map (Int.cast : ℤ → K) * W.map (algebraMap ℚ K) := by
  rw [int_cast_factors_through_rat L K, ← Matrix.map_mul, ← Matrix.map_mul, (commutant_submodule_mem_iff L W).mp hW i]

def matrix_action_on_eigenspace (P : Matrix (Fin n) (Fin n) K) : lieAlgebraCarrier L K →ₗ[K] lieAlgebraCarrier L K :=
  (linearEquiv_2 L K).toLinearMap ∘ₗ P.mulVecLin ∘ₗ (linearEquiv_2 L K).symm.toLinearMap

theorem matrix_action_unfold (P : Matrix (Fin n) (Fin n) K) (v : lieAlgebraCarrier L K) :
    matrix_action_on_eigenspace L K P v = linearEquiv_2 L K (P *ᵥ (linearEquiv_2 L K).symm v) := rfl

theorem matrix_action_smul_linear (c : K) (P : Matrix (Fin n) (Fin n) K) (v : lieAlgebraCarrier L K) :
    matrix_action_on_eigenspace L K (c • P) v = c • matrix_action_on_eigenspace L K P v := by
  rw [matrix_action_unfold, matrix_action_unfold, Matrix.smul_mulVec, map_smul]

def matrix_action_fixed_vector (v : lieAlgebraCarrier L K) : Matrix (Fin n) (Fin n) K →ₗ[K] lieAlgebraCarrier L K where
  toFun P := matrix_action_on_eigenspace L K P v
  map_add' P Q := by rw [matrix_action_unfold, matrix_action_unfold, matrix_action_unfold, Matrix.add_mulVec, map_add]
  map_smul' c P := by rw [matrix_action_smul_linear, RingHom.id_apply]

theorem commuting_matrix_action_is_derivation (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) (x y : lieAlgebraCarrier L K) :
    matrix_action_on_eigenspace L K P ⁅x, y⁆ = ⁅x, matrix_action_on_eigenspace L K P y⁆ := by
  rw [matrix_action_unfold, matrix_action_unfold, lieBracket_eq_ad_mulVec, lieBracket_eq_ad_mulVec, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, commuting_matrix_commutes_with_ad L P hP]

theorem exists_commuting_matrix_for_jordan_algebra_endomorphism (f : lieAlgebraCarrier L K →ₗ[K] lieAlgebraCarrier L K) (hf : ∀ x y : lieAlgebraCarrier L K, f ⁅x, y⁆ = ⁅x, f y⁆) :
    ∃ P : Matrix (Fin n) (Fin n) K, matrix_action_on_eigenspace L K P = f ∧
      ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P := by
  refine ⟨LinearMap.toMatrix' ((linearEquiv_2 L K).symm.toLinearMap ∘ₗ f ∘ₗ (linearEquiv_2 L K).toLinearMap), ?_, ?_⟩
  · apply LinearMap.ext; intro v
    rw [matrix_action_unfold, LinearMap.toMatrix'_mulVec]
    rfl
  · intro i
    apply Matrix.toLin'.injective
    apply LinearMap.ext; intro y
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    have h := hf (linearEquiv_2 L K (Pi.single i 1)) (linearEquiv_2 L K y)
    simp only [lieBracket_eq_ad_mulVec, LinearEquiv.symm_apply_apply, ad_single_eq_map_int_cast_derivations_valuations_frobenius] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h, LinearEquiv.symm_apply_apply]

theorem commuting_matrix_rational_decomposition (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ i, P * (L.c i).map (Int.cast : ℤ → K) = (L.c i).map (Int.cast : ℤ → K) * P) :
    ∃ (d : ℕ) (l : Fin d → K) (V : Fin d → Matrix (Fin n) (Fin n) ℚ), (∀ k, V k ∈ commutant_submodule_derivations_valuations_frobenius L) ∧
      P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
  obtain ⟨d, l, v, hl, boolean_component_weight⟩ := rational_decomposition_exists K (fun p : Fin n × Fin n => P p.1 p.2)
  let V : Fin d → Matrix (Fin n) (Fin n) ℚ := fun k => Matrix.of fun a b => v k (a, b)
  have prime_lift : P = ∑ k, l k • (V k).map (algebraMap ℚ K) := by
    ext a b
    have h1 := congrFun boolean_component_weight (a, b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, embed_rat_to_K] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, V]
    exact h1
  refine ⟨d, l, V, fun k => ?_, prime_lift⟩
  rw [commutant_submodule_mem_iff]
  intro i
  have hC := int_cast_factors_through_rat L K i
  set C := (L.c i).map (Int.cast : ℤ → ℚ)
  have hsum : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = 0 := by
    have e1 : ∀ k, (V k * C - C * V k).map (algebraMap ℚ K) = (V k).map (algebraMap ℚ K) * C.map (algebraMap ℚ K) -
        C.map (algebraMap ℚ K) * (V k).map (algebraMap ℚ K) := fun k => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have e2 : ∑ k, l k • (V k * C - C * V k).map (algebraMap ℚ K) = P * C.map (algebraMap ℚ K) - C.map (algebraMap ℚ K) * P := by
      rw [prime_lift, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [e1, smul_sub, smul_mul_assoc, mul_smul_comm]
    rw [e2, ← hC, hP i, sub_self]
  have hw := rational_decomposition_unique K l hl (fun k (p : Fin n × Fin n) => (V k * C - C * V k) p.1 p.2) (by
    funext p
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) K => M p.1 p.2) hsum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply, smul_eq_mul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, embed_rat_to_K, Pi.zero_apply, smul_eq_mul]
    exact h2) k
  exact sub_eq_zero.mp (Matrix.ext fun a b => congrFun hw (a, b))

theorem rational_matrix_integer_clearing_derivations_valuations_frobenius (W : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (N : ℕ) (ω : Matrix (Fin n) (Fin n) ℤ), 0 < N ∧ ω.map (Int.cast : ℤ → ℚ) = (N : ℚ) • W := by
  classical
  refine ⟨∏ i, ∏ j, (W i j).den, Matrix.of fun i j => (W i j).num * (((∏ i, ∏ j, (W i j).den) / (W i j).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (W i j).den_pos, ?_⟩
  ext i j
  have hd : (W i j).den ∣ ∏ i, ∏ j, (W i j).den :=
    (Finset.dvd_prod_of_mem (fun j => (W i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (W i j).den) (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := hd
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (W i j).den_pos]
  push_cast
  have h1 := Rat.mul_den_eq_num (W i j)
  linear_combination (-(k : ℚ)) * h1

variable {L K}
variable {r : ℕ} (e : Basis (Fin r × Fin 3) K (lieAlgebraCarrier L K))

def coordinate_extraction_map (s : Fin r) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] K where
  toFun W := e.repr (matrix_action_on_eigenspace L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0)
  map_add' W W' := by
    rw [Matrix.map_add _ (map_add _), matrix_action_unfold, matrix_action_unfold, matrix_action_unfold, Matrix.add_mulVec, map_add, map_add,
      Finsupp.add_apply]
  map_smul' c W := by
    have h : (c • W).map (algebraMap ℚ K) = (algebraMap ℚ K c) • W.map (algebraMap ℚ K) := by
      ext a b; simp [Matrix.smul_apply, map_mul]
    rw [h, matrix_action_smul_linear, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

theorem coordinate_extraction_map_unfold (s : Fin r) (W : Matrix (Fin n) (Fin n) ℚ) :
    coordinate_extraction_map e s W = e.repr (matrix_action_on_eigenspace L K (W.map (algebraMap ℚ K)) (e (s, 0))) (s, 0) := rfl

theorem pairwise_separation_of_coordinates (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (h_height_bound_25 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) (s t : Fin r) (hst : s ≠ t) :
    ∃ W ∈ commutant_submodule_derivations_valuations_frobenius L, coordinate_extraction_map e s W ≠ coordinate_extraction_map e t W := by
  obtain ⟨P, hPf, hPc⟩ := exists_commuting_matrix_for_jordan_algebra_endomorphism L K (block_projection e s) (block_projection_is_derivation e ht h_height_bound_25 s)
  obtain ⟨d, l, V, hV, prime_lift⟩ := commuting_matrix_rational_decomposition L K P hPc
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  have key : ∀ u : Fin r, block_projection e s (e (u, 0)) = (∑ k, l k * coordinate_extraction_map e u (V k)) • e (u, 0) := by
    intro u
    rw [← hPf, prime_lift]
    have h1 := map_sum (matrix_action_fixed_vector L K (e (u, 0))) (fun k => l k • (V k).map (algebraMap ℚ K)) Finset.univ
    simp only [matrix_action_fixed_vector, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_action_smul_linear, derivation_preserves_sl2_grading e ht h_height_bound_25 _ (commuting_matrix_action_is_derivation L K _ (commutant_maps_to_K L K _ (hV k))) u 0,
      smul_smul]
    rfl
  have hs := key s
  have h_norm_sq_nonneg := key t
  rw [block_projection_basis_action, if_pos rfl] at hs
  rw [block_projection_basis_action, if_neg (Ne.symm hst)] at h_norm_sq_nonneg
  have c1 := congrArg (fun v => e.repr v (s, 0)) hs
  simp only [Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at c1
  have c2 : (∑ k, l k * coordinate_extraction_map e t (V k)) = 0 := by
    rcases smul_eq_zero.mp h_norm_sq_nonneg.symm with h | h
    · exact h
    · exact absurd h (e.ne_zero _)
  have abs_le_one_cases : (∑ k, l k * coordinate_extraction_map e s (V k)) = ∑ k, l k * coordinate_extraction_map e t (V k) :=
    Finset.sum_congr rfl fun k _ => by rw [cubic_diophantine_bound_for_helper_fn (V k) (hV k)]
  rw [abs_le_one_cases, c2] at c1
  exact one_ne_zero c1

theorem simultaneous_coordinate_separation (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (h_height_bound_25 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ W ∈ commutant_submodule_derivations_valuations_frobenius L, ∀ s t : Fin r, s ≠ t → coordinate_extraction_map e s W ≠ coordinate_extraction_map e t W := by
  classical
  let p : {q : Fin r × Fin r // q.1 ≠ q.2} → Submodule ℚ (commutant_submodule_derivations_valuations_frobenius L) := fun q =>
    LinearMap.ker ((coordinate_extraction_map e q.1.1 - coordinate_extraction_map e q.1.2).comp (commutant_submodule_derivations_valuations_frobenius L).subtype)
  have hp : ∀ q, p q ≠ ⊤ := by
    intro q hq
    obtain ⟨W, hW, kernel_nonzero⟩ := pairwise_separation_of_coordinates e ht h_height_bound_25 q.1.1 q.1.2 q.2
    have h1 : (⟨W, hW⟩ : commutant_submodule_derivations_valuations_frobenius L) ∈ p q := by rw [hq]; exact Submodule.mem_top
    simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply,
      sub_eq_zero] at h1
    exact kernel_nonzero h1
  obtain ⟨W, hW⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨W.1, W.2, fun s t hst h => hW ⟨(s, t), hst⟩ ?_⟩
  simp only [p, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem diagonalizing_integer_matrix_existence (ht : ∀ σ i, ⁅e (σ, 1), e i⁆ = sl2_eigenvalue_coefficient K σ i • e i)
    (h_height_bound_25 : ∀ σ, ⁅e (σ, 0), e (σ, 2)⁆ = (2 : K) • e (σ, 1)) :
    ∃ (ω : Matrix (Fin n) (Fin n) ℤ) (a : Fin r → K), Function.Injective a ∧
      (∀ x, ω * ad L ℤ x = ad L ℤ x * ω) ∧
      ∀ i, matrix_action_on_eigenspace L K (ω.map (Int.cast : ℤ → K)) (e i) = a i.1 • e i := by
  obtain ⟨W, hW, hd⟩ := simultaneous_coordinate_separation e ht h_height_bound_25
  obtain ⟨N, ω, hN, hω⟩ := rational_matrix_integer_clearing_derivations_valuations_frobenius W
  have noetherian_factorization : (N : K) ≠ 0 := by exact_mod_cast hN.ne'
  have co_intertwining_map : ω.map (Int.cast : ℤ → K) = (N : K) • W.map (algebraMap ℚ K) := by
    have h1 : ω.map (Int.cast : ℤ → K) = (ω.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ K) := by
      ext a b; simp
    rw [h1, hω]
    ext a b; simp [Matrix.smul_apply, map_mul]
  have hm : ∀ A B : Matrix (Fin n) (Fin n) ℤ, (A * B).map (Int.cast : ℤ → ℚ) = A.map Int.cast * B.map Int.cast :=
    fun A B => by simpa using Matrix.map_mul (f := Int.castRingHom ℚ) (L := A) (M := B)
  refine ⟨ω, fun s => (N : K) * coordinate_extraction_map e s W, ?_, ?_, ?_⟩
  · intro s t h
    by_contra hst
    exact hd s t hst (mul_left_cancel₀ noetherian_factorization h)
  · intro x
    have s_comp_c_eq := commuting_matrix_commutes_with_ad L W ((commutant_submodule_mem_iff L W).mp hW) (fun i => ((x i : ℤ) : ℚ))
    have h_commute_8 : (ad L ℤ x).map (Int.cast : ℤ → ℚ) = ad L ℚ (fun i => ((x i : ℤ) : ℚ)) := by
      simpa using ad_map_commutes_with_ring_hom L (Int.castRingHom ℚ) x
    refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    show (ω * ad L ℤ x).map (Int.cast : ℤ → ℚ) = (ad L ℤ x * ω).map (Int.cast : ℤ → ℚ)
    rw [hm, hm, hω, h_commute_8, smul_mul_assoc, mul_smul_comm, s_comp_c_eq]
  · rintro ⟨s, k⟩
    have hs := derivation_preserves_sl2_grading e ht h_height_bound_25 (matrix_action_on_eigenspace L K (W.map (algebraMap ℚ K)))
      (commuting_matrix_action_is_derivation L K _ (commutant_maps_to_K L K W hW)) s k
    rw [co_intertwining_map, matrix_action_smul_linear, hs, smul_smul]
    rfl

end section_proof_2

section h_section_36
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def lift_vector_to_extension {ι : Type} (x : ι → F) : ι → K := fun i => algebraMap F K (x i)

theorem extension_vector_rational_basis_decomposition {ι : Type} [Fintype ι] (x : ι → K) : ∃ (d : ℕ) (l : Fin d → K) (v : Fin d → ι → F),
    LinearIndependent F l ∧ x = ∑ k, l k • lift_vector_to_extension (K := K) (v k) := by
  let W := Submodule.span F (Set.range x)
  haveI : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  have hx : ∀ i, x i ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  refine ⟨Module.finrank F W, fun k => (b k : K), fun k i => b.repr ⟨x i, hx i⟩ k, ?_, ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · funext i
    simp only [Finset.sum_apply, Pi.smul_apply, lift_vector_to_extension, smul_eq_mul]
    have h2 := congrArg Subtype.val (b.sum_repr ⟨x i, hx i⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Algebra.smul_def, mul_comm]

theorem independent_coefficients_force_zero_vectors {ι : Type} {d : ℕ} (l : Fin d → K) (hl : LinearIndependent F l) (w : Fin d → ι → F)
    (h : ∑ k, l k • lift_vector_to_extension (K := K) (w k) = 0) : ∀ k, w k = 0 := by
  intro k; funext i
  have hi := congrFun h i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, lift_vector_to_extension] at hi
  have := (Fintype.linearIndependent_iff.mp hl) (fun k => w k i) (by
    rw [← hi]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Algebra.smul_def, mul_comm])
  exact this k

theorem lift_preserves_linear_independence_derivations_valuations_frobenius {ι' m : Type} [Fintype ι'] [Fintype m] (b : ι' → m → F) (hb : LinearIndependent F b) :
    LinearIndependent K (fun j => lift_vector_to_extension (K := K) (b j)) := by
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  obtain ⟨d, l, v, hl, rfl⟩ := extension_vector_rational_basis_decomposition (F := F) μ
  have h1 : ∑ k, l k • lift_vector_to_extension (K := K) (∑ j, v k j • b j) = 0 := by
    rw [← hμ]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lift_vector_to_extension, map_sum, map_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 := independent_coefficients_force_zero_vectors l hl _ h1
  have h3 : ∀ k j, v k j = 0 := fun k => (Fintype.linearIndependent_iff.mp hb) (v k) (h2 k)
  intro j
  simp [lift_vector_to_extension, h3]

theorem lift_commutes_with_matrix_vector_product {m : Type} [Fintype m] (A : Matrix m m F) (v : m → F) :
    A.map (algebraMap F K) *ᵥ lift_vector_to_extension (K := K) v = lift_vector_to_extension (K := K) (A *ᵥ v) := by
  funext i
  simp [lift_vector_to_extension, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem lift_commutes_with_scalar_mult {m : Type} (c : F) (v : m → F) : lift_vector_to_extension (K := K) (c • v) = algebraMap F K c • lift_vector_to_extension (K := K) v := by
  funext i; simp [lift_vector_to_extension]

theorem lift_additive_derivations_valuations_frobenius {m : Type} (v w : m → F) : lift_vector_to_extension (K := K) (v + w) = lift_vector_to_extension (K := K) v + lift_vector_to_extension (K := K) w := by
  funext i; simp [lift_vector_to_extension]

theorem lift_negation {m : Type} (v : m → F) : lift_vector_to_extension (K := K) (-v) = -lift_vector_to_extension (K := K) v := by
  funext i; simp [lift_vector_to_extension]

theorem coe_zero_eq_zero {m : Type} : lift_vector_to_extension (K := K) (0 : m → F) = 0 := by
  funext i; simp [lift_vector_to_extension]

theorem rank_preserved_under_algebra_map {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m F) : (A.map (algebraMap F K)).rank = A.rank := by
  classical
  let R := LinearMap.range A.mulVecLin
  let b := Module.finBasis F R
  have hli : LinearIndependent K (fun j => lift_vector_to_extension (K := K) (b j : m → F)) :=
    lift_preserves_linear_independence_derivations_valuations_frobenius (K := K) (fun j => (b j : m → F)) (b.linearIndependent.map' R.subtype (Submodule.ker_subtype R))
  have exists_integer_valued_element_sharing_kernel : Submodule.span K (Set.range fun j => lift_vector_to_extension (K := K) (b j : m → F)) =
      LinearMap.range (A.map (algebraMap F K)).mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨v, boolean_component_weight⟩ := (b j).2
      refine ⟨lift_vector_to_extension (K := K) v, ?_⟩
      simp only [Matrix.mulVecLin_apply]
      rw [lift_commutes_with_matrix_vector_product]
      rw [show A *ᵥ v = (b j : m → F) from boolean_component_weight]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      have h_extra_22 : ∀ i, (Pi.single i (1 : K) : m → K) = lift_vector_to_extension (K := K) (Pi.single i (1 : F)) := by
        intro i; funext j; by_cases h : j = i
        · subst h; simp [lift_vector_to_extension]
        · simp [lift_vector_to_extension, Pi.single_apply, h]
      have w_single_sum : w = ∑ i, w i • (Pi.single i (1 : K) : m → K) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
      have hw : A.map (algebraMap F K) *ᵥ w = ∑ i, w i • lift_vector_to_extension (K := K) (A *ᵥ Pi.single i 1) := by
        conv_lhs => rw [w_single_sum]
        rw [Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_smul, h_extra_22, lift_commutes_with_matrix_vector_product]
      rw [hw]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      have hmem : A *ᵥ Pi.single i 1 ∈ R := ⟨Pi.single i 1, rfl⟩
      have hr' : A *ᵥ Pi.single i 1 = ∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F) := by
        have hs0 := congrArg Subtype.val (b.sum_repr ⟨_, hmem⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hs0
        exact hs0.symm
      rw [hr']
      have hs : lift_vector_to_extension (K := K) (∑ j, b.repr ⟨_, hmem⟩ j • (b j : m → F)) =
          ∑ j, algebraMap F K (b.repr ⟨_, hmem⟩ j) • lift_vector_to_extension (K := K) (b j : m → F) := by
        funext t; simp [lift_vector_to_extension, Finset.sum_apply, map_sum, map_mul, Algebra.smul_def]
      rw [hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  unfold Matrix.rank
  rw [← exists_integer_valued_element_sharing_kernel, finrank_span_eq_card hli, Fintype.card_fin]

end h_section_36

section h_section_79
open Module
local notation "𝕜" => algebraicClosure ℚ ℂ

theorem ad_commutes_with_complex_map {n : ℕ} (L : structure_alt_jac n) (x : Fin n → 𝕜) :
    ad L ℂ (lift_vector_to_extension (K := ℂ) x) = (ad L 𝕜 x).map (algebraMap 𝕜 ℂ) :=
  (ad_map_commutes_with_ring_hom L (algebraMap 𝕜 ℂ) x).symm

theorem rational_to_complex_embedding_identity {n : ℕ} (L : structure_alt_jac n) (y : Fin n → ℚ) :
    unit_conjugate (int_to_rat_coe y) = lift_vector_to_extension (K := ℂ) ((linearEquiv_2 L 𝕜).symm (lie_emb L 𝕜 y)) := by
  funext j
  simp only [lie_emb, LinearEquiv.symm_apply_apply, lift_vector_to_extension, embed_rat_to_K, unit_conjugate, int_to_rat_coe]
  rw [← IsScalarTower.algebraMap_apply ℚ 𝕜 ℂ, eq_ratCast (algebraMap ℚ ℂ)]
  simp

theorem submodule_membership_preserved_under_embedding {n : ℕ} (L : structure_alt_jac n) (𝔱 : Submodule ℚ (Fin n → ℚ)) (v : lieAlgebraCarrier L 𝕜)
    (boolean_component_weight : v ∈ abelian_submodule L 𝕜 𝔱) : lift_vector_to_extension (K := ℂ) ((linearEquiv_2 L 𝕜).symm v) ∈ cons_bit 𝔱 := by
  induction boolean_component_weight using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨y, hy, rational_to_complex_embedding_identity L y⟩
  | zero => rw [map_zero, coe_zero_eq_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add, lift_additive_derivations_valuations_frobenius]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul, lift_commutes_with_scalar_mult]; exact Submodule.smul_mem _ _ hx

theorem submodule_span_characterization {n : ℕ} (L : structure_alt_jac n) (𝔱 : Submodule ℚ (Fin n → ℚ))
    (hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0) {r : ℕ} (hr : r = finrank ℚ 𝔱)
    (e : Module.Basis (Fin r × Fin 3) 𝕜 (lieAlgebraCarrier L 𝕜)) (he : ∀ σ, e (σ, 1) ∈ abelian_submodule L 𝕜 𝔱) :
    abelian_submodule L 𝕜 𝔱 = Submodule.span 𝕜 (Set.range fun σ => e (σ, 1)) := by
  have hli : LinearIndependent 𝕜 (fun σ => e (σ, 1)) :=
    e.linearIndependent.comp (fun σ => (σ, 1)) (fun a b h => (Prod.mk.inj h).1)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]; rintro _ ⟨σ, rfl⟩; exact he σ
  · rw [finrank_span_eq_card hli, Fintype.card_fin, hr]
    exact (weight_preserving_submodule_rank L 𝕜 𝔱 hab).symm

theorem existence_of_eigenbasis_with_properties (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (h : One D 𝔱) (hpos : 0 < finrank ℚ 𝔱) :
    ∃ (r : ℕ) (e : Module.Basis (Fin r × Fin 3) ℂ (vec_2 D.n ℂ)) (ω : sq_matrix D.n ℤ) (a : Fin r → ℂ),
      (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ σ, e (σ, 1) ∈ cons_bit 𝔱) ∧
      (∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i) ∧
      (Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
        ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i) ∧
      ∀ v ∈ cons_bit 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1)) := by
  classical
  obtain ⟨r, e₀, α, hr, h1, h2, h3, h4⟩ := sl2_triple_over_alg_closure D 𝔱 h hpos
  obtain ⟨ω, a₀, hinj, hcomm, eigenvalue_lower_bound⟩ := diagonalizing_integer_matrix_existence e₀ h2 h4
  have hc : ∀ a, a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := h.1.2.1
  have hab : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 := fun a ha => (hc a).mp ha
  have hli : LinearIndependent ℂ (fun i => lift_vector_to_extension (K := ℂ) ((linearEquiv_2 D.L 𝕜).symm (e₀ i))) :=
    lift_preserves_linear_independence_derivations_valuations_frobenius (K := ℂ) (fun i => (linearEquiv_2 D.L 𝕜).symm (e₀ i))
      (e₀.linearIndependent.map' (linearEquiv_2 D.L 𝕜).symm.toLinearMap (LinearEquiv.ker _))
  have hn3 : D.n = 3 * finrank ℚ 𝔱 := by
    have h_g3_fixed := h.2.2.2.1
    rw [finrank_top, Module.finrank_fin_fun, top_inf_eq] at h_g3_fixed
    exact h_g3_fixed
  have hcard : Fintype.card (Fin r × Fin 3) = finrank ℂ (vec_2 D.n ℂ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Module.finrank_fin_fun, hn3, hr, mul_comm]
  haveI : Nonempty (Fin r × Fin 3) := ⟨(⟨0, hr ▸ hpos⟩, 0)⟩
  have he : ∀ i, (basisOfLinearIndependentOfCardEqFinrank hli hcard) i =
      lift_vector_to_extension (K := ℂ) ((linearEquiv_2 D.L 𝕜).symm (e₀ i)) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have h_deformation := submodule_span_characterization D.L 𝔱 hab hr e₀ h1
  refine ⟨r, basisOfLinearIndependentOfCardEqFinrank hli hcard, ω, fun s => algebraMap 𝕜 ℂ (a₀ s),
    ?_, ?_, ?_, ⟨?_, hcomm, ?_⟩, ?_⟩
  · intro i j
    rw [he]
    exact mem_algebraicClosure_iff.mp (((linearEquiv_2 D.L 𝕜).symm (e₀ i)) j).2
  · intro σ; rw [he]; exact submodule_membership_preserved_under_embedding D.L 𝔱 _ (h1 σ)
  · intro σ i
    rw [he, he, ad_commutes_with_complex_map, lift_commutes_with_matrix_vector_product]
    have ht := h2 σ i
    rw [lieBracket_eq_ad_mulVec] at ht
    have ht' : ad D.L 𝕜 ((linearEquiv_2 D.L 𝕜).symm (e₀ (σ, 1))) *ᵥ (linearEquiv_2 D.L 𝕜).symm (e₀ i) =
        (if σ = i.1 then 1 - ((i.2 : ℕ) : 𝕜) else 0) • (linearEquiv_2 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (linearEquiv_2 D.L 𝕜).symm ht
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [ht', lift_commutes_with_scalar_mult]
    congr 1
    split_ifs <;> simp
  · exact (algebraMap 𝕜 ℂ).injective.comp hinj
  · intro i
    rw [he]
    have hm : ω.map (Int.cast : ℤ → ℂ) = (ω.map (Int.cast : ℤ → 𝕜)).map (algebraMap 𝕜 ℂ) := by
      ext a b; simp
    rw [hm, lift_commutes_with_matrix_vector_product]
    have hi := eigenvalue_lower_bound i
    rw [matrix_action_unfold] at hi
    have hi' : ω.map (Int.cast : ℤ → 𝕜) *ᵥ (linearEquiv_2 D.L 𝕜).symm (e₀ i) = a₀ i.1 • (linearEquiv_2 D.L 𝕜).symm (e₀ i) := by
      have h5 := congrArg (linearEquiv_2 D.L 𝕜).symm hi
      rw [LinearEquiv.symm_apply_apply, map_smul] at h5
      exact h5
    rw [hi', lift_commutes_with_scalar_mult]
  · intro v boolean_component_weight
    refine (Submodule.span_le.mpr ?_) boolean_component_weight
    rintro _ ⟨y, hy, rfl⟩
    show unit_conjugate (int_to_rat_coe y) ∈ _
    have h_witness_19 : lie_emb D.L 𝕜 y ∈ abelian_submodule D.L 𝕜 𝔱 := Submodule.subset_span ⟨y, hy, rfl⟩
    rw [h_deformation] at h_witness_19
    obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp h_witness_19
    rw [rational_to_complex_embedding_identity D.L y, ← hc', map_sum]
    have hsum : ∀ (w : Fin r → Fin D.n → 𝕜), lift_vector_to_extension (K := ℂ) (∑ σ, w σ) = ∑ σ, lift_vector_to_extension (K := ℂ) (w σ) := by
      intro w; funext j; simp [lift_vector_to_extension, Finset.sum_apply, map_sum]
    rw [hsum]
    refine Submodule.sum_mem _ fun σ _ => ?_
    rw [map_smul, lift_commutes_with_scalar_mult, ← he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end h_section_79

section section_nonneg
open Module

def mul_vec_linear_map_derivations_valuations_frobenius {n : ℕ} (L : structure_alt_jac n) (K : Type) [Field K] (v : Fin n → K) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x := ad L K x *ᵥ v
  map_add' x y := by rw [ad_additive_derivations_valuations_frobenius, Matrix.add_mulVec]
  map_smul' c x := by rw [ad_smul_derivations_valuations_frobenius, Matrix.smul_mulVec, RingHom.id_apply]

theorem real_submodule_membership {n : ℕ} (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) (hy : y ∈ real_span_lie U) : unit_conjugate y ∈ cons_bit U := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero =>
    have h0 : unit_conjugate (0 : Fin n → ℝ) = 0 := by funext j; simp [unit_conjugate]
    rw [h0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h0 : unit_conjugate (x + y) = unit_conjugate x + unit_conjugate y := by funext j; simp [unit_conjugate]
    rw [h0]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h0 : unit_conjugate (c • x) = (c : ℂ) • unit_conjugate x := by funext j; simp [unit_conjugate]
    rw [h0]; exact Submodule.smul_mem _ _ hx

theorem rank_equals_support_cardinality {K : Type} [Field K] {m ι : Type} [Fintype m] [DecidableEq m] [Fintype ι]
    (e : Module.Basis ι K (m → K)) (B : Matrix m m K) (l : ι → K) (T : Finset ι) (hT : ∀ i, i ∈ T ↔ l i ≠ 0)
    (hB : ∀ i, B *ᵥ e i = l i • e i) : B.rank = T.card := by
  have hli : LinearIndependent K (e ∘ (Subtype.val : T → ι)) := e.linearIndependent.comp _ Subtype.val_injective
  have exists_integer_valued_element_sharing_kernel : Submodule.span K (Set.range (e ∘ (Subtype.val : T → ι))) = LinearMap.range B.mulVecLin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      have ht : l t.1 ≠ 0 := (hT t.1).mp t.2
      refine ⟨(l t.1)⁻¹ • e t.1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_smul, hB, smul_smul, inv_mul_cancel₀ ht, one_smul,
        Function.comp_apply]
    · rintro _ ⟨w, rfl⟩
      simp only [Matrix.mulVecLin_apply]
      rw [← e.sum_repr w, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Matrix.mulVec_smul, hB, smul_smul]
      by_cases hi : l i = 0
      · rw [hi, mul_zero, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, (hT i).mpr hi⟩, rfl⟩)
  unfold Matrix.rank
  rw [← exists_integer_valued_element_sharing_kernel, finrank_span_eq_card hli, Fintype.card_coe]

theorem card_T_equals_two_card_S {r : ℕ} (c : Fin r → ℂ) (T : Finset (Fin r × Fin 3)) (S : Finset (Fin r))
    (hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0) (hS : ∀ s, s ∈ S ↔ c s ≠ 0) : T.card = 2 * S.card := by
  have h : T = S ×ˢ ({0, 2} : Finset (Fin 3)) := by
    ext ⟨s, k⟩
    rw [hT, Finset.mem_product, hS]
    rcases fin3_exhaustive_cases_derivations_valuations_frobenius k with rfl | rfl | rfl
    · simp
    · simp
    · simp only [fin3_two_nat_coe]; norm_num
  rw [h, Finset.card_product, show ({0, 2} : Finset (Fin 3)).card = 2 by decide, mul_comm]

theorem cube_eq_neg_c_solutions (c : ℂ) (h : c ^ 3 = -c) : c = 0 ∨ c = Complex.I ∨ c = -Complex.I := by
  have h1 : c * ((c - Complex.I) * (c + Complex.I)) = 0 := by
    linear_combination h - c * Complex.I_sq
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Or.inl h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h3))
    · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h3))

theorem eigenvector_power_rule {K m : Type} [Field K] [Fintype m] [DecidableEq m] (B : Matrix m m K) (v : m → K) (μ : K)
    (h : B *ᵥ v = μ • v) : ∀ k : ℕ, (B ^ k) *ᵥ v = μ ^ k • v := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul]
    congr 1
    ring

def fin3_reversal : Fin 3 → Fin 3 := ![2, 1, 0]

theorem fin3_reversal_is_involution : ∀ k, fin3_reversal (fin3_reversal k) = k := by decide

theorem neg_I_neq_I : -Complex.I ≠ Complex.I := by
  intro h
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact Complex.I_ne_zero h3

theorem nonempty_conjugacy_from_basis_data (D : data_bundle_almost_complex_lattice_automorphic) (𝔱 : nat_le_mul_class D.n) (h : One D 𝔱) {r : ℕ} (e : Module.Basis (Fin r × Fin 3) ℂ (vec_2 D.n ℂ))
    (ω : sq_matrix D.n ℤ) (a : Fin r → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (e i j)) (h_g_d_c : ∀ σ, e (σ, 1) ∈ cons_bit 𝔱)
    (hwt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i)
    (center_eq_comap : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧
      ∀ i, ω.map (Int.cast : ℤ → ℂ) *ᵥ e i = a i.1 • e i)
    (exists_integer_valued_element_sharing_kernel : ∀ v ∈ cons_bit 𝔱, v ∈ Submodule.span ℂ (Set.range fun σ => e (σ, 1))) : Nonempty (triangular_group_structure D 𝔱) := by
  classical
  have hy : unit_conjugate D.y₀ ∈ cons_bit 𝔱 := real_submodule_membership 𝔱 D.y₀ h.1.1.2.2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (exists_integer_valued_element_sharing_kernel _ hy)
  have hB : ∀ i, ad D.L ℂ (unit_conjugate D.y₀) *ᵥ e i = (c i.1 * (1 - ((i.2 : ℕ) : ℂ))) • e i := by
    intro i
    rw [← hc]
    have h1 := map_sum (mul_vec_linear_map_derivations_valuations_frobenius D.L ℂ (e i)) (fun σ => c σ • e (σ, 1)) Finset.univ
    simp only [mul_vec_linear_map_derivations_valuations_frobenius, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [h1]
    simp only [ad_smul_derivations_valuations_frobenius, Matrix.smul_mulVec, hwt, smul_smul]
    rw [Finset.sum_eq_single i.1 (fun σ _ hσ => by rw [if_neg hσ, mul_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  have hm : ad D.L ℂ (unit_conjugate D.y₀) = (ad D.L ℝ D.y₀).map Complex.ofRealHom :=
    (ad_map_commutes_with_ring_hom D.L Complex.ofRealHom D.y₀).symm
  have p_adic_instances : ad D.L ℂ (unit_conjugate D.y₀) ^ 3 = -ad D.L ℂ (unit_conjugate D.y₀) := by
    rw [hm, ← Matrix.map_pow, D.mem.1]
    ext a b; simp
  have h_poly_ineq_2 : ∀ s, c s = 0 ∨ c s = Complex.I ∨ c s = -Complex.I := by
    intro s
    apply cube_eq_neg_c_solutions
    have h0 := hB (s, 0)
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h0
    have boolean_component_weight := eigenvector_power_rule _ _ _ h0 3
    rw [p_adic_instances, Matrix.neg_mulVec, h0, ← neg_smul] at boolean_component_weight
    exact (smul_left_injective ℂ (e.ne_zero (s, 0)) boolean_component_weight).symm
  let π : Fin r × Fin 3 → Fin r × Fin 3 := fun i => if c i.1 = Complex.I then (i.1, fin3_reversal i.2) else i
  have hπ : Function.Involutive π := by
    intro i
    by_cases hi : c i.1 = Complex.I
    · simp [π, hi, fin3_reversal_is_involution]
    · simp [π, hi]
  have h_level_bound : ∀ i, (π i).1 = i.1 := by
    intro i; by_cases hi : c i.1 = Complex.I
    · simp [π, hi]
    · simp [π, hi]
  let u : Fin r × Fin 3 → ℂˣ := fun i => if c i.1 = Complex.I ∧ i.2 = 1 then -1 else 1
  let e' := (e.reindex (hπ.toPerm π)).unitsSMul u
  have coroot_commutes_with_other_e : ∀ i, e' i = ((u i : ℂˣ) : ℂ) • e (π i) := by
    intro i
    simp only [e', Basis.unitsSMul_apply, Basis.reindex_apply, Function.Involutive.toPerm_symm,
      Function.Involutive.coe_toPerm, Units.smul_def]
  have hσ1 : ∀ σ, e' (σ, 1) = (if c σ = Complex.I then -1 else 1 : ℂ) • e (σ, 1) := by
    intro σ
    rw [coroot_commutes_with_other_e]
    by_cases hf : c σ = Complex.I
    · simp [u, π, hf, fin3_reversal]
    · simp [u, π, hf]
  let S := Finset.univ.filter fun s => c s ≠ 0
  have hS : ∀ s, s ∈ S ↔ c s ≠ 0 := fun s => by simp [S]
  let T := Finset.univ.filter fun i : Fin r × Fin 3 => c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0
  have hT : ∀ i, i ∈ T ↔ c i.1 * (1 - ((i.2 : ℕ) : ℂ)) ≠ 0 := fun i => by simp [T]
  have exponential_inverse_for_level_two : (ad D.L ℝ D.y₀).map (algebraMap ℝ ℂ) = ad D.L ℂ (unit_conjugate D.y₀) := by
    rw [hm]; rfl
  have hdm : good_dim D.L D.y₀ = S.card := by
    show (ad D.L ℝ D.y₀).rank / 2 = S.card
    rw [← rank_preserved_under_algebra_map (F := ℝ) (K := ℂ), exponential_inverse_for_level_two, rank_equals_support_cardinality e _ _ T hT hB, card_T_equals_two_card_S c T S hT hS]
    omega
  let E : Fin (good_dim D.L D.y₀) ≃ S := (finCongr hdm).trans S.equivFin.symm
  refine ⟨⟨r, e', ?_, ?_, ?_, ω, a, ⟨center_eq_comap.1, center_eq_comap.2.1, ?_⟩,
    ⟨fun j => (E j).1, fun x y hxy => E.injective (Subtype.ext hxy)⟩, ?_⟩⟩
  · intro i j
    rw [coroot_commutes_with_other_e]
    by_cases hu : c i.1 = Complex.I ∧ i.2 = 1
    · simp only [u, if_pos hu, Units.val_neg, Units.val_one, neg_smul, one_smul, Pi.neg_apply]
      exact (halg _ j).neg
    · simp only [u, if_neg hu, Units.val_one, one_smul]
      exact halg _ j
  · intro σ
    rw [hσ1]
    exact Submodule.smul_mem _ _ (h_g_d_c σ)
  · rintro σ ⟨s, k⟩
    rw [hσ1, coroot_commutes_with_other_e, ad_smul_derivations_valuations_frobenius, Matrix.smul_mulVec, Matrix.mulVec_smul, hwt, smul_smul, smul_smul, smul_smul]
    congr 1
    by_cases hs : σ = s
    · subst hs
      by_cases hf : c σ = Complex.I
      · rcases fin3_exhaustive_cases_derivations_valuations_frobenius k with rfl | rfl | rfl <;> simp [π, u, hf, fin3_reversal, fin3_two_nat_coe] <;> norm_num
      · simp [π, u, hf]
    · have h1 : σ ≠ (π (s, k)).1 := by rw [h_level_bound]; exact hs
      simp [h1, hs]
  · rintro ⟨s, k⟩
    rw [coroot_commutes_with_other_e, Matrix.mulVec_smul, center_eq_comap.2.2, h_level_bound, smul_comm]
  · have hfin : ∑ j, e' ((E j).1, 1) = ∑ σ ∈ S, e' (σ, 1) := by
      rw [← Finset.sum_coe_sort S]; exact Equiv.sum_comp E (fun x : S => e' (x.1, 1))
    show Complex.I • unit_conjugate D.y₀ = ∑ j, e' ((E j).1, 1)
    rw [hfin, ← hc, Finset.smul_sum]
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [smul_smul, hσ1]
    rcases h_poly_ineq_2 σ with h0 | h0 | h0
    · simp [h0]
    · simp [h0]
    · simp [h0, neg_I_neq_I]

theorem existence_of_special_roots_instance : one_implies_rho := by
  intro D 𝔱 h
  by_cases hpos : 0 < finrank ℚ 𝔱
  · obtain ⟨r, e, ω, a, halg, h_g_d_c, hwt, center_eq_comap, exists_integer_valued_element_sharing_kernel⟩ := existence_of_eigenbasis_with_properties D 𝔱 h hpos
    exact nonempty_conjugacy_from_basis_data D 𝔱 h e ω a halg h_g_d_c hwt center_eq_comap exists_integer_valued_element_sharing_kernel
  · have h0 : finrank ℚ 𝔱 = 0 := by omega
    have hn : D.n = 0 := by
      have h_g3_fixed := h.2.2.2.1
      rw [finrank_top, Module.finrank_fin_fun, top_inf_eq, h0] at h_g3_fixed
      simpa using h_g3_fixed
    haveI : IsEmpty (Fin D.n) := by rw [hn]; infer_instance
    have hdm : good_dim D.L D.y₀ = 0 := by
      show (ad D.L ℝ D.y₀).rank / 2 = 0
      have h1 := Matrix.rank_le_card_width (ad D.L ℝ D.y₀)
      rw [Fintype.card_fin] at h1
      omega
    exact ⟨⟨0, Module.Basis.empty _, fun i => isEmptyElim i, fun σ => σ.elim0, fun σ => σ.elim0, 0,
      fun σ => σ.elim0, ⟨fun x y _ => Subsingleton.elim x y, fun x => by simp, fun i => isEmptyElim i⟩,
      ⟨fun j => (Fin.cast hdm j).elim0, fun x => (Fin.cast hdm x).elim0⟩, Subsingleton.elim _ _⟩⟩

end section_nonneg

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
