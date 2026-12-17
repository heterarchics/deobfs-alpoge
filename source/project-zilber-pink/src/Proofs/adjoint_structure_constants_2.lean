import Mathlib
import Proofs.lie_algebra_weight_support
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false
set_option linter.style.haveILetI false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.adjoint_structure_constants

section
open Matrix

variable {n : ℕ} (L : structure_alt_jac n)

abbrev main_structure_valuation_subgroup_factorization (R : Type) [CommRing R] (i : Fin n) : Matrix (Fin n) (Fin n) R := (L.c i).map (Int.cast : ℤ → R)

theorem ad_as_linear_combination_of_matrices (R : Type) [CommRing R] (x : Fin n → R) : ad L R x = ∑ i, x i • main_structure_valuation_subgroup_factorization L R i := rfl

theorem ad_map_apply (R : Type) [CommRing R] (x : Fin n → R) (a b : Fin n) :
    ad L R x a b = ∑ i, x i * (L.c i a b : R) := by
  simp [ad, Matrix.sum_apply]

theorem ad_additive_adjoint_structure_constants (R : Type) [CommRing R] (x z : Fin n → R) : ad L R (x + z) = ad L R x + ad L R z := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem ad_smul_linear_bilinear_symplectic_bounds (R : Type) [CommRing R] (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_finset_sum (R : Type) [CommRing R] {ι : Type} (s : Finset ι) (f : ι → Fin n → R) :
    ad L R (∑ k ∈ s, f k) = ∑ k ∈ s, ad L R (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, ad_additive_adjoint_structure_constants, ih]

theorem structure_constant_commutator_adjoint_structure_constants (R : Type) [CommRing R] (i j : Fin n) :
    main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R j - main_structure_valuation_subgroup_factorization L R j * main_structure_valuation_subgroup_factorization L R i = ∑ k, (L.c i k j : R) • main_structure_valuation_subgroup_factorization L R k := by
  have h := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply] at h
  simpa [main_structure_valuation_subgroup_factorization, Int.cast_smul_eq_zsmul] using h

theorem ad_vector_product_formula (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R x *ᵥ z = ∑ i, ∑ j, (x i * z j) • (fun k => (L.c i k j : R)) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_map_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ad_of_structure_constant_column (R : Type) [CommRing R] (i j : Fin n) :
    ad L R (fun k => (L.c i k j : R)) = main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R j - main_structure_valuation_subgroup_factorization L R j * main_structure_valuation_subgroup_factorization L R i := by
  rw [structure_constant_commutator_adjoint_structure_constants]; rfl

theorem ad_vector_product_is_commutator (R : Type) [CommRing R] (x z : Fin n → R) :
    ad L R (ad L R x *ᵥ z) = ad L R x * ad L R z - ad L R z * ad L R x := by
  rw [ad_vector_product_formula, ad_finset_sum]
  simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds, ad_of_structure_constant_column]
  rw [ad_as_linear_combination_of_matrices, ad_as_linear_combination_of_matrices, Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h2 : ∑ i, ∑ j, (z i • main_structure_valuation_subgroup_factorization L R i) * (x j • main_structure_valuation_subgroup_factorization L R j) = ∑ i, ∑ j, (z j • main_structure_valuation_subgroup_factorization L R j) * (x i • main_structure_valuation_subgroup_factorization L R i) :=
    Finset.sum_comm
  rw [h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm, smul_sub, mul_comm (z j) (x i)]

theorem adjoint_pair_vanishing_symmetry (R : Type) [CommRing R] (x z : Fin n → R) : ad L R x *ᵥ z = -(ad L R z *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, ad_map_apply, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]; push_cast; ring

theorem klebdian_form_as_trace (R : Type) [CommRing R] (a b : Fin n) : transpose_relation L R a b = (main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R b).trace := by
  simp only [transpose_relation, Matrix.of_apply, main_structure_valuation_subgroup_factorization, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply]
  push_cast; rfl

theorem ad_skew_orthogonality (R : Type) [CommRing R] (x : Fin n → R) :
    (ad L R x)ᵀ * transpose_relation L R = -(transpose_relation L R * ad L R x) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, klebdian_form_as_trace, ad_map_apply]
  have e1 : ∑ k, (∑ i, x i * (L.c i k a : R)) * (main_structure_valuation_subgroup_factorization L R k * main_structure_valuation_subgroup_factorization L R b).trace =
      ∑ i, x i * ((main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R a - main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R i) * main_structure_valuation_subgroup_factorization L R b).trace := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [structure_constant_commutator_adjoint_structure_constants, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; ring
  have e2 : ∑ k, (main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R k).trace * (∑ i, x i * (L.c i k b : R)) =
      ∑ i, x i * (main_structure_valuation_subgroup_factorization L R a * (main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R b - main_structure_valuation_subgroup_factorization L R b * main_structure_valuation_subgroup_factorization L R i)).trace := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [structure_constant_commutator_adjoint_structure_constants, Finset.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]; ring
  rw [e1, e2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (main_structure_valuation_subgroup_factorization L R a * (main_structure_valuation_subgroup_factorization L R b * main_structure_valuation_subgroup_factorization L R i)).trace = (main_structure_valuation_subgroup_factorization L R i * (main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R b)).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have : ((main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R a - main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R i) * main_structure_valuation_subgroup_factorization L R b).trace +
      (main_structure_valuation_subgroup_factorization L R a * (main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R b - main_structure_valuation_subgroup_factorization L R b * main_structure_valuation_subgroup_factorization L R i)).trace = 0 := by
    have g_inverse_lipschitz : (main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R b).trace = (main_structure_valuation_subgroup_factorization L R i * (main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R b)).trace := by
      rw [Matrix.mul_assoc]
    have eventually_property_c_at_top : (main_structure_valuation_subgroup_factorization L R a * main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R b).trace = (main_structure_valuation_subgroup_factorization L R a * (main_structure_valuation_subgroup_factorization L R i * main_structure_valuation_subgroup_factorization L R b)).trace := by
      rw [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, g_inverse_lipschitz, eventually_property_c_at_top, hc]; ring
  linear_combination x i * this

end

section
open Matrix Polynomial

variable {n : ℕ}

theorem transpose_pow_anti_commute (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (k : ℕ) :
    (A ^ k)ᵀ * G = G * (-A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, pow_succ']
    simp [Matrix.mul_assoc]

theorem aeval_transpose_anti_commute (G A : Matrix (Fin n) (Fin n) ℝ) (h : Aᵀ * G = -(G * A)) (r : ℚ[X]) :
    (aeval A r)ᵀ * G = G * aeval (-A) r := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, smul_mul_assoc, transpose_pow_anti_commute G A h, mul_smul_comm]

theorem quadratic_form_change_of_basis_adjoint_structure_constants (G M : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    (M *ᵥ z) ⬝ᵥ (G *ᵥ (M *ᵥ z)) = z ⬝ᵥ ((Mᵀ * G * M) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec z, Matrix.vecMul_transpose]

theorem posdef_aeval_nilpotent_implies_zero (G A : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (h : Aᵀ * G = -(G * A)) (r : ℚ[X])
    (v : Fin n → ℝ) (boolean_component_weight : (aeval A r) *ᵥ ((aeval A r) *ᵥ v) = 0) : aeval A r *ᵥ v = 0 := by
  set N := aeval A r
  set N' := aeval (-A) r
  have h' : (-A)ᵀ * G = -(G * (-A)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, h, Matrix.mul_neg]
  have hN : Nᵀ * G = G * N' := aeval_transpose_anti_commute G A h r
  have hN' : N'ᵀ * G = G * N := by
    have := aeval_transpose_anti_commute G (-A) h' r; rwa [neg_neg] at this
  have hcomm : N * N' = N' * N := by
    have e : N' = aeval A (r.comp (-X)) := by simp [N', aeval_comp]
    rw [e]; simp only [N, ← map_mul, mul_comm]
  have hQ : ∀ w, (N *ᵥ w) ⬝ᵥ (G *ᵥ (N *ᵥ w)) = (N' *ᵥ w) ⬝ᵥ (G *ᵥ (N' *ᵥ w)) := by
    intro w
    rw [quadratic_form_change_of_basis_adjoint_structure_constants, quadratic_form_change_of_basis_adjoint_structure_constants, hN, hN', Matrix.mul_assoc, Matrix.mul_assoc, hcomm]
  have pos : ∀ w : Fin n → ℝ, w ⬝ᵥ (G *ᵥ w) = 0 → w = 0 := by
    intro w hw
    by_contra kernel_nonzero
    have := hG.dotProduct_mulVec_pos kernel_nonzero
    simp only [star_trivial] at this
    linarith
  have h1 : N' *ᵥ (N *ᵥ v) = 0 := by
    apply pos
    rw [← hQ, boolean_component_weight]; simp
  apply pos
  rw [quadratic_form_change_of_basis_adjoint_structure_constants, hN, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1]
  simp

theorem minpoly_squarefree_from_nilpotent_condition (A : Matrix (Fin n) (Fin n) ℚ)
    (existence_of_differentiable_determinant_function : ∀ (r : ℚ[X]) (v : Fin n → ℚ), aeval A r *ᵥ (aeval A r *ᵥ v) = 0 → aeval A r *ᵥ v = 0) :
    Squarefree (minpoly ℚ A) := by
  have hint : IsIntegral ℚ A := Algebra.IsIntegral.isIntegral A
  have rational_in_zmultiples_implies_zero : minpoly ℚ A ≠ 0 := minpoly.ne_zero hint
  intro r hr
  obtain ⟨h, hh⟩ := hr
  have hM : aeval A (r * h) = 0 := by
    ext i j
    have boolean_component_weight : aeval A r *ᵥ (aeval A r *ᵥ (aeval A h *ᵥ Pi.single j 1)) = 0 := by
      have e : aeval A r * aeval A r * aeval A h = aeval A (minpoly ℚ A) := by
        rw [hh]; simp only [map_mul]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e, minpoly.aeval, Matrix.zero_mulVec]
    have := congrFun (existence_of_differentiable_determinant_function r _ boolean_component_weight) i
    rw [Matrix.mulVec_mulVec, ← map_mul] at this
    simpa [Matrix.mulVec_single] using this
  have hd : minpoly ℚ A ∣ r * h := minpoly.dvd ℚ A hM
  rw [hh] at hd rational_in_zmultiples_implies_zero
  have r_exists : r * h ≠ 0 := by
    intro e; apply rational_in_zmultiples_implies_zero; rw [mul_assoc, e, mul_zero]
  have := Polynomial.natDegree_le_of_dvd hd r_exists
  have hr0 : r ≠ 0 := by rintro rfl; simp at rational_in_zmultiples_implies_zero
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by rintro rfl; simp at rational_in_zmultiples_implies_zero
  rw [mul_assoc, Polynomial.natDegree_mul hr0 (mul_ne_zero hr0 height_bound_with_discriminant_height_and_lattice_definitions), Polynomial.natDegree_mul hr0 height_bound_with_discriminant_height_and_lattice_definitions] at this
  have total_coeff_degree : r.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at total_coeff_degree
  obtain ⟨c, rfl⟩ := total_coeff_degree
  have hc : c ≠ 0 := by rintro rfl; simp at hr0
  exact (Polynomial.isUnit_C.mpr (IsUnit.mk0 c hc))

end

section
open Polynomial

section lie_algebra_data
variable {K : Type} [Field K] (p : ℕ)

def lie_algebra_data : Set K := {z | ∃ b : ℕ, ¬ p ∣ b ∧ (b : K) * z ∈ integralClosure ℤ K}

variable {p}

theorem integral_elements_in_p_integral_set (hp : p.Prime) {z : K} (hz : z ∈ integralClosure ℤ K) : z ∈ lie_algebra_data (K := K) p :=
  ⟨1, hp.not_dvd_one, by simpa using hz⟩

theorem p_integral_set_add_closed (hp : p.Prime) {z w : K} (hz : z ∈ lie_algebra_data (K := K) p) (hw : w ∈ lie_algebra_data (K := K) p) :
    z + w ∈ lie_algebra_data (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_aeval_eq_submodule⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z + w) = (c : K) * ((b : K) * z) + (b : K) * ((c : K) * w) := by
    push_cast; ring
  rw [this]
  exact add_mem (mul_mem (Subalgebra.natCast_mem _ c) hbz) (mul_mem (Subalgebra.natCast_mem _ b) h_aeval_eq_submodule)

theorem p_integral_set_mul_closed (hp : p.Prime) {z w : K} (hz : z ∈ lie_algebra_data (K := K) p) (hw : w ∈ lie_algebra_data (K := K) p) :
    z * w ∈ lie_algebra_data (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  obtain ⟨c, hc, h_aeval_eq_submodule⟩ := hw
  refine ⟨b * c, fun h => (hp.dvd_mul.mp h).elim hb hc, ?_⟩
  have : ((b * c : ℕ) : K) * (z * w) = ((b : K) * z) * ((c : K) * w) := by push_cast; ring
  rw [this]; exact mul_mem hbz h_aeval_eq_submodule

theorem p_integral_set_neg_closed {z : K} (hz : z ∈ lie_algebra_data (K := K) p) : -z ∈ lie_algebra_data (K := K) p := by
  obtain ⟨b, hb, hbz⟩ := hz
  exact ⟨b, hb, by rw [mul_neg]; exact neg_mem hbz⟩

theorem p_integral_set_sub_closed (hp : p.Prime) {z w : K} (hz : z ∈ lie_algebra_data (K := K) p) (hw : w ∈ lie_algebra_data (K := K) p) :
    z - w ∈ lie_algebra_data (K := K) p := by
  rw [sub_eq_add_neg]; exact p_integral_set_add_closed hp hz (p_integral_set_neg_closed hw)

theorem p_integral_set_finset_sum_closed (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ lie_algebra_data (K := K) p) :
    ∑ i ∈ s, f i ∈ lie_algebra_data (K := K) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_elements_in_p_integral_set hp (zero_mem _)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact p_integral_set_add_closed hp (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem p_integral_rational_denominator_coprime [CharZero K] (hp : p.Prime) (q : ℚ) (hq : algebraMap ℚ K q ∈ lie_algebra_data (K := K) p) : ¬ p ∣ q.den := by
  obtain ⟨b, hb, hbq⟩ := hq
  have corollary_Q : b ≠ 0 := by rintro rfl; exact hb (dvd_zero p)
  have h1 : IsIntegral ℤ ((b : ℚ) * q) := by
    have : algebraMap ℚ K ((b : ℚ) * q) = (b : K) * algebraMap ℚ K q := by simp
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((b : ℚ) * q)) := by
      rw [this]; exact (mem_integralClosure_iff ℤ K).mp hbq
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hq : q = (t : ℚ) / (b : ℚ) := by
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast corollary_Q
    rw [eq_div_iff hb']; simp at ht; rw [ht]; ring
  intro hpd
  have hd : ((q.den : ℤ)) ∣ (b : ℤ) := by
    have e : (t : ℚ) / (b : ℚ) = Rat.divInt t (b : ℤ) := by rw [Rat.divInt_eq_div]; push_cast; rfl
    rw [hq, e]
    exact Rat.den_dvd t b
  exact hb (Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans hd))

end lie_algebra_data

section Norm
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}

theorem galois_equiv_preserves_integral_closure (σ : K ≃ₐ[ℚ] K) {a : K} (ha : a ∈ integralClosure ℤ K) :
    σ a ∈ integralClosure ℤ K := by
  rw [mem_integralClosure_iff] at *
  exact ha.map ((σ : K →ₐ[ℚ] K).restrictScalars ℤ)

theorem unit_in_p_integral_set (hp : p.Prime) (m : ℤ) {a : K} (ha : a ∈ integralClosure ℤ K) :
    (1 + ((p : K) * m) * a) ≠ 0 ∧ (1 + ((p : K) * m) * a)⁻¹ ∈ lie_algebra_data (K := K) p := by
  classical
  set s : K := (p : K) * m with hs
  set u : K := 1 + s * a with hu
  have h_sym_in_implies : s ∈ integralClosure ℤ K := mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m)
  have index_embedding_2 : u ∈ integralClosure ℤ K := add_mem (one_mem _) (mul_mem h_sym_in_implies ha)
  have hσ : ∀ σ : K ≃ₐ[ℚ] K, σ u = 1 + s * σ a := by intro σ; simp [hu, hs, map_add, map_mul]
  have H_product_rule : ∀ T : Finset (K ≃ₐ[ℚ] K), ∃ y ∈ integralClosure ℤ K, ∏ σ ∈ T, σ u = 1 + s * y := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | insert τ T hτ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨τ a + y + s * τ a * y, add_mem (add_mem (galois_equiv_preserves_integral_closure τ ha) hy)
        (mul_mem (mul_mem h_sym_in_implies (galois_equiv_preserves_integral_closure τ ha)) hy), ?_⟩
      rw [Finset.prod_insert hτ, e, hσ]; ring
  obtain ⟨y, hy, hN⟩ := H_product_rule Finset.univ
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ u) = 1 + s * y :=
    (Algebra.norm_eq_prod_automorphisms ℚ u).trans hN
  set q := Algebra.norm ℚ u with hq_def
  have hp_w : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have integral_valued_implies_bounded_denominator : IsIntegral ℤ ((q - 1) / p) := by
    have e : algebraMap ℚ K ((q - 1) / p) = (m : K) * y := by
      rw [map_div₀, map_sub, hnorm, map_one, map_natCast, hs]
      field_simp; ring
    have h2 : IsIntegral ℤ (algebraMap ℚ K ((q - 1) / p)) := by
      rw [e]; exact (mem_integralClosure_iff ℤ K).mp (mul_mem (Subalgebra.intCast_mem _ m) hy)
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ) (algebraMap ℚ K).injective).mp h2
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral_valued_implies_bounded_denominator
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set z : ℤ := 1 + p * t with hz
  have hqt : q = (z : ℚ) := by
    simp only [algebraMap_int_eq, eq_intCast] at ht
    rw [hz]; push_cast; rw [ht]; field_simp; ring
  have hnd : ¬ (p : ℤ) ∣ z := by
    intro h
    have h1 : (p : ℤ) ∣ 1 := (Int.dvd_add_left (dvd_mul_right (p : ℤ) t)).mp h
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have zero_character_bounded_denominator : q ≠ 0 := by
    intro h0; rw [hqt] at h0; apply hnd
    have : z = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hu0 : u ≠ 0 := by
    intro h0
    have : algebraMap ℚ K q = 0 := by
      rw [hq_def, Algebra.norm_eq_prod_automorphisms]
      exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0])
    exact zero_character_bounded_denominator ((map_eq_zero_iff _ (algebraMap ℚ K).injective).mp this)
  refine ⟨hu0, z.natAbs, fun h => hnd (Int.natCast_dvd.mpr h), ?_⟩
  have prod_univ_four_inst : algebraMap ℚ K q = u * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u := by
    rw [hq_def, Algebra.norm_eq_prod_automorphisms, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]; rfl
  have hI : ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ u ∈ integralClosure ℤ K :=
    prod_mem fun σ _ => galois_equiv_preserves_integral_closure σ index_embedding_2
  have z_in_closed_ball : algebraMap ℚ K q = (z : K) := by rw [hqt]; simp
  have e1 : ((z.natAbs : ℕ) : K) = ((|z| : ℤ) : K) := by rw [← Int.natCast_natAbs]; simp
  rcases abs_choice z with h | h <;> rw [e1, h]
  · rw [← z_in_closed_ball, prod_univ_four_inst, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact hI
  · push_cast; rw [← z_in_closed_ball, prod_univ_four_inst, neg_mul, mul_comm u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]; exact neg_mem hI

theorem torsion_order_divides_exponent {z : K} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    z ^ NumberField.Units.torsionOrder K = 1 := by
  have hi : IsIntegral ℤ z := IsIntegral.of_pow hm (by rw [hz]; exact isIntegral_one)
  let w : NumberField.RingOfIntegers K := ⟨z, hi⟩
  have hw : w ^ m = 1 := by
    apply NumberField.RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow,
      map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
    exact hz
  let v : (NumberField.RingOfIntegers K)ˣ := Units.ofPowEqOne w m hw hm.ne'
  have boolean_component_weight : v ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨m, hm, Units.pow_ofPowEqOne _ _⟩
  have h1 := NumberField.Units.pow_torsionOrder_eq_one (K := K) boolean_component_weight
  have h2 : w ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg Units.val h1
    rwa [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne, Units.val_one] at this
  have h3 := congrArg (algebraMap (NumberField.RingOfIntegers K) K) h2
  rw [map_pow, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h3
  exact h3

end Norm

section filtration_structure_valuation_eval_degree_root_set
variable {K : Type} [Field K]

theorem finite_solution_set_of_product_eq_one {G : Type} [Fintype G] [DecidableEq G] (a : G → K) (ha : Function.Injective a)
    (ha0 : ∀ σ, a σ ≠ 0) (k : G → ℤ) (h_prime_order : G) (hk : k h_prime_order ≠ 0) :
    ∃ T : Finset K, ∀ s : K, (∀ σ, 1 + s * a σ ≠ 0) → ∏ σ, (1 + s * a σ) ^ (k σ) = 1 → s ∈ T := by
  classical
  set eigenvector_equation : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (k σ).toNat
  set Pm : K[X] := ∏ σ, (1 + X * C (a σ)) ^ (-k σ).toNat
  set height_zero_real : K := -(a h_prime_order)⁻¹
  have hr0 : 1 + height_zero_real * a h_prime_order = 0 := by simp [height_zero_real, ha0 h_prime_order]
  have h_remainder_8 : ∀ σ, σ ≠ h_prime_order → 1 + height_zero_real * a σ ≠ 0 := by
    intro σ hσ h
    apply hσ; apply ha
    have : a σ = a h_prime_order := by
      have h0 := ha0 h_prime_order
      simp only [height_zero_real, neg_mul] at h
      field_simp at h
      linear_combination -h
    exact this
  have kernel_nonzero : eigenvector_equation - Pm ≠ 0 := by
    intro h
    have e := congrArg (eval height_zero_real) h
    simp only [eval_sub, eval_zero, sub_eq_zero, eigenvector_equation, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul,
      eval_X, eval_C] at e
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have integer_matrix_one : ∏ σ, (1 + height_zero_real * a σ) ^ (-k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_prime_order) (by rw [hr0]; exact zero_pow (by omega))
      have total_scale : ∏ σ, (1 + height_zero_real * a σ) ^ (k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_prime_order
        · subst hσ; rw [show (k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_remainder_8 σ hσ)
      exact total_scale (e.trans integer_matrix_one)
    · have integer_matrix_one : ∏ σ, (1 + height_zero_real * a σ) ^ (k σ).toNat = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ h_prime_order) (by rw [hr0]; exact zero_pow (by omega))
      have total_scale : ∏ σ, (1 + height_zero_real * a σ) ^ (-k σ).toNat ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro σ _
        by_cases hσ : σ = h_prime_order
        · subst hσ; rw [show (-k σ).toNat = 0 by omega]; simp
        · exact pow_ne_zero _ (h_remainder_8 σ hσ)
      exact total_scale (e.symm.trans integer_matrix_one)
  refine ⟨(eigenvector_equation - Pm).roots.toFinset, fun s hs h1 => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots kernel_nonzero, IsRoot, eval_sub, sub_eq_zero]
  have hz : ∀ σ, (1 + s * a σ) ^ (k σ) = (1 + s * a σ) ^ (k σ).toNat * ((1 + s * a σ) ^ (-k σ).toNat)⁻¹ := by
    intro σ
    conv_lhs => rw [← Int.toNat_sub_toNat_neg (k σ)]
    rw [zpow_sub₀ (hs σ), zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [Finset.prod_congr rfl (fun σ _ => hz σ), Finset.prod_mul_distrib, Finset.prod_inv_distrib] at h1
  have hm0 : ∏ σ, (1 + s * a σ) ^ (-k σ).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun σ _ => pow_ne_zero _ (hs σ)
  rw [mul_inv_eq_one₀ hm0] at h1
  simp only [eigenvector_equation, Pm, eval_prod, eval_pow, eval_add, eval_one, eval_mul, eval_X, eval_C]
  exact h1

end filtration_structure_valuation_eval_degree_root_set
end

section
open Polynomial

section mordell_lang_condition
variable {K : Type} [Field K] [DecidableEq K]

def schmidt_subspace_conditions (h_omega_nonneg : Finset K) (ν : K) : K := ∏ μ ∈ h_omega_nonneg.erase ν, (ν - μ)
def transcendental_witness (h_omega_nonneg : Finset K) (ν : K) : K[X] := ∏ μ ∈ h_omega_nonneg.erase ν, (X - C μ)
def lagrange_interp_poly (h_omega_nonneg : Finset K) (c : K → K) : K[X] := 1 + ∑ ν ∈ h_omega_nonneg, C ((c ν - 1) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹) * transcendental_witness h_omega_nonneg ν

variable {h_omega_nonneg : Finset K}

theorem prod_diff_erase_ne_zero {ν : K} : schmidt_subspace_conditions h_omega_nonneg ν ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun μ hμ => sub_ne_zero.mpr (Finset.ne_of_mem_erase hμ).symm

theorem poly_prod_diff_eval (ν ν' : K) : (transcendental_witness h_omega_nonneg ν).eval ν' = ∏ μ ∈ h_omega_nonneg.erase ν, (ν' - μ) := by
  simp [transcendental_witness, eval_prod]

theorem poly_prod_diff_eval_at_self (ν : K) : (transcendental_witness h_omega_nonneg ν).eval ν = schmidt_subspace_conditions h_omega_nonneg ν := by rw [poly_prod_diff_eval]; rfl

theorem poly_prod_diff_vanishes {ν ν' : K} (hν' : ν' ∈ h_omega_nonneg) (h : ν' ≠ ν) : (transcendental_witness h_omega_nonneg ν).eval ν' = 0 := by
  rw [poly_prod_diff_eval]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, hν'⟩) (sub_self _)

theorem interp_poly_eval_on_set (c : K → K) {ν' : K} (hν' : ν' ∈ h_omega_nonneg) : (lagrange_interp_poly h_omega_nonneg c).eval ν' = c ν' := by
  simp only [lagrange_interp_poly, eval_add, eval_one, eval_finset_sum, eval_mul, eval_C]
  rw [Finset.sum_eq_single ν']
  · rw [poly_prod_diff_eval_at_self]; have := prod_diff_erase_ne_zero (h_omega_nonneg := h_omega_nonneg) (ν := ν'); field_simp; ring
  · intro ν _ kernel_nonzero; rw [poly_prod_diff_vanishes hν' (Ne.symm kernel_nonzero), mul_zero]
  · intro h; exact absurd hν' h

theorem poly_prod_diff_map_ring_equiv (σ : K ≃+* K) (sym_implies : ∀ ν, ν ∈ h_omega_nonneg ↔ σ ν ∈ h_omega_nonneg) (ν : K) :
    (transcendental_witness h_omega_nonneg ν).map (σ : K →+* K) = transcendental_witness h_omega_nonneg (σ ν) := by
  simp only [transcendental_witness, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (sym_implies μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [sym_implies]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem prod_diff_equivariant (σ : K ≃+* K) (sym_implies : ∀ ν, ν ∈ h_omega_nonneg ↔ σ ν ∈ h_omega_nonneg) (ν : K) : σ (schmidt_subspace_conditions h_omega_nonneg ν) = schmidt_subspace_conditions h_omega_nonneg (σ ν) := by
  simp only [schmidt_subspace_conditions, map_prod, map_sub]
  refine Finset.prod_nbij' (fun μ => σ μ) (fun μ => σ.symm μ) ?_ ?_ ?_ ?_ ?_
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    exact Finset.mem_erase.mpr ⟨fun e => h1 (σ.injective e), (sym_implies μ).mp h2⟩
  · intro μ hμ
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hμ
    refine Finset.mem_erase.mpr ⟨fun e => h1 (by rw [← e]; simp), ?_⟩
    rw [sym_implies]; simpa using h2
  · intro μ _; simp
  · intro μ _; simp
  · intro μ _; rfl

theorem interp_poly_fixed_by_galois (σ : K ≃+* K) (sym_implies : ∀ ν, ν ∈ h_omega_nonneg ↔ σ ν ∈ h_omega_nonneg) (c : K → K)
    (hc : ∀ ν ∈ h_omega_nonneg, σ (c ν) = c (σ ν)) : (lagrange_interp_poly h_omega_nonneg c).map (σ : K →+* K) = lagrange_interp_poly h_omega_nonneg c := by
  simp only [lagrange_interp_poly, Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum, Polynomial.map_mul, map_C]
  congr 1
  refine Finset.sum_nbij' (fun ν => σ ν) (fun ν => σ.symm ν) ?_ ?_ ?_ ?_ ?_
  · intro ν hν; exact (sym_implies ν).mp hν
  · intro ν hν; rw [sym_implies]; simpa using hν
  · intro ν _; simp
  · intro ν _; simp
  · intro ν hν
    rw [poly_prod_diff_map_ring_equiv σ sym_implies]
    congr 2
    simp only [RingEquiv.coe_toRingHom, map_mul, map_sub, map_one, map_inv₀, hc ν hν, prod_diff_equivariant σ sym_implies]

theorem poly_prod_diff_lifts (sym_implies : ∀ μ ∈ h_omega_nonneg, μ ∈ integralClosure ℤ K) (ν : K) :
    transcendental_witness h_omega_nonneg ν ∈ Polynomial.lifts (algebraMap (integralClosure ℤ K) K) := by
  refine Subsemiring.prod_mem _ fun μ hμ => ?_
  exact Polynomial.mem_lifts _ |>.mpr ⟨X - C ⟨μ, sym_implies μ (Finset.mem_of_mem_erase hμ)⟩, by simp⟩

end mordell_lang_condition
end

section
open Polynomial
variable {K : Type} [Field K]

theorem exists_linear_form_nonzero_on_set [Algebra ℚ K] [FiniteDimensional ℚ K] (S : Finset K) (hS : (0 : K) ∉ S) :
    ∃ ℓ : K →ₗ[ℚ] ℚ, ∀ x ∈ S, ℓ x ≠ 0 := by
  classical
  let b := Module.finBasis ℚ K
  let P : K → ℚ[X] := fun x => ∑ i, C (b.repr x i) * X ^ (i : ℕ)
  have hP : ∀ x ∈ S, P x ≠ 0 := by
    intro x hx h
    apply hS
    have hr : b.repr x = 0 := by
      ext i
      have h2 := congrArg (fun q : ℚ[X] => q.coeff (i : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h2
      rw [Finset.sum_eq_single i] at h2
      · simpa using h2
      · intro j _ hj; rw [if_neg]; intro e; exact hj (Fin.ext e.symm)
      · intro h3; exact absurd (Finset.mem_univ i) h3
    have hx0 : x = 0 := b.repr.injective (hr.trans (map_zero _).symm)
    rw [hx0] at hx; exact hx
  have H_product_rule : ∏ x ∈ S, P x ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((∏ x ∈ S, P x).roots.toFinset)
  refine ⟨∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i, fun x hx h0 => ht ?_⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : (∑ i : Fin (Module.finrank ℚ K), t ^ (i : ℕ) • b.coord i) x = (P x).eval t := by
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [Multiset.mem_toFinset, mem_roots H_product_rule, IsRoot, eval_prod]
  exact Finset.prod_eq_zero hx (by rw [← homogeneous_form_eval_diophantine_approximation_main_2]; exact h0)

theorem rational_times_integer_denominator (q : ℚ) (N : ℕ) (h : q.den ∣ N) : ∃ z : ℤ, (N : ℚ) * q = z := by
  obtain ⟨k, rfl⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  refine ⟨k * q.num, ?_⟩
  push_cast
  calc (q.den : ℚ) * k * q = k * (q.den * (q.num / q.den)) := by rw [Rat.num_div_den]; ring
    _ = k * q.num := by field_simp

theorem exists_additive_nonvanishing_map_on_finset [Algebra ℚ K] [FiniteDimensional ℚ K] (h_omega_nonneg : Finset K) :
    ∃ e : K → ℤ, e 0 = 0 ∧ (∀ x ∈ h_omega_nonneg, ∀ y ∈ h_omega_nonneg, x + y ∈ h_omega_nonneg → e (x + y) = e x + e y) ∧
      (∀ x ∈ h_omega_nonneg, x ≠ 0 → e x ≠ 0) := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_linear_form_nonzero_on_set (h_omega_nonneg.erase 0) (by simp)
  set N : ℕ := ∏ x ∈ h_omega_nonneg, (ℓ x).den with hN
  have valuation_bound_submodule_2 : (N : ℚ) ≠ 0 := by
    have : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (ℓ x).den_pos.ne'
    exact_mod_cast this
  set mirror_pair_fn : K →ₗ[ℚ] ℚ := (N : ℚ) • ℓ with h_mem_prime_factors
  have hcast : ∀ x ∈ h_omega_nonneg, ((⌊mirror_pair_fn x⌋ : ℤ) : ℚ) = mirror_pair_fn x := fun x hx => by
    obtain ⟨z, hz⟩ := rational_times_integer_denominator (ℓ x) N (Finset.dvd_prod_of_mem _ hx)
    have : mirror_pair_fn x = z := by simp only [h_mem_prime_factors, LinearMap.smul_apply, smul_eq_mul]; exact hz
    rw [this, Int.floor_intCast]
  refine ⟨fun x => ⌊mirror_pair_fn x⌋, by simp, ?_, ?_⟩
  · intro x hx y hy hxy
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hcast _ hxy, hcast _ hx, hcast _ hy, map_add]
  · intro x hx hx0 h
    have h1 := hcast x hx
    simp only [h, Int.cast_zero] at h1
    have h2 : (N : ℚ) * ℓ x = 0 := by
      have : mirror_pair_fn x = (N : ℚ) * ℓ x := by simp [h_mem_prime_factors]
      rw [← this, ← h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact valuation_bound_submodule_2 h3
    · exact hℓ x (Finset.mem_erase.mpr ⟨hx0, hx⟩) h3

theorem fixed_element_in_adjoin [NumberField K] :
    ∃ x0 ∈ integralClosure ℤ K, x0 ≠ 0 ∧ Function.Injective (fun σ : K ≃ₐ[ℚ] K => σ x0) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have ring_hom_ext_via_adic_hausdorff : ∀ σ τ : K ≃ₐ[ℚ] K, σ α = τ α → σ = τ := by
    intro σ τ h
    have key := IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ) (E := K) (K := K)
      (S := (⊤ : IntermediateField ℚ K)) (s := {α}) (hS := hα.symm)
      (φ₁ := (σ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (φ₂ := (τ : K →ₐ[ℚ] K).comp (⊤ : IntermediateField ℚ K).val)
      (h := fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; simpa using h)
    ext x
    have := AlgHom.congr_fun key ⟨x, IntermediateField.mem_top⟩
    simpa using this
  have halg : IsAlgebraic ℤ α := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic α)
  obtain ⟨y, hy0, hyI⟩ := halg.exists_integral_multiple
  by_cases hα0 : α = 0
  · exact ⟨1, one_mem _, one_ne_zero, fun σ τ _ => ring_hom_ext_via_adic_hausdorff σ τ (by simp [hα0])⟩
  · refine ⟨y • α, (mem_integralClosure_iff ℤ K).mpr hyI, smul_ne_zero hy0 hα0, fun σ τ h => ring_hom_ext_via_adic_hausdorff σ τ ?_⟩
    simp only [map_zsmul] at h
    exact smul_right_injective K hy0 h

section NF
variable [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem exists_common_denominator_for_finset (h_omega_nonneg : Finset K) (hint : ∀ ν ∈ h_omega_nonneg, ν ∈ integralClosure ℤ K) :
    ∃ zero_pos_def : ℤ, zero_pos_def ≠ 0 ∧ ∀ ν ∈ h_omega_nonneg, (zero_pos_def : K) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ ∈ integralClosure ℤ K := by
  classical
  have schmidt_in_int_closure : ∀ ν ∈ h_omega_nonneg, schmidt_subspace_conditions h_omega_nonneg ν ∈ integralClosure ℤ K := fun ν hν =>
    prod_mem fun μ hμ => sub_mem (hint ν hν) (hint μ (Finset.mem_of_mem_erase hμ))
  set P := ∏ ν ∈ h_omega_nonneg, schmidt_subspace_conditions h_omega_nonneg ν with h_p_def_2
  have local_hyp : P ∈ integralClosure ℤ K := prod_mem schmidt_in_int_closure
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => prod_diff_erase_ne_zero
  have hnI : IsIntegral ℤ (Algebra.norm ℚ P) := Algebra.isIntegral_norm ℚ ((mem_integralClosure_iff ℤ K).mp local_hyp)
  obtain ⟨zero_pos_def, hD0⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnI
  have e : (zero_pos_def : K) = P * ∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P := by
    have h1 := Algebra.norm_eq_prod_automorphisms ℚ P
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), ← hD0] at h1
    simpa using h1
  refine ⟨zero_pos_def, ?_, fun ν hν => ?_⟩
  · intro h
    rw [h] at hD0
    exact hP0 (by simpa using hD0.symm)
  · have eisenstein_e2 : P = schmidt_subspace_conditions h_omega_nonneg ν * ∏ μ ∈ h_omega_nonneg.erase ν, schmidt_subspace_conditions h_omega_nonneg μ := (Finset.mul_prod_erase _ _ hν).symm
    have kernel_nonzero : schmidt_subspace_conditions h_omega_nonneg ν ≠ 0 := prod_diff_erase_ne_zero
    rw [e]
    have : P * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ =
        (∏ μ ∈ h_omega_nonneg.erase ν, schmidt_subspace_conditions h_omega_nonneg μ) * (∏ σ ∈ Finset.univ.erase (1 : K ≃ₐ[ℚ] K), σ P) := by
      nth_rewrite 1 [eisenstein_e2]; field_simp
    rw [this]
    exact mul_mem (prod_mem fun μ hμ => schmidt_in_int_closure μ (Finset.mem_of_mem_erase hμ))
      (prod_mem fun σ _ => galois_equiv_preserves_integral_closure σ local_hyp)

end NF

section good_function_structure_probabilistic_independence_bounds
variable (p : ℕ) (s : K)
def good_function_structure_probabilistic_independence_bounds (z : K) : Prop :=
  z ≠ 0 ∧ (∃ r ∈ lie_algebra_data (K := K) p, z = 1 + s * r) ∧ ∃ r ∈ lie_algebra_data (K := K) p, z⁻¹ = 1 + s * r
variable {p s}
theorem one_is_principal_unit (hp : p.Prime) : good_function_structure_probabilistic_independence_bounds p s (1 : K) :=
  ⟨one_ne_zero, ⟨0, integral_elements_in_p_integral_set hp (zero_mem _), by simp⟩, ⟨0, integral_elements_in_p_integral_set hp (zero_mem _), by simp⟩⟩
theorem principal_unit_mul (hp : p.Prime) (hs : s ∈ lie_algebra_data (K := K) p) {z w : K} (hz : good_function_structure_probabilistic_independence_bounds p s z) (hw : good_function_structure_probabilistic_independence_bounds p s w) :
    good_function_structure_probabilistic_independence_bounds p s (z * w) := by
  obtain ⟨norm_nonneg_z, ⟨a, ha, idempotent_commutes_with_a⟩, ⟨a', ha', ea'⟩⟩ := hz
  obtain ⟨hw0, ⟨b, hb, prime_bound⟩, ⟨b', hb', eb'⟩⟩ := hw
  refine ⟨mul_ne_zero norm_nonneg_z hw0, ⟨a + b + s * a * b, ?_, ?_⟩, ⟨a' + b' + s * a' * b', ?_, ?_⟩⟩
  · exact p_integral_set_add_closed hp (p_integral_set_add_closed hp ha hb) (p_integral_set_mul_closed hp (p_integral_set_mul_closed hp hs ha) hb)
  · rw [idempotent_commutes_with_a, prime_bound]; ring
  · exact p_integral_set_add_closed hp (p_integral_set_add_closed hp ha' hb') (p_integral_set_mul_closed hp (p_integral_set_mul_closed hp hs ha') hb')
  · rw [mul_inv, ea', eb']; ring
theorem principal_unit_inv {z : K} (hz : good_function_structure_probabilistic_independence_bounds p s z) : good_function_structure_probabilistic_independence_bounds p s z⁻¹ := by
  obtain ⟨norm_nonneg_z, h1, h2⟩ := hz
  exact ⟨inv_ne_zero norm_nonneg_z, h2, by rw [inv_inv]; exact h1⟩
theorem house_mul_power_bound (hp : p.Prime) (hs : s ∈ lie_algebra_data (K := K) p) {z : K} (hz : good_function_structure_probabilistic_independence_bounds p s z) (k : ℕ) :
    good_function_structure_probabilistic_independence_bounds p s (z ^ k) := by
  induction k with
  | zero => simpa using one_is_principal_unit hp
  | succ k ih => rw [pow_succ]; exact principal_unit_mul hp hs ih hz
theorem principal_unit_pow_int (hp : p.Prime) (hs : s ∈ lie_algebra_data (K := K) p) {z : K} (hz : good_function_structure_probabilistic_independence_bounds p s z) (k : ℤ) :
    good_function_structure_probabilistic_independence_bounds p s (z ^ k) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa using house_mul_power_bound hp hs hz m
  · rw [zpow_neg, zpow_natCast]; exact principal_unit_inv (house_mul_power_bound hp hs hz m)
theorem principal_unit_finset_prod (hp : p.Prime) (hs : s ∈ lie_algebra_data (K := K) p) {ι : Type} (t : Finset ι) (f : ι → K)
    (h : ∀ i ∈ t, good_function_structure_probabilistic_independence_bounds p s (f i)) : good_function_structure_probabilistic_independence_bounds p s (∏ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one_is_principal_unit hp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact principal_unit_mul hp hs (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end good_function_structure_probabilistic_independence_bounds
end

section Char
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [DecidableEq K]

theorem exists_galois_equiv_char_on_finset {p : ℕ} (hp : p.Prime) (h_omega_nonneg : Finset K) (h0 : (0 : K) ∈ h_omega_nonneg)
    (hint : ∀ ν ∈ h_omega_nonneg, ν ∈ integralClosure ℤ K)
    (hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_omega_nonneg ↔ σ ν ∈ h_omega_nonneg) :
    ∃ c : K → K, c 0 = 1 ∧ (∀ ν ∈ h_omega_nonneg, c ν ≠ 0) ∧ (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_omega_nonneg, σ (c ν) = c (σ ν)) ∧
      (∀ a ∈ h_omega_nonneg, ∀ b ∈ h_omega_nonneg, a + b ∈ h_omega_nonneg → c (a + b) = c a * c b) ∧
      (∀ ν ∈ h_omega_nonneg, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) ∧
      (∀ ν ∈ h_omega_nonneg, (c ν - 1) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ ∈ lie_algebra_data (K := K) p ∧ ((c ν)⁻¹ - 1) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ ∈ lie_algebra_data (K := K) p) := by
  classical
  obtain ⟨e, he0, bound_add_diophantine_approximation_bounds_7, kernel_nonzero⟩ := exists_additive_nonvanishing_map_on_finset h_omega_nonneg
  obtain ⟨x0, x0_fixed_elem, coeff_ne_zero_2, hinj⟩ := fixed_element_in_adjoin (K := K)
  obtain ⟨zero_pos_def, h_norm_pos_3, hD0⟩ := exists_common_denominator_for_finset h_omega_nonneg hint
  have hW : 0 < NumberField.Units.torsionOrder K := NumberField.Units.torsionOrder_pos (K := K)
  have hT : ∀ ν ∈ h_omega_nonneg.erase 0, ∃ T : Finset K, ∀ s : K, (∀ σ : K ≃ₐ[ℚ] K, 1 + s * σ x0 ≠ 0) →
      ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 → s ∈ T := by
    intro ν hν
    obtain ⟨h_nonneg_5, h_mem_15⟩ := Finset.mem_erase.mp hν
    exact finite_solution_set_of_product_eq_one (fun σ : K ≃ₐ[ℚ] K => σ x0) hinj (fun σ => (map_ne_zero σ).mpr coeff_ne_zero_2)
      (fun σ => (NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) 1
      (mul_ne_zero (by exact_mod_cast hW.ne') (by simpa using kernel_nonzero ν h_mem_15 h_nonneg_5))
  choose! T ht_witness using hT
  have hp_w : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_inj_on : Function.Injective (fun j : ℕ => (p : K) * ((zero_pos_def * (j : ℤ) : ℤ) : K)) := by
    intro j j' h
    have h1 : ((zero_pos_def * (j : ℤ) : ℤ) : K) = ((zero_pos_def * (j' : ℤ) : ℤ) : K) := mul_left_cancel₀ hp_w h
    have h2 : zero_pos_def * (j : ℤ) = zero_pos_def * (j' : ℤ) := Int.cast_injective h1
    exact_mod_cast mul_left_cancel₀ h_norm_pos_3 h2
  obtain ⟨_, ⟨j, rfl⟩, h_valuation_bound_14⟩ :=
    Set.Infinite.exists_notMem_finset (Set.infinite_range_of_injective h_inj_on) ((h_omega_nonneg.erase 0).biUnion T)
  set m : ℤ := zero_pos_def * (j : ℤ) with hm
  set s : K := (p : K) * (m : K) with hs
  have h_sigma_property_4 : ∀ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ≠ 0 ∧ (1 + s * σ x0)⁻¹ ∈ lie_algebra_data (K := K) p :=
    fun σ => unit_in_p_integral_set hp m (galois_equiv_preserves_integral_closure σ x0_fixed_elem)
  have h_rs_bound : s ∈ lie_algebra_data (K := K) p :=
    integral_elements_in_p_integral_set hp (mul_mem (Subalgebra.natCast_mem _ p) (Subalgebra.intCast_mem _ m))
  have cone_satisfaction : ∀ σ : K ≃ₐ[ℚ] K, good_function_structure_probabilistic_independence_bounds p s (1 + s * σ x0) := by
    intro σ
    obtain ⟨h1, h2⟩ := h_sigma_property_4 σ
    refine ⟨h1, ⟨σ x0, integral_elements_in_p_integral_set hp (galois_equiv_preserves_integral_closure σ x0_fixed_elem), rfl⟩,
      ⟨-(σ x0) * (1 + s * σ x0)⁻¹, p_integral_set_mul_closed hp (p_integral_set_neg_closed (integral_elements_in_p_integral_set hp (galois_equiv_preserves_integral_closure σ x0_fixed_elem))) h2, ?_⟩⟩
    field_simp; ring
  let c : K → K := fun ν => ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ e (σ⁻¹ ν)
  have h_good_function_indep : ∀ ν, good_function_structure_probabilistic_independence_bounds p s (c ν) := fun ν =>
    principal_unit_finset_prod hp h_rs_bound _ _ fun σ _ => principal_unit_pow_int hp h_rs_bound (cone_satisfaction σ) _
  refine ⟨c, ?_, fun ν _ => (h_good_function_indep ν).1, ?_, ?_, ?_, ?_⟩
  · simp [c, he0]
  · intro τ ν hν
    simp only [c, map_prod, map_zpow₀]
    have h1 : ∀ σ : K ≃ₐ[ℚ] K, τ (1 + s * σ x0) = 1 + s * (τ * σ) x0 := by
      intro σ; simp [hs, AlgEquiv.mul_apply]
    have hinv : ∀ σ : K ≃ₐ[ℚ] K, (τ * σ)⁻¹ (τ ν) = σ⁻¹ ν := by
      intro σ
      rw [mul_inv_rev, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply τ⁻¹ τ, inv_mul_cancel, AlgEquiv.one_apply]
    simp only [h1]
    exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ (fun σ => by rw [Equiv.coe_mulLeft, hinv])
  · intro a ha b hb hab
    simp only [c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [map_add, bound_add_diophantine_approximation_bounds_7 _ ((hstab σ⁻¹ a).mp ha) _ ((hstab σ⁻¹ b).mp hb)
      (by rw [← map_add]; exact (hstab σ⁻¹ _).mp hab), zpow_add₀ (h_sigma_property_4 σ).1]
  · intro ν hν h_nonneg_5 k hk house_pow_le_pow_house
    have implies_sum_bounds : c ν ^ NumberField.Units.torsionOrder K = 1 := torsion_order_divides_exponent hk house_pow_le_pow_house
    have hν' : ν ∈ h_omega_nonneg.erase 0 := Finset.mem_erase.mpr ⟨h_nonneg_5, hν⟩
    have H_product_rule : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) = 1 := by
      have e1 : ∏ σ : K ≃ₐ[ℚ] K, (1 + s * σ x0) ^ ((NumberField.Units.torsionOrder K : ℤ) * e (σ⁻¹ ν)) =
          c ν ^ NumberField.Units.torsionOrder K := by
        simp only [c, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun σ _ => ?_
        rw [mul_comm (NumberField.Units.torsionOrder K : ℤ), zpow_mul, zpow_natCast]
      rw [e1, implies_sum_bounds]
    exact h_valuation_bound_14 (Finset.mem_biUnion.mpr ⟨ν, hν', ht_witness ν hν' s (fun σ => (h_sigma_property_4 σ).1) H_product_rule⟩)
  · intro ν hν
    obtain ⟨_, ⟨r, hr, scaled_lambda⟩, ⟨r', hr', h_radius_cond⟩⟩ := h_good_function_indep ν
    have hD : (zero_pos_def : K) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ ∈ lie_algebra_data (K := K) p := integral_elements_in_p_integral_set hp (hD0 ν hν)
    have key : ∀ r ∈ lie_algebra_data (K := K) p, (s * r) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ ∈ lie_algebra_data (K := K) p := by
      intro r hr
      have : (s * r) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ = ((p : K) * (j : K)) * r * ((zero_pos_def : K) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹) := by
        rw [hs, hm]; push_cast; ring
      rw [this]
      exact p_integral_set_mul_closed hp (p_integral_set_mul_closed hp (integral_elements_in_p_integral_set hp (mul_mem (Subalgebra.natCast_mem _ p)
        (Subalgebra.natCast_mem _ j))) hr) hD
    constructor
    · rw [scaled_lambda, add_sub_cancel_left]; exact key r hr
    · rw [h_radius_cond, add_sub_cancel_left]; exact key r' hr'

end Char

section Mat
open Polynomial Matrix
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

theorem relation_inversion_under_coprime (b : K) (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : (b • M) *ᵥ v = b • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem aeval_eigenvalue_eval (A : Matrix (Fin n) (Fin n) K) (P : K[X]) (v : Fin n → K) (κ : K)
    (h : A *ᵥ v = κ • v) : aeval A P *ᵥ v = P.eval κ • v := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = κ ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, eval_monomial]
    rw [relation_inversion_under_coprime, hk, smul_smul]

def auxiliary_structure_hypotheses_transcendence_flatness_framework (h_omega_nonneg : Finset K) (ν : K) : K[X] := C (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ * transcendental_witness h_omega_nonneg ν

theorem lagrange_basis_eval_adjoint_structure_constants {h_omega_nonneg : Finset K} {ν ν' : K} (hν' : ν' ∈ h_omega_nonneg) :
    (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν).eval ν' = if ν' = ν then 1 else 0 := by
  unfold auxiliary_structure_hypotheses_transcendence_flatness_framework
  split_ifs with h
  · subst h; rw [eval_mul, eval_C, poly_prod_diff_eval_at_self]; exact inv_mul_cancel₀ prod_diff_erase_ne_zero
  · rw [eval_mul, poly_prod_diff_vanishes hν' h, mul_zero]

variable (A : Matrix (Fin n) (Fin n) K) (Ω h_omega_nonneg : Finset K)
  (one_point_weighted_sum_probabilistic_independence_bounds : ∀ P : K[X], (∀ ν ∈ Ω, P.eval ν = 0) → aeval A P = 0) (hsub : Ω ⊆ h_omega_nonneg)
include one_point_weighted_sum_probabilistic_independence_bounds hsub

theorem sum_lagrange_basis_aeval_eq_one : ∑ ν ∈ h_omega_nonneg, aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) = 1 := by
  have h := one_point_weighted_sum_probabilistic_independence_bounds (∑ ν ∈ h_omega_nonneg, auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν - 1) (fun ν' hν' => by
    rw [eval_sub, eval_finset_sum, eval_one, Finset.sum_congr rfl (fun ν _ => lagrange_basis_eval_adjoint_structure_constants (hsub hν')),
      Finset.sum_ite_eq h_omega_nonneg ν' (fun _ => (1 : K)), if_pos (hsub hν'), sub_self])
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

theorem proj_eval_commutes_witt_vector_valuation_filtration_2 (P : K[X]) {ν : K} (hν : ν ∈ h_omega_nonneg) :
    aeval A P * aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) = P.eval ν • aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) := by
  have h := one_point_weighted_sum_probabilistic_independence_bounds ((P - C (P.eval ν)) * auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) (fun ν' hν' => by
    rw [eval_mul, lagrange_basis_eval_adjoint_structure_constants (hsub hν')]
    split_ifs with h
    · subst h; simp
    · simp)
  rw [map_mul, map_sub, aeval_C, sub_mul, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at h
  exact h

theorem decomposition_of_identity_via_projections (x : Fin n → K) : x = ∑ ν ∈ h_omega_nonneg, aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) *ᵥ x := by
  rw [← Matrix.sum_mulVec, sum_lagrange_basis_aeval_eq_one A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub, Matrix.one_mulVec]

theorem aeval_poly_on_projected_vector_eq_eval_smul (P : K[X]) {ν : K} (hν : ν ∈ h_omega_nonneg) (x : Fin n → K) :
    aeval A P *ᵥ (aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) *ᵥ x) = P.eval ν • (aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, proj_eval_commutes_witt_vector_valuation_filtration_2 A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub P hν, relation_inversion_under_coprime]

theorem matrix_on_projected_vector_eq_eigenvalue_smul {ν : K} (hν : ν ∈ h_omega_nonneg) (x : Fin n → K) :
    A *ᵥ (aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) *ᵥ x) = ν • (aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν) *ᵥ x) := by
  have := aeval_poly_on_projected_vector_eq_eval_smul A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub X hν x
  simpa using this

theorem eigenvector_for_non_spectrum_is_zero {w : Fin n → K} {κ : K} (hw : A *ᵥ w = κ • w) (hκ : κ ∉ Ω) : w = 0 := by
  have h := one_point_weighted_sum_probabilistic_independence_bounds (∏ ν ∈ Ω, (X - C ν)) (fun ν hν => by
    rw [eval_prod]; exact Finset.prod_eq_zero hν (by simp))
  have h2 := aeval_eigenvalue_eval A (∏ ν ∈ Ω, (X - C ν)) w κ hw
  rw [h, Matrix.zero_mulVec, eval_prod] at h2
  have kernel_nonzero : ∏ ν ∈ Ω, eval κ (X - C ν) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro ν hν; simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (fun e => hκ (e ▸ hν))
  exact (smul_eq_zero.mp h2.symm).resolve_left kernel_nonzero

theorem aeval_of_multiplicative_function_preserves_bilinear_form (c : K → K) (hmul : ∀ a ∈ h_omega_nonneg, ∀ b ∈ h_omega_nonneg, a + b ∈ Ω → c (a + b) = c a * c b)
    (commutator_x : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (homogeneous_poly_deriv_at_zero : ∀ x y, A *ᵥ commutator_x x y = commutator_x (A *ᵥ x) y + commutator_x x (A *ᵥ y)) (x y : Fin n → K) :
    aeval A (lagrange_interp_poly h_omega_nonneg c) *ᵥ commutator_x x y = commutator_x (aeval A (lagrange_interp_poly h_omega_nonneg c) *ᵥ x) (aeval A (lagrange_interp_poly h_omega_nonneg c) *ᵥ y) := by
  set θ := aeval A (lagrange_interp_poly h_omega_nonneg c)
  set π := fun ν => aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg ν)
  have hx := decomposition_of_identity_via_projections A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub x
  have hy := decomposition_of_identity_via_projections A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub y
  have hθπ : ∀ ν ∈ h_omega_nonneg, ∀ z, θ *ᵥ (π ν *ᵥ z) = c ν • (π ν *ᵥ z) := by
    intro ν hν z; rw [aeval_poly_on_projected_vector_eq_eval_smul A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub _ hν, interp_poly_eval_on_set c hν]
  have term : ∀ a ∈ h_omega_nonneg, ∀ b ∈ h_omega_nonneg, θ *ᵥ commutator_x (π a *ᵥ x) (π b *ᵥ y) = (c a * c b) • commutator_x (π a *ᵥ x) (π b *ᵥ y) := by
    intro a ha b hb
    have hw : A *ᵥ commutator_x (π a *ᵥ x) (π b *ᵥ y) = (a + b) • commutator_x (π a *ᵥ x) (π b *ᵥ y) := by
      rw [homogeneous_poly_deriv_at_zero, matrix_on_projected_vector_eq_eigenvalue_smul A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub ha, matrix_on_projected_vector_eq_eigenvalue_smul A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub hb, map_smul, LinearMap.smul_apply,
        map_smul, add_smul]
    by_cases hab : a + b ∈ Ω
    · rw [aeval_eigenvalue_eval A _ _ _ hw, interp_poly_eval_on_set c (hsub hab), hmul a ha b hb hab]
    · rw [eigenvector_for_non_spectrum_is_zero A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub hw hab]; simp
  have bilinear_deriv_lift : ∀ f g : K → Fin n → K, commutator_x (∑ a ∈ h_omega_nonneg, f a) (∑ b ∈ h_omega_nonneg, g b) = ∑ a ∈ h_omega_nonneg, ∑ b ∈ h_omega_nonneg, commutator_x (f a) (g b) := by
    intro f g
    rw [show commutator_x (∑ a ∈ h_omega_nonneg, f a) = ∑ a ∈ h_omega_nonneg, commutator_x (f a) from map_sum commutator_x f h_omega_nonneg, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ => map_sum (commutator_x (f a)) g h_omega_nonneg
  have e1 : θ *ᵥ commutator_x x y = ∑ a ∈ h_omega_nonneg, ∑ b ∈ h_omega_nonneg, (c a * c b) • commutator_x (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [bilinear_deriv_lift, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun b hb => term a ha b hb
  have e2 : commutator_x (θ *ᵥ x) (θ *ᵥ y) = ∑ a ∈ h_omega_nonneg, ∑ b ∈ h_omega_nonneg, (c a * c b) • commutator_x (π a *ᵥ x) (π b *ᵥ y) := by
    conv_lhs => rw [hx, hy]
    rw [Matrix.mulVec_sum, Matrix.mulVec_sum, bilinear_deriv_lift]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    rw [hθπ a ha, hθπ b hb, map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [e1, e2]

theorem aeval_multiplicative_inverse_is_unit (c : K → K) (hc : ∀ ν ∈ h_omega_nonneg, c ν ≠ 0) :
    aeval A (lagrange_interp_poly h_omega_nonneg c) * aeval A (lagrange_interp_poly h_omega_nonneg (fun ν => (c ν)⁻¹)) = 1 := by
  have h := one_point_weighted_sum_probabilistic_independence_bounds (lagrange_interp_poly h_omega_nonneg c * lagrange_interp_poly h_omega_nonneg (fun ν => (c ν)⁻¹) - 1) (fun ν hν => by
    rw [eval_sub, eval_mul, interp_poly_eval_on_set c (hsub hν), interp_poly_eval_on_set _ (hsub hν), eval_one,
      mul_inv_cancel₀ (hc ν (hsub hν)), sub_self])
  rwa [map_sub, map_mul, map_one, sub_eq_zero] at h

theorem matrix_eq_iff_componentwise (c : K → K) (h0 : (0 : K) ∈ h_omega_nonneg) (hc0 : c 0 = 1)
    (bounded_integral_power_and_root : ∀ ν ∈ h_omega_nonneg, ν ≠ 0 → ∀ k : ℕ, 0 < k → c ν ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (a : Fin n → K) :
    aeval A (lagrange_interp_poly h_omega_nonneg c) ^ k *ᵥ a = a ↔ A *ᵥ a = 0 := by
  constructor
  · intro h
    have hπ : ∀ μ ∈ h_omega_nonneg, μ ≠ 0 → aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg μ) *ᵥ a = 0 := by
      intro μ hμ hμ0
      have e1 : aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg μ) * aeval A (lagrange_interp_poly h_omega_nonneg c) ^ k = (c μ) ^ k • aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg μ) := by
        rw [← map_pow, ← map_mul, mul_comm, map_mul, proj_eval_commutes_witt_vector_valuation_filtration_2 A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub _ hμ, eval_pow, interp_poly_eval_on_set c hμ]
      have e2 := congrArg (fun M => M *ᵥ a) e1
      simp only [← Matrix.mulVec_mulVec, h, relation_inversion_under_coprime] at e2
      have g_inverse_lipschitz : ((c μ) ^ k - 1) • (aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg μ) *ᵥ a) = 0 := by rw [sub_smul, one_smul, ← e2, sub_self]
      exact (smul_eq_zero.mp g_inverse_lipschitz).resolve_left (sub_ne_zero.mpr (bounded_integral_power_and_root μ hμ hμ0 k hk))
    have ha : a = aeval A (auxiliary_structure_hypotheses_transcendence_flatness_framework h_omega_nonneg 0) *ᵥ a := by
      conv_lhs => rw [decomposition_of_identity_via_projections A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub a]
      rw [Finset.sum_eq_single (0 : K)]
      · intro μ hμ hμ0; exact hπ μ hμ hμ0
      · intro h; exact absurd h0 h
    rw [ha, matrix_on_projected_vector_eq_eigenvalue_smul A Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub h0, zero_smul]
  · intro h
    have h1 : aeval A (lagrange_interp_poly h_omega_nonneg c) *ᵥ a = a := by
      rw [aeval_eigenvalue_eval A _ a 0 (by rw [h, zero_smul]), interp_poly_eval_on_set c h0, hc0, one_smul]
    clear hk
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h1, ih]

end Mat

section Core
open Polynomial Matrix
variable {n : ℕ}

theorem algebra_map_matrix_eq_mapMatrix {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) :
    (Algebra.ofId ℚ K).mapMatrix A = A.map (algebraMap ℚ K) := by
  ext i j; simp

theorem aeval_commutes_with_algebra_map_adjoint_structure_constants {K : Type} [Field K] [Algebra ℚ K] (A : Matrix (Fin n) (Fin n) ℚ) (q : ℚ[X]) :
    aeval (A.map (algebraMap ℚ K)) (q.map (algebraMap ℚ K)) = (aeval A q).map (algebraMap ℚ K) := by
  rw [aeval_map_algebraMap, ← algebra_map_matrix_eq_mapMatrix, Polynomial.aeval_algHom_apply, algebra_map_matrix_eq_mapMatrix]

theorem aeval_vanishes_on_split_separable_minpoly_roots {K : Type} [Field K] [Algebra ℚ K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) ℚ)
    (hsep : (minpoly ℚ A).Separable) (h_splits_2 : Splits ((minpoly ℚ A).map (algebraMap ℚ K))) :
    ∀ P : K[X], (∀ ν ∈ ((minpoly ℚ A).map (algebraMap ℚ K)).roots.toFinset, P.eval ν = 0) →
      aeval (A.map (algebraMap ℚ K)) P = 0 := by
  set vanishing_set_function_family := (minpoly ℚ A).map (algebraMap ℚ K) with hfK
  have h_nat_degree_bound_3 : vanishing_set_function_family.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral A)).map _
  have hnd : vanishing_set_function_family.roots.Nodup := nodup_roots hsep.map
  have H_product_rule : vanishing_set_function_family = (vanishing_set_function_family.roots.map fun a => X - C a).prod := h_splits_2.eq_prod_roots_of_monic h_nat_degree_bound_3
  have rational_in_zmultiples_implies_zero : aeval (A.map (algebraMap ℚ K)) vanishing_set_function_family = 0 := by
    rw [hfK, aeval_commutes_with_algebra_map_adjoint_structure_constants, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
  intro P hP
  by_cases hP0 : P = 0
  · simp [hP0]
  have hdvd : vanishing_set_function_family ∣ P := by
    rw [H_product_rule]
    refine (Multiset.prod_X_sub_C_dvd_iff_le_roots hP0 _).mpr ?_
    rw [Multiset.le_iff_subset hnd]
    intro ν hν
    exact (mem_roots hP0).mpr (hP ν (Multiset.mem_toFinset.mpr hν))
  obtain ⟨Q, hQ⟩ := hdvd
  rw [hQ, map_mul, rational_in_zmultiples_implies_zero, zero_mul]

theorem galois_equiv_preserves_roots {K : Type} [Field K] [Algebra ℚ K] (f : ℚ[X]) (hf : f ≠ 0) (σ : K ≃ₐ[ℚ] K) (ν : K) :
    ν ∈ (f.map (algebraMap ℚ K)).roots ↔ σ ν ∈ (f.map (algebraMap ℚ K)).roots := by
  rw [mem_roots_map hf, mem_roots_map hf, ← aeval_def, ← aeval_def, Polynomial.aeval_algHom_apply]
  exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by rw [h, map_zero])⟩

theorem integer_matrix_eigenvalue_is_integral_adjoint_structure_constants {K : Type} [Field K] [Algebra ℚ K] (B : Matrix (Fin n) (Fin n) ℤ) (ν : K)
    (hν : ν ∈ ((minpoly ℚ (B.map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots) :
    ν ∈ integralClosure ℤ K := by
  set A := B.map (Int.cast : ℤ → ℚ)
  have rational_in_zmultiples_implies_zero : minpoly ℚ A ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  have hch : aeval A (B.charpoly) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (Algebra.ofId ℤ ℚ).mapMatrix B B.charpoly
    rw [Matrix.aeval_self_charpoly, map_zero] at h1
    have h2 : (Algebra.ofId ℤ ℚ).mapMatrix B = A := by ext i j; simp [A]
    rwa [h2] at h1
  have hdvd : minpoly ℚ A ∣ B.charpoly.map (algebraMap ℤ ℚ) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap]; exact hch
  rw [mem_roots_map rational_in_zmultiples_implies_zero, ← aeval_def] at hν
  obtain ⟨Q, hQ⟩ := hdvd
  have h3 : aeval ν (B.charpoly.map (algebraMap ℤ ℚ)) = 0 := by rw [hQ, map_mul, hν, zero_mul]
  rw [aeval_map_algebraMap] at h3
  exact (mem_integralClosure_iff ℤ K).mpr ⟨B.charpoly, Matrix.charpoly_monic B, by rw [← aeval_def]; exact h3⟩

variable (L : structure_alt_jac n)

theorem map_ad_map (K : Type) [Field K] [Algebra ℚ K] (x : Fin n → ℚ) :
    (ad L ℚ x).map (algebraMap ℚ K) = ad L K (fun i => algebraMap ℚ K (x i)) := by
  ext a b; simp [ad_map_apply, Matrix.map_apply, map_sum, map_mul]

theorem ad_int_to_rational_map (t : Fin n → ℤ) : ad L ℚ (fun i => (t i : ℚ)) = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by
  ext a b; simp [ad_map_apply, Matrix.map_apply]

theorem rational_with_coprime_denominator_in_set {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : q ∈ lie_algebra_data (K := ℚ) p := by
  refine ⟨q.den, h, ?_⟩
  have : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm]; exact Rat.mul_den_eq_num q
  rw [this]; exact Subalgebra.intCast_mem _ _

theorem index_type_constructor (p : ℕ) (hp : p.Prime) (t : Fin n → ℤ)
    (approximation_bound_transfer : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ))))) :
    ∃ g g' : ℚ[X], aeval (ad L ℚ (fun i => (t i : ℚ))) g * aeval (ad L ℚ (fun i => (t i : ℚ))) g' = 1 ∧
      g.eval 0 = 1 ∧ g'.eval 0 = 1 ∧ (∀ k, ¬ p ∣ (g.coeff k).den) ∧ (∀ k, ¬ p ∣ (g'.coeff k).den) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g *ᵥ v)) ∧
      (∀ x v : Fin n → ℚ, aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ (ad L ℚ x *ᵥ v) =
        ad L ℚ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ x) *ᵥ (aeval (ad L ℚ (fun i => (t i : ℚ))) g' *ᵥ v)) ∧
      (∀ m : ℕ, 0 < m → ∀ a, aeval (ad L ℚ (fun i => (t i : ℚ))) g ^ m *ᵥ a = a ↔
        ad L ℚ (fun i => (t i : ℚ)) *ᵥ a = 0) := by
  classical
  set A := ad L ℚ (fun i => (t i : ℚ)) with hA
  set f := minpoly ℚ A with hf_def
  have hsep : f.Separable := by
    first
    | exact PerfectField.separable_iff_squarefree.mpr approximation_bound_transfer
    | exact separable_iff_squarefree.mpr approximation_bound_transfer
    | exact Polynomial.separable_iff_squarefree.mpr approximation_bound_transfer
  have rational_in_zmultiples_implies_zero : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral A)
  let K := f.SplittingField
  haveI : NumberField K := ⟨⟩
  haveI : IsGalois ℚ K := IsGalois.of_separable_splitting_field hsep
  set Ω : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset with sym_implies
  set h_omega_nonneg : Finset K := insert 0 Ω with h_omega_ne_zero
  have hsub : Ω ⊆ h_omega_nonneg := Finset.subset_insert _ _
  have h0 : (0 : K) ∈ h_omega_nonneg := Finset.mem_insert_self _ _
  have hstab : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν, ν ∈ h_omega_nonneg ↔ σ ν ∈ h_omega_nonneg := by
    intro σ ν
    simp only [h_omega_ne_zero, sym_implies, Finset.mem_insert, Multiset.mem_toFinset]
    rw [← galois_equiv_preserves_roots f rational_in_zmultiples_implies_zero σ ν, map_eq_zero_iff σ σ.injective]
  have hint : ∀ ν ∈ h_omega_nonneg, ν ∈ integralClosure ℤ K := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with h | h
    · rw [h]; exact zero_mem _
    · have hAB : A = (ad L ℤ t).map (Int.cast : ℤ → ℚ) := by rw [hA]; exact ad_int_to_rational_map L t
      have h' : ν ∈ ((minpoly ℚ ((ad L ℤ t).map (Int.cast : ℤ → ℚ))).map (algebraMap ℚ K)).roots := by
        rw [← hAB]; simpa [sym_implies, hf_def] using h
      exact integer_matrix_eigenvalue_is_integral_adjoint_structure_constants (ad L ℤ t) ν h'
  obtain ⟨c, hc0, h_tensor_nonzero, nu_sum_eq_m, h_mul_le_mul_card, h_residue_bound_2, hcR⟩ := exists_galois_equiv_char_on_finset hp h_omega_nonneg h0 hint hstab
  have log_height_rational_bound : ∀ c' : K → K, (∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_omega_nonneg, σ (c' ν) = c' (σ ν)) →
      ∃ q : ℚ[X], q.map (algebraMap ℚ K) = lagrange_interp_poly h_omega_nonneg c' := by
    intro c' hc'
    have hfix : ∀ σ : K ≃ₐ[ℚ] K, (lagrange_interp_poly h_omega_nonneg c').map (σ.toRingEquiv : K →+* K) = lagrange_interp_poly h_omega_nonneg c' :=
      fun σ => interp_poly_fixed_by_galois σ.toRingEquiv (hstab σ) c' (hc' σ)
    have hl : lagrange_interp_poly h_omega_nonneg c' ∈ lifts (algebraMap ℚ K) := by
      rw [lifts_iff_coeff_lifts]; intro k
      have hk : (lagrange_interp_poly h_omega_nonneg c').coeff k ∈ (⊥ : IntermediateField ℚ K) := (IsGalois.mem_bot_iff_fixed _).mpr fun σ => by
        have := congrArg (fun P => P.coeff k) (hfix σ); simpa [coeff_map] using this
      exact IntermediateField.mem_bot.mp hk
    exact (mem_lifts _).mp hl
  have inverse_galois_equivariance : ∀ σ : K ≃ₐ[ℚ] K, ∀ ν ∈ h_omega_nonneg, σ ((fun ν => (c ν)⁻¹) ν) = (fun ν => (c ν)⁻¹) (σ ν) := by
    intro σ ν hν; simp only [map_inv₀, nu_sum_eq_m σ ν hν]
  obtain ⟨seq_E4_toM, h_last_hyp_2⟩ := log_height_rational_bound c nu_sum_eq_m
  obtain ⟨log_height_bound_9, seq_e4_le_g43⟩ := log_height_rational_bound _ inverse_galois_equivariance
  have h_deg : ∀ c' : K → K, (∀ ν ∈ h_omega_nonneg, (c' ν - 1) * (schmidt_subspace_conditions h_omega_nonneg ν)⁻¹ ∈ lie_algebra_data (K := K) p) →
      ∀ q : ℚ[X], q.map (algebraMap ℚ K) = lagrange_interp_poly h_omega_nonneg c' → ∀ k, ¬ p ∣ (q.coeff k).den := by
    intro c' hc' q hq k
    apply p_integral_rational_denominator_coprime (K := K) hp
    have : algebraMap ℚ K (q.coeff k) = (lagrange_interp_poly h_omega_nonneg c').coeff k := by rw [← hq, coeff_map]
    rw [this]
    simp only [lagrange_interp_poly, coeff_add, coeff_one, finset_sum_coeff, coeff_C_mul]
    refine p_integral_set_add_closed hp ?_ (p_integral_set_finset_sum_closed hp _ _ fun ν hν => p_integral_set_mul_closed hp (hc' ν hν) (integral_elements_in_p_integral_set hp ?_))
    · split_ifs
      · exact integral_elements_in_p_integral_set hp (one_mem _)
      · exact integral_elements_in_p_integral_set hp (zero_mem _)
    · have hl := poly_prod_diff_lifts (h_omega_nonneg := h_omega_nonneg) hint ν
      rw [lifts_iff_coeff_lifts] at hl
      obtain ⟨z, hz⟩ := hl k
      rw [← hz]; exact z.2
  have one_point_weighted_sum_probabilistic_independence_bounds := aeval_vanishes_on_split_separable_minpoly_roots (K := K) A hsep (SplittingField.splits f)
  set h_mapped_ideal_2 := A.map (algebraMap ℚ K) with h_mapped_ideal
  have hAK : h_mapped_ideal_2 = ad L K (fun i => (t i : K)) := by
    rw [h_mapped_ideal, hA, map_ad_map]; congr 1 <;> (try funext i) <;> (try simp)
  let commutator_x : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
    LinearMap.mk₂ K (fun x y => ad L K x *ᵥ y)
      (fun x x' y => by simp only [ad_additive_adjoint_structure_constants, Matrix.add_mulVec])
      (fun a x y => by simp only [ad_smul_linear_bilinear_symplectic_bounds]; exact relation_inversion_under_coprime a _ y)
      (fun x y y' => Matrix.mulVec_add _ _ _)
      (fun a x y => Matrix.mulVec_smul _ _ _)
  have commutator_in_r : ∀ x y, commutator_x x y = ad L K x *ᵥ y := fun x y => rfl
  have homogeneous_poly_deriv_at_zero : ∀ x y, h_mapped_ideal_2 *ᵥ commutator_x x y = commutator_x (h_mapped_ideal_2 *ᵥ x) y + commutator_x x (h_mapped_ideal_2 *ᵥ y) := by
    intro x y
    simp only [commutator_in_r]
    rw [hAK, ad_vector_product_is_commutator, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_add_cancel]
  have hmul : ∀ a ∈ h_omega_nonneg, ∀ b ∈ h_omega_nonneg, a + b ∈ Ω → c (a + b) = c a * c b :=
    fun a ha b hb hab => h_mul_le_mul_card a ha b hb (hsub hab)
  have hmul' : ∀ a ∈ h_omega_nonneg, ∀ b ∈ h_omega_nonneg, a + b ∈ Ω → (c (a + b))⁻¹ = (c a)⁻¹ * (c b)⁻¹ :=
    fun a ha b hb hab => by rw [h_mul_le_mul_card a ha b hb (hsub hab), mul_inv]
  have v_injective : Function.Injective (fun v : Fin n → ℚ => fun i => algebraMap ℚ K (v i)) :=
    fun v w h => funext fun i => (algebraMap ℚ K).injective (congrFun h i)
  have alg_hom_result : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ),
      (fun i => algebraMap ℚ K ((M *ᵥ v) i)) = M.map (algebraMap ℚ K) *ᵥ (fun i => algebraMap ℚ K (v i)) :=
    fun M v => funext fun i => RingHom.map_mulVec _ M v i
  have h_bounded_alg_dep : (aeval A seq_E4_toM).map (algebraMap ℚ K) = aeval h_mapped_ideal_2 (lagrange_interp_poly h_omega_nonneg c) := by
    rw [← h_last_hyp_2, h_mapped_ideal, aeval_commutes_with_algebra_map_adjoint_structure_constants]
  have preimage_elem_2 : (aeval A log_height_bound_9).map (algebraMap ℚ K) = aeval h_mapped_ideal_2 (lagrange_interp_poly h_omega_nonneg (fun ν => (c ν)⁻¹)) := by
    rw [← seq_e4_le_g43, h_mapped_ideal, aeval_commutes_with_algebra_map_adjoint_structure_constants]
  have h_interp_poly_cond : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = lagrange_interp_poly h_omega_nonneg c' →
      (∀ a ∈ h_omega_nonneg, ∀ b ∈ h_omega_nonneg, a + b ∈ Ω → c' (a + b) = c' a * c' b) →
      ∀ x v : Fin n → ℚ, aeval A q *ᵥ (ad L ℚ x *ᵥ v) = ad L ℚ (aeval A q *ᵥ x) *ᵥ (aeval A q *ᵥ v) := by
    intro q c' hq hm x v
    apply v_injective
    have h_q_eval_y_in_k : (aeval A q).map (algebraMap ℚ K) = aeval h_mapped_ideal_2 (lagrange_interp_poly h_omega_nonneg c') := by rw [← hq, h_mapped_ideal, aeval_commutes_with_algebra_map_adjoint_structure_constants]
    simp only [alg_hom_result, map_ad_map, h_q_eval_y_in_k]
    have := aeval_of_multiplicative_function_preserves_bilinear_form h_mapped_ideal_2 Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub c' hm commutator_x homogeneous_poly_deriv_at_zero (fun i => algebraMap ℚ K (x i)) (fun i => algebraMap ℚ K (v i))
    simp only [commutator_in_r] at this
    rw [this]
  have f_eval_zero : ∀ (q : ℚ[X]) (c' : K → K), q.map (algebraMap ℚ K) = lagrange_interp_poly h_omega_nonneg c' → c' 0 = 1 → q.eval 0 = 1 := by
    intro q c' hq h1
    apply (algebraMap ℚ K).injective
    rw [map_one, ← Polynomial.coeff_zero_eq_eval_zero, ← coeff_map, hq, Polynomial.coeff_zero_eq_eval_zero,
      interp_poly_eval_on_set c' h0, h1]
  refine ⟨seq_E4_toM, log_height_bound_9, ?_, f_eval_zero seq_E4_toM c h_last_hyp_2 hc0, f_eval_zero log_height_bound_9 _ seq_e4_le_g43 (by simp [hc0]),
    h_deg c (fun ν hν => (hcR ν hν).1) seq_E4_toM h_last_hyp_2, h_deg _ (fun ν hν => (hcR ν hν).2) log_height_bound_9 seq_e4_le_g43,
    h_interp_poly_cond seq_E4_toM c h_last_hyp_2 hmul, h_interp_poly_cond log_height_bound_9 _ seq_e4_le_g43 hmul', ?_⟩
  · apply Matrix.map_injective (algebraMap ℚ K).injective
    beta_reduce
    rw [Matrix.map_mul, h_bounded_alg_dep, preimage_elem_2, aeval_multiplicative_inverse_is_unit h_mapped_ideal_2 Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub c h_tensor_nonzero, Matrix.map_one _ (map_zero _) (map_one _)]
  · intro m hm a
    rw [← v_injective.eq_iff, ← v_injective.eq_iff (b := 0)]
    simp only [alg_hom_result, Matrix.map_pow, h_bounded_alg_dep]
    have := matrix_eq_iff_componentwise h_mapped_ideal_2 Ω h_omega_nonneg one_point_weighted_sum_probabilistic_independence_bounds hsub c h0 hc0 h_residue_bound_2 m hm (fun i => algebraMap ℚ K (a i))
    rw [this]
    simp [h_mapped_ideal] <;> exact Iff.rfl

end Core

section Dom
open Matrix Polynomial
variable {n : ℕ} (L : structure_alt_jac n)

theorem ad_zero_is_zero (R : Type) [CommRing R] : ad L R 0 = 0 := by simp [ad]

theorem ad_single_eq_basis (R : Type) [CommRing R] (l : Fin n) : ad L R (Pi.single l 1) = main_structure_valuation_subgroup_factorization L R l := by
  rw [ad_as_linear_combination_of_matrices]; simp [Pi.single_apply]

theorem dot_product_adjoint_trace (a b : Fin n → ℝ) : a ⬝ᵥ (transpose_relation L ℝ *ᵥ b) = (ad L ℝ a * ad L ℝ b).trace := by
  rw [ad_as_linear_combination_of_matrices, ad_as_linear_combination_of_matrices, Finset.sum_mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, klebdian_form_as_trace, Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem transpose_conjugate_trace (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (Mᵀ * transpose_relation L ℝ * M) i j = (ad L ℝ (fun k => M k i) * ad L ℝ (fun k => M k j)).trace := by
  rw [← dot_product_adjoint_trace]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

local notation "rR" => (algebraMap ℚ ℝ)

theorem matrix_map_mul_rR_multiplicative (M N : Matrix (Fin n) (Fin n) ℚ) : (M * N).map rR = M.map rR * N.map rR :=
  Matrix.map_mul

theorem adjoint_commutes_with_map_rR (θ : Matrix (Fin n) (Fin n) ℚ) (homogeneous_submodule : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ)
    (x : Fin n → ℝ) : θ.map rR * ad L ℝ x = ad L ℝ (θ.map rR *ᵥ x) * θ.map rR := by
  set theta_map := θ.map rR
  have hb : ∀ i, theta_map * main_structure_valuation_subgroup_factorization L ℝ i = ad L ℝ (fun k => theta_map k i) * theta_map := by
    intro i
    have h := congrArg (fun M => M.map rR) (homogeneous_submodule (Pi.single i 1))
    simp only [matrix_map_mul_rR_multiplicative, map_ad_map] at h
    have e1 : (fun j => rR ((Pi.single i (1 : ℚ) : Fin n → ℚ) j)) = Pi.single i 1 := by
      funext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have e2 : (fun j => rR ((θ *ᵥ Pi.single i 1) j)) = fun k => theta_map k i := by
      funext k; simp [theta_map, Matrix.mulVec_single_one]
    rw [e1, e2, ad_single_eq_basis] at h
    exact h
  have h_val_ge_one_2 : theta_map *ᵥ x = ∑ i, x i • (fun k => theta_map k i) := by
    ext k; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  rw [ad_as_linear_combination_of_matrices L ℝ x, h_val_ge_one_2, ad_finset_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, hb]

theorem conjugate_power_identity_adjoint_structure_constants (θ β X : Matrix (Fin n) (Fin n) ℝ) (h1 : θ * β = 1) (h2 : β * θ = 1) (k : ℕ) :
    (θ * X * β) ^ k = θ * X ^ k * β := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc θ * X ^ k * β * (θ * X * β) = θ * X ^ k * (β * θ) * X * β := by simp only [Matrix.mul_assoc]
      _ = θ * (X ^ k * X) * β := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem intertwiner_preserves_cone (θ β : Matrix (Fin n) (Fin n) ℚ) (h_theta_beta_inv : θ * β = 1) (h_product : β * θ = 1)
    (homogeneous_submodule : ∀ x, θ * ad L ℚ x = ad L ℚ (θ *ᵥ x) * θ) (J : Fin n → ℝ) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) :
    θ.map rR *ᵥ J ∈ special_mu_set L := by
  set theta_map := θ.map rR with h_card_le_n
  set alg_hom_beta := β.map rR with beta_norm_bound
  have h1 : theta_map * alg_hom_beta = 1 := by rw [h_card_le_n, beta_norm_bound, ← matrix_map_mul_rR_multiplicative, h_theta_beta_inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : alg_hom_beta * theta_map = 1 := by rw [h_card_le_n, beta_norm_bound, ← matrix_map_mul_rR_multiplicative, h_product, Matrix.map_one _ (map_zero _) (map_one _)]
  have hconj : ∀ x : Fin n → ℝ, ad L ℝ (theta_map *ᵥ x) = theta_map * ad L ℝ x * alg_hom_beta := by
    intro x
    calc ad L ℝ (theta_map *ᵥ x) = ad L ℝ (theta_map *ᵥ x) * (theta_map * alg_hom_beta) := by rw [h1, Matrix.mul_one]
      _ = theta_map * ad L ℝ x * alg_hom_beta := by rw [← Matrix.mul_assoc, ← adjoint_commutes_with_map_rR      L θ homogeneous_submodule x]
  have hK : theta_mapᵀ * transpose_relation L ℝ * theta_map = transpose_relation L ℝ := by
    ext i j
    rw [transpose_conjugate_trace, klebdian_form_as_trace]
    have e : ∀ l, (fun k => theta_map k l) = theta_map *ᵥ Pi.single l 1 := by
      intro l; ext k; simp [Matrix.mulVec_single_one]
    rw [e i, e j, hconj, hconj, ad_single_eq_basis, ad_single_eq_basis]
    have : theta_map * main_structure_valuation_subgroup_factorization L ℝ i * alg_hom_beta * (theta_map * main_structure_valuation_subgroup_factorization L ℝ j * alg_hom_beta) = theta_map * (main_structure_valuation_subgroup_factorization L ℝ i * main_structure_valuation_subgroup_factorization L ℝ j * alg_hom_beta) := by
      calc theta_map * main_structure_valuation_subgroup_factorization L ℝ i * alg_hom_beta * (theta_map * main_structure_valuation_subgroup_factorization L ℝ j * alg_hom_beta) = theta_map * main_structure_valuation_subgroup_factorization L ℝ i * (alg_hom_beta * theta_map) * main_structure_valuation_subgroup_factorization L ℝ j * alg_hom_beta := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  have h_theta_nonneg : transpose_relation L ℝ * theta_map = alg_hom_betaᵀ * transpose_relation L ℝ := by
    calc transpose_relation L ℝ * theta_map = (theta_map * alg_hom_beta)ᵀ * (transpose_relation L ℝ * theta_map) := by rw [h1, Matrix.transpose_one, Matrix.one_mul]
      _ = alg_hom_betaᵀ * (theta_mapᵀ * transpose_relation L ℝ * theta_map) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = alg_hom_betaᵀ * transpose_relation L ℝ := by rw [hK]
  obtain ⟨hc, hpd⟩ := left_kernel_of_one_minus_eps
  refine ⟨?_, ?_⟩
  · rw [hconj, conjugate_power_identity_adjoint_structure_constants _ _ _ h1 h2, hc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [hconj, conjugate_power_identity_adjoint_structure_constants _ _ _ h1 h2]
    have e : -(transpose_relation L ℝ * (1 + (2 : ℝ) • (theta_map * ad L ℝ J ^ 2 * alg_hom_beta))) =
        alg_hom_betaᴴ * (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))) * alg_hom_beta := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      have : (1 : Matrix (Fin n) (Fin n) ℝ) + (2 : ℝ) • (theta_map * ad L ℝ J ^ 2 * alg_hom_beta) =
          theta_map * (1 + (2 : ℝ) • ad L ℝ J ^ 2) * alg_hom_beta := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_theta_nonneg]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [e]
    refine hpd.conjTranspose_mul_mul_same ?_
    intro v w hvw
    have := congrArg (fun u => theta_map *ᵥ u) hvw
    simpa [Matrix.mulVec_mulVec, h1] using this

theorem linear_map_preserves_solution_set (y₀ y : Fin n → ℝ) (hy : y ∈ affine_set L y₀) (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : Continuous F)
    (h_cone_admissibility : ∀ J ∈ special_mu_set L, F J ∈ special_mu_set L) (hfix : F y = y) : ∀ y' ∈ affine_set L y₀, F y' ∈ affine_set L y₀ := by
  intro y' hy'
  have hd : affine_set L y₀ = connectedComponentIn (special_mu_set L) y := connectedComponentIn_eq hy
  rw [hd] at hy' ⊢
  have hyp : y ∈ special_mu_set L := connectedComponentIn_subset _ _ hy
  have hpre : IsPreconnected (F '' connectedComponentIn (special_mu_set L) y) :=
    isPreconnected_connectedComponentIn.image F hF.continuousOn
  have hsub : F '' connectedComponentIn (special_mu_set L) y ⊆ special_mu_set L := by
    rintro _ ⟨z, hz, rfl⟩; exact h_cone_admissibility z (connectedComponentIn_subset _ _ hz)
  have hmem : y ∈ F '' connectedComponentIn (special_mu_set L) y := ⟨y, mem_connectedComponentIn hyp, hfix⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨y', hy', rfl⟩

theorem cone_element_gives_squarefree_minpoly (y : Fin n → ℝ) (hy : y ∈ special_mu_set L) (t : Fin n → ℤ)
    (ht : ad L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0) : Squarefree (minpoly ℚ (ad L ℚ (fun i => (t i : ℚ)))) := by
  set A := ad L ℚ (fun i => (t i : ℚ))
  set G := -(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))
  have hG : G.PosDef := hy.2
  set height_bounds_and_theta_series_approximation := A.map rR with h_coeff_bounded_2
  have ad_map_rewrite : height_bounds_and_theta_series_approximation = ad L ℝ (fun i => (t i : ℝ)) := by rw [h_coeff_bounded_2, map_ad_map]; congr 1 <;> (try funext i) <;> (try simp)
  have hcomm : height_bounds_and_theta_series_approximation * ad L ℝ y = ad L ℝ y * height_bounds_and_theta_series_approximation := by
    have h := ad_vector_product_is_commutator L ℝ y (fun i => (t i : ℝ))
    rw [ht, ad_zero_is_zero] at h
    rw [ad_map_rewrite]; exact (sub_eq_zero.mp h.symm).symm
  have h_deriv_pairing_zero : height_bounds_and_theta_series_approximationᵀ * G = -(G * height_bounds_and_theta_series_approximation) := by
    have hk := ad_skew_orthogonality L ℝ (fun i => (t i : ℝ))
    rw [← ad_map_rewrite] at hk
    have norm_inv_two_complex_le_one : height_bounds_and_theta_series_approximation * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = (1 + (2 : ℝ) • ad L ℝ y ^ 2) * height_bounds_and_theta_series_approximation := by
      have hc : Commute height_bounds_and_theta_series_approximation (ad L ℝ y) := hcomm
      exact (Commute.one_right height_bounds_and_theta_series_approximation).add_right ((hc.pow_right 2).smul_right 2)
    simp only [G, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [← Matrix.mul_assoc, hk, Matrix.neg_mul, Matrix.mul_assoc, norm_inv_two_complex_le_one, Matrix.mul_assoc]
    exact neg_neg _
  apply minpoly_squarefree_from_nilpotent_condition
  intro r v boolean_component_weight
  have map_proportional : (aeval A r).map rR = aeval height_bounds_and_theta_series_approximation r := by
    rw [h_coeff_bounded_2, ← aeval_commutes_with_algebra_map_adjoint_structure_constants (K := ℝ), aeval_map_algebraMap]
  have hinj : Function.Injective (fun w : Fin n → ℚ => fun i => rR (w i)) :=
    fun w w' h => funext fun i => (algebraMap ℚ ℝ).injective (congrFun h i)
  apply hinj
  have alg_hom_result : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (w : Fin n → ℚ),
      (fun i => rR ((M *ᵥ w) i)) = M.map rR *ᵥ (fun i => rR (w i)) :=
    fun M w => funext fun i => RingHom.map_mulVec _ M w i
  have hv' := congrArg (fun w : Fin n → ℚ => fun i => rR (w i)) boolean_component_weight
  simp only [alg_hom_result, map_proportional, map_zero] at hv'
  have := posdef_aeval_nilpotent_implies_zero G height_bounds_and_theta_series_approximation hG h_deriv_pairing_zero r _ (by ext i; simpa [Matrix.mulVec_mulVec] using congrFun hv' i)
  simp only [alg_hom_result, map_proportional]
  ext i; simpa using congrFun this i

end Dom

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.adjoint_structure_constants

namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open Matrix Polynomial

theorem prime_coprime_eigenvalue_property_holds : prime_coprime_eigenvalue_property := by
  intro D p hp y hy t h_diff_on_ball_4
  classical
  set A := ad D.L ℚ (cast_vec_int_to_rat t) with hA
  have h_extra_24 : A = ad D.L ℚ (fun i => (t i : ℚ)) := rfl
  have y_in_component : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hy
  have log_bound_12 : (fun i => (algebraMap ℚ ℝ) (cast_vec_int_to_rat t i)) = fun i => (t i : ℝ) := by funext i; simp [cast_vec_int_to_rat]
  have ht : ad D.L ℝ y *ᵥ (fun i => (t i : ℝ)) = 0 := by
    have h := h_diff_on_ball_4
    simp only [transfer_structure_congruence.spectral_sl2_analytic] at h
    have e : int_to_rat_coe (cast_vec_int_to_rat t) = fun i => (t i : ℝ) := by funext i; simp [int_to_rat_coe, cast_vec_int_to_rat]
    rwa [e] at h
  have approximation_bound_transfer := adjoint_structure_constants.cone_element_gives_squarefree_minpoly D.L y y_in_component t ht
  obtain ⟨g, g', h_theta_beta_inv, hg0, h_hg_at_zero, alg_elem_in_bot_over_alg_closed, h_local_data, homogeneous_submodule, h_adjoint_construct, hfix⟩ := adjoint_structure_constants.index_type_constructor D.L p hp t approximation_bound_transfer
  have h_product : aeval A g' * aeval A g = 1 := mul_eq_one_comm.mp h_theta_beta_inv
  have h_p_divides : ∀ q : ℚ[X], (∀ k, ¬ p ∣ (q.coeff k).den) → ∀ i j, ¬ p ∣ ((aeval A q) i j).den := by
    intro q hq i j
    have hmem : (aeval A q) i j ∈ adjoint_structure_constants.lie_algebra_data (K := ℚ) p := by
      rw [aeval_eq_sum_range, Matrix.sum_apply]
      refine adjoint_structure_constants.p_integral_set_finset_sum_closed hp _ _ fun k _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      refine adjoint_structure_constants.p_integral_set_mul_closed hp (adjoint_structure_constants.rational_with_coprime_denominator_in_set (hq k)) (adjoint_structure_constants.integral_elements_in_p_integral_set hp ?_)
      have e : A ^ k = ((ad D.L ℤ t) ^ k).map (Int.cast : ℤ → ℚ) := by
        rw [h_extra_24, adjoint_structure_constants.ad_int_to_rational_map]; exact (map_pow (Int.castRingHom ℚ).mapMatrix _ k).symm
      rw [e, Matrix.map_apply]; exact Subalgebra.intCast_mem _ _
    first
    | exact adjoint_structure_constants.p_integral_rational_denominator_coprime hp _ hmem
    | exact adjoint_structure_constants.p_integral_rational_denominator_coprime hp _ (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hmem)
  have distance_bound_for_approximants_probabilistic_independence_bounds : ∀ q : ℚ, ¬ p ∣ q.den → Nat.Coprime q.den p := fun q h =>
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
  have den_val_eq_one : ∀ (q : ℚ) (N : ℕ), q.den ∣ N → ((N : ℚ) * q).den = 1 := by
    intro q N h; obtain ⟨z, hz⟩ := adjoint_structure_constants.rational_times_integer_denominator q N h; rw [hz]; simp
  set θ := aeval A g with hθ
  set β := aeval A g' with hβ
  set N : ℕ := ∏ i, ∏ j, ((θ i j).den * (β i j).den) with hN
  have h_log_bound_33 : ∀ i j, (θ i j).den ∣ N := fun i j =>
    (dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have d_eq_g : ∀ i j, (β i j).den ∣ N := fun i j =>
    (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (θ i j).den * (β i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, ((θ i j).den * (β i j).den)) (Finset.mem_univ i)))
  have matrix_prop : ∀ (M : Matrix (Fin D.n) (Fin D.n) ℚ),
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) →
      ∀ x, M * ad D.L ℚ x = ad D.L ℚ (M *ᵥ x) * M := by
    intro M hM x; ext a b
    have h := hM x (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
    have := congrFun h a
    simpa [Matrix.mulVec_single_one] using this
  have hcast : ∀ M : Matrix (Fin D.n) (Fin D.n) ℚ, M.map (Rat.cast : ℚ → ℝ) = M.map (algebraMap ℚ ℝ) := by
    intro M; ext i j; simp
  have is_integral_y : A.map (algebraMap ℚ ℝ) *ᵥ y = 0 := by
    rw [hA, adjoint_structure_constants.map_ad_map, adjoint_structure_constants.adjoint_pair_vanishing_symmetry, log_bound_12, ht, neg_zero]
  have of_add_eq : ∀ q : ℚ[X], q.eval 0 = 1 → (aeval A q).map (algebraMap ℚ ℝ) *ᵥ y = y := by
    intro q hq
    rw [← adjoint_structure_constants.aeval_commutes_with_algebra_map_adjoint_structure_constants, adjoint_structure_constants.aeval_eigenvalue_eval _ _ y 0 (by rw [is_integral_y, zero_smul]), Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq, map_one, one_smul]
  have hcont : ∀ M : Matrix (Fin D.n) (Fin D.n) ℝ, Continuous (fun v : Fin D.n → ℝ => M *ᵥ v) :=
    fun M => (Matrix.mulVecLin M).continuous_of_finiteDimensional
  have h_homogeneous_in_ideal_2 : ∀ (M M' : Matrix (Fin D.n) (Fin D.n) ℚ) (q : ℚ[X]), M = aeval A q → q.eval 0 = 1 → M * M' = 1 → M' * M = 1 →
      (∀ x v : Fin D.n → ℚ, M *ᵥ (ad D.L ℚ x *ᵥ v) = ad D.L ℚ (M *ᵥ x) *ᵥ (M *ᵥ v)) → D.Hom D M := by
    intro M M' q hMq hq h1 h2 hM
    refine ⟨matrix_prop M hM, fun y' hy' => ?_⟩
    rw [hcast]
    exact adjoint_structure_constants.linear_map_preserves_solution_set D.L D.y₀ y hy (fun v => M.map (algebraMap ℚ ℝ) *ᵥ v) (hcont _)
      (fun J left_kernel_of_one_minus_eps => adjoint_structure_constants.intertwiner_preserves_cone D.L M M' h1 h2 (matrix_prop M hM) J left_kernel_of_one_minus_eps) (by rw [hMq]; exact of_add_eq q hq) y' hy'
  refine ⟨θ, N, ?_, ⟨?_, h_homogeneous_in_ideal_2 θ β g rfl hg0 h_theta_beta_inv h_product homogeneous_submodule, β, h_homogeneous_in_ideal_2 β θ g' rfl h_hg_at_zero h_product h_theta_beta_inv h_adjoint_construct, h_product, h_theta_beta_inv,
    fun i j => ⟨den_val_eq_one _ _ (h_log_bound_33 i j), den_val_eq_one _ _ (d_eq_g j i)⟩⟩, Polynomial.aeval_mem_adjoin_singleton ℚ A, hfix⟩
  · exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun j _ =>
      Nat.coprime_mul_iff_left.mpr ⟨distance_bound_for_approximants_probabilistic_independence_bounds _ (h_p_divides g alg_elem_in_bot_over_alg_closed i j), distance_bound_for_approximants_probabilistic_independence_bounds _ (h_p_divides g' h_local_data i j)⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.mul_pos (θ i j).den_pos (β i j).den_pos

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
