module
public import Proofs.trace_polynomial_bounds
public import Proofs.charpoly_trace_integral

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance adjoin_simple_charZero (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem is_integral_over_adjoin.pow {u : K} (hu : η.is_integral_over_adjoin u) (k : ℕ) : η.is_integral_over_adjoin (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem aeval_gen_eq_coe (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem aeval_gen_injective_Frame_3 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (aeval_gen_eq_coe Q).symm

omit [CharZero F] in
private theorem zero_Frame : η.mv_to_poly_equiv 0 = 0 := by
  simpa using inverse_aeval_gen_roundtrip (η := η) (0 : F[X])

omit [CharZero F] in
private theorem one_Frame : η.mv_to_poly_equiv 1 = 1 := by
  simpa using inverse_aeval_gen_roundtrip (η := η) (1 : F[X])

private theorem coeff_charpoly_coeff (u : K) (j : ℕ) :
    (η.charpoly_monomial_sum u).coeff j = η.mv_to_poly_equiv ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [charpoly_monomial_sum, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), zero_Frame]

private theorem charpoly_leading_coeff_one (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.intermediate_bound = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem charpoly_coeff_is_integral_Frame (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (charpoly_coeff_integral hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem is_integral_over_adjoin.charpoly_coeff {u : K} (hu : η.is_integral_over_adjoin u) (j : ℕ) :
    η.is_integral_over_adjoin ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  charpoly_coeff_is_integral_Frame (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem is_integral_over_adjoin.map_eq_charpoly {u : K} (hu : η.is_integral_over_adjoin u) :
    (η.charpoly_monomial_sum u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, coeff_charpoly_coeff]
  exact aeval_gen_inverse_roundtrip (hu.charpoly_coeff j)

theorem natDegree_eq_2 (u : K) : (η.charpoly_monomial_sum u).natDegree = η.intermediate_bound := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [coeff_charpoly_coeff, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), zero_Frame]
  · rw [coeff_charpoly_coeff, charpoly_leading_coeff_one, one_Frame]
    exact one_ne_zero

theorem char_poly_monic_Frame (u : K) : (η.charpoly_monomial_sum u).Monic := by
  rw [Monic, leadingCoeff, natDegree_eq_2, coeff_charpoly_coeff, charpoly_leading_coeff_one, one_Frame]

theorem is_integral_over_adjoin.char_poly_annihilates {u : K} (hu : η.is_integral_over_adjoin u) : aevalAeval η.T u (η.charpoly_monomial_sum u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have is_unit_preserved_under_ring_map : (η.charpoly_monomial_sum u).map (aeval (R := F) η.T).toRingHom =
      ((η.charpoly_monomial_sum u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.charpoly_monomial_sum u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [is_unit_preserved_under_ring_map, aeval_map_algebraMap,
    hu.map_eq_charpoly, Algebra.aeval_self_charpoly_lmul]

theorem frame_condition_D.char_poly_coeff_degree_bound {D : ℕ} {u : K} (hu : η.frame_condition_D D u) (j : ℕ) :
    ((η.charpoly_monomial_sum u).coeff j).natDegree ≤ (η.intermediate_bound - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with h_c_def
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.intermediate_bound - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := charpoly_coeff_is_integral_Frame _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [charpoly_coeff_scalar_mul] at h
  rw [coeff_charpoly_coeff]
  apply algebraic_degree_bound (η := η)
  rw [aeval_gen_eq_coe, aeval_gen_inverse_roundtrip (hr.charpoly_coeff j)]
  refine ⟨hr.charpoly_coeff j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem is_integral_over_adjoin.char_poly_partial_sum_identity {u : K} (hu : η.is_integral_over_adjoin u) {j : ℕ} (hj : j ≤ η.intermediate_bound) :
    ∑ i ∈ Finset.range j, (η.charpoly_monomial_sum u).coeff (η.intermediate_bound - i) * η.trace_polynomial (u ^ (j - i)) =
      -(j : F[X]) * (η.charpoly_monomial_sum u).coeff (η.intermediate_bound - j) := by
  apply aeval_gen_injective_Frame_3 (η := η)
  unfold intermediate_bound at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, coeff_charpoly_coeff, aeval_gen_inverse_roundtrip (hu.charpoly_coeff _),
    ← newton_identity_charpoly_trace (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, coeff_charpoly_coeff, aeval_gen_inverse_roundtrip (hu.charpoly_coeff _), ← (hu.pow _).trace_eq_aeval_minpoly]

theorem is_integral_over_adjoin.norm_eq_determinant {u : K} (hu : η.is_integral_over_adjoin u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.intermediate_bound * aeval (AdjoinSimple.gen F η.T) ((η.charpoly_monomial_sum u).coeff 0) := by
  rw [coeff_charpoly_coeff, aeval_gen_inverse_roundtrip (hu.charpoly_coeff 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem is_integral_over_adjoin.char_poly_smul_scaling {u : K} (hu : η.is_integral_over_adjoin u) (c : F) (j : ℕ) :
    (η.charpoly_monomial_sum (c • u)).coeff j = c ^ (η.intermediate_bound - j) • (η.charpoly_monomial_sum u).coeff j := by
  have hcu : η.is_integral_over_adjoin (c • u) := IsIntegral.smul c hu
  apply aeval_gen_injective_Frame_3 (η := η)
  rw [coeff_charpoly_coeff, coeff_charpoly_coeff, aeval_gen_inverse_roundtrip (hcu.charpoly_coeff j), ← algebraMap_smul F⟮η.T⟯ c u,
    charpoly_coeff_scalar_mul, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), aeval_gen_inverse_roundtrip (hu.charpoly_coeff j),
    Algebra.smul_def, map_pow]
  rfl

theorem is_integral_over_adjoin.vanishing_powers_implies_zero {u : K} (hu : η.is_integral_over_adjoin u)
    (h : ∀ j, j < η.intermediate_bound → η.trace_polynomial (u ^ (j + 1)) = 0) : u = 0 := by
  refine trace_powers_vanishing_implies_zero (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).trace_eq_aeval_minpoly, h j hj, map_zero]

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
