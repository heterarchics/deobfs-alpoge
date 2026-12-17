import Proofs.adjoin_span_bound_existence
import Proofs.growth_bound_predicates_2
import Proofs.metric_decomp_properties
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix Module NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding
open W (irreducibility_and_nonzero commutant_of_lie_element)
open frobenius_lift_framework (map_int_to_rat)
theorem field_adjoin_bound_condition_instance : matrix_determinant_diophantine_approximation.field_adjoin_bound_condition_matrix_determinant_diophantine_approximation := fun n => ⟨(1 + (2 * (n * n) + 2) * (n * n)) * 2, fun D X hn s hX => by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (compose_single D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (centralizer_elements_commute_under_action D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := commuting_operator_eigenvalue s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : commutant_of_lie_element D = compose_single D.L ℚ := Set.ext fun _ => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* sq_matrix D.n ℚ), ∀ ω, ω ∈ compose_single D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨compose_single D.L ℚ, f.toField, (compose_single D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ compose_single D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
  let z : sq_matrix D.n ℤ →+* sq_matrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have gamma_in_level3_implies : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have val_D_L : z (transpose_relation D.L ℤ) = transpose_relation D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (transpose_relation D.L ℤ).det ≠ 0 := fun q => M_nonsingular (R := ℚ) D.mem (by rw [← val_D_L, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((transpose_relation D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (transpose_relation D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := integral_matrix_trace_factorization ρ (gamma_in_level3_implies (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (m x), mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (m ξ), mul_assoc, ← ad_embed_eq_mapMatrix (m ξ), ← ad_trace_bilinear_form, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(transpose_relation D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (transpose_relation D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have dvd_map := Int.natAbs_le_of_dvd_ne_zero (discr_divides_power_if_integral_criterion _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ gamma_in_level3_implies A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at dvd_map
  obtain ⟨b, hb⟩ := weight_decomposition_proximity.contraction_like_map.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (compose_single D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ compose_single D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (map_int_to_rat '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((transpose_relation D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ compose_single D.L ℝ := r ▸ rational_centralizer_maps_to_R (m _)
  obtain ⟨P, P', d, u, q, w⟩ := q_selfadjoint_factorization (Q := D.real_quadratic_operator y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * T := matrix_bilinear_form_injective fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, centralizer_bilinear_form_symmetry c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c y) 2).smul_right (2 : ℝ))
    rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [matrix_determinant_diophantine_approximation.evaluation_norm_bound, matrix_determinant_diophantine_approximation.evaluation_norm_bound, q, w, pow_mul]
  refine Q_leq_hom_subgroup u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := eigenvalue_embedding_into_complex ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast constant_99_pow4_le_E1 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) dvd_map)⟩
end almost_complex_lattice_automorphic.zmod_two
