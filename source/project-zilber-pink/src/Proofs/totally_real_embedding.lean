import Proofs.matrix_determinant_diophantine
import Proofs.centralizer_matrix_embedding
import Proofs.galois_span_factorization

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix Complex NumberField Module Polynomial almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Z.ultraproduct_germs_and_hyperfilter
open W (irreducibility_and_nonzero commutant_of_lie_element)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem commutation_with_y0 {X : sq_matrix D.n ℝ} (h : X ∈ compose_single D.L ℝ) : Xᵀ * neg_j_times_tau D.L D.y₀ = neg_j_times_tau D.L D.y₀ * X := by
  have k : Xᵀ * transpose_relation D.L ℝ = transpose_relation D.L ℝ * X := matrix_bilinear_form_injective fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, centralizer_bilinear_form_symmetry h]
  have c : Commute X (ad D.L ℝ D.y₀) := mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 h _
  have c' : X * left_mult_conjugation D.L D.y₀ = left_mult_conjugation D.L D.y₀ * X := (Commute.one_right X).add_right ((c.pow_right 2).smul_right (2 : ℝ))
  rw [neg_j_times_tau, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c']
theorem eigenvalue_is_real {Q T : sq_matrix D.n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) {μ : ℂ} (z : (scalar _ μ - T.map ofReal).det = 0) :
    ∃ r : ℝ, μ = r := by
  obtain ⟨P, P', d, e, -, rfl⟩ := q_selfadjoint_factorization h s
  have e1 : scalar _ μ = P.map ofReal * (diagonal fun _ => μ) * P'.map ofReal := by
    rw [scalar_apply, ← smul_one_eq_diagonal, mul_smul_comm, smul_mul_assoc, mul_one, map_ofReal_inverse e]
  rw [e1, map_ofReal_mul_local_invertibility_and_analytic_estimates, map_ofReal_mul_local_invertibility_and_analytic_estimates, diagonal_map ofReal_zero, ← sub_mul, ← mul_sub, diagonal_sub, det_mul, det_mul, mul_right_comm, ← det_mul, map_ofReal_inverse e,
    det_one, one_mul, det_diagonal, Finset.prod_eq_zero_iff] at z
  obtain ⟨i, -, a⟩ := z
  exact ⟨_, sub_eq_zero.1 a⟩
theorem totally_real_number_field_embedding (s : irreducibility_and_nonzero D) (b : growth_param_conditions D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* sq_matrix D.n ℚ),
    1 < finrank ℚ K ∧ ∀ ω, ω ∈ commutant_of_lie_element D ↔ ∃ x, ρ x = ω := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (compose_single D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (centralizer_elements_commute_under_action D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := commuting_operator_eigenvalue s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* sq_matrix D.n ℚ), ∀ ω, ω ∈ commutant_of_lie_element D ↔ ∃ x, ρ x = ω :=
    ⟨compose_single D.L ℚ, f.toField, (compose_single D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  refine ⟨K, inferInstance, {}, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩, ρ,
    by_contra fun l => ?_, h⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (map_to_real_x (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := eigenvalue_is_real (posDef_simultaneous_diagonalization_lie D.mem) (commutation_with_y0 (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 ((h _).2 ⟨x, rfl⟩)))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · obtain ⟨ω, m, n⟩ := b
    obtain ⟨x, rfl⟩ := (h ω).1 m
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (1 : K) one_ne_zero).1 (le_antisymm (not_lt.1 l) finrank_pos) x
    exact n c (by rw [map_rat_smul, map_one])

theorem lift_to_set_member {B A' : sq_matrix D.n ℤ} (e : (1 + (3 : ℤ) • B) * A' = 1) (r : matrix_entrywise_analytic_complex_structure_analytic_matrices.uniformly_expressible_family D ((1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ))) :
    ∃ γ ∈ D.tag_of 3, γ.1 = 1 + (3 : ℤ) • B := by
  have inj : Function.Injective ((Int.castRingHom ℝ).mapMatrix : sq_matrix D.n ℤ →+* sq_matrix D.n ℝ) := Matrix.map_injective Int.cast_injective
  refine ⟨⟨_, A', e, mul_eq_one_comm.1 e⟩, Subgroup.subset_closure ⟨⟨fun x => inj ?_, Set.Subset.antisymm (Set.image_subset_iff.2 r.2)
    fun x hx => ⟨_, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.inverse_preserves_condition_galois_analytic_approximation r).2 x hx, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (mul_nonsing_inv _ r.1.1)).trans
      (one_mulVec x))⟩⟩, fun i j => ?_⟩, rfl⟩
  · rw [map_mul, map_mul, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.ad_int_cast_ring_hom_map]
    exact (r.1.2 _).trans (congrArg (fun v => ad D.L ℝ v * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℝ) _ x i).symm))
  · simp only [add_sub_cancel_left]
    exact Dvd.intro _ rfl

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
