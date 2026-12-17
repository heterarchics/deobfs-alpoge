import Proofs.totally_real_embedding
import Proofs.adjoint_reduction_commutation
import Proofs.admissible_ring_torsion
import Proofs.analytic_section_main
import Proofs.scalar_mul_congruence
import Proofs.integral_matrix_trace
import Proofs.intertwining_matrix_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.zmod_two
open Matrix Complex Module Polynomial NumberField almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open W (irreducibility_and_nonzero commutant_of_lie_element)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem pair_action_identity (s : irreducibility_and_nonzero D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* sq_matrix D.n ℚ),
    Set.range ρ = commutant_of_lie_element D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (transpose_relation D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (transpose_relation D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : sq_matrix D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((transpose_relation D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (compose_single D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (centralizer_elements_commute_under_action D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := commuting_operator_eigenvalue s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : commutant_of_lie_element D = compose_single D.L ℚ := Set.ext fun _ => mem_centralizer_iff_commute_eigenspace_valuation_conjugation.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* sq_matrix D.n ℚ), ∀ ω, ω ∈ compose_single D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨compose_single D.L ℚ, f.toField, (compose_single D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ compose_single D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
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
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, dvd_map, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (map_to_real_x (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := eigenvalue_is_real (posDef_simultaneous_diagonalization_lie D.mem) (commutation_with_y0 (rational_centralizer_maps_to_R (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : vec_2 D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => matrix_int_to_zmod (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open transfer_structure_congruence.modular_matrix_reduction in
theorem commutation_divisibility {M : ℕ} {γ : gl_int D.n} (d : 3 ∣ M) (h : γ ∈ D.tag_of M) : ∀ ω ∈ commutant_of_lie_element D, ω * matrix_determinant_diophantine_approximation.map_int_to_rat γ = matrix_determinant_diophantine_approximation.map_int_to_rat γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : sq_matrix D.n ℤ →+* sq_matrix D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from zmod_two.map_ad_map (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((field_property_instance D M).1 γ).1 h
  have k : ∀ z, main_hypothesis_structure_hypothesis_chains_and_bounded_existence (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := ring_equiv_fixes_zeta3 transfer_structure_congruence.l_fixes_vector_c (posDef_simultaneous_diagonalization_lie D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => transfer_structure_congruence.congruent_mod_N_refl) (fun _ _ => γ.mul_inv ▸ transfer_structure_congruence.congruent_mod_N_refl) (transfer_structure_congruence.approx_cong_of_dvd d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨eigenvector_transpose_commutation (central_element_commutes_after_reduction c) _, _, fun x => by
      rw [mul_assoc, L.parabolic_automorphism_structure.action_preserves_membership a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end almost_complex_lattice_automorphic.zmod_two
