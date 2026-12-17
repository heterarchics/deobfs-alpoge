import Proofs.spectral_decomposition_triangular
import Proofs.adjoint_trace_form
import Proofs.integer_poly_roots
import Proofs.kronecker_product_alg

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.spectral_decomposition_core.algebraic_integrality_bounds
open Matrix almost_complex_lattice_automorphic.L
theorem exists_root_at_places : existence_of_reduction := fun ℓ _ j h => existence_irreducible_integer_polynomial_complex ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : structure_alt_jac n) {μ : Fin d → sq_matrix d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def lower_tail_sup : structure_alt_jac (n * d) where
  c p := proj_second_component (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := kronecker_commutator_structure_constants L.jac s1 s2 _ _ _ _
theorem adjoint_of_tensor_product {u : vec_2 d ℤ} (cancellation_mod_three : ∑ k, u k • μ k = 1) (x : vec_2 n R) :
    ad (lower_tail_sup L s1 s2) R (definable_x 1 (fun k => (u k : R)) *ᵥ x) = proj_second_component (ad L R x) 1 := kronecker_sum_identity_with_partition cancellation_mod_three x
theorem trace_map_mul_commute : transpose_relation (lower_tail_sup L s1 s2) R = proj_second_component (transpose_relation L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((proj_second_component (L.c (eq n d p).1) (μ (eq n d p).2) * proj_second_component (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [tensor_one_mul, kronecker_product_trace, Int.cast_mul]
  rfl
end
theorem intermediate_field_prime_ideal_holds : domain_transfer_to := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, cancellation_mod_three, existence_bound_nat_param, iterated_ack_right_bound, e6_weight_finset, e7_weight_finset⟩ := gaussian_sum_modulus m r
  have pt : ∀ y ∈ special_mu_set D.L, definable_x 1 (fun k => (u k : ℝ)) *ᵥ y ∈ special_mu_set (lower_tail_sup D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [adjoint_of_tensor_product D.L s1 s2 cancellation_mod_three]
    · rw [pow_three, tensor_one_mul, tensor_one_mul, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (span_eps_image _) _
    · rw [kronecker_one_plus_two_A_sq, trace_map_mul_commute, tensor_one_mul, mul_one]
      exact neg_kronecker_product_posdef h.2 e7_weight_finset
  refine ⟨⟨_, lower_tail_sup D.L s1 s2, _, pt _ D.mem⟩, definable_x 1 u, proj_second_component 1 w, ⟨fun x => ?_, fun y h => ?_⟩, block_matrix_commutes_with_scalar existence_bound_nat_param,
    ⟨m, (Polynomial.aeval_algHom_apply (real_inner_product_compatibility D.n _) w f).trans (by rw [iterated_ack_right_bound, map_zero])⟩, bijective_krylov_map e6_weight_finset⟩
  · show (definable_x 1 u).map Int.cast * _ = ad (lower_tail_sup D.L s1 s2) ℚ ((definable_x 1 u).map Int.cast *ᵥ x) * (definable_x 1 u).map Int.cast
    rw [kronecker_one_int_cast_map, adjoint_of_tensor_product D.L s1 s2 cancellation_mod_three, special_set_mul_closed, kronecker_product_matVec_mul, one_mulVec, one_mul, mul_one]
  · have e : ((definable_x (1 : sq_matrix D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = definable_x 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (kronecker_one_int_cast_map u)
    refine (congrArg (fun M => M *ᵥ y ∈ affine_set (lower_tail_sup D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : vec_2 D.n ℝ => definable_x 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := special_mu_set (lower_tail_sup D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : structure_alt_jac n} {L' : structure_alt_jac m} {R S : Type} [CommRing R] [CommRing S]
theorem map_matrix_adjoint_commutes (f : R →+* S) (x : vec_2 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem matrix_ad_intertwining_map (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine linear_combination_of_evaluations (mulLeftLinearMap _ S (α.map f) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L S) (mulRightLinearMap _ S (α.map f) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, map_matrix_adjoint_commutes] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), ring_hom_preserves_pi_single_tensor_product_kronecker_algebra] at this
theorem central_matrix_ad_commute_map (f : R →+* S) {Ω : sq_matrix n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine linear_combination_of_evaluations (LinearMap.mulRight S (Ω.map f) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, map_matrix_adjoint_commutes, ring_hom_preserves_pi_single_tensor_product_kronecker_algebra] at this
  exact this
theorem central_matrix_ad_action {T : sq_matrix n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : vec_2 n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_mulVec, b, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem lift_zmod_equidistribution_approximation : lift_property_through_extension := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, double_submodule_via_product⟩ := existence_of_matrix_inverse B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure⟩ := index_type_constructor (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((eval_eq_aeval_int f θ).trans z)
    (B.rel.1.natDegree_map _) (aeval_map_preserves_root B.rel.2) u1 double_submodule_via_product
  have hm := matrix_ad_intertwining_map (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := central_matrix_ad_commute_map (Int.castRingHom ℚ_[ℓ]) B.exists_commute
  have q0 := q_bracket_bound 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product field_extension_rational_function_closure
  choose P₁ hP using fun k => field_extension_rational_function_closure (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have submonoid_element_is_nonsingular : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [ad_additive_adjoint_structure_constants, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, ad_additive_adjoint_structure_constants, Matrix.add_mul]
    · rw [ad_zero_simultaneous_diagonalization_lie, show j ∘ (0 : vec_2 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, ad_zero_simultaneous_diagonalization_lie, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, q_bracket_bound, smul_mulVec, one_mulVec, ad_smul_linear_bilinear_symplectic_bounds, ← mulVec_mulVec, central_matrix_ad_action fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, pm_identity, Matrix.smul_mul, Matrix.smul_mul, ev_negation_identity _ _ (hm y).symm (ce _), map_matrix_adjoint_commutes]
  have minimum_exponential_sum_implies_zero_derivative : ∀ {A B C : sq_matrix D₁.n ℚ_[ℓ]} {A' B' C' : sq_matrix D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => four_arg_typed_product _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (four_arg_typed_product _ ?_), fun k n => four_arg_typed_product _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => four_arg_typed_product _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.weight_equiv_negation k l n, Matrix.zero_mul]),
    fun k l m x n => minimum_exponential_sum_implies_zero_derivative (hP m) (submonoid_element_is_nonsingular _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.commutator_x k l m _ n)⟩,
    fun U h b graded_alg_hom_iterated k kappa_injective => ?_, fun g g₁ a b h k l n => minimum_exponential_sum_implies_zero_derivative (hP l) (ev_negation_identity g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, graded_alg_hom_iterated, rfl⟩ k kappa_injective)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : vec_2 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end almost_complex_lattice_automorphic.spectral_decomposition_core.algebraic_integrality_bounds
