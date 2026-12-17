module
public import Proofs.symplectic_pairing_ring_hom
public import Proofs.localized_matrix_ring

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
open MvPolynomial Matrix bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem det_cofactor_expansion (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem det_of_row_replacement_matrix (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem weighted_homogeneous_aeval_scaling_commutativity_under_representation {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem aeval_ring_hom_commutes_commutativity_under_representation {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem eval_injective_commutativity_under_representation {F G : localized_ring_gaussian_theta_transformations g} (h : ∀ p : invertible_matrix_opens g, smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p F = smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p G) :
    F = G :=
  Subtype.ext (funext h)

theorem eval_of_construction (c : derivation_rank_kernel_structure g M) (p : invertible_matrix_opens g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (theta_series_with_characteristic M c) = p.1 none * theta_series_zero_linear_term M (matrix_from_extended_function p.1) c :=
  eval_of_single_coefficient M c p

theorem eval_of_family_construction_commutativity_under_representation (E : Fin g → derivation_rank_kernel_structure g M) (p : invertible_matrix_opens g) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (frame_determinant_element M E) = p.1 none ^ (g + 2) * determinant_of_column_matrix M (matrix_from_extended_function p.1) E :=
  eval_of_family_construction_gaussian_theta_transformations M E p

variable (T : ConeData g M)

theorem rho_is_aeval (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M → derivation_rank_kernel_structure g M →
  MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ}

def eval_option_elim (R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M → even_indexed_pair_type g M → derivation_rank_kernel_structure g M →
    MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ) (a : derivation_rank_kernel_structure g M) (e e' : even_indexed_pair_type g M)
    (c : derivation_rank_kernel_structure g M) : localized_ring_gaussian_theta_transformations g :=
  aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)) (theta_series_with_characteristic M))
    (R a e e' c)

theorem rho_of_eval_option_elim (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (construct_cone_data T R U).E)
    (c : T.cone.θ) : T.ρ ((construct_cone_data T R U).R a e e' c) =
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (eval_option_elim R (T.theta_equiv a) e e' (T.theta_equiv c)) := by
  change T.ρ (aeval _ (R (T.theta_equiv a) e e' (T.theta_equiv c))) = _
  unfold eval_option_elim
  rw [← aeval_ring_hom_commutes_commutativity_under_representation, ← aeval_ring_hom_commutes_commutativity_under_representation]
  congr 2
  funext o
  cases o with
  | none => simp [T.rho_root_eq, IsScalarTower.algebraMap_apply ℂ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)]
  | some b => simp [T.rho_inl_eq_theta]

theorem eval_of_eval_option_elim {s : ℕ} (hR : weighted_homogeneous_identity s R) (p : invertible_matrix_opens g) (a e e' c) :
    smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (eval_option_elim R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) (theta_series_zero_linear_term M (matrix_from_extended_function p.1)))
        (R a e e' c) := by
  show (smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p : localized_ring_gaussian_theta_transformations g →+* ℂ) (aeval _ _) = _
  rw [← aeval_ring_hom_commutes_commutativity_under_representation, ← weighted_homogeneous_aeval_scaling_commutativity_under_representation ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M)) = p.1 none ^ 0 * root_of_unity_exponential M
    simp
  | some b =>
    show smooth_function_subalgebra_ring_localization_derivation.pullback_section_to_ring p (theta_series_with_characteristic M b) = p.1 none ^ 1 * theta_series_zero_linear_term M (matrix_from_extended_function p.1) b
    rw [eval_of_construction, pow_one]

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.commutativity_under_representation_2
