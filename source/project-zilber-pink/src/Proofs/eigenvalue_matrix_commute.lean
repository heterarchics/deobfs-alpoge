import Proofs.algebraic_independence_transfer_3
import Proofs.eigenvalue_ring_hom
import Proofs.orthogonality_matrix_construction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.matrix_eigenspace_communication
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.eigenvalue_polynomial_evaluation
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

theorem map_ad_map {n : ℕ} {L : structure_alt_jac n} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : vec_2 n R) :
    φ.mapMatrix (ad L R x) = ad L S (φ ∘ x) := Matrix.ext fun i j => by
  simp only [RingHom.mapMatrix_apply, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul,
    map_intCast, Function.comp_apply]
theorem homomorphism_yields_map (h : y ∈ D.X) {g : sq_matrix D.n ℚ} (hm : parabolic_automorphism_structure D.L (g.map (Rat.cast : ℚ → ℂ)))
    (u : IsUnit (g.map (Rat.cast : ℚ → ℂ))) (fx : map_to_real_x g *ᵥ y = y) : D.matroid_isomorphism D g := by
  replace u : IsUnit g := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero
    (((Rat.castHom ℂ).map_det _).symm.trans (by rw [z, map_zero])))
  obtain ⟨g', hg⟩ := u.exists_right_inv
  exact ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, ad_intertwining_map (Rat.castHom ℂ) hm, fun x m =>
    (connectedComponentIn_eq h).ge ((isPreconnected_connectedComponentIn.image (map_to_real_x g *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := special_mu_set D.L) ⟨y, h, fx⟩
      (Set.image_subset_iff.2 fun z b => parabolic_automorphism_structure.special_mu_set (g := map_to_real_x g) (ad_intertwining_map ofRealHom ((congrArg (parabolic_automorphism_structure D.L) (Matrix.ext fun i j =>
        ofReal_ratCast (g i j))).mpr hm)) (g' := map_to_real_x g') (by rw [← rat_det_mul, hg, coe_matrix_one])
        (connectedComponentIn_subset _ _ b)) ⟨x, m, rfl⟩)⟩
def prod_pow_units (a s : ℂ) : ℂ := a * ((s * s - s) / 2) + a⁻¹ * ((s + s * s) / 2) + (1 - s * s)
theorem eigenvector_scaling_formula (a : ℂ) {s : ℂ} {v : vec_2 D.n ℂ} (e : adjoin_matrix D.L (unit_conjugate y) *ᵥ v = s • v) : filter_mul_step D y a *ᵥ v = prod_pow_units a s • v := by
  simp only [filter_mul_step, via_exponential, pm_via_exponential, p_minus, p_plus, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, e,
    mulVec_smul, prod_pow_units]
  module
theorem commute_scalar_matrix (a : ℂ) {M : sq_matrix D.n ℂ} (c : Commute M (D.embed_right_real y)) : Commute M (filter_mul_step D y a) := by
  have c1 : Commute _ (D.pm y) := ((c.smul_right I).sub_right (c.pow_right 2)).smul_right _
  have c2 : Commute _ (D.filter_add_step y) := (((c.smul_right I).add_right (c.pow_right 2)).smul_right _).neg_right
  exact ((c2.smul_right a).add_right (c1.smul_right _)).add_right (((Commute.one_right M).sub_right c2).sub_right c1)
theorem end_ext {n : ℕ} {H M M' : sq_matrix n ℂ} (h : H * H * H = H)
    (e : ∀ s : ℂ, s = 0 ∨ s = 1 ∨ s = -1 → ∀ v, H *ᵥ v = s • v → M *ᵥ v = M' *ᵥ v) : M = M' := ext_iff_mulVec.2 fun v => by
  have h' : H *ᵥ H *ᵥ H *ᵥ v = H *ᵥ v := by rw [mulVec_mulVec, mulVec_mulVec, h]
  have e0 := e 0 (.inl rfl) (v - H *ᵥ H *ᵥ v) (by rw [mulVec_sub, h', sub_self, zero_smul])
  have e1 := e 1 (.inr (.inl rfl)) (H *ᵥ H *ᵥ v + H *ᵥ v) (by rw [mulVec_add, h', one_smul, add_comm])
  have e2 := e (-1) (.inr (.inr rfl)) (H *ᵥ H *ᵥ v - H *ᵥ v) (by rw [mulVec_sub, h', neg_one_smul, neg_sub])
  simp only [mulVec_add, mulVec_sub] at e0 e1 e2
  linear_combination (norm := module) e0 + (2⁻¹ : ℂ) • e1 + (2⁻¹ : ℂ) • e2
theorem involutory_ad_unitary (h : y ∈ D.X) {a : ℂ} (a0 : a ≠ 0) : parabolic_automorphism_structure D.L (filter_mul_step D y a) ∧ filter_mul_step D y a * filter_mul_step D y a⁻¹ = 1 := by
  have c : triple_nesting_nilpotent D.L (unit_conjugate y) := real_vector_in_range (connectedComponentIn_subset _ _ h)
  refine ⟨fun z => end_ext c fun s m x e => ?_, end_ext c fun s m x e => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie z, ad_antisymmetric_simultaneous_diagonalization_lie (_ *ᵥ z), mulVec_neg, mulVec_mulVec, mulVec_mulVec z]
    refine congrArg (fun M => -(M *ᵥ z)) (end_ext c fun t m' w e' => ?_)
    have k : adjoin_matrix D.L (unit_conjugate y) *ᵥ ad D.L ℂ x *ᵥ w = (s + t) • ad D.L ℂ x *ᵥ w := by
      rw [mulVec_mulVec, ← eq_sub_iff_add_eq.1 (adjugate_mul_smul_Leibniz (unit_conjugate y) x), add_mulVec, ← mulVec_mulVec, e, e', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
        mulVec_smul, add_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, eigenvector_scaling_formula a e, eigenvector_scaling_formula a e', eigenvector_scaling_formula a k, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul]
    obtain z0 | z0 := eq_or_ne (ad D.L ℂ x *ᵥ w) 0
    · rw [z0, smul_zero, smul_zero]
    have := congrArg (· *ᵥ ad D.L ℂ x *ᵥ w) c
    simp only [← mulVec_mulVec, k, mulVec_smul, smul_smul] at this
    replace this := smul_left_injective ℂ z0 this
    congr 1
    rcases m with rfl | rfl | rfl <;> rcases m' with rfl | rfl | rfl <;>
      first | (norm_num [prod_pow_units, a0]; done) | (norm_num at this)
  · rw [← mulVec_mulVec, eigenvector_scaling_formula _ e, mulVec_smul, eigenvector_scaling_formula _ e, smul_smul, one_mulVec]
    rcases m with rfl | rfl | rfl <;> norm_num [prod_pow_units, a0]
theorem diagonal_orthogonal_to_ring_homomorphism (c : D.matrix_entrywise_bounded_analytic y) (σ : ℂ ≃+* ℂ) : D.embed_right_real y *ᵥ (σ ∘ unit_conjugate y) = 0 := by
  have M := (projection_satisfies_relation c.1).2.2
  refine (Submodule.span_le (p := LinearMap.ker (D.embed_right_real y).mulVecLin)).2 ?_ (lie_algebra_galois_descent.2 fun φ => toR_mem_span_toR.1 M
    (φ ∘ₗ (σ.toRingHom.comp ofRealHom).toRatAlgHom.toLinearMap) : σ ∘ unit_conjugate y ∈ cons_bit (D.minimal_sub_object y))
  rintro _ ⟨t, k, rfl⟩
  show D.embed_right_real y *ᵥ unit_conjugate (int_to_rat_coe t) = 0
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, trivial_action_on_orthogonal_complement c.2 y M _ (coe_mem_real_span k)]
  exact funext fun _ => rfl
theorem entries_are_integral_over_q (c : D.matrix_entrywise_bounded_analytic y) (i : Fin D.n) : IsIntegral ℚ (unit_conjugate y i) := by
  have M := projection_satisfies_relation c.1
  have p : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ c.1
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := orthogonal_complement_projection (D.minimal_sub_object y) (fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (nondegenerate_on_span (strong_implies_weak_condition M) _ (coe_mem_real_span a) (rational_orthogonality_lifts_to_real k)) j)) ((transpose_relation D.L ℚ)⁻¹ *ᵥ Pi.single i 1)
  have e := rational_orthogonality_lifts_to_real k_leq_R_bound y M.2.2
  rw [dot_product_symmetry, show int_to_rat_coe (_ - b) = int_to_rat_coe _ - int_to_rat_coe b from funext fun _ => Rat.cast_sub _ _, mulVec_sub, dotProduct_sub,
    sub_eq_zero, ad_trace_bilinear_form y (int_to_rat_coe b), show transpose_relation D.L ℝ = map_to_real_x (transpose_relation D.L ℚ) from Matrix.ext fun i j => by simp [transpose_relation, map_to_real_x], coe_matrix_vecMul_commute,
    mulVec_mulVec, mul_nonsing_inv _ (M_nonsingular p).isUnit, one_mulVec, show int_to_rat_coe (Pi.single i 1) = Pi.single i 1 from
      funext fun j => by simp [int_to_rat_coe, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)], dotProduct_single_one] at e
  have tuple_x := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) y (int_to_rat_coe b)
  rw [trivial_action_on_orthogonal_complement c.2 y M.2.2 _ (coe_mem_real_span bound_iterated), ad_zero_simultaneous_diagonalization_lie, ad_real_commutes_with_coe] at tuple_x
  rw [ad_real_commutes_with_coe] at e
  generalize ad D.L ℚ b = A at e tuple_x
  have r : (ad D.L ℝ y * map_to_real_x A) * (ad D.L ℝ y * map_to_real_x A) * (ad D.L ℝ y * map_to_real_x A) = map_to_real_x (-(A * A)) * (ad D.L ℝ y * map_to_real_x A) := by
    have k : Commute (ad D.L ℝ y) (map_to_real_x A) := sub_eq_zero.1 tuple_x.symm
    rw [← pow_three', k.mul_pow, p.1, show map_to_real_x (-(A * A)) = -(map_to_real_x A * map_to_real_x A) from
      (map_neg (Rat.castHom ℝ).mapMatrix _).trans (congrArg _ (rat_det_mul _ _)), neg_mul, neg_mul, ← mul_assoc,
      ← (k.mul_right k).eq]
    noncomm_ring
  generalize ad D.L ℝ y * map_to_real_x A = T at e r
  rw [show unit_conjugate y i = (T.map ofRealHom).trace from (congrArg ofReal e).trans (AddMonoidHom.map_trace ofRealHom T),
    trace_eq_sum_roots_charpoly]
  refine IsIntegral.multiset_sum fun μ m => ?_
  obtain ⟨v, v0, boolean_component_weight⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans (Polynomial.isRoot_of_mem_roots m))
  replace boolean_component_weight : T.map ofRealHom *ᵥ v = μ • v := by
    rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at boolean_component_weight
    exact boolean_component_weight.symm
  obtain rfl | mu_is_nonzero := eq_or_ne μ 0
  · exact isIntegral_zero
  have k := congrArg (fun M : sq_matrix D.n ℝ => M.map ofRealHom *ᵥ v) r
  simp only [Matrix.map_mul, ← mulVec_mulVec, boolean_component_weight, mulVec_smul] at k
  replace k : (-(A * A)).map (Rat.cast : ℚ → ℂ) *ᵥ v = (μ ^ 2) • v := by
    rw [pow_two, mul_smul, smul_right_injective _ mu_is_nonzero k]
    exact congrArg (· *ᵥ v) (Matrix.ext fun i j => (ofReal_ratCast _).symm)
  refine IsIntegral.of_pow two_pos ⟨_, (-(A * A)).charpoly_monic, (smul_eq_zero.1 ((ev k _).symm.trans ?_)).resolve_right v0⟩
  rw [aeval_self_charpoly, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]

theorem tor (property_N : matrix_quadratic_form_bounds.F.structural_axioms) : existence_x := by
  intro D y c
  classical
  obtain ⟨K, _, _, scaling_factor_is_one_and_matrix_factorization, period_domain_implies_product_expansion⟩ : ∃ K : vector_field_and_frame_conditions, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ I ∈ K ∧ ∀ i, unit_conjugate y i ∈ K := by
    have it : ∀ o : Option (Fin D.n), IsIntegral ℚ (o.elim I (unit_conjugate y)) := fun o => by
      cases o
      · exact IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)
      · exact entries_are_integral_over_q c _
    obtain ⟨f, hf⟩ : ∃ f : Polynomial ℚ, ∀ o : Option (Fin D.n), o.elim I (unit_conjugate y) ∈ f.rootSet ℂ :=
      ⟨∏ o : Option (Fin D.n), minpoly ℚ (o.elim I (unit_conjugate y)), fun o => (Polynomial.mem_rootSet_of_ne
        (Finset.prod_ne_zero_iff.2 fun o _ => minpoly.ne_zero (it o))).2 (by
          rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ o) (minpoly.aeval _ _))⟩
    have := IntermediateField.adjoin_rootSet_isSplittingField (L := ℂ) (p := f) (IsAlgClosed.splits _)
    have := Polynomial.IsSplittingField.finiteDimensional (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (f.rootSet ℂ)) f
    exact ⟨IntermediateField.adjoin ℚ (f.rootSet ℂ), inferInstance, {}, IntermediateField.subset_adjoin _ _ (hf none),
      fun i => IntermediateField.subset_adjoin _ _ (hf (some i))⟩
  let ι : sq_matrix D.n K →+* sq_matrix D.n ℂ := (algebraMap K ℂ).mapMatrix
  have inj : Function.Injective ι := map_injective (algebraMap K ℂ).injective
  have submatrix_2 : ∀ a ∈ K, ∀ M ∈ ι.range, a • M ∈ ι.range := fun a h _ ⟨M, e⟩ => e ▸ ⟨(⟨a, h⟩ : K) • M, rfl⟩
  have height_zero_real : D.embed_right_real y ∈ ι.range := ⟨ad D.L K fun i => ⟨_, period_domain_implies_product_expansion i⟩, map_ad_map _ _⟩
  have matrix_left_inverse : (2 : ℂ)⁻¹ ∈ K := inv_mem (ofNat_mem K 2)
  have r1 : D.filter_add_step y ∈ ι.range := neg_mem (submatrix_2 _ matrix_left_inverse _ (add_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2)))
  have r2 : D.pm y ∈ ι.range := submatrix_2 _ matrix_left_inverse _ (sub_mem (submatrix_2 _ scaling_factor_is_one_and_matrix_factorization _ height_zero_real) (pow_mem height_zero_real 2))
  have en : ∀ M ∈ ι.range, ∀ i j, M i j ∈ K := fun _ ⟨M, e⟩ i j => e ▸ (M i j).2
  choose s hs using fun τ : K ≃ₐ[ℚ] K => (property_N K.toSubfield (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := K))).1
    ((algebraMap K ℂ).comp (τ : K →+* K))
  replace hs : ∀ (τ : K ≃ₐ[ℚ] K) (a : K), s τ a = τ a := hs
  have cm : ∀ (σ : ℂ ≃+* ℂ) a b, Commute ((filter_mul_step D y a).map σ) (filter_mul_step D y b) := fun σ a b => by
    have k : Commute (σ.symm.mapMatrix (D.embed_right_real y)) (D.embed_right_real y) := by
      have := ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (unit_conjugate y) (σ.symm ∘ unit_conjugate y)
      rw [show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, ad_zero_simultaneous_diagonalization_lie] at this
      exact (congrArg (Commute · _) (map_ad_map σ.symm.toRingHom (unit_conjugate y))).mpr (sub_eq_zero.1 this.symm).symm
    exact commute_scalar_matrix b ((congrArg (Commute _) (σ.mapMatrix.apply_symm_apply _)).mp ((commute_scalar_matrix a k).map σ.mapMatrix).symm)
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ : ∃ l : List (K ≃ₐ[ℚ] K), l.Nodup ∧ ∀ τ, τ ∈ l :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun τ => Finset.mem_toList.2 (Finset.mem_univ τ)⟩
  refine ⟨K, l.map s, inferInstance, inferInstance, fun i j => ⟨en _ r1 i j, en _ r2 i j⟩, fun τ => ?_, cm,
    fun a preserves_mem a0 => ?_⟩
  · obtain ⟨i, p, rfl⟩ := List.getElem_of_mem (choice_q_H_pi_bound τ)
    refine ⟨⟨i, by simpa using p⟩, fun a => by simp [hs], fun j k => Fin.ext ((l1.getElem_inj_iff (hi := by
      simpa using j.2) (hj := p)).1 (AlgEquiv.ext fun a => Subtype.ext (by simpa [hs] using k a)))⟩
  obtain ⟨m, hm⟩ : filter_mul_step D y a ∈ ι.range := add_mem (add_mem (submatrix_2 _ preserves_mem _ r1) (submatrix_2 _ (inv_mem preserves_mem) _ r2))
    (sub_mem (sub_mem (one_mem _) r1) r2)
  have e : ∀ τ : K ≃ₐ[ℚ] K, (filter_mul_step D y a).map (s τ) = ι (m.map τ) := fun τ => hm ▸ Matrix.ext fun i j => hs τ _
  have mp : ∀ ρ τ : K ≃ₐ[ℚ] K, (ρ : K →+* K).mapMatrix (m.map τ) = m.map (ρ * τ) := fun _ _ => rfl
  have c2 : ∀ ρ τ : K ≃ₐ[ℚ] K, Commute (m.map ρ) (m.map τ) := fun ρ τ => by
    have := Commute.map (Commute.of_map inj (x := m.map (τ⁻¹ * ρ)) (y := m) (by
      rw [← e, hm]; exact cm _ a a)) (τ : K →+* K).mapMatrix
    rwa [mp, mul_inv_cancel_left] at this
  choose g hg using fun i j => (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ)
    ((l.map fun τ : K ≃ₐ[ℚ] K => m.map τ).prod i j)).2 fun ρ => congrFun (congrFun ((map_list_prod
      (ρ : K →+* K).mapMatrix _).trans (List.Perm.prod_eq' (by
        rw [List.map_map, show _ ∘ _ = (fun τ : K ≃ₐ[ℚ] K => m.map τ) ∘ (ρ * ·) from funext (mp ρ), ← List.map_map]
        exact ((List.perm_ext_iff_of_nodup l1 (l1.map (mul_right_injective ρ))).2 fun τ => iff_of_true (choice_q_H_pi_bound τ)
          (List.mem_map.2 ⟨ρ⁻¹ * τ, choice_q_H_pi_bound _, mul_inv_cancel_left _ _⟩)).map _)
        (List.pairwise_map.2 (List.pairwise_of_forall c2))).symm) i) j
  have eg : (of g).map (Rat.cast : ℚ → ℂ) = ((l.map s).map fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ).prod := by
    rw [List.map_map, show (fun σ : ℂ ≃+* ℂ => (filter_mul_step D y a).map σ) ∘ s = ι ∘ fun τ : K ≃ₐ[ℚ] K => m.map τ from funext e,
      ← List.map_map, ← map_list_prod]
    exact Matrix.ext fun i j => (map_ratCast (algebraMap K ℂ) _).symm.trans (congrArg (algebraMap K ℂ) (hg i j))
  obtain ⟨g1, g2, eta2_over_eta3_cubed⟩ : parabolic_automorphism_structure D.L ((of g).map (Rat.cast : ℚ → ℂ)) ∧ IsUnit ((of g).map (Rat.cast : ℚ → ℂ)) ∧
      (of g).map (Rat.cast : ℚ → ℂ) *ᵥ unit_conjugate y = unit_conjugate y := by
    rw [eg]
    refine List.prod_induction (fun M => parabolic_automorphism_structure D.L M ∧ IsUnit M ∧ M *ᵥ unit_conjugate y = unit_conjugate y) (fun M M' p q => ⟨p.1.mul q.1,
      p.2.1.mul q.2.1, by rw [← mulVec_mulVec, q.2.2, p.2.2]⟩) ⟨fun x => by rw [one_mul, mul_one, one_mulVec], isUnit_one,
        one_mulVec _⟩ fun M k => ?_
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 k
    obtain ⟨h1, h2⟩ := involutory_ad_unitary c.1 a0
    have z : filter_mul_step D y a *ᵥ (σ.symm ∘ unit_conjugate y) = σ.symm ∘ unit_conjugate y := by
      rw [eigenvector_scaling_formula a (s := 0) (by rw [adjoin_matrix, smul_mulVec, show ad D.L ℂ (unit_conjugate y) *ᵥ _ = 0 from diagonal_orthogonal_to_ring_homomorphism c _, smul_zero, zero_smul])]
      simp [prod_pow_units]
    refine ⟨ad_intertwining_map σ.symm.toRingHom ((congrArg _ (σ.mapMatrix.symm_apply_apply _)).mpr h1),
      (IsUnit.of_mul_eq_one _ h2).map σ.mapMatrix, funext fun i => ?_⟩
    have := σ.toRingHom.map_mulVec (filter_mul_step D y a) (σ.symm ∘ unit_conjugate y) i
    rw [z, show σ.toRingHom ∘ σ.symm ∘ unit_conjugate y = unit_conjugate y from funext fun j => σ.apply_symm_apply _] at this
    exact this.symm.trans (σ.apply_symm_apply _)
  have fx : map_to_real_x (of g) *ᵥ y = y := funext fun i => ofReal_injective (congrFun ((mat_vec_mul_commutes_real_embedding _ y).trans ((congrArg (· *ᵥ unit_conjugate y)
    (Matrix.ext fun i j => ofReal_ratCast _)).trans eta2_over_eta3_cubed)) i)
  exact ⟨of g, homomorphism_yields_map c.1 g1 g2 fx, fx, eg⟩

end almost_complex_lattice_automorphic.H.matrix_eigenspace_communication
