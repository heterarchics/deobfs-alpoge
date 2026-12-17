import Proofs.matrix_eigenvalue_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {y b : vec_2 D.n ℝ} {w : vec_2 D.n ℂ}

theorem eigenvector_norm_and_adjoint_product (h : y ∈ special_mu_set D.L) (e : D.embed_right_real y *ᵥ w = -I • w) : parabolic_automorphism_structure D.L (D.e2 w) ∧ D.e2 w * truncated_expansion (-ad D.L ℂ w) = 1 := by
  have k := adjugate_mul_smul_Leibniz (L := D.L) (unit_conjugate y) w
  rw [show adjoin_matrix D.L (unit_conjugate y) *ᵥ w = w by rw [adjoin_matrix, smul_mulVec, show ad D.L ℂ (unit_conjugate y) *ᵥ w = _ from e, smul_smul]; simp] at k
  have c := real_vector_in_range h
  unfold triple_nesting_nilpotent at c
  have := (indicator_energy_bound (H := -adjoin_matrix D.L (unit_conjugate y)) (W := ad D.L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  exact ⟨nilpotent_adjugate_in_group this, truncated_expansion_inverse this⟩
theorem ad_stability_submodule_membership (h : y ∈ special_mu_set D.L) (m : b ∈ reindex_family_via_equiv_structure_transfer_via_reindexing D.L y) {U : Submodule ℝ (vec_2 D.n ℝ)} (s : Lie.Sub D.L U)
    (t : ∀ x ∈ U, ad D.L ℝ y *ᵥ x ∈ U) : real_to_complex D.L y b - y ∈ U ↔ b ∈ U := by
  refine ⟨fun d => ?_, fun d => ?_⟩
  · let V := Submodule.span ℂ (unit_conjugate '' (U : Set (vec_2 D.n ℝ)))
    have k : ∀ z, (∀ x ∈ U, ad D.L ℝ z *ᵥ x ∈ U) → ∀ v ∈ V, D.pm z *ᵥ v ∈ V := fun z a v q => by
      have : ∀ v ∈ V, D.embed_right_real z *ᵥ v ∈ V := (Submodule.span_le (p := V.comap (D.embed_right_real z).mulVecLin)).2
        (Set.image_subset_iff.2 fun x c => Submodule.subset_span ⟨_, a x c, (matrix_mul_commutes_with_complexification_simultaneous_diagonalization_lie z x).symm⟩)
      rw [data_bundle_almost_complex_lattice_automorphic.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
      exact V.smul_mem _ (sub_mem (V.smul_mem _ (this v q)) (this _ (this v q)))
    have matrix_right_inverse := k y t
    have matrix_left_inverse := k (real_to_complex D.L y b) fun x c => by
      rw [← sub_add_cancel (real_to_complex D.L y b) y, ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (s _ d x c) (t x c)
    have u := (pm_det_nonzero h m).isUnit
    obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (D.pm (real_to_complex D.L y b) * D.pm y +
      (1 - D.pm (real_to_complex D.L y b)) * (1 - D.pm y)).mulVecLin.restrict (p := V) (q := V) fun v q => by
        rw [mulVecLin_apply, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
        exact add_mem (matrix_left_inverse _ (matrix_right_inverse v q)) (sub_mem (sub_mem q (matrix_right_inverse v q)) (matrix_left_inverse _ (sub_mem q (matrix_right_inverse v q)))))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (congrArg Subtype.val e)))
      ⟨_, matrix_left_inverse _ (Submodule.subset_span ⟨_, neg_mem d, rfl⟩)⟩
    replace q : _ *ᵥ v.1 = D.pm (real_to_complex D.L y b) *ᵥ unit_conjugate (-(real_to_complex D.L y b - y)) := congrArg Subtype.val q
    rw [neg_sub, eq_real_to_complex, map_sub, mulVec_sub, ← eq_real_to_complex, ← eq_real_to_complex, (eigenvector_decomposition_complex (D := D) (y := real_to_complex D.L y b)
      ((ad_self_zero _).trans (zero_smul ℂ _).symm)).1, mul_zero, mul_zero, sub_zero, mul_zero, zero_smul, sub_zero] at q
    rw [← real_part_of_lie_is_b y b, ← co_equals_lie h m, data_bundle_almost_complex_lattice_automorphic.co, ← q, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]
    refine Submodule.span_induction (p := fun v _ => ∀ c : ℂ, (fun i => ((c • v) i).re) ∈ U) ?_ (fun c => ?_) (fun v v' _ _ a a' c => ?_)
      (fun c' v _ a c => ?_) v.2 I
    · rintro _ ⟨x, a, rfl⟩ c
      exact Set.mem_of_eq_of_mem (funext fun i => by simp [unit_conjugate]) (U.smul_mem c.re a)
    · exact Set.mem_of_eq_of_mem (funext fun i => by simp) U.zero_mem
    · rw [smul_add]; exact add_mem (a c) (a' c)
    · rw [smul_smul]; exact a _
  · obtain ⟨v, q⟩ := LinearMap.surjective_of_injective (f := (1 - ad D.L ℝ b).mulVecLin.restrict (p := U) (q := U) fun v q => by
        rw [mulVecLin_apply, sub_mulVec, one_mulVec]; exact sub_mem q (s b d v q))
      (fun _ _ e => Subtype.ext (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (cayley_denominator_invertible m)) (congrArg Subtype.val e)))
      ⟨_, U.smul_mem (-2) (t b d)⟩
    replace q : (1 - ad D.L ℝ b) *ᵥ v.1 = (-2 : ℝ) • ad D.L ℝ y *ᵥ b := congrArg Subtype.val q
    rw [← (cayley_transform_equation (y' := v.1 + y) m).2 (by rw [mulVec_add, q, sub_mulVec, add_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie b]; module), add_sub_cancel_right]
    exact v.2

theorem lie_algebra_property_instance : Lie.main_structural_properties := fun n L J h => by
  let D : data_bundle_almost_complex_lattice_automorphic := ⟨n, L, J, h⟩
  have x : J ∈ D.X := mem_connectedComponentIn h
  rw [lie_eq_x (D := D) h]
  refine ⟨⟨fun b m => (complexify_cone_eq_image h).1.ge ⟨b, m, rfl⟩, fun b m b' m' e => ?_, (complexify_cone_eq_image h).1.le⟩, cayley_domain_convex,
    (compact_sublevel_set_simultaneous_diagonalization_lie h).isBounded.subset fun b m => ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, (complexify_cone_eq_image h).2, ?_, fun y m => ?_,
    fun b m => ?_⟩
  · rw [← real_part_of_lie_is_b (D := D) J b, ← co_equals_lie h m, show real_to_complex D.L J b = real_to_complex D.L J b' from e, co_equals_lie h m', real_part_of_lie_is_b]
  · have := finrank_meet_eq_double_dim (D := D) (U := ⊤) ⟨x, fun _ _ _ _ => trivial, fun _ _ => mem_real_span_top⟩
    rw [data_bundle_almost_complex_lattice_automorphic.product_height, show real_span_lie ⊤ = ⊤ from eq_top_iff.2 fun _ _ => mem_real_span_top, top_inf_eq] at this
    exact (lie_instance D J x).2.1 ▸ this
  · obtain ⟨b, q, rfl⟩ := (complexify_cone_eq_image h).1.le m
    obtain ⟨Y, p, e, -⟩ := exp_map_from_set_membership h q
    exact ⟨Y, (lie_pp_iff (D := D)).2 p, ⟨IsUnit.of_mul_eq_one _ (exp_neg_exp_identity _), exp_conjugation_formula Y⟩, e⟩
  obtain ⟨a, i⟩ := eigenvector_norm_and_adjoint_product (D := D) h (eigenvalue_neg_I_lie m.1)
  obtain ⟨t1, t2⟩ := holds_for_lie x m
  refine ⟨⟨IsUnit.of_mul_eq_one _ i, a⟩, fun B f => ⟨t1, ?_, (rank_mul_eq_right_of_isUnit_det _ (of B)
    (isUnit_det_of_right_inverse i)).trans f.2.2⟩, fun U => ad_stability_submodule_membership (D := D) h m⟩
  ext k j
  have u : p_adic_field_data L (unit_conjugate J) fun k => B k j := (via_exponential D J ▸ (matrix_eigenvalue_identity (D := D) h).2 (funext fun k => by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]; exact congrFun₂ f.2.1 k j) :)
  have := (matrix_eigenvalue_identity (X_mem_domain_of_L t1)).1 ((congrArg (· *ᵥ _) (via_exponential D _)).trans
    ((p_adic_field_data.joint_condition_transfer (real_vector_in_range (X_mem_domain_of_L t1)) (a.tuple_x i (real_vector_in_range h)) (via_exponential D _ ▸ t2 :) _).2 (a.up i u)))
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real] at this
  exact congrFun this k


end almost_complex_lattice_automorphic.L
