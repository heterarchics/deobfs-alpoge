import Proofs.integral_subring_eigenvalue_bounds
import Proofs.condition_implication_chain
import Proofs.lie_algebra_killing_ring_hom
import Proofs.commuting_matrix_nilpotency

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.A.K almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Algebra (adjoin)
open W (is_killing_subalgebra block_extract_lower_right G)
open lie_adjugation_intertwining.R (span_le_iff set_Q_membership bracket_span_closure)

section
variable {n : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {S H Z : theta_function_properties_trace_identities_and_valuation_bounds n ℂ} {a b z : vec_2 n ℂ}
include left_kernel_of_one_minus_eps
theorem snd (s : is_killing_subalgebra L S) : ∀ x ∈ S, (∀ y ∈ S, kappa_abs_sum L x y = 0) → x = 0 := fun x m h =>
  have := s.transpose_relation
  congrArg Subtype.val (Q_to_B (F := ℂ) (L := block_extract_lower_right s.1) (M := G L ℂ) (x := ⟨x, m⟩)
    (fun _ k => Subtype.ext (ad_trivial_kernel left_kernel_of_one_minus_eps (mulVec_injective (funext fun v => (k v).trans (zero_mulVec v).symm)))) fun y =>
    (LieModule.traceForm_apply_apply ..).trans ((congrArg (LinearMap.trace ℂ (vec_2 n ℂ)) (LinearMap.ext fun v =>
      mulVec_mulVec v (ad L ℂ x) (ad L ℂ y.1))).trans ((trace_toLin'_eq _).trans ((ad_trace_bilinear_form x y.1).symm.trans (h _ y.2)))))
variable (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L ℂ a)) (admissible_from_relation : a ∈ H) (max_bound_bounded_arithmetic_instances_3_2 : ∀ b ∈ H, (spectrum ℂ (ad L ℂ b)).ncard ≤ (spectrum ℂ (ad L ℂ a)).ncard)
include d admissible_from_relation max_bound_bounded_arithmetic_instances_3_2
theorem ad_kernel_isotropic_subspace (s : is_killing_subalgebra L S) (l : S ≤ H) (h : Lie.Sub L H) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : b ∈ S) (k : ad L ℂ a *ᵥ b = 0) :
    ad L ℂ b ∈ adjoin ℂ {ad L ℂ a} := by
  obtain ⟨t, ⟨-, t1⟩, t2, sum_bounded_by_next_growth⟩ := ad_action_nilpotent_on_join left_kernel_of_one_minus_eps (I := ⊤) (fun _ _ _ => trivial) d le_top admissible_from_relation max_bound_bounded_arithmetic_instances_3_2 (h a admissible_from_relation) b (Submodule.mem_sup_left (l m)) k
  replace t1 : ad L ℂ t ∈ adjoin ℂ {ad L ℂ a} := t1
  obtain ⟨u, u1, double_submodule_via_product⟩ := c_vertex_element (z := b - t) s.1 (snd left_kernel_of_one_minus_eps s) fun w q => by
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec]; exact sub_mem (s.1 b m w q) (lift_matrix_invariance t1 N w q)
  obtain rfl := snd left_kernel_of_one_minus_eps s u u1 fun w q => by
    have := (double_submodule_via_product w q).1
    rwa [map_sub, LinearMap.sub_apply, ad_killing_form_symmetric, sum_bounded_by_next_growth w (Submodule.mem_sup_left (l q)), zero_sub, neg_eq_zero] at this
  rw [sub_zero] at double_submodule_via_product
  rwa [sub_eq_zero.1 (matrix_vector_product_trivial_kernel left_kernel_of_one_minus_eps (x := b - t) fun y => ?_)]
  obtain ⟨v, v1, v2⟩ := s.killing_adjoint_decomposition (P := ⊤) (Q := LinearMap.ker (kappa_abs_sum L (b - t))) le_top (fun x q w _ => neg_eq_zero.1 (by
    rw [← adjugate_relation_inverse, ad_orthogonal_symmetric (double_submodule_via_product x q).2, map_zero, LinearMap.zero_apply])) (m := y) trivial
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at v2
  refine v2.trans (main_prop_holds_height_reduction (W := differential_matrix_data L S) d (fun y q => mem_joint_ker_iff.2 fun x r => ?_) (by
    rw [mulVec_sub, k, ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps t1 (ad_self_zero a)), sub_self]) (fun y q r => (ad_killing_form_symmetric _ _).trans (ad_killing_form_nilpotent_orthogonal_zero (ad_orthogonal_symmetric (by
      rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mem_joint_ker_iff.1 q b m, adjoin_preserves_annihilation left_kernel_of_one_minus_eps t1 r, sub_self])) t2)) v (mem_joint_ker_iff.2 v1))
  have := mem_joint_ker_iff.1 q _ (N x r)
  rwa [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, mem_joint_ker_iff.1 q x r, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec] at this
theorem integer_cast_bound_at_level (c : ∀ x ∈ Z, ad L ℂ a *ᵥ x = 0 ∧ ∀ y ∈ Z, ad L ℂ x *ᵥ y = 0) (m : z ∈ Z) (mk_derivative_from_leibniz : cyclic_vector_property_cartan_subalgebra_spectral (ad L ℂ z))
    (h : ∀ (w w' : vec_2 n ℂ) (ω ω' : vec_2 n ℂ →ₗ[ℂ] ℂ), w ≠ 0 → w' ≠ 0 → (∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w) →
      (∀ x ∈ Z, ad L ℂ x *ᵥ w' = ω' x • w') → (∀ x ∈ Z ⊓ H, ω x = ω' x) → ω z = ω' z) : ad L ℂ z ∈ adjoin ℂ {ad L ℂ a} := by
  have t : ∀ (μ ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ∃ w, ∃ ω : vec_2 n ℂ →ₗ[ℂ] ℂ, w ≠ 0 ∧
      ad L ℂ a *ᵥ w = μ • w ∧ ω z = ν ∧ ∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w := fun μ ν v o p q => by
    obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, w_is_grade_zero, W_cubed_zero⟩ := common_eigenvector_commuting (𝒜 := ad L ℂ '' Z) (by rintro _ ⟨x, r, rfl⟩ _ ⟨y, s, rfl⟩; exact ad_orthogonal_implies_commute ((c x r).2 y s))
      ((ad L ℂ a).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ μ) ⊓ (ad L ℂ z).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ ν))
      ((Submodule.ne_bot_iff _).2 ⟨v, ⟨p, q⟩, o⟩) (by
        rintro _ ⟨x, r, rfl⟩ y ⟨s, s'⟩
        exact ⟨(commuting_matrices_apply_commutatively (ad_orthogonal_implies_commute (c x r).1) y).trans ((congrArg _ s).trans (mulVec_smul ..)),
          (commuting_matrices_apply_commutatively (ad_orthogonal_implies_commute ((c z m).2 x r)) y).trans ((congrArg _ s').trans (mulVec_smul ..))⟩)
    obtain ⟨i, W_Ex_zero_if_EE_eigen⟩ := Function.ne_iff.1 w_is_grade_zero
    have e : ∀ x (μ : ℂ), ad L ℂ x *ᵥ w = μ • w → ((w i)⁻¹ • LinearMap.proj i ∘ₗ (matrix_block_diagonal_support L).flip w) x = μ := fun x μ r =>
      (congrArg ((w i)⁻¹ * · i) r).trans ((congrArg ((w i)⁻¹ * ·) (mul_comm μ (w i))).trans (inv_mul_cancel_left₀ W_Ex_zero_if_EE_eigen μ))
    exact ⟨w, _, w_is_grade_zero, w_of_EE_identity, e z ν w_of_WEx_identity, fun x r => (W_cubed_zero _ ⟨x, r, rfl⟩).elim fun μ s => (e x μ s).symm ▸ s⟩
  have : ∀ μ : ℂ, ∃ ν' : ℂ, ∀ (ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ν = ν' := fun μ => by
    by_cases k : ∃ (ν : ℂ) (v : _), v ≠ 0 ∧ ad L ℂ a *ᵥ v = μ • v ∧ ad L ℂ z *ᵥ v = ν • v
    swap
    · exact ⟨0, fun ν v o p q => (k ⟨ν, v, o, p, q⟩).elim⟩
    obtain ⟨ν', v', o', p', q'⟩ := k
    refine ⟨ν', fun ν v o p q => ?_⟩
    obtain ⟨w, ω, w_is_grade_zero, w_of_EE_identity, rfl, w_of_WEx_identity⟩ := t μ ν v o p q
    obtain ⟨w', ω', period_matrix_prop, h_col0_eq_one, rfl, w_le_basic_open⟩ := t μ ν' v' o' p' q'
    refine h w w' ω ω' w_is_grade_zero period_matrix_prop w_of_WEx_identity w_le_basic_open fun x r => ?_
    obtain ⟨s, ⟨-, s1⟩, s2⟩ := index_type_constructor left_kernel_of_one_minus_eps (I := ⊤) (fun _ _ _ => trivial) d le_top admissible_from_relation max_bound_bounded_arithmetic_instances_3_2 r.2 (c x r.1).1
    obtain ⟨ψ, f⟩ := adjoin_element_has_eigenvalue_map_exists (show ad L ℂ s ∈ adjoin ℂ {ad L ℂ a} from s1)
    have e : ∀ w (ν : ℂ), w ≠ 0 → ad L ℂ a *ᵥ w = μ • w → ad L ℂ x *ᵥ w = ν • w → ν = ψ μ := fun w ν o p q => by
      have : ad L ℂ (x - s) *ᵥ w = (ν - ψ μ) • w := by rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, q, f μ w p, sub_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 (this.symm.trans (nilpotent_eigenvector_is_zero s2 this))).resolve_right o)
    exact (e w _ w_is_grade_zero w_of_EE_identity (w_of_WEx_identity x r.1)).trans (e w' _ period_matrix_prop h_col0_eq_one (w_le_basic_open x r.1)).symm
  choose ψ f using this
  obtain ⟨M, p, q⟩ := normalizer_element_has_weight (ad L ℂ a) ψ
  rwa [sub_eq_zero.1 (matrix_zero_from_common_eigenvector_annihilation (M := ad L ℂ z - M) d mk_derivative_from_leibniz (ad_orthogonal_implies_commute (c z m).1).symm fun μ ν v r s => ?_)]
  obtain rfl | o := eq_or_ne v 0
  · exact mulVec_zero _
  · rw [sub_mulVec, s, q μ v r, f μ ν v o r s, sub_self]
end
theorem exists_subalgebra_with_adjoin_membership {D : data_bundle_almost_complex_lattice_automorphic} {y} {V 𝔰 : theta_function_properties_trace_identities_and_valuation_bounds D.n ℂ} {a c} (hu : eigenvector_linear_independence y V) (block_extract_lower_right : Lie.Sub D.L V) (e : 𝔰 = cons_bit (D.shift_deriv (D.minimal_sub_object y)) ⊓ (V ⊔ cons_bit (twist_unit y)))
    (k : splits_at_roots D.L 𝔰) (l : 𝔰 ≤ V) (m : D.minimal_sub_object y = twist_unit y ⊔ D.shift_deriv (D.minimal_sub_object y)) (z : cons_bit (twist_unit y) ≤ Submodule.span ℂ {z ∈ cons_bit (twist_unit y) | bounded_representation_data c (ad D.L ℂ z)})
    (admissible_from_relation : a ∈ V) (d : cyclic_vector_property_cartan_subalgebra_spectral (ad D.L ℂ a)) (max_bound_bounded_arithmetic_instances_3_2 : ∀ b ∈ V, (spectrum ℂ (ad D.L ℂ b)).ncard ≤ (spectrum ℂ (ad D.L ℂ a)).ncard) :
    ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, commutes_with_all_tovs D.L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ cons_bit (twist_unit y), ad D.L ℂ s ∈ adjoin ℂ {ad D.L ℂ a} := by
  have c : ∀ x ∈ cons_bit (D.minimal_sub_object y), ∀ w ∈ cons_bit (twist_unit y), ad D.L ℂ x *ᵥ w = 0 := fun x p w q => (span_le_iff (S := ⊥)).2
    (fun _ r => (congrArg _ ((Submodule.mem_bot ℚ).1 r)).trans (map_zero _)) (bracket_span_closure (V := D.minimal_sub_object y) (W := twist_unit y) (W' := ⊥) (fun x p w q => mem_iff_ad_zero.1 q.2 x p) x p w q)
  have zeta_eval_triple : cons_bit (twist_unit y) ≤ cons_bit (D.minimal_sub_object y) := span_le_iff.2 fun _ r => set_Q_membership r.1
  obtain ⟨w, w_of_EE_identity, s, s1, rfl⟩ := Submodule.mem_sup.1 ((span_le_iff (S := cons_bit (twist_unit y) ⊔ cons_bit (D.shift_deriv (D.minimal_sub_object y)))).2 (fun x p => by
    obtain ⟨w, w_of_EE_identity, s, s1, rfl⟩ := Submodule.mem_sup.1 (m.le p)
    exact map_add (LT.rational_to_complex_matrix_embedding D.n) w s ▸ Submodule.add_mem_sup (set_Q_membership w_of_EE_identity) (set_Q_membership s1)) (hu.1 admissible_from_relation))
  have s2 : s ∈ 𝔰 := e.ge ⟨s1, add_sub_cancel_left w s ▸ sub_mem (Submodule.mem_sup_left admissible_from_relation) (Submodule.mem_sup_right w_of_EE_identity)⟩
  have r : ∀ x ∈ 𝔰, ad D.L ℂ (w + s) *ᵥ x = ad D.L ℂ s *ᵥ x := fun x p => by
    rw [ad_additive_adjoint_structure_constants, add_mulVec, ad_orthogonal_symmetric (c x (hu.1 (l p)) w w_of_EE_identity), zero_add]
  refine ⟨𝔰 ⊓ LinearMap.ker (ad D.L ℂ (w + s)).mulVecLin, inf_le_left, fun x p q => ⟨p, (r x p).trans (ad_orthogonal_symmetric (q s ⟨s2,
    (r s s2).trans (ad_self_zero s)⟩))⟩, fun _ p => sup_le (c := (adjoin ℂ {ad D.L ℂ (w + s)}).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie D.L ℂ)) (fun b p =>
      ad_kernel_isotropic_subspace D.mem d admissible_from_relation max_bound_bounded_arithmetic_instances_3_2 (W.implies_killing k) l block_extract_lower_right (fun x q => (r x q).symm ▸ k.1 s s2 x q) p.1 p.2) (z.trans (Submodule.span_le.2 fun b p =>
        integer_cast_bound_at_level D.mem d admissible_from_relation max_bound_bounded_arithmetic_instances_3_2 (fun x q => ⟨c _ (hu.1 admissible_from_relation) x q, c x (zeta_eval_triple q)⟩) p.1 (separable_minpoly_implies_diagonalizable (etale_orthogonality p.2)) fun v v' ω ω' o o' f f' g => ?_)) p⟩
  have := hu.2 2 ![1, -1] ![v, v'] ![ω, ω'] (Fin.forall_fin_two.2 ⟨⟨o, f⟩, o', f'⟩) (fun x q => by
    obtain ⟨u, u1, t, t1, rfl⟩ := Submodule.mem_sup.1 q.2
    simp [-map_add, g _ ⟨q.1, add_mem u1 (l (e.ge ⟨t1, add_sub_cancel_left u t ▸ sub_mem (Submodule.mem_sup_right q.1)
      (Submodule.mem_sup_left u1)⟩))⟩]) b p.1
  simpa [add_neg_eq_zero] using this

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms.structure_morphism_data
