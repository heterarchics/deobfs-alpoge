import Proofs.dense_action_splitting_map
import Proofs.eigenvalue_cyclic_vector

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module NumberField Polynomial
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation)
open almost_complex_lattice_automorphic.LT.A.K (height_growth_structure eigenvector_in_weight_space connected_group_induction ad_exp_submonoid_monotone gv_minus_v_in_submodule)
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
open Algebra (adjoin)
section
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {h v : vec_2 n K} {p : ℤ → Prop} {g g' A M : sq_matrix n K}
theorem conjugate_adjoin_membership (i : g * g' = 1) (m : M ∈ adjoin K {A}) : g * M * g' ∈ adjoin K {g * A * g'} := by
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ rfl)
  | algebraMap c => rw [← Algebra.commutes, mul_assoc _ g, i, mul_one]; exact Subalgebra.algebraMap_mem _ c
  | add a b _ _ p q => rw [mul_add, add_mul]; exact add_mem p q
  | mul a b _ _ p q =>
    have := mul_mem p q
    rwa [mul_assoc (g * a), ← mul_assoc g', ← mul_assoc g', mul_eq_one_comm.1 i, one_mul, ← mul_assoc (g * a), mul_assoc g a] at this
variable [CharZero K]
theorem weight_space_char_poly_iff : v ∈ height_growth_structure L h p ↔ ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0 := by
  have e : ∀ (i : ℤ) w, aeval (ad L K h) (X - C i : ℤ[X]) *ᵥ w = ad L K h *ᵥ w - (i : K) • w := fun i w => by
    rw [map_sub, aeval_X, aeval_C, sub_mulVec, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  have d : ∀ s t : Finset ℤ, s ⊆ t → ∀ w, aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ w = 0 →
      aeval (ad L K h) (∏ i ∈ t, (X - C i) : ℤ[X]) *ᵥ w = 0 := fun s t u w z => by
    rw [← Finset.prod_sdiff u, map_mul, ← mulVec_mulVec, z, mulVec_zero]
  refine ⟨connected_group_induction ⟨⟨⟨{v | ∃ s : Finset ℤ, (∀ i ∈ s, p i) ∧ aeval (ad L K h) (∏ i ∈ s, (X - C i) : ℤ[X]) *ᵥ v = 0},
    fun ⟨s, a, b⟩ ⟨t, a', b'⟩ => ⟨s ∪ t, fun i u => (Finset.mem_union.1 u).elim (a i) (a' i), by
      rw [mulVec_add, d _ _ Finset.subset_union_left _ b, d _ _ Finset.subset_union_right _ b', add_zero]⟩⟩, ∅, by simp, mulVec_zero _⟩,
    fun c _ ⟨s, a, b⟩ => ⟨s, a, by rw [mulVec_smul, b, smul_zero]⟩⟩ fun i u w z => ⟨{i}, by simpa using u, by
      rw [Finset.prod_singleton, e, z, sub_self]⟩, ?_⟩
  rintro ⟨s, a, b⟩
  refine ad_exp_submonoid_monotone a ?_
  clear a
  induction s using Finset.induction_on generalizing v with
  | empty =>
    rw [Finset.prod_empty, map_one, one_mulVec] at b
    exact b ▸ zero_mem _
  | insert i s u ih =>
    rw [Finset.prod_insert u, mul_comm, map_mul, ← mulVec_mulVec] at b
    obtain ⟨w, m, q⟩ := connected_group_induction ((height_growth_structure L h (· ∈ s)).map (aeval (ad L K h) (X - C i : ℤ[X])).mulVecLin) (fun j r w z =>
      ⟨((j : K) - i)⁻¹ • w, Submodule.smul_mem _ _ (eigenvector_in_weight_space r z), by
        rw [map_smul, mulVecLin_apply, e, z, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 fun q => u ((Int.cast_injective (α := K) q : j = i) ▸ r))]⟩) (ih b)
    rw [← sub_add_cancel v w]
    refine add_mem (eigenvector_in_weight_space (Finset.mem_insert_self i s) (sub_eq_zero.1 ?_)) (ad_exp_submonoid_monotone (fun _ => Finset.mem_insert_of_mem) m)
    rw [← e, mulVec_sub, ← q, mulVecLin_apply, sub_self]
theorem zero_and_positive_weight_intersection_trivial (a : v ∈ wt L h 0) (b : v ∈ height_growth_structure L h (· > 0)) : v = 0 := by
  obtain ⟨M, -, q⟩ := LT.A.K.existence_of_commuting_projection L h (· = 0)
  have e1 := connected_group_induction ⊥ (fun i k => absurd k.2 k.1.ne') (q _ v b).1
  have e2 := connected_group_induction ⊥ (fun i k => absurd k.1 k.2) (q (· = 0) v (eigenvector_in_weight_space rfl (End.mem_eigenspace_iff.1 a))).2
  rwa [(Submodule.mem_bot K).1 e1, sub_zero] at e2
omit [CharZero K] in
theorem char_zero_cancellation : v ∈ wt L h 0 ↔ ad L K h *ᵥ v = 0 := End.mem_eigenspace_iff.trans (by simp)
variable {D : data_bundle_almost_complex_lattice_automorphic} (𝔱 : nat_le_mul_class D.n) (K)
def commuting_subalgebra_def : Subalgebra K (sq_matrix D.n K) := adjoin K (ad D.L K '' (p_adic_val K '' (𝔱 : Set _)))
variable {𝔱 K} {M N : sq_matrix D.n K}
theorem ad_span_mem_subalgebra {b} (m : b ∈ Submodule.span K (p_adic_val K '' (𝔱 : Set _))) : ad D.L K b ∈ commuting_subalgebra_def K 𝔱 :=
  Algebra.span_le_adjoin _ _ (Submodule.apply_mem_span_image_of_mem_span (ad_linear_map_simultaneous_diagonalization_lie D.L K) m)
theorem subalgebra_map_preservation {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') (m : M ∈ commuting_subalgebra_def K 𝔱) : M.map f ∈ commuting_subalgebra_def K' 𝔱 := by
  induction m using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨_, ⟨t, u, rfl⟩, rfl⟩ := m
    exact Algebra.subset_adjoin ⟨_, ⟨t, u, rfl⟩, by rw [map_ad_map, vector_map_field_hom]⟩
  | algebraMap c =>
    rw [show (algebraMap K (sq_matrix D.n K) c).map f = algebraMap K' _ (f c) from diagonal_map (map_zero f)]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ p q => rw [Matrix.map_add _ (map_add f)]; exact add_mem p q
  | mul a b _ _ p q => rw [Matrix.map_mul]; exact mul_mem p q
theorem subalgebra_elements_commute (c : D.exists_commute 𝔱 = 𝔱) (m : M ∈ commuting_subalgebra_def K 𝔱) (m' : N ∈ commuting_subalgebra_def K 𝔱) : Commute M N := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute m' fun _ ⟨_, ⟨t, u, e⟩, e'⟩ =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m fun _ ⟨_, ⟨t', u', f⟩, f'⟩ => sub_eq_zero.1 ?_).symm
  rw [← e', ← e, ← f', ← f, ← ad_antisymmetry_lie_algebra_adjoint_properties, ad_commutes_with_cast, matrix_rat_cast_vec_mul, mem_iff_ad_zero.1 (c.ge u') t u, ad_commutes_with_cast, ad_zero_simultaneous_diagonalization_lie, matrix_rat_cast_zero]
theorem star_self_adjoint_finite_order (re : unitary_finite_order_is_real) {x} (p : D.good_sequence_properties 𝔱 x) (c : D.exists_commute 𝔱 = 𝔱) (m : M ∈ commuting_subalgebra_def K 𝔱) (a : Lie.is_good_transform D.L M) (o : IsOfFinOrder M)
    (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have m' := subalgebra_map_preservation τ.toRingHom m
  have a' := lie_element_map_ring_hom τ.toRingHom a
  refine congrFun₂ (re _ D.L x (connectedComponentIn_subset _ _ p.1) _ (parabolic_automorphism_structure.transpose_relation a'.2 (stability_inverse a').1) (subalgebra_elements_commute c m' ?_)
    (subalgebra_elements_commute c m' (subalgebra_map_preservation (starRingEnd ℂ) m')) (τ.toRingHom.mapMatrix.toMonoidHom.isOfFinOrder o)) i j
  rw [ad_complex_lifts_real]
  exact subalgebra_map_preservation Complex.ofRealHom (ad_span_mem_subalgebra p.2.2)
theorem star_idempotent_self_adjoint (re : unitary_finite_order_is_real) (c : M ∈ compose_single D.L K) (d : M * M = M) (τ : K ≃+* ℂ) (i j) : star (τ (M i j)) = τ (M i j) := by
  have c' := sub_mem (one_mem _) (add_mem (central_element_map_field_hom τ.toRingHom c) (central_element_map_field_hom τ.toRingHom c))
  have d' : M.map τ.toRingHom * M.map τ.toRingHom = M.map τ.toRingHom := by rw [← Matrix.map_mul, d]
  have q : ∀ s, s = 1 - (M.map τ.toRingHom + M.map τ.toRingHom) → s * s = 1 := fun s e => by
    simp only [e, mul_sub, sub_mul, mul_add, add_mul, d', mul_one, one_mul]
    abel
  have := congrFun₂ (re _ D.L _ D.mem _ (matrix_bilinear_form_injective fun u v => by
    rw [mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, centralizer_bilinear_form_symmetry c', mulVec_mulVec v, q _ rfl, one_mulVec])
    (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c' _) (centralizer_elements_commute_under_action D.mem c' (central_element_map_field_hom (starRingEnd ℂ) c')) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, (sq _).trans (q _ rfl)⟩)) i j
  simp only [map_apply, Matrix.sub_apply, Matrix.add_apply, star_sub, star_add, one_apply, apply_ite star, star_one, star_zero,
    sub_right_inj] at this
  rw [← two_mul, ← two_mul] at this
  exact mul_left_cancel₀ two_ne_zero this
end
variable {F : Type} [Field F] [NumberField F] {D₀ D : data_bundle_almost_complex_lattice_automorphic} {l : ℕ} [Fact l.Prime] {ι : compatible_embedding_structure D₀ D} {ω : F →+* sq_matrix D.n ℚ} {e : sq_matrix D₀.n F}
  {P : algebraic_structure_data_centralizer_adjoin_approximation D₀.n D.n F} {i : F →+* def_null_condition l} {ε : sq_matrix D.n ℚ_[l]} {a b : vec_2 D.n ℚ_[l]} {p : ℤ → Prop}
namespace e7_structure
variable (h : e7_structure ι ω e P)
include h
theorem ev (Q : ℤ[X]) : ∀ b, conditional_select P i (aeval (ad D.L ℚ_[l] a) Q *ᵥ b) = aeval (ad D₀.L _ (conditional_select P i a)) Q *ᵥ conditional_select P i b := by
  induction Q using Polynomial.induction_on with
  | C c =>
    intro b
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, map_zsmul]
  | add p q u v => exact fun b => by rw [map_add, map_add, add_mulVec, map_add, u, v, add_mulVec]
  | monomial k c u =>
    intro b
    rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ X, aeval_X, aeval_X, ← mulVec_mulVec, u, h.commutator_x, mulVec_mulVec]
theorem weight_space_preserved_by_projection (m : b ∈ height_growth_structure D.L a p) : conditional_select P i b ∈ height_growth_structure D₀.L (conditional_select P i a) p :=
  weight_space_char_poly_iff.2 ((weight_space_char_poly_iff.1 m).imp fun _ q => ⟨q.1, (h.ev _ b).symm.trans ((congrArg (conditional_select P i) q.2).trans (map_zero _))⟩)
theorem eval_constant_coeff (t : shift_le_x P i ε) (u : ε *ᵥ b = b) {Q : ℤ[X]} (z : aeval (ad D₀.L _ (conditional_select P i a)) Q *ᵥ conditional_select P i b = 0) :
    aeval (ad D.L ℚ_[l] a) Q *ᵥ b = 0 := by
  have := (t.ker _).1 ((h.ev Q b).trans z)
  rwa [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ _) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 t.c a)).eq,
    ← mulVec_mulVec, u] at this
theorem membership_transfer_via_isomorphism (t : shift_le_x P i ε) (u : ε *ᵥ b = b) (m : conditional_select P i b ∈ height_growth_structure D₀.L (conditional_select P i a) p) : b ∈ height_growth_structure D.L a p :=
  weight_space_char_poly_iff.2 ((weight_space_char_poly_iff.1 m).imp fun _ q => ⟨q.1, h.eval_constant_coeff t u q.2⟩)
theorem invariant_fixed_under (t : shift_le_x P i ε) (u : ε *ᵥ a = a) (m : of_lb_and D₀.L (conditional_select P i a) = ⊤) : of_lb_and D.L a = ⊤ := Submodule.eq_top_iff'.2 fun b => by
  rw [← add_sub_cancel (ε *ᵥ b) b, gv_minus_v_in_submodule]
  refine add_mem (h.membership_transfer_via_isomorphism t (by rw [mulVec_mulVec, t.id]) (gv_minus_v_in_submodule.1 (m.ge trivial))) (LT.A.K.ext_implies_group_action_axioms trivial ?_)
  rw [mulVec_sub, ← central_element_adjoint_shift t.c, u, sub_self]
theorem multiplicative_map_preserves_nilpotent (t : shift_le_x P i ε) (u : ε *ᵥ a = a) (m : IsNilpotent (ad D₀.L _ (conditional_select P i a))) : IsNilpotent (ad D.L ℚ_[l] a) :=
  m.elim fun k q => ⟨k + 1, ext_iff_mulVec.2 fun b => by
    have := h.eval_constant_coeff (a := a) (Q := X ^ k) t (show ε *ᵥ ad D.L _ a *ᵥ b = _ by rw [ad_commutes_with_embed t.c, ← central_element_adjoint_shift t.c, u]) (by
      rw [aeval_X_pow, q, zero_mulVec])
    rwa [aeval_X_pow, mulVec_mulVec, ← pow_succ, ← zero_mulVec b] at this⟩
theorem computable_pred_exists_mem_list_computable_function_closure_5 (x : transfer_data_e7_padic_matrix_and_dense_action ι) {g} (u : g ∈ height_inv_real_le_two D₀.L ℚ_[l]) : ∀ b, conditional_select P i (x.ex _ g *ᵥ b) = g.map (ack_monotone_add l) *ᵥ conditional_select P i b :=
  x.top (V := LinearMap.eqLocus (conditional_select P i ∘ₗ (x.ex _ g).mulVecLin) ((g.map (ack_monotone_add l)).mulVecLin.restrictScalars ℚ_[l] ∘ₗ conditional_select P i))
    fun X c b => show conditional_select P i (x.ex _ g *ᵥ _) = g.map (ack_monotone_add l) *ᵥ conditional_select P i _ by
      rw [mulVec_mulVec, mem_congruent_subgroup_iff_approx.1 (x.ex_in_integral_set u) _ (rational_centralizer_maps_to_R c), ← mulVec_mulVec, mulVec_mulVec b, x.ex_right_commutes_with u, ← mulVec_mulVec]
      obtain ⟨f, rfl⟩ := h.exists_commute.ge (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c)
      rw [h.proj_omega_action, h.proj_omega_action, h.iInf_mem_x, h.iInf_mem_x, mulVec_smul, ring_hom_map_matVec_mul, mulVec_mulVec, mulVec_mulVec, mem_congruent_subgroup_iff_approx.1 (centralizer_map_ring_hom (ack_monotone_add l) u) _ h.e_map_i_idempotent.1]
omit [Fact l.Prime] in
theorem jet_extension_exists {s : sq_matrix D₀.n F} (c : s * e = e * s) (a : parabolic_automorphism_structure D₀.L s) (o : IsOfFinOrder s) {𝔱 : nat_le_mul_class D₀.n} {x} (p : D₀.good_sequence_properties 𝔱 x)
    (f : ∀ b ∈ 𝔱, s *ᵥ p_adic_val F b = p_adic_val F b) : ∃ t, P * map_int_poly_to_rat F t = s * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ height_inv_real_le_two D.L ℚ ∧
      ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := by
  obtain ⟨t, q⟩ := h.lt.reduction_type_nonempty (s * P)
  rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, h.lt.span_implies] at q
  obtain ⟨N, triangular_action_conditions, o⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  have o' : t ^ N = 1 := h.lt.P_cast_injective_on_matrices (by
    rw [matrix_map_rat_cast_one, Matrix.mul_one, ← Matrix.one_mul P, ← o, Matrix.mul_assoc, o, Matrix.one_mul, ← o]
    clear o triangular_action_conditions
    induction N with
    | zero => rw [pow_zero, pow_zero, matrix_map_rat_cast_one, Matrix.mul_one, Matrix.one_mul]
    | succ N ih => rw [pow_succ, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, q, pow_succ, Matrix.mul_assoc])
  have f' : ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b := fun b u => h.lt.vector_injectivity_under_P (by
    rw [← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul, mulVec_mulVec, q, mulVec_mulVec, Matrix.mul_assoc, mulVec_mulVec, h.io, c, ← mulVec_mulVec, f b u])
  obtain ⟨X, quarter_min⟩ := h.quarter_min
  have m := quarter_min.2.2.2.1 x p.1
  refine ⟨t, q, hom_of_invertible_with_X_condition (fun z => h.lt.P_cast_injective_on_matrices ?_) ((mul_pow_sub_one triangular_action_conditions.ne' t).trans o') m ?_, isOfFinOrder_iff_pow_eq_one.2 ⟨N, triangular_action_conditions, o'⟩,
    centralizer_iff_commute_with_W.2 fun X c => h.lt.P_cast_injective_on_matrices ?_, f'⟩
  · rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, ← ad_commutes_with_cast, ← ad_commutes_with_cast, h.log_house, Matrix.mul_assoc, h.log_house, Matrix.mul_assoc, q,
      ← Matrix.mul_assoc, a, ← matrix_rat_cast_vec_mul, mulVec_mulVec, mulVec_mulVec, q, Matrix.mul_assoc]
  · rwa [← matrix_product_composition_filtered_ring_approximation, show integrality_conditions_main (t * ι) x = integrality_conditions_main ι x from (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x (t * ι)).mulVecLin (map_to_real_x ι).mulVecLin)).2
      (fun b u => (coe_matrix_vecMul_commute _ b).trans ((congrArg int_to_rat_coe ((mulVec_mulVec _ _ _).symm.trans (f' b u))).trans (coe_matrix_vecMul_commute _ b).symm)) p.2.2]
  · obtain ⟨f, rfl⟩ := h.exists_commute.ge c
    rw [matrix_map_rat_cast_mul, matrix_map_rat_cast_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q, h.om, Matrix.mul_assoc, h.om, Matrix.smul_mul, q, Matrix.mul_smul]
theorem M_of (t : shift_le_x P i ε) {h₁ : vec_2 D₀.n (def_null_condition l)} {s : Finset (vec_2 D₀.n (def_null_condition l))} (f : of_lb_and D₀.L h₁ = ⊤)
    (u : ∀ w ∈ insert h₁ (s : Set _), ∃ b, ε *ᵥ b = b ∧ conditional_select P i b = w)
    (v : ∀ a ∈ s, of_lb_and D₀.L a = ⊤ ∧ ∀ b, Lie.commutator_x D₀.L _ h₁ b = 0 → Lie.commutator_x D₀.L _ a b = 0)
    (w : ∀ b ∈ LinearMap.range (e.map i).mulVecLin, Lie.commutator_x D₀.L _ h₁ b = 0 → b ∈ Submodule.span (def_null_condition l) (s : Set _)) : weight_data_structure_analytic_structural_axioms D ε := by
  obtain ⟨a, a1, rfl⟩ := u h₁ (.inl rfl)
  have z : ∀ b, Lie.commutator_x D.L _ a b = 0 → Lie.commutator_x D₀.L _ (conditional_select P i a) (conditional_select P i b) = 0 := fun b q =>
    (h.commutator_x a b).symm.trans ((congrArg _ q).trans (map_zero _))
  refine ⟨a, a1, h.invariant_fixed_under t a1 f, fun b bound_iterated k_leq_R_bound => bound_iterated ▸ h.mem_open_map_mul t (fun f v m => ?_) (Submodule.span_mono (fun c m => ?_) (w _ ⟨_, h.perm_cond_apply b⟩ (z b k_leq_R_bound)))⟩
  · rw [← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨X, c, s, s1, s2, cancellation_mod_three, rfl⟩
    exact Submodule.subset_span ⟨_, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (mul_mem (h.gamma_bound_to_self_bound f) (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c)), s, s1, s2, cancellation_mod_three, (mulVec_mulVec _ _ _).trans
      (congrArg (· *ᵥ s) (matrix_map_rat_cast_mul _ _).symm)⟩
  · obtain ⟨c, c1, rfl⟩ := u c (.inr m)
    have k : ∀ b, Lie.commutator_x D.L _ a b = 0 → Lie.commutator_x D.L _ c b = 0 := fun b q => by
      have := (t.ker _).1 ((h.commutator_x c b).trans ((v _ m).2 _ (z b q)))
      rwa [ad_commutes_with_embed t.c, ← central_element_adjoint_shift t.c, c1] at this
    exact ⟨c, Submodule.subset_span ⟨1, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (one_mem _), c, h.invariant_fixed_under t c1 (v _ m).1, LT.A.K.ad_orthogonal_symmetric (k a (ad_self_zero a)), k,
      ((congrArg (· *ᵥ c) matrix_map_rat_cast_one).trans (one_mulVec c)).symm⟩, rfl⟩
end e7_structure
end almost_complex_lattice_automorphic.E7
