import Proofs.e7_idempotent_kernel
import Proofs.p_adic_norm_integral

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.E7
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.lie_adjugation_intertwining almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.centralizer_idempotent_matrix_embedding almost_complex_lattice_automorphic.Top.U Module NumberField
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation embedding_injective_transfer_structure_congruence embedding_mul_vec)
open scoped almost_complex_lattice_automorphic.E.p_adic_complete_regular
open W (theta_functoriality integrality_conditions_main irreducibility_and_nonzero)
variable {F : Type} [Field F] [NumberField F] {D₀ D : data_bundle_almost_complex_lattice_automorphic} {α β : compatible_embedding_structure D₀ D} {y : vec_2 D₀.n ℝ} {U : nat_le_mul_class D.n}
theorem matrix_action_agreement_on_domain (a : intertwines_ad D₀.L D.L α) (b : intertwines_ad D₀.L D.L β) (e : integrality_conditions_main α y = integrality_conditions_main β y) : ∀ x ∈ D₀.minimal_sub_object y, α *ᵥ x = β *ᵥ x :=
  sInf_le (s := {U | D₀.Sub U ∧ y ∈ real_span_lie U}) (a := LinearMap.eqLocus α.mulVecLin β.mulVecLin) ⟨fun x u z v =>
    show α *ᵥ _ = β *ᵥ _ by rw [a.commutator_x, b.commutator_x, show α *ᵥ x = β *ᵥ x from u, show α *ᵥ z = β *ᵥ z from v],
    toR_mem_span_toR.2 fun φ => (qlinear_map_matrix_vecMul_commute φ α y).symm.trans ((congrArg _ e).trans (qlinear_map_matrix_vecMul_commute φ β y))⟩
theorem membership_via_rational_span (f : Top.complex_structure_matrix D U) {V : nat_le_mul_class D.n} (h : ∀ ω ∈ compose_single D.L ℚ, ∀ x ∈ U, ω *ᵥ x ∈ V) (v : vec_2 D.n ℚ) : v ∈ V :=
  (f.2.trans (Submodule.span_le.2 fun _ ⟨ω, w, x, u, e⟩ => e ▸ h ω (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w) x u)) trivial
theorem fourier_expansion_as_linear_combination {U₀ : nat_le_mul_class D₀.n} (f : Top.complex_structure_matrix D₀ U₀) (e : ∀ x ∈ U₀, α *ᵥ x = β *ᵥ x)
    (c : ∀ ω ∈ W.commutant_of_lie_element D₀, ∃ ω' : sq_matrix D.n ℚ, α * ω = ω' * α ∧ β * ω = ω' * β) : α = β :=
  ext_iff_mulVec.2 (membership_via_rational_span f (V := LinearMap.eqLocus α.mulVecLin β.mulVecLin) fun ω w x u => show α *ᵥ _ = β *ᵥ _ by
    obtain ⟨ω', p, q⟩ := c ω (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w)
    rw [mulVec_mulVec, mulVec_mulVec, p, q, ← mulVec_mulVec, e x u, mulVec_mulVec])
theorem trace_congruence_modular (f : Top.complex_structure_matrix D U) (K : Type) [Field K] [CharZero K] : ∃ (A : sq_matrix D.n ℚ) (G : sq_matrix D.n K →ₗ[K] sq_matrix D.n K),
    (∀ a, A *ᵥ a ∈ U) ∧ ∀ g ∈ height_inv_real_le_two D.L K, G (g * map_int_poly_to_rat K A) = g := by
  obtain ⟨A, A1, A2⟩ := height_range_card U
  choose φ h using fun j => universal_membership_in_submodule (V := gamma_existence_2 D.L (map_int_poly_to_rat K A)) (fun v => span_membership_in_submodule (by
    rintro _ ⟨ω, w, a, u, rfl⟩
    rw [← A2 a u, ← matrix_rat_cast_vec_mul, ← matrix_rat_cast_vec_mul]
    exact central_element_mulvec_in_stabilizer (rational_centralizer_maps_to_R (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 w)) _) v (f.2 trivial)) (Pi.single j 1)
  exact ⟨A, (transposeLinearEquiv _ _ K _).toLinearMap ∘ₗ (ofLinearEquiv K).toLinearMap ∘ₗ LinearMap.pi φ, A1, fun g q =>
    Matrix.ext fun p j => (congrFun (h j g (mem_congruent_subgroup_iff_approx.1 q)) p).trans (by simp)⟩
theorem option_equiv_index_type (theta_specialization : Top.complex_structure_matrix D U) (f : vec_2 D.n ℚ → vec_2 D.n ℚ) (h1 : ∀ x ∈ U, ∀ z ∈ U, ad D.L ℚ (f x) *ᵥ z = ad D.L ℚ x *ᵥ f z)
    (h2 : ∀ x ∈ U, ∀ z ∈ U, f (ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ f z) : ∃ c ∈ compose_single D.L ℚ, ∀ x ∈ U, c *ᵥ x = f x := by
  choose g hg using membership_via_rational_span theta_specialization (V := ⟨⟨⟨{v | ∃ w, ∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z}, fun ⟨w, p⟩ ⟨w', q⟩ =>
    ⟨w + w', fun z u => by rw [ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, add_mulVec, add_mulVec, p z u, q z u]⟩⟩, 0, fun z _ => by simp [ad_zero_simultaneous_diagonalization_lie]⟩,
    fun c _ ⟨w, p⟩ => ⟨c • w, fun z u => by rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_mulVec, p z u]⟩⟩) fun ω w x u =>
      ⟨ω *ᵥ f x, fun z v => by rw [ad_embed_eq_mapMatrix w, ad_embed_eq_mapMatrix w, ← mulVec_mulVec, ← mulVec_mulVec, h1 x u z v]⟩
  have u : ∀ v w, (∀ z ∈ U, ad D.L ℚ w *ᵥ z = ad D.L ℚ v *ᵥ f z) → g v = w := fun v w p => ad_L_injective_char_zero D.mem (ext_iff_mulVec.2
    (membership_via_rational_span theta_specialization (V := LinearMap.eqLocus (ad D.L ℚ (g v)).mulVecLin (ad D.L ℚ w).mulVecLin) fun ω c z q =>
      (ad_commutes_with_embed c _ _).symm.trans ((congrArg _ ((hg v z q).trans (p z q).symm)).trans (ad_commutes_with_embed c _ _))))
  have l : IsLinearMap ℚ g := ⟨fun a b => u _ _ fun z q => by rw [ad_additive_adjoint_structure_constants, ad_additive_adjoint_structure_constants, add_mulVec, add_mulVec, hg a z q, hg b z q],
    fun c a => u _ _ fun z q => by rw [ad_smul_linear_bilinear_symplectic_bounds, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, smul_mulVec, hg a z q]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' g) *ᵥ z = g z := LinearMap.toMatrix'_mulVec _
  generalize LinearMap.toMatrix' (l.mk' g) = c at e
  refine ⟨c, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 (membership_via_rational_span theta_specialization (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ c ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ) (LinearMap.mulRight ℚ c ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ))
    fun ω w x q => show c * ad D.L ℚ _ = ad D.L ℚ _ * c from ext_iff_mulVec.2 fun v => ?_), fun x q => (e x).trans (u _ _ (h1 x q))⟩
  rw [ad_embed_eq_mapMatrix w]
  simp only [← mulVec_mulVec, e]
  refine u _ _ fun z r => ?_
  simp only [ad_embed_eq_mapMatrix w, ad_antisymmetry_lie_algebra_adjoint_properties, ← mulVec_mulVec, sub_mulVec]
  rw [hg v z r, hg v _ (theta_specialization.1 x q z r), h2 x q z r]
variable {l : ℕ} [Fact l.Prime] {ι : compatible_embedding_structure D₀ D} {ω : F →+* sq_matrix D.n ℚ} {e : sq_matrix D₀.n F} {P : algebraic_structure_data_centralizer_adjoin_approximation D₀.n D.n F} {j : F →+* def_null_condition l}
  {ε : sq_matrix D.n ℚ_[l]}
theorem e7_structure.field_extension_implies_property_g (h : e7_structure ι ω e P) (theta_specialization : Top.complex_structure_matrix D U) {z} (n : D.compatible_tau_lie U z) (t : U ≠ ⊤) : ∃ F₄ : Subfield F, F₄ ≠ ⊤ ∧
    ∀ i j : F →+* def_null_condition l, (∀ a ∈ F₄, i a = j a) → ∃ Θ : sq_matrix D₀.n (def_null_condition l), ∀ u ∈ U, conditional_select P j (option_elim_nat u) = Θ *ᵥ conditional_select P i (option_elim_nat u) := by
  let A : Subalgebra ℚ F :=
    { carrier := {b | ∀ u ∈ U, ω b *ᵥ u ∈ U}
      mul_mem' := fun p q u v => by rw [map_mul, ← mulVec_mulVec]; exact p _ (q u v)
      add_mem' := fun p q u v => by rw [map_add, add_mulVec]; exact add_mem (p u v) (q u v)
      algebraMap_mem' := fun q u v => by
        rw [ω.map_rat_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact U.smul_mem q v }
  let E := A.toIntermediateField fun x u => A.inv_mem_of_algebraic (x := ⟨x, u⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  let ρ := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin D.n)
  have first_coord_increases : ∀ b x, ρ (ω b *ᵥ x) = b • ρ x := fun b x => show P *ᵥ p_adic_val F _ = b • P *ᵥ p_adic_val F x by
    rw [← matrix_rat_cast_vec_mul, mulVec_mulVec, h.om, smul_mulVec]
  have pr : ∀ b, ∃ c : E, ∀ u ∈ U, ∀ x ∈ U, (ω c *ᵥ u) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = (ω b *ᵥ u) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x := fun b => by
    choose p p1 p2 using orthogonal_complement_projection U fun w u => bounded_lattice_approximation.lie_module_property n u
    simp only [sub_dotProduct, sub_eq_zero] at p2
    have q : ∀ x ∈ U, ∀ z, p (ω b *ᵥ ad D.L ℚ x *ᵥ z) = ad D.L ℚ x *ᵥ p (ω b *ᵥ z) := fun x u z => sub_eq_zero.1 (bounded_lattice_approximation.lie_module_property n
      (sub_mem (p1 _) (theta_specialization.1 x u _ (p1 _))) fun a v => by
        rw [sub_dotProduct, ← p2 _ a v, ad_commutes_with_embed (h.gamma_bound_to_self_bound b), ad_skew_orthogonality, ad_skew_orthogonality, ← p2 _ _ (theta_specialization.1 x u a v), sub_self])
    obtain ⟨c, m, r⟩ := option_equiv_index_type theta_specialization (fun x => p (ω b *ᵥ x)) (fun x u z v => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, ← q z v, ← q x u]
      exact sub_eq_zero.1 (bounded_lattice_approximation.lie_module_property n (sub_mem (neg_mem (p1 _)) (p1 _)) fun a w => by
        rw [sub_dotProduct, neg_dotProduct, ← p2 _ a w, ← p2 _ a w, ad_antisymmetric_simultaneous_diagonalization_lie x, mulVec_neg, neg_dotProduct, sub_self])) fun x u z _ => q x u z
    obtain ⟨c, rfl⟩ := h.exists_commute.ge (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 m)
    exact ⟨⟨c, fun u v => (r u v).symm ▸ p1 _⟩, fun u v x w => by rw [r u v, ← p2 _ x w]⟩
  choose c hc using pr
  let M : Submodule E (vec_2 D₀.n F) := ⟨(U.map ρ).toAddSubmonoid, fun b _ ⟨u, v, q⟩ => ⟨_, b.2 u v, q ▸ first_coord_increases b u⟩⟩
  let B := finBasis E M
  choose u u1 double_submodule_via_product using fun k => (B k).2
  let N : algebraic_structure_data_centralizer_adjoin_approximation D₀.n _ F := (Matrix.of fun k => (B k).1)ᵀ
  have approx_norm : ∀ b, N *ᵥ b = ∑ k, b k • (B k).1 := fun b => funext fun a => by simp [N, mulVec, dotProduct, mul_comm]
  obtain ⟨Q, q⟩ := N.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun b z => funext fun k => by_contra fun index_three => by
    have integer_matrix_one : ∑ m, ω ((b k)⁻¹ * b m) *ᵥ u m = 0 := h.lt.inj _ (show ρ _ = 0 by
      simp only [map_sum, first_coord_increases, double_submodule_via_product, mul_smul, ← Finset.smul_sum, ← approx_norm]
      exact (congrArg _ z).trans (smul_zero _))
    have total_scale : ∑ m, ω (c ((b k)⁻¹ * b m)) *ᵥ u m = 0 := bounded_lattice_approximation.lie_module_property n (sum_mem fun m _ => (c _).2 _ (u1 m)) fun a w => by
      rw [sum_dotProduct, Finset.sum_congr rfl fun m _ => hc _ _ (u1 m) a w, ← sum_dotProduct, integer_matrix_one, zero_dotProduct]
    have power_p_minus_one_in_closure := Fintype.linearIndependent_iff.1 B.linearIndependent (fun m => c ((b k)⁻¹ * b m)) (Subtype.ext (by
      have := congrArg ρ total_scale
      simp only [map_sum, first_coord_increases, double_submodule_via_product, map_zero] at this
      rw [Submodule.coe_sum]
      exact this)) k
    rw [inv_mul_cancel₀ index_three] at power_p_minus_one_in_closure
    refine B.ne_zero k (Subtype.ext ((double_submodule_via_product k).symm.trans ((congrArg ρ (bounded_lattice_approximation.lie_module_property n (u1 k) fun a w => ?_)).trans (map_zero ρ))))
    rw [← one_mulVec (u k), ← map_one ω, ← hc 1 _ (u1 k) a w, power_p_minus_one_in_closure, ZeroMemClass.coe_zero, map_zero, zero_mulVec, zero_dotProduct])
  refine ⟨E.toSubfield, fun z => t (Submodule.eq_top_iff'.2 (membership_via_rational_span theta_specialization fun X w x v => ?_)), fun i j s =>
    ⟨N.map j * (LinearMap.toMatrix' Q).map i, fun x v => ?_⟩⟩
  · obtain ⟨b, rfl⟩ := h.exists_commute.ge (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w)
    exact z.ge (Subfield.mem_top b) x v
  · have r : ρ x = N *ᵥ fun k => (B.repr ⟨ρ x, x, v, rfl⟩ k).1 := by
      rw [approx_norm]
      exact (congrArg Subtype.val (B.sum_repr ⟨ρ x, x, v, rfl⟩)).symm.trans (Submodule.coe_sum _ _ _)
    have p : ∀ i : F →+* def_null_condition l, conditional_select P i (option_elim_nat x) = i ∘ ρ x := fun i =>
      (congrArg _ ((vector_map_field_hom (ack_monotone_add l) x).trans (vector_map_field_hom i x).symm)).trans (ring_hom_map_matVec_mul i P _).symm
    rw [p, p, ← mulVec_mulVec, ← ring_hom_map_matVec_mul, LinearMap.toMatrix'_mulVec, r, show Q (N *ᵥ _) = _ from LinearMap.congr_fun q _, ring_hom_map_matVec_mul]
    exact congrArg _ (funext fun k => (s _ (B.repr _ k).2).symm)
theorem topology_transfer_across_embedding (s : irreducibility_and_nonzero D) (t : transfer_data_e7_padic_matrix_and_dense_action ι) (theta_specialization : Top.complex_structure_matrix D₀ (D₀.minimal_sub_object y)) (n : D.compatible_tau_lie U (integrality_conditions_main ι y)) (z : U ≠ ⊥) : Top.complex_structure_matrix D U := by
  have k : D₀.minimal_sub_object y ≤ (top_divides_y0 D.L U).comap ι.mulVecLin := sInf_le ⟨fun a u b v => show ι *ᵥ _ ∈ _ by
    rw [t.log_house.commutator_x]; exact stabilizer_is_lie_subalgebra _ u _ v, toR_mem_span_toR.2 fun φ => predicate_iff.2 fun b v => by
      rw [mulVecLin_apply, ← qlinear_map_matrix_vecMul_commute, ← ad_map_linear_eq]; exact toR_mem_span_toR.1 (n.2.2 b v) φ⟩
  have o : ∀ X ∈ compose_single D.L ℚ, ∀ a ∈ top_divides_y0 D.L U, X *ᵥ a ∈ top_divides_y0 D.L (closure_transfer_across_spans D U) := fun X c a u => predicate_iff.2 ((Submodule.span_le
    (p := (closure_transfer_across_spans D U).comap (ad D.L ℚ (X *ᵥ a)).mulVecLin)).2 fun _ ⟨Y, c', b, v, q⟩ => Submodule.subset_span ⟨_, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (mul_mem c
      (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c')), _, predicate_iff.1 u b v, by rw [q, mulVecLin_apply, ad_embed_eq_mapMatrix c, ← mulVec_mulVec, ← ad_commutes_with_embed (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c'), mulVec_mulVec]⟩)
  refine ⟨n.2.1, ((s.2 (closure_transfer_across_spans D U) fun x => predicate_iff.1 (t.top (K := ℚ) (fun X c => membership_via_rational_span theta_specialization (V := (top_divides_y0 D.L (closure_transfer_across_spans D U)).comap
    (X.mulVecLin ∘ₗ ι.mulVecLin)) fun Y c' a u => show X *ᵥ ι *ᵥ Y *ᵥ a ∈ top_divides_y0 D.L (closure_transfer_across_spans D U) from ?_) x)).resolve_left fun q => z (le_bot_iff.1 fun x u =>
      q.le (Submodule.subset_span ⟨1, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 (one_mem _), x, u, (one_mulVec x).symm⟩))).ge⟩
  obtain ⟨Y', c'', q⟩ := t.exists_commute (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 c')
  rw [mulVec_mulVec _ ι, q, ← mulVec_mulVec, mulVec_mulVec _ X]
  exact o _ (mul_mem c (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.2 c'')) _ (k u)
theorem e7_structure.gen (ul : commutativity_condition) (h : e7_structure ι ω e P) (t : shift_le_x P j ε) (pl : transcendental_witness D ε)
    (pair_action_identity : ∀ F₄ : Subfield F, F₄ ≠ ⊤ → ∃ i : F →+* def_null_condition l, (∃ a, ‖j a‖ ≠ ‖i a‖) ∧ ∀ a ∈ F₄, i a = j a) (hy : y ∈ D₀.X)
    (theta_specialization : Top.complex_structure_matrix D₀ (D₀.minimal_sub_object y)) {M : ℕ} (m : 3 ≤ M) (c : M.Coprime l) : field_data D M ε (integrality_conditions_main ι y) := by
  obtain ⟨X, quarter_min⟩ := h.quarter_min
  obtain ⟨x⟩ := existence_of_transfer_data quarter_min h.scaled_sum_in_span
  have dimension_and_lattice_properties_from_hypotheses : ∀ α ∈ submodule_extension_structure D l M, α ∈ height_inv_real_le_two D.L ℚ := fun α u => centralizer_iff_commute_with_W.2 (ul D l M Fact.out m c α u)
  refine ⟨quarter_min.2.2.2.1 y hy, ⟨0, fun α u => ?_⟩, fun U n z top_level_sigma_equals_base => ?_⟩
  · rw [x.is_lift_unique (K := ℚ) (dimension_and_lattice_properties_from_hypotheses α u.1.1) (one_mem _) ((fourier_expansion_as_linear_combination theta_specialization (matrix_action_agreement_on_domain (x.log_house.mul u.1.1.1.1) x.log_house ((matrix_product_composition_filtered_ring_approximation _ _ _).trans u.2)) fun ω w =>
      (x.exists_commute w).imp fun ω' q => ⟨by rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, centralizer_iff_commute_with_W.1 (dimension_and_lattice_properties_from_hypotheses α u.1.1) _ q.1, Matrix.mul_assoc],
        q.2⟩).trans (Matrix.one_mul ι).symm)]
    exact ⟨one_pos, by simp, 1, 1, by simp [frobenius_lift_framework.map_int_to_rat], by simp [frobenius_lift_framework.map_int_to_rat]⟩
  · have triple_y_one_one_y_inv := topology_transfer_across_embedding h.submatrix_2 x theta_specialization n.1 z
    obtain ⟨F₄, f, q⟩ := h.field_extension_implies_property_g (l := l) triple_y_one_one_y_inv n.1 top_level_sigma_equals_base
    obtain ⟨i, d, s⟩ := pair_action_identity F₄ f
    obtain ⟨Θ, q⟩ := q i j s
    obtain ⟨G, r⟩ := ((1 - ε).mulVecLin ∘ₗ (Submodule.span ℚ_[l] (option_elim_nat '' (U : Set _))).subtype).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun b (z : (1 - ε) *ᵥ b.1 = 0) => Subtype.ext (by
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
        refine z.trans ((t.ker _).1 (Eq.trans ((Submodule.span_le (p := LinearMap.eqLocus (conditional_select P j) (Θ.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
          conditional_select P i))).2 (Set.image_subset_iff.2 q) b.2) (show Θ *ᵥ conditional_select P i b.1 = 0 from ?_)))
        rw [z, h.multidim_character_sum t d, mulVec_zero]))
    obtain ⟨A, Ψ, a1, a2⟩ := trace_congruence_modular triple_y_one_one_y_inv ℚ_[l]
    obtain ⟨R, pair_relation_def, hR⟩ := SemilinearMapClass.bound_of_continuous (Ψ ∘ₗ LinearMap.mulLeftRight ℚ_[l]
      (LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ G), map_int_poly_to_rat _ A)) (LinearMap.continuous_of_finiteDimensional _)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt R (adic_norm_subgroup_structure.height_one_inv_le_two (l := l))
    have extract_witness_from_existential_bounded_field_degree_framework : ∀ g ∈ submodule_extension_structure D l M, (∀ u ∈ U, g *ᵥ u ∈ U) → ‖(1 - ε) * p_adic_complete_regular.le_pow_base_bound ℚ_[l] g‖ ≤ 1 → ‖p_adic_complete_regular.le_pow_base_bound ℚ_[l] g‖ ≤ l ^ k := fun g u v w => by
      refine le_trans (le_of_eq (congrArg _ ((a2 _ (centralizer_scalar_extension (dimension_and_lattice_properties_from_hypotheses g u))).symm.trans (congrArg Ψ (ext_of_mulVec_single fun a => ?_)))))
        ((hR _).trans ((mul_le_of_le_one_right pair_relation_def.le w).trans hk.le))
      rw [LinearMap.mulLeftRight_apply, ← single_embedding_idempotent]
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, matrix_rat_cast_vec_mul]
      rw [show p_adic_complete_regular.le_pow_base_bound ℚ_[l] g *ᵥ _ = _ from matrix_rat_cast_vec_mul g _]
      exact (congrArg Subtype.val (LinearMap.congr_fun r ⟨_, Submodule.subset_span ⟨_, v _ (a1 _), rfl⟩⟩)).symm
    refine ⟨k, fun α u => ?_⟩
    obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := (adic_norm_subgroup_structure.membership_iff_norm_conditions pl).1 u.1
    refine (adic_norm_subgroup_structure.membership_char_q_scaled u1).2 ⟨extract_witness_from_existential_bounded_field_degree_framework α u1 (fun a v => u.2.le ⟨a, v, rfl⟩) double_submodule_via_product, extract_witness_from_existential_bounded_field_degree_framework _ (adic_norm_subgroup_structure.inverse_closed_in u1) (fun a v => ?_) triple_product_of_t_minus_one_is_zero⟩
    obtain ⟨b, w, rfl⟩ := u.2.ge v
    rwa [mulVecLin_apply, mulVec_mulVec, nonsing_inv_mul _ u1.2.1.choose_spec.2.1.isUnit, one_mulVec]
end almost_complex_lattice_automorphic.E7
