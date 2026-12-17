import Proofs.lie_bracket_weight_vectors
import Proofs.adjoint_iterate_filtration
import Proofs.lie_algebra_complexification

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Lie Module Polynomial
open scoped ComplexOrder
variable {n : ℕ} {L : structure_alt_jac n} {J y : vec_2 n ℝ} {E : IntermediateField ℚ ℂ} {x z : vec_2 n ℂ} {l : ℂ}

def rational_to_complex_matrix_embedding (n : ℕ) : vec_2 n ℚ →ₗ[ℚ] vec_2 n ℂ := (Algebra.linearMap ℚ ℂ).compLeft _
theorem ad_rational_lift (t : vec_2 n ℚ) : ad L ℂ (rational_to_complex_matrix_embedding n t) = (ad L ℚ t).map (algebraMap ℚ ℂ) := ad_commutes_algebra_map t
theorem ad_product_commutes_with_embedding (t u : vec_2 n ℚ) : rational_to_complex_matrix_embedding n (ad L ℚ t *ᵥ u) = ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ rational_to_complex_matrix_embedding n u :=
  ad_rational_lift (L := L) t ▸ funext fun i => (algebraMap ℚ ℂ).map_mulVec _ u i
theorem embedding_equals_composition_map (t : vec_2 n ℚ) : rational_to_complex_matrix_embedding n t = unit_conjugate (int_to_rat_coe t) := funext fun _ => (ofReal_ratCast _).symm
section
variable (σ : ℂ ≃+* ℂ)
theorem sigma_commutes_with_ad_product (x z : vec_2 n ℂ) : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem tensor_product_smul_compat (c : ℂ) (x : vec_2 n ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem sigma_fixes_rational_matrices (t : vec_2 n ℚ) : σ ∘ rational_to_complex_matrix_embedding n t = rational_to_complex_matrix_embedding n t := funext fun _ => map_ratCast σ _
theorem sigma_symm_inverse (x : vec_2 n ℂ) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem sigma_preserves_nonzero_lie_subalgebra_classification (h : x ≠ 0) : σ ∘ x ≠ 0 := fun e => h (funext fun i => (map_eq_zero σ).1 (congrFun e i))
theorem sigma_eigenvalue_transfer (h : ad L ℂ (σ.symm ∘ x) *ᵥ z = l • z) : ad L ℂ x *ᵥ σ ∘ z = σ l • σ ∘ z := by
  rw [← tensor_product_smul_compat, ← h, sigma_commutes_with_ad_product, sigma_symm_inverse]
end
theorem ad_entry_in_set (h : ∀ k, x k ∈ E) (i j : Fin n) : ad L ℂ x i j ∈ E := by
  rw [ad, Matrix.sum_apply]
  exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)
theorem ad_product_entry_in_set (h : ∀ k, x k ∈ E) (h' : ∀ k, z k ∈ E) (i : Fin n) : (ad L ℂ x *ᵥ z) i ∈ E :=
  show ∑ k, ad L ℂ x i k * z k ∈ E from sum_mem fun k _ => mul_mem (ad_entry_in_set h i k) (h' k)
theorem unique_solution_bound (h : x ≠ 0) : ∃ z : vec_2 n ℂ, z ≠ 0 ∧ (∀ k, z k ∈ E) ∧ ∀ A : sq_matrix n ℂ, (∀ i j, A i j ∈ E) → A *ᵥ x = 0 → A *ᵥ z = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h
  obtain ⟨φ, e⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff E _).1 hk)
  refine ⟨fun k => φ (x k), fun q => e (Subtype.ext (congrFun q k)), fun k => (φ (x k)).2, fun A a q => funext fun i => ?_⟩
  have := congrFun (linear_map_commutes_matrix_vec φ (of fun i j => ⟨A i j, a i j⟩) x) i
  exact ((algebraMap E ℂ).map_mulVec _ _ i).symm.trans ((congrArg _ (this.symm.trans ((congrArg φ (congrFun q i)).trans
    φ.map_zero))).trans (map_zero _))
theorem ad_L_anticommutes_with (h : y ∈ special_mu_set L) {t : vec_2 n ℝ} (c : ad L ℝ y *ᵥ t = 0) : (x ≠ 0 → ad L ℂ (unit_conjugate t) *ᵥ x = l • x → star l = -l) ∧
    (ad L ℂ (unit_conjugate t) *ᵥ ad L ℂ (unit_conjugate t) *ᵥ x = 0 → ad L ℂ (unit_conjugate t) *ᵥ x = 0) := by
  have a := left_mult_matrix_is_invertible h.1 t
  rw [show left_mult_conjugation L y *ᵥ t = t by rw [left_mult_conjugation, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, c, mulVec_zero, smul_zero, add_zero,
    one_mulVec]] at a
  have b := congrArg ofRealHom.mapMatrix (show (ad L ℝ t)ᵀ * -(transpose_relation L ℝ * left_mult_conjugation L y) = -(-(transpose_relation L ℝ * left_mult_conjugation L y) * ad L ℝ t) by
    linear_combination (norm := noncomm_ring) -(ad_transpose_anti_commute t * left_mult_conjugation L y) - transpose_relation L ℝ * a)
  have q : (ofRealHom.mapMatrix (-(transpose_relation L ℝ * left_mult_conjugation L y))).PosDef := one_over_E_positive h.2
  rw [map_mul, map_neg _ (_ * ad L ℝ t), map_mul _ _ (ad L ℝ t), show ofRealHom.mapMatrix (ad L ℝ t) = _ from (ad_complex_lifts_real t).symm,
    show ofRealHom.mapMatrix (ad L ℝ t)ᵀ = (ad L ℂ (unit_conjugate t))ᴴ from ad_complex_lifts_real t ▸ Matrix.ext fun _ _ => (conj_ofReal _).symm] at b
  generalize ofRealHom.mapMatrix (-(transpose_relation L ℝ * left_mult_conjugation L y)) = Q, ad L ℂ (unit_conjugate t) = A at b q ⊢
  have k : ∀ v, star (A *ᵥ x) ⬝ᵥ Q *ᵥ v = -(star x ⬝ᵥ Q *ᵥ A *ᵥ v) := fun v => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, b, neg_mulVec, dotProduct_neg, mulVec_mulVec]
  refine ⟨fun d e => mul_right_cancel₀ (q.dotProduct_mulVec_pos d).ne' ?_, fun e => by_contra fun d =>
    (q.dotProduct_mulVec_pos d).ne' (by rw [k, e, mulVec_zero, dotProduct_zero, neg_zero])⟩
  simpa only [e, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, neg_mul] using k x
theorem span_covers_top (h : y ∈ special_mu_set L) (d : x ≠ 0) (e : ad L ℂ (unit_conjugate y) *ᵥ x = l • x) : ∃ m : ℤ, |m| ≤ 1 ∧ l = I * m := by
  have := congrArg (· *ᵥ x) (ad_left_cubed_is_neg_self h)
  simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at this
  have k : l * ((l - I) * (l + I)) = 0 := by linear_combination smul_left_injective ℂ d this - l * I_mul_I
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨0, by simp, by simpa using k⟩
  rcases mul_eq_zero.1 k with k | k
  exacts [⟨1, by simp, by simpa [sub_eq_zero] using k⟩, ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using k⟩]
theorem mt_implies {P : ℚ[X]} (d : P ≠ 0) (i : aeval I P = 0) (h : ∀ l : ℂ, aeval l P = 0 → star l = -l) :
    ∃ E, matrix_entrywise_bounded_analytic E ∧ ∀ l : ℂ, aeval l P = 0 → l ∈ E := by
  have m := fun (l : ℂ) k => IntermediateField.subset_adjoin ℚ _ ((mem_rootSet_of_ne (a := l) d).2 k)
  refine ⟨_, ⟨IntermediateField.finiteDimensional_adjoin fun l k => IsAlgebraic.isIntegral ⟨P, d, (mem_rootSet_of_ne d).1 k⟩,
    ⟨I, m I i, by simp⟩, fun σ a k => ?_⟩, m⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    replace k := (mem_rootSet_of_ne d).1 k
    have : aeval (σ a) P = 0 := (aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [k, map_zero])
    exact ⟨m _ this, by rw [h _ k, h _ this, map_neg]⟩
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem ev (t : vec_2 n ℚ) : aeval l (ad L ℚ t).charpoly = 0 ↔ ∃ x, x ≠ 0 ∧ ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ x = l • x := by
  rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly, ← exists_mulVec_eq_zero_iff, ad_rational_lift]
  simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm]
theorem exists_element_with_annihilator_property (field_special_element_in_closure : F.special_element_in_closure) (h : J ∈ special_mu_set L) : ∃ y ∈ affine_set L J, ∃ a : nat_le_mul_class n, y ∈ real_span_lie a ∧ ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0 := by
  let D : data_bundle_almost_complex_lattice_automorphic := ⟨n, L, J, h⟩
  obtain ⟨y, -, hy, cm⟩ := closure_nonempty_iff.1 ⟨J, (field_special_element_in_closure D).2.2 ⊤ J
    ⟨mem_connectedComponentIn h, fun _ _ _ _ => trivial, mem_real_span_top⟩⟩
  obtain ⟨a, ⟨a1, a2⟩, a3⟩ := (wellFounded_gt (α := nat_le_mul_class n)).has_min {a | y ∈ real_span_lie a ∧ ∀ x ∈ a, ∀ z ∈ a, ad L ℚ x *ᵥ z = 0}
    ⟨D.minimal_sub_object y, (projection_satisfies_relation hy).2.2, fun x u z v => cm.le (Submodule.subset_span ⟨x, u, z, v, rfl⟩)⟩
  refine ⟨y, hy, a, a1, fun z => ⟨fun u x v => a2 x v z u, fun k => (le_sup_left.eq_of_not_lt (a3 (a ⊔ ℚ ∙ z)
    ⟨real_span_mono.2 le_sup_left a1, fun x u w v => ?_⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))⟩⟩
  obtain ⟨x, p, _, u', rfl⟩ := Submodule.mem_sup.1 u
  obtain ⟨w, q, _, v', rfl⟩ := Submodule.mem_sup.1 v
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 u'
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 v'
  simp [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie z w, k x p, k w q, a2 x p w q]
theorem additive_map_on_field_extension (aut : matrix_quadratic_form_bounds.F.structural_axioms) [FiniteDimensional ℚ E] (d : x ≠ 0) (h : ∀ k, x k ∈ E) {W : Submodule ℂ (vec_2 n ℂ)}
    (w : ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W) : ∃ t, t ≠ 0 ∧ rational_to_complex_matrix_embedding n t ∈ W := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 d
  have e := fun k => trace_eq_sum_embeddings ℂ (K := ℚ) (x := (⟨_, div_mem (h k) (h j)⟩ : E))
  have : Nonempty (E →ₐ[ℚ] ℂ) := ⟨E.val⟩
  refine ⟨fun k => Algebra.trace ℚ E ⟨_, div_mem (h k) (h j)⟩, fun q => ?_, Set.mem_of_eq_of_mem
    (funext fun k => (e k).trans (Finset.sum_apply k _ fun (τ : E →ₐ[ℚ] ℂ) k => τ ⟨_, div_mem (h k) (h j)⟩).symm)
    (sum_mem fun τ _ => ?_)⟩
  · have := (e j).symm.trans (congrArg _ (congrFun q j))
    rw [show (⟨_, div_mem (h j) (h j)⟩ : E) = 1 from Subtype.ext (div_self hj)] at this
    simp [finrank_pos.ne'] at this
  · obtain ⟨σ, s⟩ := (aut E.toSubfield (finBasis ℚ E).equivFun.injective.countable).1 τ.toRingHom
    exact Set.mem_of_eq_of_mem (funext fun k => (s ⟨_, div_mem (h k) (h j)⟩).symm.trans
      ((map_div₀ σ _ _).trans (div_eq_inv_mul _ _))) (W.smul_mem (σ (x j))⁻¹ (w σ))
theorem main_existence_theorem_lie_subalgebra_classification (h : y ∈ special_mu_set L) {a : nat_le_mul_class n} (a1 : y ∈ real_span_lie a) (a2 : ∀ z, z ∈ a ↔ ∀ x ∈ a, ad L ℚ x *ᵥ z = 0) :
    ∃ (H : Submodule ℂ (vec_2 n ℂ)) (E : IntermediateField ℚ ℂ), matrix_entrywise_bounded_analytic E ∧ unit_conjugate y ∈ H ∧ (∀ σ : ℂ ≃+* ℂ, ∀ x ∈ H, σ ∘ x ∈ H) ∧
      (∀ x ∈ H, ∀ z ∈ H, ad L ℂ x *ᵥ z = 0) ∧ (∀ z, (∀ x ∈ H, ad L ℂ x *ᵥ ad L ℂ x *ᵥ z = 0) → z ∈ H) ∧
      ∀ (β : vec_2 n ℂ →ₗ[ℂ] ℂ) z, z ≠ 0 → (∀ x ∈ H, ad L ℂ x *ᵥ z = β x • z) → ∃ w : vec_2 n ℂ, w ≠ 0 ∧ (∀ k, w k ∈ E) ∧
        ∀ x ∈ H, ad L ℂ x *ᵥ w = β x • w ∧ ad L ℂ x *ᵥ star w = -β x • star w := by
  have hc : ∀ x, x ∈ Submodule.span ℂ (rational_to_complex_matrix_embedding n '' a) ↔ ∀ t ∈ a, ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ x = 0 := fun x =>
    (span_rational_characterization (R := ℂ)).trans ⟨fun k t u => funext fun i => (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      congrFun ((ad_rational_lift t ▸ linear_map_commutes_matrix_vec φ _ x :).trans ((a2 _).1 (k φ) t u)) i, fun k φ => (a2 _).2 fun t u => by
      rw [← linear_map_commutes_matrix_vec, ← ad_rational_lift, k t u]; exact funext fun _ => φ.map_zero⟩
  have lin : ∀ (β : vec_2 n ℂ →ₗ[ℂ] ℂ) z, (∀ t ∈ a, ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ z = β (rational_to_complex_matrix_embedding n t) • z) →
      ∀ x ∈ Submodule.span ℂ (rational_to_complex_matrix_embedding n '' a), ad L ℂ x *ᵥ z = β x • z := fun β z k x u => (ad_antisymmetric_simultaneous_diagonalization_lie x z).trans
    ((Submodule.span_le (p := LinearMap.eqLocus (-(ad L ℂ z).mulVecLin) (β.smulRight z))).2
      (Set.image_subset_iff.2 fun t v => (ad_antisymmetric_simultaneous_diagonalization_lie _ z).symm.trans (k t v)) u)
  have ty : ∀ t ∈ a, ad L ℝ (int_to_rat_coe t) *ᵥ y = 0 := fun t u => ad_real_span_closure (W := ⊥) (fun x v => by
    rw [ad_real_mulVec_coe, (a2 x).1 v t u]; exact funext fun _ => Rat.cast_zero) y a1
  have sk := fun t u x l => ad_L_anticommutes_with (x := x) (l := l) h ((ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← embedding_equals_composition_map] at sk
  obtain ⟨T, rfl⟩ := IsNoetherian.noetherian a
  obtain ⟨E, cm, m⟩ := mt_implies (P := (X ^ 2 + C 1) * ∏ t ∈ T, (ad L ℚ t).charpoly) ((monic_X_pow_add_C _ two_ne_zero).mul
    (monic_prod_of_monic _ _ fun t _ => charpoly_monic _)).ne_zero (by simp) fun l k => by
      rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at k
      obtain k | ⟨t, u, k⟩ := k
      · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (show l ^ 2 = I ^ 2 by simpa [add_eq_zero_iff_eq_neg] using k) <;> simp
      · obtain ⟨x, d, e⟩ := (ev t).1 k
        exact (sk t (Submodule.subset_span u) x l).1 d e
  refine ⟨_, E, cm, (hc _).2 fun t u => by rw [embedding_equals_composition_map, ad_complex_lifts_real, ← mat_vec_mul_commutes_real_embedding, ty t u]; exact funext fun _ => ofReal_zero,
    fun σ x u => (hc _).2 fun t v => by rw [← sigma_fixes_rational_matrices σ, ← sigma_commutes_with_ad_product, (hc x).1 u t v]; exact funext fun _ => map_zero σ,
    fun x u z v => (lin 0 z (fun t k => ((hc z).1 v t k).trans (zero_smul ℂ z).symm) x u).trans (zero_smul ℂ z),
    fun z k => (hc z).2 fun t u => (sk t u z 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩)), fun β z d k => ?_⟩
  replace k := fun t u => k _ (Submodule.subset_span ⟨t, u, rfl⟩)
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity, W_cubed_zero⟩ := unique_solution_bound (E := E) d
  replace W_cubed_zero : ∀ t ∈ Submodule.span ℚ (T : Set (vec_2 n ℚ)), ad L ℂ (rational_to_complex_matrix_embedding n t) *ᵥ w = β (rational_to_complex_matrix_embedding n t) • w := fun t u => by
    have : β (rational_to_complex_matrix_embedding n t) ∈ E := (Submodule.span_le (p := E.toSubalgebra.toSubmodule.comap (β.restrictScalars ℚ ∘ₗ rational_to_complex_matrix_embedding n))).2
      (fun t v => m _ (by
        rw [map_mul, map_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero v ((ev t).2 ⟨z, d, k t (Submodule.subset_span v)⟩)))) u
    have := W_cubed_zero (ad L ℂ (rational_to_complex_matrix_embedding n t) - diagonal fun _ => β (rational_to_complex_matrix_embedding n t)) (fun i j => sub_mem (ad_entry_in_set (fun _ => E.algebraMap_mem _) i j)
      (by rw [diagonal_apply]; split_ifs; exacts [this, zero_mem E])) (by rw [sub_mulVec, diagonal_const_mulVec, k t u, sub_self])
    rwa [sub_mulVec, diagonal_const_mulVec, sub_eq_zero] at this
  exact ⟨w, w_of_EE_identity, w_of_WEx_identity, fun x u => ⟨lin β w W_cubed_zero x u, lin (-β) _ (fun t v => (sigma_eigenvalue_transfer starRingAut ((sigma_fixes_rational_matrices _ t).symm ▸ W_cubed_zero t v)).trans
    (congrArg (· • star w) ((sk t v w _).1 w_of_EE_identity (W_cubed_zero t v)))) x u⟩⟩

theorem linear_form_in_ideal (field_special_element_in_closure : F.special_element_in_closure) (aut : matrix_quadratic_form_bounds.F.structural_axioms) : coefficient_valuation_transfer := fun n L J h eventually_bounded_equiv => by
  obtain ⟨y, hy, a, a1, a2⟩ := exists_element_with_annihilator_property field_special_element_in_closure h
  have p : y ∈ special_mu_set L := connectedComponentIn_subset _ _ hy
  obtain ⟨H, E, cm, h1, h2, h3, h4, h5⟩ := main_existence_theorem_lie_subalgebra_classification p a1 a2
  obtain ⟨r, A, e, f, α, S, eval_shift_hom, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (e f : Fin r → vec_2 n ℂ)
      (α : Fin r → vec_2 n ℂ →ₗ[ℂ] ℂ) (s : Set (vec_2 n ℂ)), (finite_type_cartan_matrix A ∧ 0 < r) ∧
      (∀ i, e i ≠ 0 ∧ e i ∈ s ∧ ad L ℂ (e i) *ᵥ f i ∈ H ∧ (∀ x ∈ H, ad L ℂ x *ᵥ e i = α i x • e i) ∧
        (∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = α i x • y) → ∃ c : ℂ, c • e i = y) ∧
        ∀ y, (∀ x ∈ H, ad L ℂ x *ᵥ y = -α i x • y) → ∃ c : ℂ, c • f i = y) ∧
      (∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ e i = A i j • e i ∧ (i ≠ j → ad L ℂ (e i) *ᵥ f j = 0)) ∧
      (∀ x, ∀ y ∈ s, ad L ℂ x *ᵥ y ∈ s) ∧ (∀ W, Sub L W → (∀ i, e i ∈ W ∧ f i ∈ W) → s ⊆ W) ∧
      ∀ v, local_solution_data_group_action_analytic_solution A v → ∃ y : vec_2 n ℂ, y ≠ 0 ∧ ∀ x ∈ H, ad L ℂ x *ᵥ y = (∑ k, v k * α k x) • y := by
    letI := left_right_mul L ℂ; letI := la L ℂ
    have := membership_implies_lie_property L ℂ h
    have := Fin.pos_iff_nonempty.1 eventually_bounded_equiv.1
    exact semisimple_lie_algebra_classification (H := ⟨H, fun u v => Set.mem_of_eq_of_mem (h3 _ u _ v) (zero_mem H)⟩) h3 h4
  choose w w_of_EE_identity w_of_WEx_identity W_cubed_zero using fun i => h5 _ _ (g1 i).1 (g1 i).2.2.2.1
  choose s hs using fun i => (g1 i).2.2.2.2.1 _ fun x u => (W_cubed_zero i x u).1
  choose c hc using fun i => (g1 i).2.2.2.2.2 _ fun x u => (W_cubed_zero i x u).2
  have s0 : ∀ i, s i ≠ 0 := fun i => left_ne_zero_of_smul (hs i ▸ w_of_EE_identity i)
  have c0 : ∀ i, c i ≠ 0 := fun i => left_ne_zero_of_smul (hc i ▸ star_ne_zero.2 (w_of_EE_identity i))
  have bound_iterated : ∀ i j, ad L ℂ (w i) *ᵥ (s j)⁻¹ • f j = (s i / s j) • ad L ℂ (e i) *ᵥ f j := fun i j => by
    rw [← hs, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, div_eq_mul_inv]
  have k_leq_R_bound : ∀ i, ad L ℂ (w i) *ᵥ (s i)⁻¹ • f i = ad L ℂ (e i) *ᵥ f i := fun i => by rw [bound_iterated, div_self (s0 i), one_smul]
  have card_le_two_pow_T : ∀ i j, ad L ℂ (ad L ℂ (e j) *ᵥ f j) *ᵥ w i = A i j • w i := fun i j => by
    rw [← hs, mulVec_smul, (g2 i j).1, smul_comm]
  have block_matrix_assembly : ∀ i, star (w i) = (c i * s i) • (s i)⁻¹ • f i := fun i => by rw [mul_smul, smul_inv_smul₀ (s0 i), hc]
  have iterated_power_tower_bounded_height_finiteness := fun (σ : ℂ ≃+* ℂ) i => sigma_eigenvalue_transfer σ (W_cubed_zero i _ (h2 σ.symm _ h1)).1
  choose μ _ hμ using fun σ i => span_covers_top p (sigma_preserves_nonzero_lie_subalgebra_classification σ (w_of_EE_identity i)) (iterated_power_tower_bounded_height_finiteness σ i)
  have block_extract_lower_right : ∀ W, Sub L W → (∀ i, w i ∈ W ∧ (s i)⁻¹ • f i ∈ W) → S ⊆ W := fun W u v => analytic_zeta_polynomial_dependence_result W u fun i =>
    ⟨(W.smul_mem_iff (s0 i)).1 (hs i ▸ (v i).1), (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (v i).2⟩
  refine ⟨y, hy, E, r, A, cm, ⟨w, fun i => (s i)⁻¹ • f i, fun i => c i * s i, μ, eval_shift_hom, fun i => ⟨w_of_EE_identity i, fun k => ⟨w_of_WEx_identity i k, ?_⟩, block_matrix_assembly i⟩,
    fun i j => ⟨(congrArg (ad L ℂ · *ᵥ _) (k_leq_R_bound j)).trans (card_le_two_pow_T i j), fun d => (bound_iterated i j).trans (smul_eq_zero_of_right _ ((g2 i j).2 d))⟩,
    fun σ i => hμ σ i ▸ iterated_power_tower_bounded_height_finiteness σ i, fun σ i j => h3 _ (h2 σ _ ((k_leq_R_bound i).symm ▸ (g1 i).2.2.1 :)) _ ((k_leq_R_bound j).symm ▸ (g1 j).2.2.1 :),
    ⟨⟨fun _ _ _ _ => span_rational_characterization.2 fun _ => trivial, fun _ _ => span_rational_characterization.2 fun _ => trivial⟩, fun W u => ?_⟩,
    fun W u v σ i j => ?_⟩, fun σ v k => ?_⟩
  · have st : ∀ k, star (w i) k ∈ E := fun k => (cm.2.2 starRingAut _ (w_of_WEx_identity i k)).1
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (w_of_EE_identity i)
    have := div_mem (ad_product_entry_in_set (L := L) (ad_product_entry_in_set (L := L) (w_of_WEx_identity i) st) (w_of_WEx_identity i) j) (add_mem (w_of_WEx_identity i j) (w_of_WEx_identity i j))
    rw [block_matrix_assembly, mulVec_smul, k_leq_R_bound, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, card_le_two_pow_T, eval_shift_hom.1.two, two_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      mul_div_cancel_right₀ _ (add_self_eq_zero.not.2 hj)] at this
    have := div_mem (st k) this
    rwa [block_matrix_assembly, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ (mul_ne_zero (c0 i) (s0 i))] at this
  · let V := Submodule.span ℂ {z | ∃ σ : ℂ ≃+* ℂ, ∃ x ∈ S, z = σ ∘ x}
    have le : V ≤ W := Submodule.span_le.2 fun _ ⟨σ, x, m, q⟩ => q ▸ block_extract_lower_right ⟨⟨⟨{x | ∀ σ : ℂ ≃+* ℂ, σ ∘ x ∈ W}, fun a b σ =>
      Set.mem_of_eq_of_mem (funext fun _ => map_add σ _ _) (add_mem (a σ) (b σ))⟩, fun σ => Set.mem_of_eq_of_mem
      (funext fun _ => map_zero σ) W.zero_mem⟩, fun c x a σ => tensor_product_smul_compat σ c x ▸ W.smul_mem _ (a σ)⟩
      (fun x a z b σ => Set.mem_of_eq_of_mem (sigma_commutes_with_ad_product σ x z) (u.1 _ (a σ) _ (b σ))) (fun i => ⟨fun σ => u.2 σ i,
        (Submodule.smul_mem_iff _ (mul_ne_zero (c0 i) (s0 i))).1 (block_matrix_assembly i ▸ fun σ => u.2 (starRingAut.trans σ) i)⟩) m σ
    have := cm.1
    obtain ⟨t, t0, t1⟩ := additive_map_on_field_extension aut (w_of_EE_identity ⟨0, eval_shift_hom.2⟩) (w_of_WEx_identity _) (W := V) fun σ => by
      rw [← hs, tensor_product_smul_compat]; exact V.smul_mem _ (Submodule.subset_span ⟨σ, _, (g1 _).2.1, rfl⟩)
    refine Submodule.span_le.2 (Set.image_subset_iff.2 fun x _ => le (((eventually_bounded_equiv.2 ((V.restrictScalars ℚ).comap (rational_to_complex_matrix_embedding n))
      fun x z m => ?_).resolve_left fun q => t0 (q.le t1)).ge (Submodule.mem_top (x := x))))
    change rational_to_complex_matrix_embedding n (ad L ℚ x *ᵥ z) ∈ V
    rw [ad_product_commutes_with_embedding]
    refine (Submodule.span_le (p := V.comap (ad L ℂ (rational_to_complex_matrix_embedding n x)).mulVecLin)).2 ?_ m
    rintro _ ⟨σ, v, k, rfl⟩
    exact Submodule.subset_span ⟨σ, _, eta2_over_eta3_cubed (rational_to_complex_matrix_embedding n x) v k, by rw [sigma_commutes_with_ad_product, sigma_fixes_rational_matrices]; rfl⟩
  · rw [commutator_x, ← hs j, mulVec_smul]
    exact W.smul_mem _ (block_extract_lower_right W u v (eta2_over_eta3_cubed _ _ (g1 j).2.1))
  · obtain ⟨z, z0, integer_matrix_one⟩ := integer_null_vector_existence_result v k
    obtain ⟨m, m1, double_poly_map⟩ := span_covers_top p (sigma_preserves_nonzero_lie_subalgebra_classification σ z0) (sigma_eigenvalue_transfer σ (integer_matrix_one _ (h2 σ.symm _ h1)))
    simp only [map_sum, map_mul, map_intCast, hμ, mul_left_comm _ I, ← Finset.mul_sum, mul_right_inj' I_ne_zero] at double_poly_map
    exact (show v ⬝ᵥ μ σ = m by exact_mod_cast double_poly_map) ▸ m1

end almost_complex_lattice_automorphic.LT
