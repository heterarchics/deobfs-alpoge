import Proofs.quaternion_lie_subalgebra

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.quaternion_lie_algebra_lift
open Matrix Complex matrix_quadratic_form_bounds
open automorphic_forms.sl2_triple_structure_analytic_structural_axioms (bilinear_deriv_lift span_membership_set map_submodule_by_linear preserves_Q_and_set is_eigenvector_with_kernel_condition signature_condition small_leading_coefficient)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace D
section
variable {V ι : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ)
def zeta_norm_bounds (u : V) : V →ₗ[ℚ] V := LinearMap.id - (B u).smulRight ((2 / B u u) • u)
theorem reflection_apply_x (u v : V) : zeta_norm_bounds B u v = v - (2 * B u v / B u u) • u := by
  rw [zeta_norm_bounds, LinearMap.sub_apply, LinearMap.smulRight_apply, smul_smul, LinearMap.id_apply]
  congr 2
  ring

theorem cartan_dieudonne_reflection [Fintype ι] (hB : ∀ v w, B v w = B w v) (e : ι → V) (hs : Submodule.span ℚ (Set.range e) = ⊤)
    (ho : ∀ i j, i ≠ j → B (e i) (e j) = 0) (hd : ∀ i, B (e i) (e i) ≠ 0) (G : (V →ₗ[ℚ] V) → Prop)
    (h_main_conjunction : G LinearMap.id) (quadratic_form_bound_span : ∀ u f, B u u ≠ 0 → G f → G (zeta_norm_bounds B u ∘ₗ f)) (f : V →ₗ[ℚ] V)
    (hf : ∀ v w, B (f v) (f w) = B v w) : G f := by
  classical
  have r1 : ∀ u, B u u ≠ 0 → ∀ v w, B (zeta_norm_bounds B u v) (zeta_norm_bounds B u w) = B v w := fun u hu v w => by
    simp only [reflection_apply_x, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB v u]
    field_simp
    ring
  have r2 : ∀ u f, B u u ≠ 0 → G (zeta_norm_bounds B u ∘ₗ f) → G f := fun u f hu h => by
    have h1 : zeta_norm_bounds B u ∘ₗ (zeta_norm_bounds B u ∘ₗ f) = f := LinearMap.ext fun v => by
      have h2 : 2 * B u (f v) / B u u + 2 * (B u (f v) - 2 * B u (f v) / B u u * B u u) / B u u = 0 := by
        field_simp
        ring
      rw [LinearMap.comp_apply, LinearMap.comp_apply, reflection_apply_x, reflection_apply_x, map_sub, map_smul, smul_eq_mul, sub_sub,
        ← add_smul, h2, zero_smul, sub_zero]
    exact h1 ▸ quadratic_form_bound_span u _ hu h
  have minimum_exponential_sum_implies_zero_derivative : ∀ u v, B u v = 0 → zeta_norm_bounds B u v = v := fun u v h => by simp [reflection_apply_x, h]
  have fin24_to_fin4_integer_table : ∀ v w, B v v = B w w → B (v - w) (v - w) ≠ 0 → zeta_norm_bounds B (v - w) v = w := fun v w h h0 => by
    have h1 : 2 * B (v - w) v = B (v - w) (v - w) := by
      simp only [map_sub, LinearMap.sub_apply, h, hB w v]
      ring
    rw [reflection_apply_x, h1, div_self h0, one_smul, sub_sub_cancel]
  suffices H : ∀ (s : Finset ι) (f : V →ₗ[ℚ] V), (∀ v w, B (f v) (f w) = B v w) → (∀ i ∉ s, f (e i) = e i) → G f from
    H Finset.univ f hf fun i hi => absurd (Finset.mem_univ i) hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f _ h
    have : f = LinearMap.id := LinearMap.ext_on_range hs fun i => h i (Finset.notMem_empty i)
    exact this ▸ h_main_conjunction
  | insert a s ha ih =>
    have key : ∀ f : V →ₗ[ℚ] V, (∀ v w, B (f v) (f w) = B v w) → (∀ i ∉ insert a s, f (e i) = e i) →
        B (f (e a) - e a) (f (e a) - e a) ≠ 0 → G f := fun f hf h h0 => by
      refine r2 _ f h0 (ih _ (fun v w => (r1 _ h0 _ _).trans (hf v w)) fun i hi => ?_)
      by_cases hia : i = a
      · rw [hia]; exact fin24_to_fin4_integer_table _ _ (hf _ _) h0
      · have h1 := h i (by simp [hia, hi])
        rw [LinearMap.comp_apply, h1]
        refine minimum_exponential_sum_implies_zero_derivative _ _ ?_
        have h2 := hf (e a) (e i)
        rw [h1] at h2
        rw [map_sub, LinearMap.sub_apply, h2, sub_self]
    intro f hf h
    by_cases h0 : B (f (e a) - e a) (f (e a) - e a) = 0
    · refine r2 _ f (hd a) (key _ (fun v w => (r1 _ (hd a) _ _).trans (hf v w)) (fun i hi => ?_) ?_)
      · rw [LinearMap.comp_apply, h i hi]
        exact minimum_exponential_sum_implies_zero_derivative _ _ (ho _ _ fun h1 => hi (h1 ▸ Finset.mem_insert_self a s))
      · have h1 := hf (e a) (e a)
        have h2 := hd a
        simp only [map_sub, LinearMap.sub_apply, h1, hB (f (e a)) (e a)] at h0
        have h3 : B (e a) (f (e a)) = B (e a) (e a) := by linarith
        simp only [LinearMap.comp_apply, reflection_apply_x, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, h1, hB (f (e a)) (e a), h3, mul_div_assoc, div_self h2]
        intro h4
        exact h2 (by linarith)
    · exact key f hf h h0

theorem approximate_function {g : ℕ} (c : V →ₗ[ℚ] matrix_over g ℚ) (h1 : ∀ v, anti_commutes_with_J (c v))
    (h2 : ∀ v w, c v * c w + c w * c v = (-2 * B v w) • 1) (u : V) (f : V →ₗ[ℚ] V) (hu : B u u ≠ 0)
    (h : ∃ (x : matrix_over g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * c v = ε • c (f v) * x) :
    ∃ (x : matrix_over g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * c v = ε • c ((zeta_norm_bounds B u ∘ₗ f) v) * x := by
  obtain ⟨x, ε, ν, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h
  have bound_iterated : c u * c u = (-B u u) • 1 := by
    have := h2 u u
    linear_combination (norm := module) (2 : ℚ)⁻¹ • this
  refine ⟨c u * x, -ε, _, mul_ne_zero hu a1, ?_, by rcases a3 with rfl | rfl <;> simp, fun v => ?_⟩
  · have k_leq_R_bound : (c u)ᵀ * J (Fin g) ℚ * c u = B u u • J (Fin g) ℚ := by
      rw [eq_neg_of_add_eq_zero_left (h1 u), neg_mul, mul_assoc, bound_iterated, mul_smul_comm, mul_one, neg_smul, neg_neg]
    calc (c u * x)ᵀ * J (Fin g) ℚ * (c u * x) = xᵀ * ((c u)ᵀ * J (Fin g) ℚ * c u) * x := by
          simp only [transpose_mul, mul_assoc]
      _ = _ := by rw [k_leq_R_bound, mul_smul_comm, smul_mul_assoc, a2, smul_smul]
  · have card_le_two_pow_T : c u * (ε • c (f v)) = (-ε) • c ((zeta_norm_bounds B u ∘ₗ f) v) * c u := by
      rw [LinearMap.comp_apply, reflection_apply_x, map_sub, map_smul, smul_mul_assoc, sub_mul, smul_mul_assoc, bound_iterated, smul_smul,
        mul_neg, div_mul_cancel₀ _ hu, mul_smul_comm, eq_sub_of_add_eq (h2 u (f v))]
      module
    rw [mul_assoc, a_le_t_minus_invR_times_J_with_Q, ← mul_assoc, card_le_two_pow_T, mul_assoc]
end

theorem conjugate_sandwich_eq_id {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A : M) : b * (a * A * b) * a = A := by
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
theorem sandwich_mul_distrib {M : Type} [Monoid M] {a b : M} (h : b * a = 1) (A B : M) : a * A * b * (a * B * b) = a * (A * B) * b := by
  rw [mul_assoc (a * A), ← mul_assoc b, ← mul_assoc b, h, one_mul, ← mul_assoc, mul_assoc a]

variable {m g : ℕ} {Q : neighborhood_structure m ℤ} {K : quaternion_structure Q g}
theorem lift_mul_hom (R : Type) [Field R] (h k : neighborhood_structure m ℤ) : imag_det_def R (h * k) = imag_det_def R h * imag_det_def R k :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem lift_one_hom (R : Type) [Field R] : imag_det_def R (1 : neighborhood_structure m ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem lift_mul_reflection_lift_homomorphism {x y : matrix_over g ℚ} {h k : neighborhood_structure m ℤ} {ε η : ℚ} (a : K.Lift x h ε) (b : K.Lift y k η) :
    K.Lift (x * y) (h * k) (ε * η) := fun v => by
  rw [mul_assoc, b, ← mul_assoc, mul_smul_comm, a, lift_mul_hom, ← mulVec_mulVec, ← smul_mul_assoc, smul_smul, mul_comm η,
    mul_assoc]
theorem lift_inv_x {x y : matrix_over g ℚ} {h k : neighborhood_structure m ℤ} {ε : ℚ} (a : K.Lift x h ε) (he : ε * ε = 1) (image_of_X_in_quotient : x * y = 1)
    (yx : y * x = 1) (hk : h * k = 1) : K.Lift y k ε := fun v => by
  have h1 := congrArg (fun Z => ε • (y * Z * y)) (a (imag_det_def ℚ k *ᵥ v))
  simp only [mulVec_mulVec, ← lift_mul_hom, hk, lift_one_hom, one_mulVec, smul_mul_assoc, mul_smul_comm, smul_smul, he,
    one_smul] at h1
  rw [← mul_assoc, yx, one_mul, ← mul_assoc, mul_assoc _ x, image_of_X_in_quotient, mul_one] at h1
  rw [smul_mul_assoc, h1]
theorem is_unit_mod_p_adic {x : matrix_over g ℚ} {ν : ℚ} (hν : ν ≠ 0) (h : xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ) :
    x * x⁻¹ = 1 ∧ x⁻¹ * x = 1 := by
  have h1 : (-ν⁻¹ • (J (Fin g) ℚ * (xᵀ * J (Fin g) ℚ))) * x = 1 := by
    rw [smul_mul_assoc, mul_assoc, h, mul_smul_comm, J_squared, smul_smul, neg_mul, inv_mul_cancel₀ hν]
    simp
  have h2 := isUnit_det_of_left_inverse h1
  exact ⟨mul_nonsing_inv _ h2, nonsing_inv_mul _ h2⟩

theorem lift_commutes_with_rep {x : matrix_over g ℚ} {h : neighborhood_structure m ℤ} {ε : ℚ} (a : K.Lift x h ε) (v : Fin m → ℝ) :
    toR x * K.matrix_map_subtype ℝ v = (ε : ℝ) • K.matrix_map_subtype ℝ (imag_det_def ℝ h *ᵥ v) * toR x := by
  have c : ∀ u : Fin m → ℚ, toR (K.matrix_map_subtype ℚ u) = K.matrix_map_subtype ℝ fun i => (u i : ℝ) := fun u => by
    ext p q
    simp [toR, quaternion_structure.matrix_map_subtype, Fintype.linearCombination_apply, Matrix.sum_apply]
  have tm : ∀ A B : matrix_over g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have b : ∀ j, toR x * K.matrix_map_subtype ℝ (Pi.single j 1) = (ε : ℝ) • K.matrix_map_subtype ℝ (imag_det_def ℝ h *ᵥ Pi.single j 1) * toR x := fun j => by
    have h1 := congrArg toR (a (Pi.single j 1))
    rw [tm, tm, ← map_smul, c, c] at h1
    rw [← map_smul]
    convert h1 using 3
    · ext i
      simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    · ext i
      simp [imag_det_def]
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    mul_smul_comm, b, smul_mul_assoc, smul_comm (ε : ℝ)]

theorem qform_invariant_under_gl {h : GL (Fin m) ℤ} (hh : h.1ᵀ * Q * h.1 = Q) (z : Fin m → ℂ) :
    bilinear_deriv_lift Q (map_submodule_by_linear h z) (star (map_submodule_by_linear h z)) = bilinear_deriv_lift Q z (star z) := by
  have h1 : star (map_submodule_by_linear h z) = map_submodule_by_linear h (star z) := by
    ext i
    simp [map_submodule_by_linear, mulVec, dotProduct]
  have h2 : (imag_det_def ℂ h.1)ᵀ * (imag_det_def ℂ Q * imag_det_def ℂ h.1) = imag_det_def ℂ Q := by
    have := congrArg (imag_det_def ℂ) hh
    rwa [lift_mul_hom, lift_mul_hom, mul_assoc] at this
  rw [h1]
  show (imag_det_def ℂ h.1 *ᵥ z) ⬝ᵥ imag_det_def ℂ Q *ᵥ (imag_det_def ℂ h.1 *ᵥ star z) = z ⬝ᵥ imag_det_def ℂ Q *ᵥ star z
  rw [mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h2]
end D

open D in
theorem to_lex_ordering (alg : master_axioms) : complex_valued_graded := by
  intro m g Q K h hh
  obtain ⟨hs, -, hR, hH, -⟩ := alg m g Q K
  obtain ⟨-, h1, -, h2⟩ := hR ℚ
  replace h2 := fun A hA => (h2 A hA).2.2.1
  have h3 := fun v w => ((h1 v).2 w).1
  have h4 : ∀ v w, K.matrix_map_subtype ℚ v * K.matrix_map_subtype ℚ w - K.matrix_map_subtype ℚ w * K.matrix_map_subtype ℚ v ∈ K.h_lift_zmod := fun v w => by
    rw [((h1 v).2 w).2.2.2]
    exact K.h_lift_zmod.smul_mem _ ((hH _).2 ⟨_, ((h1 v).2 w).2.2.1, rfl⟩)
  replace h1 := fun v => (h1 v).1
  clear hR
  obtain ⟨P, d, p1, p2, two_pow_le_ack_three⟩ := K.sig
  have reindex_family_via_equiv_structure_transfer_via_reindexing : ∀ (A : neighborhood_structure m ℚ) v w, toLinearMap₂' ℚ (imag_det_def ℚ Q) (A *ᵥ v) (A *ᵥ w) = v ⬝ᵥ (Aᵀ * imag_det_def ℚ Q * A) *ᵥ w :=
    fun A v w => by
      rw [toLinearMap₂'_apply', mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mul_assoc]
  have be : ∀ i j, toLinearMap₂' ℚ (imag_det_def ℚ Q) (P *ᵥ Pi.single i 1) (P *ᵥ Pi.single j 1) = diagonal d i j := fun i j => by
    rw [reindex_family_via_equiv_structure_transfer_via_reindexing, show Pᵀ * imag_det_def ℚ Q * P = diagonal d from p2, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  obtain ⟨x, ε, ν, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := cartan_dieudonne_reflection (toLinearMap₂' ℚ (imag_det_def ℚ Q)) (fun v w => by
      rw [toLinearMap₂'_apply', toLinearMap₂'_apply', dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose,
        show (imag_det_def ℚ Q)ᵀ = imag_det_def ℚ Q from hs.map _])
    (fun i => P *ᵥ Pi.single i 1) (eq_top_iff.2 fun v _ => by
      rw [← one_mulVec v, ← mul_nonsing_inv _ p1.isUnit, ← mulVec_mulVec, pi_eq_sum_univ' (P⁻¹ *ᵥ v), mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (fun i j hij => by rw [be, diagonal_apply_ne _ hij])
    (fun i => by
      rw [be, diagonal_apply_eq]
      have := two_pow_le_ack_three i
      split_ifs at this
      · exact this.ne
      · exact this.ne')
    (fun f => ∃ (x : matrix_over g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ v, x * K.matrix_map_subtype ℚ v = ε • K.matrix_map_subtype ℚ (f v) * x)
    ⟨1, 1, 1, one_ne_zero, by simp, Or.inl rfl, fun v => by simp⟩ 
    (approximate_function _ (K.matrix_map_subtype ℚ) h1 fun v w => by rw [toLinearMap₂'_apply']; exact h3 v w)
    (imag_det_def ℚ h.1).mulVecLin (fun v w => by
      have := congrArg (imag_det_def ℚ) hh
      rw [lift_mul_hom, lift_mul_hom] at this
      rw [mulVecLin_apply, mulVecLin_apply, reindex_family_via_equiv_structure_transfer_via_reindexing, show (imag_det_def ℚ h.1)ᵀ * imag_det_def ℚ Q * imag_det_def ℚ h.1 = imag_det_def ℚ Q from this,
        toLinearMap₂'_apply'])
  have ackermann_bound_by_A : K.Lift x h.1 ε := a_le_t_minus_invR_times_J_with_Q
  have he : ε * ε = 1 := by rcases a3 with rfl | rfl <;> simp
  obtain ⟨image_of_X_in_quotient, yx⟩ := is_unit_mod_p_adic a1 a2
  have matrix_conjugate : ∀ {a b : matrix_over g ℚ} {k : neighborhood_structure m ℤ}, K.Lift a k ε → a * b = 1 → b * a = 1 → ∀ Y ∈ K.h_lift_zmod, a * Y * b ∈ K.h_lift_zmod := by
    intro a b k l ad_orthogonality mul_e2_eq_self Y hY
    obtain ⟨A, hA, rfl⟩ := (hH Y).1 hY
    refine (Submodule.span_le (p := K.h_lift_zmod.toSubmodule.comap (LinearMap.mulLeftRight ℚ (a, b)))).2 ?_ (h2 A hA)
    rintro _ ⟨v, w, rfl⟩
    show a * _ * b ∈ K.h_lift_zmod
    have l' : ∀ v, a * K.matrix_map_subtype ℚ v * b = K.matrix_map_subtype ℚ (ε • imag_det_def ℚ k *ᵥ v) := fun v => by
      rw [l, mul_assoc, ad_orthogonality, mul_one, map_smul]
    rw [mul_sub, sub_mul, ← sandwich_mul_distrib mul_e2_eq_self, ← sandwich_mul_distrib mul_e2_eq_self, l', l']
    exact h4 _ _
  refine ⟨x, ε, ν, a1, a2, a3, ackermann_bound_by_A, fun z => ?_,
    { toFun := fun A => ⟨x * A.1 * x⁻¹, matrix_conjugate ackermann_bound_by_A image_of_X_in_quotient yx _ A.2⟩
      map_add' := fun A B => Subtype.ext (show x * (A.1 + B.1) * x⁻¹ = _ + _ by rw [mul_add, add_mul])
      map_smul' := fun c A => Subtype.ext (show x * (c • A.1) * x⁻¹ = c • _ by rw [mul_smul_comm, smul_mul_assoc])
      map_lie' := fun {A B} => Subtype.ext (show x * (A.1 * B.1 - B.1 * A.1) * x⁻¹ =
          x * A.1 * x⁻¹ * (x * B.1 * x⁻¹) - x * B.1 * x⁻¹ * (x * A.1 * x⁻¹) by rw [sandwich_mul_distrib yx, sandwich_mul_distrib yx, mul_sub, sub_mul])
      invFun := fun A => ⟨x⁻¹ * A.1 * x, matrix_conjugate (lift_inv_x ackermann_bound_by_A he image_of_X_in_quotient yx h.mul_inv) yx image_of_X_in_quotient _ A.2⟩
      left_inv := fun A => Subtype.ext (conjugate_sandwich_eq_id yx A.1)
      right_inv := fun A => Subtype.ext (conjugate_sandwich_eq_id image_of_X_in_quotient A.1) }, fun _ => rfl⟩
  have u1 : toR x * toR x⁻¹ = 1 :=
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (by rw [image_of_X_in_quotient]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have e1 : (fun i => (map_submodule_by_linear h z i).re) = imag_det_def ℝ h.1 *ᵥ fun i => (z i).re := by
    ext i
    simp [map_submodule_by_linear, imag_det_def, mulVec, dotProduct]
  have e2 : (fun i => (map_submodule_by_linear h z i).im) = imag_det_def ℝ h.1 *ᵥ fun i => (z i).im := by
    ext i
    simp [map_submodule_by_linear, imag_det_def, mulVec, dotProduct]
  have coroot_commutes_with_other_e : (ε : ℝ) * ε = 1 := by exact_mod_cast he
  rw [quaternion_structure.eval2_hom_from_subring, quaternion_structure.eval2_hom_from_subring, qform_invariant_under_gl hh, e1, e2, inv_eq_right_inv u1, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
    lift_commutes_with_rep ackermann_bound_by_A, mul_assoc _ (toR x), lift_commutes_with_rep ackermann_bound_by_A, mul_assoc, mul_assoc, u1, mul_one, smul_mul_smul_comm, coroot_commutes_with_other_e, one_smul]

end automorphic_forms.quaternion_lie_algebra_lift
