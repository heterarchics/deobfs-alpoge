module
public import Proofs.graded_complex_homotopy

@[expose] public section

noncomputable section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial graded_complex Matrix

variable {ι B : Type*} [CommRing B]

private lemma graded_piece_iff_homogeneous_aeval (C : graded_complex ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.span_power j d ↔ ∀ l s, (v l).coeff s ≠ 0 → (s.degree : ℤ) = d - C.twist j l := by
  simp only [span_power, Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun l => ?_
  have hw : ∀ s : ι →₀ ℕ, Finsupp.weight 1 s = s.degree := fun s => by
    rw [Finsupp.degree_eq_weight_one]; rfl
  split_ifs with h
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun boolean_component_weight s hs => ?_, fun boolean_component_weight s hs => ?_⟩
    · have := boolean_component_weight hs
      rw [hw] at this
      omega
    · have := boolean_component_weight s hs
      rw [hw]
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun boolean_component_weight s hs => absurd (by rw [boolean_component_weight]; rfl) hs, fun boolean_component_weight => ?_⟩
    ext s
    by_contra hs
    have := boolean_component_weight s hs
    omega

private def graded_projection (C : graded_complex ι B) (j : ℕ) (d : ℤ) :
    (Fin (C.rank j) → MvPolynomial ι B) →ₗ[B] (Fin (C.rank j) → MvPolynomial ι B) :=
  LinearMap.pi fun l =>
    (if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat else 0) ∘ₗ
      LinearMap.proj l

private lemma graded_projection_coeff (C : graded_complex ι B) (j : ℕ) (d : ℤ)
    (v : Fin (C.rank j) → MvPolynomial ι B) (l : Fin (C.rank j)) (s : ι →₀ ℕ) :
    (graded_projection C j d v l).coeff s =
      if (s.degree : ℤ) = d - C.twist j l then (v l).coeff s else 0 := by
  simp only [graded_projection, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  split_ifs with h₁ h₂ h₂
  · rw [coeff_homogeneousComponent, ite_eq_left (by omega)]
  · rw [coeff_homogeneousComponent, ite_eq_right (by omega)]
  · omega
  · rfl

private lemma graded_projection_in_component (C : graded_complex ι B) (j : ℕ) (d : ℤ)
    (v : Fin (C.rank j) → MvPolynomial ι B) : graded_projection C j d v ∈ C.span_power j d := by
  refine (graded_piece_iff_homogeneous_aeval C).2 fun l s hs => ?_
  rw [graded_projection_coeff] at hs
  by_contra h
  exact hs (ite_eq_right h)

private lemma graded_projection_idempotent (C : graded_complex ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} (boolean_component_weight : v ∈ C.span_power j d) : graded_projection C j d v = v := by
  funext l
  ext s
  rw [graded_projection_coeff]
  split_ifs with h
  · rfl
  · by_contra hs
    exact h ((graded_piece_iff_homogeneous_aeval C).1 boolean_component_weight l s (Ne.symm hs))

private lemma graded_projection_commutes_with_diff (C : graded_complex ι B) (j : ℕ) (d : ℤ)
    (u : Fin (C.rank (j + 1)) → MvPolynomial ι B) :
    C.diff j *ᵥ graded_projection C (j + 1) d u = graded_projection C j d (C.diff j *ᵥ u) := by
  classical
  funext k
  ext s
  simp only [graded_projection_coeff, Matrix.mulVec, dotProduct, coeff_sum, coeff_mul]
  have key : ∀ l, ∀ p ∈ Finset.antidiagonal s, (C.diff j k l).coeff p.1 ≠ 0 →
      ((p.2.degree : ℤ) = d - C.twist (j + 1) l ↔ (s.degree : ℤ) = d - C.twist j k) := by
    intro l p hp ha
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l fun h0 => ha (by rw [h0]; rfl)
    have total_coeff_degree : p.1.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hh ha
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, map_add]
    push_cast
    omega
  split_ifs with hs
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p hp => ?_
    by_cases ha : (C.diff j k l).coeff p.1 = 0
    · simp [ha]
    · rw [ite_eq_left ((key l p hp ha).2 hs)]
  · refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun p hp => ?_
    by_cases ha : (C.diff j k l).coeff p.1 = 0
    · simp [ha]
    · rw [ite_eq_right (mt (key l p hp ha).1 hs), mul_zero]

theorem nonzero_divisor_preserves_condition_trivial : nonzero_divisor_preserves_condition.{u} := by
  intro ι B _ _ C x d₀ k hx hM hC j hj d hd
  set φ := Ideal.Quotient.mk (Ideal.span {x})
  set ψ : MvPolynomial ι B →+* MvPolynomial ι (B ⧸ Ideal.span {x}) := MvPolynomial.map φ
  intro h_intro_var_48 h_cyc hcyc
  have existence_of_differentiable_determinant_function : ∀ p, ψ p = 0 → ∃ q, p = x • q := by
    intro p hp
    have hmem : p ∈ RingHom.ker ψ := hp
    rw [ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton'] at hmem
    obtain ⟨q, hq⟩ := hmem
    exact ⟨q, by rw [← hq, mul_comm, C_mul']⟩
  have psi_eq_aeval : ∀ p, ψ (x • p) = 0 := by
    intro p
    rw [← C_mul', map_mul, map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x),
      C_0, zero_mul]
  have hreg : ∀ {i} (p : Fin (C.rank i) → MvPolynomial ι B), x • p = 0 → p = 0 := by
    intro i p hp
    funext l
    ext s
    have := congrArg (fun q => (q l).coeff s) hp
    simp only [Pi.smul_apply, coeff_smul, smul_eq_mul] at this
    simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this ⊢
    exact (mul_cancel_left_mem_nonZeroDivisors hx).1 (by rw [this, mul_zero])
  have h_poly_coefficient_bound : ∀ i (u : Fin (C.rank (i + 1)) → MvPolynomial ι B) l,
      ψ ((C.diff i *ᵥ u) l) = ((C.map_graded_complex φ).diff i *ᵥ fun l' => ψ (u l')) l :=
    fun i u l => RingHom.map_mulVec ψ _ _ l
  choose v₀ hv₀ using fun l : Fin (C.rank (j + 1)) =>
    MvPolynomial.map_surjective φ Ideal.Quotient.mk_surjective (h_intro_var_48 l)
  set v := graded_projection C (j + 1) d v₀
  have boolean_component_weight : v ∈ C.span_power (j + 1) d := graded_projection_in_component C _ _ _
  have h_psi_eq : (fun l => ψ (v l)) = h_intro_var_48 := by
    funext l
    ext s
    simp only [ψ, coeff_map, v, graded_projection_coeff]
    split_ifs with h
    · rw [← coeff_map, hv₀]
    · rw [map_zero]
      by_contra hs
      exact h ((graded_piece_iff_homogeneous_aeval _).1 h_cyc l s (Ne.symm hs))
  choose w₀ hw₀ using fun l =>
    existence_of_differentiable_determinant_function _ ((h_poly_coefficient_bound j v l).trans
      ((congrFun (congrArg ((C.map_graded_complex φ).diff j *ᵥ ·) h_psi_eq) l).trans (congrFun hcyc l)))
  set w := graded_projection C j d w₀
  have hw : w ∈ C.span_power j d := graded_projection_in_component C _ _ _
  have hxw : x • w = C.diff j *ᵥ v := by
    rw [← map_smul, show x • w₀ = C.diff j *ᵥ v from (funext hw₀).symm, ← graded_projection_commutes_with_diff,
      graded_projection_idempotent C boolean_component_weight]
  obtain ⟨w', hw'⟩ : ∃ w', C.diff j *ᵥ w' = w := by
    cases j with
    | zero =>
      have hy := hM d hd (Submodule.Quotient.mk ⟨w, hw⟩) (by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact ⟨v, by simp [hxw]⟩)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hy
      obtain ⟨w', hw'⟩ := hy
      exact ⟨w', by simpa using hw'⟩
    | succ i =>
      refine hC i (by omega) d hd w hw (hreg _ ?_)
      rw [← Matrix.mulVec_smul, hxw, Matrix.mulVec_mulVec, C.diff_mul_diff, Matrix.zero_mulVec]
  have diagonal_neg_x : C.diff j *ᵥ graded_projection C (j + 1) d w' = w := by
    rw [graded_projection_commutes_with_diff, hw', graded_projection_idempotent C hw]
  obtain ⟨u, hu⟩ := hC j hj d hd (v - x • graded_projection C (j + 1) d w')
    (sub_mem boolean_component_weight (Submodule.smul_mem _ x (graded_projection_in_component C _ _ _)))
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, diagonal_neg_x, hxw, sub_self])
  refine ⟨fun l => ψ (u l), funext fun l => (h_poly_coefficient_bound (j + 1) u l).symm.trans ?_⟩
  rw [hu]
  change ψ (v l - x • graded_projection C (j + 1) d w' l) = h_intro_var_48 l
  rw [map_sub, psi_eq_aeval, sub_zero]
  exact congrFun h_psi_eq l

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

end
