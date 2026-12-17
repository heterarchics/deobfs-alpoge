import Proofs.lattice_inner_product_invariance
import Proofs.idempotent_matrix_factorization

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g : ℕ}

private def fin_curry_equiv (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] pair_of_rational_vectors (Fin g) := LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem matrix_action_via_equiv (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    affine_transform Ω (replace_form (fin_curry_equiv g x)) = extend_omega Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem bilinear_form_via_equiv (x y) : cross_term_matrix (fin_curry_equiv g x) (fin_curry_equiv g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [fin_curry_equiv, cross_term_matrix, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem equiv_mem_lattice_iff_integer {x} : fin_curry_equiv g x ∈ growth_condition_transcendence_degree_bounds_6 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [growth_condition_transcendence_degree_bounds_6, fin_curry_equiv, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem idempotent_decomposition_matrix_quadratic_forms {Ω N : Matrix (Fin g) (Fin g) ℂ} (sym_implies : symmetric_positive_definite_imaginary Ω) {p : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)}
    (linear : ∀ a, affine_transform Ω (replace_form (p a)) = N *ᵥ affine_transform Ω (replace_form a)) (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ growth_condition_transcendence_degree_bounds_6 _, d • p l ∈ growth_condition_transcendence_degree_bounds_6 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ) (φ : pair_of_rational_vectors (Fin h) →ₗ[ℚ] pair_of_rational_vectors (Fin g))
      (ψ : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin h)), symmetric_positive_definite_imaginary W ∧ (∀ a, affine_transform Ω (replace_form (φ a)) = M *ᵥ affine_transform W (replace_form a)) ∧
      (∀ a b, cross_term_matrix (φ a) (φ b) = cross_term_matrix a b) ∧ (∀ a, φ (ψ a) = p a) ∧ (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ growth_condition_transcendence_degree_bounds_6 _ → a ∈ growth_condition_transcendence_degree_bounds_6 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, fin_curry_equiv g (E *ᵥ x) = p (fin_curry_equiv g x) :=
    ⟨LinearMap.toMatrix' ((fin_curry_equiv g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (equiv_mem_lattice_iff_integer (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (equiv_mem_lattice_iff_integer.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have embed_lower_right : E * E = E := ext_iff_mulVec.2 fun x => (fin_curry_equiv g).injective (by rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ := existence_of_polarized_factorization (Rat.castHom ℂ)
    (N := N) (e := e) sym_implies (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he, Matrix.smul_mul,
        Matrix.mul_smul, embed_lower_right, Nat.cast_smul_eq_nsmul])) (by
      have : extend_omega Ω * E.map ((↑) : ℚ → ℂ) = N * extend_omega Ω := by
        ext a b
        have := linear (fin_curry_equiv g (Pi.single b 1))
        rw [← hE, matrix_action_via_equiv, matrix_action_via_equiv, cast, mulVec_mulVec, mulVec_mulVec, show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E := smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, fin_curry_equiv g ∘ₗ Φ.mulVecLin ∘ₗ (fin_curry_equiv h).symm,
    fin_curry_equiv h ∘ₗ Ψ.mulVecLin ∘ₗ (fin_curry_equiv g).symm, hW, (fin_curry_equiv h).surjective.forall.2 fun x => ?_,
    (fin_curry_equiv h).surjective.forall₂.2 fun x y => ?_, (fin_curry_equiv g).surjective.forall.2 fun x => by simp [range, hE],
    fun a => by simp [inv], (fin_curry_equiv h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((fin_curry_equiv h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, matrix_action_via_equiv,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, bilinear_form_via_equiv]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (equiv_mem_lattice_iff_integer (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact equiv_mem_lattice_iff_integer.2 (int x n hn)

theorem lift_group_action_through_injection {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B] (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (E_element_sum_zero : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using E_element_sum_zero
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem dimension_reduction_via_projection_public : dimension_reduction_via_projection := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : (c * k) • p l ∈ growth_condition_transcendence_degree_bounds_6 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    idempotent_decomposition_matrix_quadratic_forms X.symm_implies hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : pair_of_rational_vectors (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := lift_group_action_through_injection X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.E_element_sum_zero σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.comap_alg_hom hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha => int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩, (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (lattice_membership_via_pairing fun m hm => (pairing_is_integer_on_lattice_matrix_quadratic_forms (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, pairing_smul_left_nat, hp.adjoint, keep, pairing_smul_right_nat]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end matrix_quadratic_forms_2
