import Proofs.lattice_uniform_boundedness
import Proofs.polarization_effective_bound

namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

private theorem cocycle_period_difference_identity {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V → ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a, c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a), div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

private theorem continuous_quotient_of_scalar_multiple {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) : Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

open ring_automorphism_lifting.K in
private theorem symplectic_form_invariance_under_lattice_map {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') (S : V (Fin g) →L[ℝ] V (Fin g))
    (hS : ∀ l, ∃ u, S (energy_vector l) = energy_vector u) (k : ∀ a, ∃ c : ℂ, one_point_coords 2 Ω a = c • one_point_coords 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) : sym (S (energy_vector l)) (S (energy_vector l')) = sym (energy_vector l) (energy_vector l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, symmetric_positive_definite_imaginary W → Continuous (one_point_coords 2 W) := fun hW =>
    continuous_pi fun b => (structure_differentiable_at_zero.alg_ev_map hW hW.gaussians_is_gaussian (scaled_base_point b)).continuous_2.comp (continuous_const_smul _)
  have ne := h'.even_index_theta_nonzero even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.even_index_theta_nonzero even_two two_ne_zero a (by rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → V (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * sym a (energy_vector l) - (2 : ℕ) ^ 2 * sym (S a) (S (energy_vector l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, sym]
    fun_prop
  have mult : ∀ l a, c (a + energy_vector l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + energy_vector l)
    rw [map_add, hu, h.gaussian_even_power_shift even_two, h'.gaussian_even_power_shift even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := cocycle_period_difference_identity (continuous_quotient_of_scalar_multiple (cont h) ((cont h').comp S.continuous) (fun a => ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : V (Fin g), sym 0 a = 0 := fun a => by simp [sym]
  simp only [β, map_zero, zero, sym_antisymmetric_complex_exponential_fundamentals (energy_vector l) (energy_vector l'), sym_antisymmetric_complex_exponential_fundamentals (S (energy_vector l)) (S (energy_vector l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

open ring_automorphism_lifting.K in
private theorem matrix_vector_product_equals_lattice_image (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    extend_omega Ω *ᵥ (fun i => (v i : ℂ)) = affine_transform Ω (energy_vector (v ∘ Sum.inl, v ∘ Sum.inr)) := by
  funext i
  simp [affine_transform, energy_vector, embed_real_to_complex_complex_exponential_fundamentals, mulVec, dotProduct, one_apply]

open ring_automorphism_lifting.K in
private theorem symplectic_form_via_dot_product (v w : Fin g ⊕ Fin g → ℤ) :
    sym (energy_vector (v ∘ Sum.inl, v ∘ Sum.inr)) (energy_vector (w ∘ Sum.inl, w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [sym_lattice_formula, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

open ring_automorphism_lifting.K in
theorem equivalence_of_period_matrices {M : ℕ} {L : Type} [Field L] [NumberField L] (z : theta_data_structure g M L) (M₀ : M ≠ 0)
    (hM : bounding_constant_definition g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : ring_automorphism_lifting.K.symmetric_positive_definite_imaginary Ω') {c : ℂ}
    (k : evaluate_quadratic_form M z.Ω = c • evaluate_quadratic_form M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * extend_omega z.Ω = extend_omega Ω' * U.map ((↑) : ℤ → ℂ) ∧ Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, boolean_component_weight⟩ := number_field_linear_equiv_exists z M₀ hM h k
  obtain ⟨P, hP⟩ := z.symm_implies.lift_equiv_from_images
  obtain ⟨P', hP'⟩ := h.lift_equiv_from_images
  let S : V (Fin g) →L[ℝ] V (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, affine_transform Ω' (S a) = T (affine_transform z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (energy_vector (v ∘ Sum.inl, v ∘ Sum.inr)) = energy_vector (u ∘ Sum.inl, u ∘ Sum.inr) := fun v => by
    obtain ⟨u, hu⟩ := (hT (extend_omega z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← matrix_vector_product_equals_lattice_image, ← matrix_vector_product_equals_lattice_image]
    exact hu.symm
  have form := symplectic_form_invariance_under_lattice_map z.symm_implies h S (fun l => (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := boolean_component_weight (affine_transform z.Ω a)
    rw [z.symm_implies.gaussian_power_formula, h.gaussian_power_formula, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_exp_ne_zero_complex_exponential_fundamentals _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (energy_vector (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← matrix_vector_product_equals_lattice_image, ← matrix_vector_product_equals_lattice_image, ← LinearEquiv.coe_coe, ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl, Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, symplectic_form_via_dot_product, symplectic_form_via_dot_product, Int.cast_inj, neg_inj, mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end matrix_quadratic_forms
