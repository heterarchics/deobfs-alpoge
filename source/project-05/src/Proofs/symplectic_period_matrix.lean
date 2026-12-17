import Proofs.polarization_integrality
import Proofs.gauss_sum_kahler_potential

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem cocycle_consistency {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : V →
    ℂ} (hc : Continuous c)
    (h0 : ∀ a, c a ≠ 0) {β β' : V → ℂ} (hβ : Continuous β) (hβ' : Continuous β') {l l' : V}
    (h : ∀ a, c (a + l) = Complex.exp (β a) * c a) (h' : ∀ a,
      c (a + l') = Complex.exp (β' a) * c a) :
    β l' - β 0 = β' l - β' 0 := by
  obtain ⟨φ, -, hφ⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨c a, h0 a⟩, hc.subtype_mk _⟩ : C(V, {z : ℂ // z ≠ 0})) 0 _
    (Subtype.ext (Complex.exp_log (h0 0)))).exists
  have e : ∀ a, Complex.exp (φ a) = c a := fun a => congrArg Subtype.val (congrFun hφ a)
  have key : ∀ {β : V → ℂ} {l : V}, Continuous β → (∀ a, c (a + l) = Complex.exp (β a) * c a) →
      ∀ a, φ (a + l) - φ a - β a = φ (0 + l) - φ 0 - β 0 := fun {β l} hβ h a => by
    have one : ∀ a, Complex.exp (φ (a + l) - φ a - β a) = 1 := fun a => by
      rw [Complex.exp_sub, Complex.exp_sub, e, e, h, mul_div_cancel_right₀ _ (h0 a),
        div_self (Complex.exp_ne_zero _)]
    exact Complex.isCoveringMap_exp.const_of_comp (g := fun a => φ (a + l) - φ a - β a) (by
      fun_prop)
      (fun a a' => Subtype.ext ((one a).trans (one a').symm)) a 0
  have e₁ := key hβ h l'
  have e₂ := key hβ' h' l
  rw [zero_add] at e₁ e₂
  rw [add_comm] at e₂
  linear_combination e₂ - e₁

theorem continuous_quotient {X ι : Type} [TopologicalSpace X] {f f' : X → ι → ℂ} {c : X → ℂ}
    (hf : Continuous f) (hf' : Continuous f') (h0 : ∀ a, f' a ≠ 0) (h : ∀ a, f a = c a • f' a) :
      Continuous c := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 a)
  have h1 : Continuous fun x => f' x i := (continuous_apply i).comp hf'
  refine (((continuous_apply i).comp hf).continuousAt.div h1.continuousAt hi).congr ?_
  filter_upwards [h1.continuousAt.eventually_ne hi] with x hx
  simp only [Pi.div_apply, Function.comp_apply, h, Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ _ hx

private theorem symplectic_form_invariance {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}
    (h : valid_kahler_potential Ω) (h' : valid_kahler_potential Ω') (S : phase_space_pair (Fin g) →L[ℝ] phase_space_pair
    (Fin g))
    (hS : ∀ l, ∃ u, S (cast_integer_to_real_pair l) = cast_integer_to_real_pair u) (k : ∀ a, ∃ c : ℂ,
      gauss_sum_eval_scaled 2 Ω a = c • gauss_sum_eval_scaled 2 Ω' (S a))
    (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
      symplectic_form_gaussian_sum_identities (S (cast_integer_to_real_pair l)) (S (cast_integer_to_real_pair l')) = symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l)
      (cast_integer_to_real_pair l') := by
  choose c hc using k
  have cont : ∀ {W : Matrix (Fin g) (Fin g) ℂ}, valid_kahler_potential W →
    Continuous (gauss_sum_eval_scaled 2 W) := fun hW =>
    continuous_pi fun b => (oscillatory_integrand_class.gauss_kernel_twist hW hW.theta_analytic_one
      (scale_lattice_point b)).gaussian_integral_continuous.comp (continuous_const_smul _)
  have ne := h'.even_degree_nonvanishing even_two two_ne_zero
  have h0 : ∀ a, c a ≠ 0 := fun a e => h.even_degree_nonvanishing even_two two_ne_zero a (by
    rw [hc, e, zero_smul])
  let β : (Fin g → ℤ) × (Fin g → ℤ) → phase_space_pair (Fin g) → ℂ := fun l a =>
    Real.pi * Complex.I * ((2 : ℕ) ^ 2 * symplectic_form_gaussian_sum_identities a (cast_integer_to_real_pair l) -
      (2 : ℕ) ^ 2 * symplectic_form_gaussian_sum_identities (S a) (S (cast_integer_to_real_pair l)))
  have hβ : ∀ l, Continuous (β l) := fun l => by
    simp only [β, symplectic_form_gaussian_sum_identities]
    fun_prop
  have mult : ∀ l a, c (a + cast_integer_to_real_pair l) = Complex.exp (β l a) * c a := fun l a => by
    obtain ⟨u, hu⟩ := hS l
    have e := hc (a + cast_integer_to_real_pair l)
    rw [map_add, hu, h.gaussian_shift_even even_two,
      h'.gaussian_shift_even even_two, hc, smul_smul, smul_smul] at e
    have e' := smul_left_injective ℂ (ne _) e
    simp only [β, hu, mul_sub, Complex.exp_sub]
    rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _)]
    exact e'.symm
  have key := cocycle_consistency (continuous_quotient (cont h) ((cont h').comp S.continuous) (fun a =>
    ne _) hc) h0
    (hβ l) (hβ l') (mult l) (mult l')
  have zero : ∀ a : phase_space_pair (Fin g), symplectic_form_gaussian_sum_identities 0 a = 0 := fun a => by simp [symplectic_form_gaussian_sum_identities]
  simp only [β, map_zero, zero, symplectic_form_antisymm (cast_integer_to_real_pair l) (cast_integer_to_real_pair l'),
    symplectic_form_antisymm (S (cast_integer_to_real_pair l)) (S (cast_integer_to_real_pair l'))] at key
  have p : (Real.pi : ℂ) * Complex.I * 8 ≠ 0 := by simp [Real.pi_ne_zero]
  refine Complex.ofReal_injective (mul_left_cancel₀ p ?_)
  push_cast at key
  linear_combination key

private theorem matrix_vector_product_formula (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℤ) :
    extend_matrix_with_unit_column Ω *ᵥ (fun i => (v i : ℂ)) = shifted_momentum Ω (cast_integer_to_real_pair (v ∘ Sum.inl,
      v ∘ Sum.inr)) := by
  funext i
  simp [shifted_momentum, cast_integer_to_real_pair, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, one_apply]

private theorem symplectic_pairing_via_J (v w : Fin g ⊕ Fin g → ℤ) :
    symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair (v ∘ Sum.inl, v ∘ Sum.inr)) (cast_integer_to_real_pair (w ∘ Sum.inl,
      w ∘ Sum.inr)) = (-(v ⬝ᵥ J (Fin g) ℤ *ᵥ w) : ℤ) := by
  rw [symplectic_form_of_lattice_pair, J, fromBlocks_mulVec]
  simp [dotProduct, neg_mulVec, sub_eq_neg_add]

theorem period_matrix_equivalence {M : ℕ} {L : Type} [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L)
    (M₀ : M ≠ 0)
    (hM : bounding_constant_definition g ∣ M) {Ω' : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω') {c : ℂ}
    (k : eval_quadratic_form_on_lattice M z.Ω = c • eval_quadratic_form_on_lattice M Ω') : ∃ (T : Matrix (Fin g) (Fin g) ℂ) (U : Matrix _ _ ℤ),
      T * extend_matrix_with_unit_column z.Ω = extend_matrix_with_unit_column Ω' * U.map ((↑) : ℤ → ℂ) ∧
        Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  obtain ⟨T, hT, boolean_component_weight⟩ := linear_equiv_preserves_lattice z M₀ hM h k
  obtain ⟨P, hP⟩ := z.symmetric_implies.hermitian_positive_definite_diagonalization
  obtain ⟨P', hP'⟩ := h.hermitian_positive_definite_diagonalization
  let S : phase_space_pair (Fin g) →L[ℝ] phase_space_pair (Fin g) := P'.symm.toContinuousLinearMap ∘L
    (T.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) ∘L P.toContinuousLinearMap
  have hS : ∀ a, shifted_momentum Ω' (S a) = T (shifted_momentum z.Ω a) := fun a => by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have image : ∀ v : Fin g ⊕ Fin g → ℤ, ∃ u : Fin g ⊕ Fin g → ℤ,
      S (cast_integer_to_real_pair (v ∘ Sum.inl, v ∘ Sum.inr)) = cast_integer_to_real_pair (u ∘ Sum.inl, u ∘ Sum.inr) :=
        fun v => by
    obtain ⟨u, hu⟩ := (hT (extend_matrix_with_unit_column z.Ω *ᵥ fun i => (v i : ℂ))).2 ⟨v, rfl⟩
    refine ⟨u, P'.injective ?_⟩
    rw [hP', hS, ← matrix_vector_product_formula, ← matrix_vector_product_formula]
    exact hu.symm
  have form := symplectic_form_invariance z.symmetric_implies h S (fun l =>
    (image (Sum.elim l.1 l.2)).elim fun u hu => ⟨_, hu⟩) fun a => by
    obtain ⟨c, hc⟩ := boolean_component_weight (shifted_momentum z.Ω a)
    rw [z.symmetric_implies.gaussian_expansion,
      h.gaussian_expansion, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_exp_never_zero _)]⟩
  choose u hu using fun k => image (Pi.single k 1)
  refine ⟨LinearMap.toMatrix' T.toLinearMap, of fun i k => u k i, ?_, ?_⟩
  · ext i k
    have e := hS (cast_integer_to_real_pair (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr))
    rw [hu, ← matrix_vector_product_formula, ← matrix_vector_product_formula, ← LinearEquiv.coe_coe,
      ← LinearMap.toMatrix'_mulVec,
      mulVec_mulVec] at e
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using (congrFun e i).symm
  · ext k k'
    have e := form (Pi.single k 1 ∘ Sum.inl, Pi.single k 1 ∘ Sum.inr) (Pi.single k' 1 ∘ Sum.inl,
      Pi.single k' 1 ∘ Sum.inr)
    rw [hu, hu, symplectic_pairing_via_J, symplectic_pairing_via_J, Int.cast_inj, neg_inj,
      mulVec_single_one,
      single_one_dotProduct] at e
    rw [Matrix.mul_assoc]
    exact e

end matrix_quadratic_forms
