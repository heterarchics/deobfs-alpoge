import Proofs.matrix_theta_equivalence
import Proofs.symplectic_sigma_decomposition

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M]
  {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic} {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n)} {θ' : pair_of_rational_vectors n' → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ' : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n' ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n')} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def linear_map_prod_comp (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] pair_of_rational_vectors n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def to_rat_linear_map : pair_of_rational_vectors n →ₗ[ℚ] V n := (AddMonoidHom.mk' replace_form additive_sigma_decomposition_and_lattice).toRatLinearMap

omit [Fintype n] in
theorem coordinate_smul_lattice (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : pair_of_rational_vectors n) : linear_map_prod_comp l (t • replace_form a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [linear_map_prod_comp, replace_form, this]

omit [Fintype n] in
theorem coordinates_inject {x y : V n} (h : ∀ l, linear_map_prod_comp l x = linear_map_prod_comp l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_integer_basis : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (pair_of_rational_vectors n)),
    (∀ i, replace_form (b' i) = b i) ∧ ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [replace_form, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := integral_lattice_valuation.membership_via_pair_embedding.1 ha
    rcases i with i | i <;> simp

theorem lattice_spans_V {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • replace_form a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_integer_basis (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem extend_lattice_hom (φ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (replace_form a) = replace_form (φ a)) ∧
    ∀ l x, linear_map_prod_comp l (φ' x) = φ (linear_map_prod_comp l x) := by
  obtain ⟨b, b', e, -⟩ := exists_integer_basis (n := n)
  have k : ∀ a, b.constr ℝ (fun i => replace_form (φ (b' i))) (replace_form a) = replace_form (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => replace_form (φ (b' i))).restrictScalars ℚ).comp to_rat_linear_map)
    (f₂ := to_rat_linear_map.comp φ) fun i => by
      change b.constr ℝ _ (replace_form (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => lattice_spans_V (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, coordinate_smul_lattice, coordinate_smul_lattice, map_smul]

end

structure hermitian_structure (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n) : Prop where
  p : ∀ a, P a = affine_transform Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = linear_map_prod_comp l (J (replace_form a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem hermitian_structure_exists (h : symmetric_positive_definite_imaginary Ω) : ∃ P J j, hermitian_structure Ω P J j := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := exists_complex_structure_J_sigma_decomposition_and_lattice h
  rw [← hP] at aeval_ring_hom_transcendence_composite_result
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [aeval_ring_hom_transcendence_composite_result, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [aeval_ring_hom_transcendence_composite_result, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => linear_map_prod_comp l ∘ₗ J'.restrictScalars ℚ ∘ₗ to_rat_linear_map, congrFun hP, aeval_ring_hom_transcendence_composite_result,
    fun _ _ => rfl, fun a b => (j_cusp_form_discriminant_decay a b).2, h_main_implication⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → pair_of_rational_vectors n' →ₗ[ℚ] pair_of_rational_vectors n'}

theorem hermitian_structure.linear_2 (h : hermitian_structure Ω P J j) (h' : hermitian_structure Ω' P' J' j') {φ : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n'} :
    matrix_equivalence_via_linear_map Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := extend_lattice_hom φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := lattice_spans_V (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := lattice_spans_V (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (coordinates_inject fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end sigma_decomposition_and_lattice
