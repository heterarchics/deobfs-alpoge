import Mathlib.Algebra.Module.StablyFree.Basic
import Proofs.periodic_torus_embedding
import Proofs.integer_lattice_symplectic

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def is_compatible_with_lattice (Ω : Matrix n n ℂ) (L : AddSubgroup (rational_pair_type n)) (F : phase_space_pair n → ℂ) :
    Prop :=
  oscillatory_integrand_class Ω 1 F ∧ ∀ b ∈ L, ∃ ε : ℂ, ε ^ 2 = 1 ∧
    gauss_kernel_twist 1 (cast_rat_to_real_pair b) F = ε • F

structure full_adelic_structure {M : intermediate_field_Q_galois_automorphisms_alg_closure} (E : ℚ → alg_closure_Q) (θ : rational_pair_type n →
    alg_closure_Q) (Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)) :
    Prop where
  left_mult_conjugation : ∀ r, 2 ≤ r → weil_representation_structure r E θ
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, weil_galois_action E θ g.1 N U ∧ ∀ a : rational_pair_type n,
    N • a ∈ integer_lattice_subgroup n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset alg_closure_Q, ∀ g : field_fixing_subgroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y
  automorphism_separating_valuation : ∃ m, ∀ g : field_fixing_subgroup M, near_identity_exists m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y
  tau_to_symplectic : ∀ e : alg_closure_Q →+* ℂ, ∃ Ω F, valid_kahler_potential Ω ∧ is_compatible_with_lattice Ω (integer_lattice_subgroup n) F ∧
    ∀ N : ℕ, N ≠ 0 → ∃ U : rational_pair_type n →ₗ[ℚ] rational_pair_type n,
    (∀ l ∈ integer_lattice_subgroup n, U l ∈ integer_lattice_subgroup n) ∧ ∀ a, N • a ∈ integer_lattice_subgroup n →
      e (θ a) = F (cast_rat_to_real_pair (U a)) ∧
      ∀ b, N • b ∈ integer_lattice_subgroup n →
        e (E (rational_symplectic_form a b)) = complex_exponential_factor (rational_symplectic_form (U a) (U b))

structure embedding_compatibility_gaussian_sum_identities (e : alg_closure_Q →+* ℂ) (Ω : Matrix n n ℂ) (c : ℂ) (E : ℚ →
    alg_closure_Q) (θ : rational_pair_type n → alg_closure_Q) : Prop where
  sg : valid_kahler_potential Ω
  ex : ∀ t, e (E t) = complex_exponential_factor t
  coefficient_true_branch : ∀ a, gauss_sum_shifted Ω (cast_rat_to_real_pair a) = c * e (θ a)

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
open NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def is_linear_period_map (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : rational_pair_type n → rational_pair_type n') :
    Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, shifted_momentum Ω' (cast_rat_to_real_pair (φ a)) = N *ᵥ shifted_momentum Ω
    (cast_rat_to_real_pair a)

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
open NumberField

structure weak_adelic_structure {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_automorphisms_alg_closure} (E : ℚ →
    alg_closure_Q) (θ : rational_pair_type n → alg_closure_Q)
    (Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, weil_galois_action E θ g.1 N U ∧ ∀ a : rational_pair_type n,
    N • a ∈ integer_lattice_subgroup n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset alg_closure_Q, ∀ g : field_fixing_subgroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure is_compatible_lattice_family {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type n') (N : ℕ) : Prop where
  lin : ∀ i, is_linear_period_map Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, rational_symplectic_form (φ i a) (φ i b) = rational_symplectic_form a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ integer_lattice_subgroup n, N • φ i a ∈ integer_lattice_subgroup n'

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {E : ℚ →
    alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q}
  {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)} {e : alg_closure_Q →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (rational_pair_type n)} {R : Finset (rational_pair_type n)} {F : phase_space_pair n → ℂ}
section
open Complex

theorem exists_complex_structure_J_gaussian_sum_identities (h : valid_kahler_potential Ω) :
    ∃ J : phase_space_pair n → phase_space_pair n, (∀ a, shifted_momentum Ω (J a) = Complex.I • shifted_momentum Ω a) ∧
    (∀ a b, symplectic_form_gaussian_sum_identities (J a) (J b) = symplectic_form_gaussian_sum_identities a b ∧
      symplectic_form_gaussian_sum_identities (J a) b = symplectic_form_gaussian_sum_identities (J b) a) ∧
      ∀ a ≠ 0, 0 < symplectic_form_gaussian_sum_identities (J a) a := by
  obtain ⟨E, hE⟩ := h.hermitian_positive_definite_diagonalization
  choose J left_kernel_of_one_minus_eps using fun a => E.surjective (Complex.I • shifted_momentum Ω a)
  rw [hE] at left_kernel_of_one_minus_eps
  have d := symmetric_bilinear_form_product_rule h.1
  have im : ∀ a b : phase_space_pair n,
    (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω b).im = a.1 ⬝ᵥ Ω.map im *ᵥ b.1 := fun a b => by
    rw [dot_product_im_of_real_complex, ← imag_part_omega_map]
    simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities]
  refine ⟨J, left_kernel_of_one_minus_eps, fun a b => ?_, fun a ha => ?_⟩
  · have e₁ := d (J a) (J b)
    have e₂ := d (J a) b
    have e₃ := d (J b) a
    simp only [left_kernel_of_one_minus_eps, dotProduct_smul, smul_eq_mul] at e₁ e₂ e₃
    have : (symplectic_form_gaussian_sum_identities (J a) (J b) : ℂ) = symplectic_form_gaussian_sum_identities a b + Complex.I *
      (symplectic_form_gaussian_sum_identities (J a) b - symplectic_form_gaussian_sum_identities (J b) a) := by
      linear_combination -e₁ + Complex.I * e₂ - Complex.I * e₃ + d a b +
        (embed_real_to_complex_gaussian_sum_identities b.1 ⬝ᵥ shifted_momentum Ω a - embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω b) * I_mul_I
    exact ⟨by simpa using congrArg Complex.re this, by simpa [sub_eq_zero] using (congrArg
      Complex.im this).symm⟩
  · have e₁ := congrArg Complex.re (d (J a) a)
    have e₂ := im (J a) (J a)
    simp only [left_kernel_of_one_minus_eps, dotProduct_smul, smul_eq_mul, add_re, I_mul_re, I_mul_im, ofReal_re, im] at e₁ e₂
    have p := fun x => h.2.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at p
    refine (add_nonneg (p a.1) (p (J a).1)).lt_of_ne' (fun q => ha ?_) |>.trans_eq (by linarith)
    have z : ∀ x : n → ℝ, x ⬝ᵥ Ω.map Complex.im *ᵥ x = 0 → x = 0 := fun x e => by_contra fun n =>
      (h.2.dotProduct_mulVec_pos n).ne' e
    have a1 := z a.1 (by linarith [p a.1, p (J a).1])
    have a2 := z (J a).1 (by linarith [p a.1, p (J a).1])
    refine Prod.ext a1 (funext fun i => ?_)
    have := (congrArg (fun v => (v i).im) (left_kernel_of_one_minus_eps a)).symm
    simpa [shifted_momentum, a1, a2, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct] using this

variable (Ω) in
noncomputable def real_period_matrix (T : phase_space_pair n → phase_space_pair n) : Matrix n n ℂ :=
  (Matrix.of fun j => shifted_momentum Ω (T (Pi.single j 1, 0)))ᵀ

variable (Ω) in
noncomputable def imag_period_matrix (T : phase_space_pair n → phase_space_pair n) : Matrix n n ℂ :=
  (Matrix.of fun j => shifted_momentum Ω (T (0, Pi.single j 1)))ᵀ

omit [DecidableEq n] in
theorem isometry_implies_bijective {T : phase_space_pair n →ₗ[ℝ] phase_space_pair n} (hs : ∀ a b,
    symplectic_form_gaussian_sum_identities (T a) (T b) = symplectic_form_gaussian_sum_identities a b) :
    Function.Bijective T := by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [symplectic_form_gaussian_sum_identities, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg,
      sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by
      linarith))
  exact ⟨this, LinearMap.injective_iff_surjective.1 this⟩

theorem period_matrix_factorization (h : valid_kahler_potential Ω)
    {T₀ : phase_space_pair n →ₗ[ℝ] phase_space_pair n} (k : ∀ a b,
    symplectic_form_gaussian_sum_identities (T₀ a) (T₀ b) = symplectic_form_gaussian_sum_identities a b) :
    (imag_period_matrix Ω T₀).det ≠ 0 ∧
      valid_kahler_potential ((imag_period_matrix Ω T₀)⁻¹ * real_period_matrix Ω T₀) ∧
      ∀ a, shifted_momentum Ω (T₀ a) = imag_period_matrix Ω T₀ *ᵥ shifted_momentum
        ((imag_period_matrix Ω T₀)⁻¹ * real_period_matrix Ω T₀) a := by
  obtain ⟨T, rfl⟩ : ∃ T : phase_space_pair n ≃ₗ[ℝ] phase_space_pair n, T₀ = T :=
    ⟨.ofBijective T₀ (isometry_implies_bijective k), rfl⟩
  replace k : ∀ a b, symplectic_form_gaussian_sum_identities (T a) (T b) = symplectic_form_gaussian_sum_identities a b := k
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := exists_complex_structure_J_gaussian_sum_identities h
  obtain ⟨E, hE⟩ := h.hermitian_positive_definite_diagonalization
  let φ := T.trans E.toLinearEquiv
  have alg_equiv_of_bijective : ∀ a, φ a = shifted_momentum Ω (T a) := fun a => congrFun hE _
  let K := fun a => T.symm (J (T a))
  have φK : ∀ a, φ (K a) = Complex.I • φ a := fun a => by rw [alg_equiv_of_bijective, alg_equiv_of_bijective, T.apply_symm_apply, aeval_ring_hom_transcendence_composite_result]
  have k' : ∀ a b, symplectic_form_gaussian_sum_identities (T.symm a) b = symplectic_form_gaussian_sum_identities a (T b) := fun a b => by
    rw [← k, T.apply_symm_apply]
  have degree_formula_local_embedding_approximation : ∀ a b, symplectic_form_gaussian_sum_identities (K a) (K b) = symplectic_form_gaussian_sum_identities a b ∧
    symplectic_form_gaussian_sum_identities (K a) b = symplectic_form_gaussian_sum_identities (K b) a := fun a b =>
    ⟨by rw [k', T.apply_symm_apply, (j_cusp_form_discriminant_decay _ _).1, k], by rw [k', k', (j_cusp_form_discriminant_decay _ _).2]⟩
  have unit_shift_lemma : ∀ a ≠ 0, 0 < symplectic_form_gaussian_sum_identities (K a) a := fun a ha => k' _ _ ▸ h_main_implication _ (by simpa using ha)
  have e : ∀ a : phase_space_pair n,
    φ a = real_period_matrix Ω T.toLinearMap *ᵥ embed_real_to_complex_gaussian_sum_identities a.1 + imag_period_matrix Ω
    T.toLinearMap *ᵥ embed_real_to_complex_gaussian_sum_identities a.2 :=
    fun a => by
      conv_lhs => rw [show a = ∑ i, a.1 i • (Pi.single i 1, 0) + ∑ i, a.2 i • (0, Pi.single i 1) by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
      simp only [map_add, map_sum, map_smul]
      simp only [alg_equiv_of_bijective]
      ext i
      simp [real_period_matrix, imag_period_matrix, mulVec, dotProduct, embed_real_to_complex_gaussian_sum_identities, mul_comm]
  generalize real_period_matrix Ω T.toLinearMap = A, imag_period_matrix Ω T.toLinearMap = N at e ⊢
  have c0 : embed_real_to_complex_gaussian_sum_identities (0 : n → ℝ) = 0 := torus_map_zero
  have u : IsUnit N := mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero N.mulVecLin).2
    fun v q => by
      have s : v = embed_real_to_complex_gaussian_sum_identities (fun i => (v i).re) + Complex.I • embed_real_to_complex_gaussian_sum_identities fun i =>
        (v i).im := by
        ext i
        simp [embed_real_to_complex_gaussian_sum_identities, mul_comm Complex.I]
      generalize (fun i => (v i).re) = x, (fun i => (v i).im) = y at s
      subst s
      have z : (0, x) + K (0, y) = 0 := φ.map_eq_zero_iff.1 (by
        rw [map_add, φK, e, e]
        simpa [c0, mulVec_add, mulVec_smul] using q)
      have residual_vector : ((0, y) : phase_space_pair n) = 0 := by_contra fun m => (unit_shift_lemma _ m).ne' (by
        rw [eq_neg_of_add_eq_zero_right z]
        simp [symplectic_form_gaussian_sum_identities])
      obtain rfl : y = 0 := congrArg Prod.snd residual_vector
      simp only [mulVecLin_apply, c0, smul_zero, add_zero] at q ⊢
      have : φ (0, x) = 0 := by rw [e, c0, mulVec_zero, zero_add, q]
      rw [show x = 0 from congrArg Prod.snd (φ.map_eq_zero_iff.1 this), c0])
  have u' := (isUnit_iff_isUnit_det _).1 u
  have p : ∀ a, N *ᵥ shifted_momentum (N⁻¹ * A) a = φ a := fun a => by
    rw [shifted_momentum, mulVec_add, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u', e]
  generalize N⁻¹ * A = W at p
  have w : ∀ x, K (0, W.map im *ᵥ x) = (x, -(W.map Complex.re *ᵥ x)) := fun x =>
    φ.injective (by
      rw [φK, ← p, ← p, ← mulVec_smul]
      congr 1
      ext i
      apply Complex.ext <;> simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct])
  have s1 : ∀ i j, (W i j).re = (W j i).re ∧ (W i j).im = (W j i).im := fun i j => by
    have := degree_formula_local_embedding_approximation (0, W.map im *ᵥ Pi.single i 1) (0, W.map im *ᵥ Pi.single j 1)
    simp only [w] at this
    simpa [symplectic_form_gaussian_sum_identities, sub_eq_zero, neg_add_eq_zero] using this
  refine ⟨u'.ne_zero, ⟨Matrix.ext fun i j => Complex.ext (s1 j i).1 (s1 j i).2,
    .of_dotProduct_mulVec_pos (Matrix.ext fun i j => by simpa using (s1 j i).2) fun x hx => ?_⟩,
    fun a => (alg_equiv_of_bijective a).symm.trans (p a).symm⟩
  have := unit_shift_lemma (0, W.map im *ᵥ x) fun q => hx (by
    have := w x
    rw [q] at this
    have z : φ (K 0) = 0 := by rw [φK, map_zero, smul_zero]
    rw [φ.map_eq_zero_iff.1 z] at this
    exact (congrArg Prod.fst this).symm)
  rw [w] at this
  simpa [symplectic_form_gaussian_sum_identities] using this

end

omit [Fintype n] [DecidableEq n] in
theorem embedding_additive_gaussian_sum_identities (a b : rational_pair_type n) :
    cast_rat_to_real_pair (a + b) = cast_rat_to_real_pair a + cast_rat_to_real_pair b := by ext <;> simp [cast_rat_to_real_pair]

omit [DecidableEq n] in
theorem embedding_preserves_pairing (a b : rational_pair_type n) :
    symplectic_form_gaussian_sum_identities (cast_rat_to_real_pair a) (cast_rat_to_real_pair b) = rational_symplectic_form a b := by
      simp [symplectic_form_gaussian_sum_identities, rational_symplectic_form, cast_rat_to_real_pair, dotProduct]

theorem embedding_dense_range_gaussian_sum_identities : DenseRange (cast_rat_to_real_pair : rational_pair_type n → phase_space_pair n) :=
  dense_nonvanishing_set.mono fun _ => surjectivity_onto_positive_definite

theorem q_isom_extends_to_real_isometry {T : rational_pair_type n ≃ₗ[ℚ] rational_pair_type n} (h : ∀ a b,
    rational_symplectic_form (T a) (T b) = rational_symplectic_form a b) :
    ∃ T' : phase_space_pair n →L[ℝ] phase_space_pair n, (∀ a, T' (cast_rat_to_real_pair a) = cast_rat_to_real_pair (T a)) ∧ ∀ a b,
      symplectic_form_gaussian_sum_identities (T' a) (T' b) = symplectic_form_gaussian_sum_identities a b := by
  let r : rational_pair_type n →ₗ[ℚ] phase_space_pair n :=
    (AddMonoidHom.mk' cast_rat_to_real_pair embedding_additive_gaussian_sum_identities).toRatLinearMap
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T' := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => cast_rat_to_real_pair (T (b' i)))
  have e : ∀ a, T' (cast_rat_to_real_pair a) = cast_rat_to_real_pair (T a) := LinearMap.congr_fun (b'.ext
    (f₁ := (T'.toLinearMap.restrictScalars ℚ).comp r) (f₂ := r.comp T.toLinearMap) fun i => by
      have : cast_rat_to_real_pair (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [cast_rat_to_real_pair, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (cast_rat_to_real_pair (b' i)) = _
      rw [this, b.constr_basis]
      rfl)
  refine ⟨T', e, fun x y => embedding_dense_range_gaussian_sum_identities.induction_on₂ (p := fun x y =>
    symplectic_form_gaussian_sum_identities (T' x) (T' y) = symplectic_form_gaussian_sum_identities x y)
    (isClosed_eq (by unfold symplectic_form_gaussian_sum_identities; fun_prop) (by
      unfold symplectic_form_gaussian_sum_identities; fun_prop)) (fun a b => ?_) x y⟩
  rw [e, e, embedding_preserves_pairing, embedding_preserves_pairing, h]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M]
  {E : ℚ → alg_closure_Q} {θ : rational_pair_type n → alg_closure_Q} {Φ : field_fixing_subgroup M →* AddMonoid.End
    (rational_pair_type n ⧸ integer_lattice_subgroup n)} {θ' : rational_pair_type n' → alg_closure_Q}
  {Φ' : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n' ⧸ integer_lattice_subgroup n')} {e : alg_closure_Q →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def lift_rat_linear_map (l : ℝ →ₗ[ℚ] ℚ) : phase_space_pair n →ₗ[ℚ] rational_pair_type n :=
  (l.compLeft n).prodMap (l.compLeft n)

noncomputable def real_to_rational_linear_map : rational_pair_type n →ₗ[ℚ] phase_space_pair n :=
  (AddMonoidHom.mk' cast_rat_to_real_pair embedding_additive_gaussian_sum_identities).toRatLinearMap

omit [Fintype n] in
theorem lift_rat_linear_map_smul_embed (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : rational_pair_type n) :
    lift_rat_linear_map l (t • cast_rat_to_real_pair a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [lift_rat_linear_map, cast_rat_to_real_pair, this]

omit [Fintype n] in
theorem lift_rat_linear_map_injective {x y : phase_space_pair n} (h : ∀ l,
    lift_rat_linear_map l x = lift_rat_linear_map l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem exists_integer_basis_compatible :
    ∃ (b : Module.Basis (n ⊕ n) ℝ (phase_space_pair n)) (b' : Module.Basis (n ⊕ n) ℚ (rational_pair_type n)),
    (∀ i, cast_rat_to_real_pair (b' i) = b i) ∧ ∀ a ∈ integer_lattice_subgroup n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [cast_rat_to_real_pair, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := lattice_membership_integer_components.1 ha
    rcases i with i | i <;> simp

theorem real_span_induction {p : phase_space_pair n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y →
    p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • cast_rat_to_real_pair a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := exists_integer_basis_compatible (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem rat_linear_map_extends_compatibly (φ : rational_pair_type n →ₗ[ℚ] rational_pair_type n') :
    ∃ φ' : phase_space_pair n →ₗ[ℝ] phase_space_pair n', (∀ a, φ' (cast_rat_to_real_pair a) = cast_rat_to_real_pair (φ a)) ∧
    ∀ l x, lift_rat_linear_map l (φ' x) = φ (lift_rat_linear_map l x) := by
  obtain ⟨b, b', e, -⟩ := exists_integer_basis_compatible (n := n)
  have k : ∀ a, b.constr ℝ (fun i => cast_rat_to_real_pair (φ (b' i))) (cast_rat_to_real_pair a) = cast_rat_to_real_pair
    (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => cast_rat_to_real_pair (φ (b' i))).restrictScalars ℚ).comp real_to_rational_linear_map)
    (f₂ := real_to_rational_linear_map.comp φ) fun i => by
      change b.constr ℝ _ (cast_rat_to_real_pair (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => real_span_induction (by simp) (fun x y p q => by
    simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, lift_rat_linear_map_smul_embed, lift_rat_linear_map_smul_embed, map_smul]

end

structure polarization_data_gaussian_sum_identities (Ω : Matrix n n ℂ) (P : phase_space_pair n ≃ₗ[ℝ] (n →
    ℂ)) (J : phase_space_pair n →ₗ[ℝ] phase_space_pair n)
    (j : (ℝ →ₗ[ℚ] ℚ) → rational_pair_type n →ₗ[ℚ] rational_pair_type n) : Prop where
  p : ∀ a, P a = shifted_momentum Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = lift_rat_linear_map l (J (cast_rat_to_real_pair a))
  adj : ∀ a b, symplectic_form_gaussian_sum_identities (J a) b = symplectic_form_gaussian_sum_identities (J b) a
  pos : ∀ a ≠ 0, 0 < symplectic_form_gaussian_sum_identities (J a) a

theorem exists_polarization_data_gaussian_sum_identities (h : valid_kahler_potential Ω) :
    ∃ P J j, polarization_data_gaussian_sum_identities Ω P J j := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨J, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, h_main_implication⟩ := exists_complex_structure_J_gaussian_sum_identities h
  rw [← hP] at aeval_ring_hom_transcendence_composite_result
  let J' : phase_space_pair n →ₗ[ℝ] phase_space_pair n :=
    ⟨⟨J, fun a b => P.injective (by simp only [aeval_ring_hom_transcendence_composite_result, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [aeval_ring_hom_transcendence_composite_result, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l =>
    lift_rat_linear_map l ∘ₗ J'.restrictScalars ℚ ∘ₗ real_to_rational_linear_map, congrFun hP, aeval_ring_hom_transcendence_composite_result,
    fun _ _ => rfl, fun a b => (j_cusp_form_discriminant_decay a b).2, h_main_implication⟩

variable {P : phase_space_pair n ≃ₗ[ℝ] (n → ℂ)} {J : phase_space_pair n →ₗ[ℝ] phase_space_pair n} {j : (ℝ →ₗ[ℚ] ℚ) →
    rational_pair_type n →ₗ[ℚ] rational_pair_type n}
  {P' : phase_space_pair n' ≃ₗ[ℝ] (n' → ℂ)} {J' : phase_space_pair n' →ₗ[ℝ] phase_space_pair n'} {j' : (ℝ →ₗ[ℚ] ℚ) →
    rational_pair_type n' →ₗ[ℚ] rational_pair_type n'}

theorem polarization_data_gaussian_sum_identities.polarization_data_equiv_iff (h : polarization_data_gaussian_sum_identities Ω P J j)
    (h' : polarization_data_gaussian_sum_identities Ω' P' J' j') {φ : rational_pair_type n →ₗ[ℚ] rational_pair_type n'} :
    is_linear_period_map Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := rat_linear_map_extends_compatibly φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := real_span_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := real_span_induction (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (lift_rat_linear_map_injective fun l => by rw [q, ← h.j, k, h'.j, p])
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

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end
