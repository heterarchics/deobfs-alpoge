import Proofs.kronecker_submatrix_hom
import Proofs.integer_matrix_props

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series Topology
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_bound_via_real_span {κ : Type} (t : κ → ℝ) {O : Set (κ → ℝ)} (h : O ∈ 𝓝 t) : ∃ φ : ℝ →ₗ[ℚ] ℚ, (fun k => (φ (t k) : ℝ)) ∈ O := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let F : (Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) → κ → ℝ := fun c k => (B.repr (t k)).sum fun j q => q • c j
  have c : Continuous F := continuous_pi fun k => continuous_finset_sum _ fun j _ => by fun_prop
  have e : F B = t := funext fun k => B.linearCombination_repr (t k)
  obtain ⟨q, a⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (c.continuousAt.preimage_mem_nhds (e ▸ h))
  refine ⟨B.constr ℚ q, ?_⟩
  convert a using 2 with k
  simp [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
omit [DecidableEq ι] in
theorem positive_definite_is_open {H : Matrix ι ι ℝ} (h : H.PosDef) : ∀ᶠ A in 𝓝 H, Aᵀ = A → A.PosDef := by
  have := (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := H)
    (P := fun A x => 0 < x ⬝ᵥ A *ᵥ x) fun x hx => (continuous_const.continuousAt.eventually_lt
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousAt
      (by simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))
  refine this.mono fun A a s => PosDef.of_dotProduct_mulVec_pos s fun x n => ?_
  have p := norm_pos_iff.2 n
  have := a (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
theorem scaled_y0 {g : ℕ} {X : matrix_over g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ symm_implies g, cast_to_complex τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have g_inverse_lipschitz : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : triplet_structure g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at g_inverse_lipschitz; exact congrFun (congrFun g_inverse_lipschitz k) l
  rw [cast_to_complex, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp

def matrix_conjugation_alg_hom {R a b : Type} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (Q : Matrix a b R)
    (Q' : Matrix b a R) (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) : Matrix a a R →ₐ[R] Matrix b b R :=
  AlgHom.ofLinearMap
    { toFun x := Q' * x * Q
      map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (by change Q' * (1 : Matrix a a R) * Q = 1; rw [Matrix.mul_one, h2]) fun x y => by
      change Q' * (x * y) * Q = Q' * x * Q * (Q' * y * Q)
      rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
abbrev mod_p_map {a b : Type} (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) : Matrix a b R := A.map Rat.cast
theorem rat_matrix_det_mul {a b c : Type} [Fintype b] (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) (B : Matrix b c ℚ) :
    mod_p_map R (A * B) = mod_p_map R A * mod_p_map R B := Matrix.map_mul (f := Rat.castHom R)
theorem rat_matrix_det_one {a : Type} [DecidableEq a] (R : Type) [Field R] [CharZero R] : mod_p_map R (1 : Matrix a a ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem matrix_rat_cast_id {a b : Type} (A : Matrix a b ℚ) : mod_p_map ℚ A = A := rfl
structure lie_algebra_map_structure (S : Matrix ι ι ℚ) (G : ℕ) where
  Ψ : ∀ (R : Type) [Field R] [CharZero R], Matrix ι ι R →ₐ[R] matrix_over G R
  map : ∀ (R : Type) [Field R] [CharZero R] x, mod_p_map R (Ψ ℚ x) = Ψ R (mod_p_map R x)
  inj : ∀ (R : Type) [Field R] [CharZero R], Function.Injective (Ψ R)
  sp : ∀ x, xᵀ * S + S * x = 0 → anti_commutes_with_J (Ψ ℚ x)
  pos : ∀ x, (-(mod_p_map ℝ S * x)).PosDef → (-(J (Fin G) ℝ * Ψ ℝ x)).PosDef
theorem predicate_from_rational {K : Type} [Field K] [CharZero K] {P : Matrix ι ι K → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (h : ∀ (c : K) x, P (c • mod_p_map K x)) (x : Matrix ι ι K) : P x :=
  Matrix.induction_on' x (by simpa using h 0 0) add fun i j c => by
    convert h c (single i j 1); ext a b; simp [single_apply, apply_ite (Rat.cast : ℚ → K)]
theorem is_integer_matrix_integer_matrix_properties.lift_zero_mem {a b K : Type} [Field K] [CharZero K] {x : Matrix a b ℚ} (h : is_integer_matrix_integer_matrix_properties x) (Γ : Subring K) (i : a) (j : b) :
    mod_p_map K x i j ∈ Γ := by
  obtain ⟨n, e⟩ := h i j
  change ((x i j : ℚ) : K) ∈ Γ
  rw [← e, eq_intCast, Rat.cast_intCast]; exact intCast_mem Γ n
theorem pair_shift (S S' : Matrix ι ι ℚ) (z : is_integer_matrix_integer_matrix_properties S) (h : Sᵀ = -S) (hi : S' * S = 1) : ∃ E : lie_algebra_map_structure S (4 * Fintype.card ι),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K), ∀ x ∈ Γ.matrix, mod_p_map K S * x * mod_p_map K S' ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  obtain ⟨G, Q, Q', q_bracket_bound, pm_identity, ev_negation_identity, -, -, -, -, -, -, T, T', u, v, ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩, field_extension_rational_function_closure⟩ := mvpoly_vanishes_on_torus S S' z h hi
  obtain rfl : G = 4 * Fintype.card ι := by
    have t1 := trace_mul_comm Q Q'
    rw [q_bracket_bound, pm_identity, trace_one, trace_one, Nat.cast_inj] at t1
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1
    omega
  have r1 : ∀ (R : Type) [Field R] [CharZero R], mod_p_map R Q * mod_p_map R Q' = 1 := fun R _ _ => by rw [← rat_matrix_det_mul, q_bracket_bound, rat_matrix_det_one]
  let e := Equiv.refl (ι × eight_dim_index)
  have j : ∀ (R : Type) [Field R] [CharZero R] x, J _ R * (mod_p_map R Q' * evaluate_group_homomorphism_at_point e R x * mod_p_map R Q) =
      (mod_p_map R Q)ᵀ * evaluate_group_homomorphism_at_point e R (mod_p_map R S * x) * mod_p_map R Q := fun R _ _ x => by
    rw [← Matrix.map_J _ (Rat.castHom R), ← ev_negation_identity, map_mul, ← alg_hom_kronecker_submatrix_map_commutes e _ Rat.cast_zero]
    change mod_p_map R (Qᵀ * evaluate_group_homomorphism_at_point e ℚ S * Q) * _ = _
    rw [rat_matrix_det_mul, rat_matrix_det_mul, Matrix.mul_assoc _ (mod_p_map R Q), ← Matrix.mul_assoc (mod_p_map R Q), ← Matrix.mul_assoc (mod_p_map R Q), r1,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]; rfl
  refine ⟨⟨fun R _ _ => (matrix_conjugation_alg_hom (mod_p_map R Q) (mod_p_map R Q') (r1 R) (by rw [← rat_matrix_det_mul, pm_identity, rat_matrix_det_one])).comp (evaluate_group_homomorphism_at_point e R), fun R _ _ x => ?_,
    fun R _ _ x y a => alg_hom_kronecker_submatrix_injective e (fun _ => .inl 0) ?_, fun x a => ?_, fun x a => ?_⟩, fun K _ _ Γ x a b => ?_⟩
  · change mod_p_map R (Q' * evaluate_group_homomorphism_at_point e ℚ x * Q) = mod_p_map R Q' * evaluate_group_homomorphism_at_point e R (mod_p_map R x) * mod_p_map R Q
    rw [rat_matrix_det_mul, rat_matrix_det_mul, ← alg_hom_kronecker_submatrix_map_commutes e _ Rat.cast_zero]
  · have := congrArg (mod_p_map R Q * · * mod_p_map R Q') (show mod_p_map R Q' * evaluate_group_homomorphism_at_point e R x * mod_p_map R Q = mod_p_map R Q' * evaluate_group_homomorphism_at_point e R y * mod_p_map R Q from a)
    simpa only [← Matrix.mul_assoc, r1, Matrix.one_mul, Matrix.mul_assoc _ (mod_p_map R Q), Matrix.mul_one] using this
  · change (mod_p_map ℚ Q' * evaluate_group_homomorphism_at_point e ℚ x * mod_p_map ℚ Q)ᵀ * _ + _ * (mod_p_map ℚ Q' * evaluate_group_homomorphism_at_point e ℚ x * mod_p_map ℚ Q) = 0
    have : (S * x)ᵀ = S * x := by rw [transpose_mul, h, mul_neg, neg_eq_of_add_eq_zero_right a]
    rw [add_eq_zero_iff_neg_eq, ← mul_neg, ← J_transpose, ← transpose_mul, j, transpose_mul, transpose_mul, alg_hom_kronecker_submatrix_transpose, matrix_rat_cast_id S, this,
      transpose_transpose, Matrix.mul_assoc]
  · change (-(_ * (mod_p_map ℝ Q' * evaluate_group_homomorphism_at_point e ℝ x * mod_p_map ℝ Q))).PosDef
    rw [j, ← Matrix.neg_mul, ← Matrix.mul_neg, ← map_neg]
    exact (alg_hom_kronecker_submatrix_pos_def e a).conjTranspose_mul_mul_same (Function.LeftInverse.injective (g := (mod_p_map ℝ Q').mulVec) fun v =>
      (mulVec_mulVec v _ (mod_p_map ℝ Q)).trans (by rw [← rat_matrix_det_mul, pm_identity, rat_matrix_det_one, one_mulVec]))
  · have : mod_p_map K Q' * evaluate_group_homomorphism_at_point e K x * mod_p_map K Q = mod_p_map K T' * ((mod_p_map K S * x * mod_p_map K S') ⊗ₖ mod_p_map K u + x ⊗ₖ mod_p_map K v) * mod_p_map K T := by
      clear a b
      induction x using predicate_from_rational with
      | add x y p q =>
        rw [map_add, Matrix.mul_add, Matrix.add_mul, p, q, ← Matrix.add_mul, ← Matrix.mul_add, mul_add, add_mul, add_kronecker,
          add_kronecker, add_add_add_comm]
      | h c x =>
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, ← smul_add]
        rw [← alg_hom_kronecker_submatrix_map_commutes e _ Rat.cast_zero, ← rat_matrix_det_mul, ← rat_matrix_det_mul, show Q' * evaluate_group_homomorphism_at_point e ℚ x * Q = _ from field_extension_rational_function_closure x, rat_matrix_det_mul, rat_matrix_det_mul, ← rat_matrix_det_mul K S,
          ← rat_matrix_det_mul K (S * x)]
        congr 3; ext; simp
    change mod_p_map K Q' * evaluate_group_homomorphism_at_point e K x * mod_p_map K Q ∈ _
    rw [this]
    exact fun i j => Γ.sum_mem fun k _ => Γ.mul_mem (Γ.sum_mem fun l _ => Γ.mul_mem (total_scale.lift_zero_mem Γ _ _) (Γ.add_mem
      (Γ.mul_mem (b _ _) (power_p_minus_one_in_closure.lift_zero_mem Γ _ _)) (Γ.mul_mem (a _ _) (four_vector_interleave.lift_zero_mem Γ _ _)))) (integer_matrix_one.lift_zero_mem Γ _ _)

end almost_complex_lattice_automorphic.integer_matrix_properties
