import Proofs.height_extension_invariance
import Proofs.symplectic_lattice_pairing

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι]
    {M : intermediate_field_Q_galois_automorphisms_alg_closure}
  [NumberField M] {E : ℚ → alg_closure_Q} {θ : rational_pair_type n →
    alg_closure_Q} {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)}
  {θ' : rational_pair_type n' → alg_closure_Q} {Φ' : field_fixing_subgroup M →* AddMonoid.End
    (rational_pair_type n' ⧸ integer_lattice_subgroup n')} {e : alg_closure_Q →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → rational_pair_type n →ₗ[ℚ] rational_pair_type n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem map_smul_linear (k : ℕ) (a : rational_pair_type n) :
    cast_rat_to_real_pair (k • a) = (k : ℝ) • cast_rat_to_real_pair a := by ext <;> simp [cast_rat_to_real_pair]

omit [DecidableEq n'] [Fintype n'] in
theorem linear_map_extends_to_continuous (φ : rational_pair_type n →ₗ[ℚ] rational_pair_type n') :
    ∃ T : phase_space_pair n →L[ℝ] phase_space_pair n', ∀ a, T (cast_rat_to_real_pair a) = cast_rat_to_real_pair (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => cast_rat_to_real_pair (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' cast_rat_to_real_pair embedding_additive_gaussian_sum_identities).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' cast_rat_to_real_pair embedding_additive_gaussian_sum_identities).toRatLinearMap.comp φ) fun i => by
      have : cast_rat_to_real_pair (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [cast_rat_to_real_pair, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (cast_rat_to_real_pair (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem integral_invariance_under_double_lattice (h : valid_kahler_potential Ω) (l : (n → ℤ) × (n → ℤ)) :
    gauss_kernel_twist 1 ((2 : ℝ) • cast_integer_to_real_pair l) (gauss_sum_shifted Ω) = gauss_sum_shifted Ω := by
  have := h.theta_shift_sign ((2 : ℤ) • l)
  rw [lattice_map_smul_gaussian_sum_identities, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem integral_invariance_under_even_lattice (h : valid_kahler_potential Ω) {u l : rational_pair_type n}
    (hu : 2 • u ∈ integer_lattice_subgroup n) (hl : l ∈ integer_lattice_subgroup n) :
    gauss_kernel_twist 1 (cast_rat_to_real_pair (2 • l)) (gauss_kernel_twist 1 (cast_rat_to_real_pair u) (gauss_sum_shifted Ω)) =
      gauss_kernel_twist 1 (cast_rat_to_real_pair u) (gauss_sum_shifted Ω) := by
  obtain ⟨z, hz⟩ := bilinear_form_on_integer_set_is_integer hu hl
  obtain ⟨x, hx⟩ := lattice_membership_via_embedding.1 hl
  have := gaussian_integral_composition 1 (cast_rat_to_real_pair u) (cast_rat_to_real_pair (2 • l)) (gauss_sum_shifted Ω)
  rw [map_smul_linear 2 l, hx, Nat.cast_ofNat,
    integral_invariance_under_double_lattice h] at this
  rw [gaussian_integral_composition, map_smul_linear 2 l, hx, Nat.cast_ofNat, this,
    add_comm, bilinear_antisymmetric (cast_rat_to_real_pair u)]
  congr 1
  refine periodic_mod_two z ?_
  rw [← hx, bilinear_smul_left, bilinear_antisymmetric, ← Rat.cast_intCast (α := ℂ), ← hz,
    ← Complex.ofReal_ratCast,
    ← embedding_preserves_pairing, map_smul_linear, bilinear_smul_left]
  push_cast
  ring

theorem product_integral_transfer (h : is_compatible_lattice_family Ω Ω' φ N) (sym_implies : valid_kahler_potential Ω)
    (h_is_symm : valid_kahler_potential Ω') : ∃ T : ι → phase_space_pair n → phase_space_pair n',
    (∀ i a, T i (cast_rat_to_real_pair a) = cast_rat_to_real_pair (φ i a)) ∧ ∀ u : ι → rational_pair_type n',
      (∀ i, 2 • u i ∈ integer_lattice_subgroup n') →
      oscillatory_integrand_class Ω 1 (fun a => ∏ i, gauss_kernel_twist 1 (cast_rat_to_real_pair (u i)) (gauss_sum_shifted Ω')
        (T i a)) ∧ ∀ l, gauss_kernel_twist 1 (((2 * N : ℕ) : ℝ) • cast_integer_to_real_pair l)
        (fun a => ∏ i, gauss_kernel_twist 1 (cast_rat_to_real_pair (u i)) (gauss_sum_shifted Ω') (T i a)) = fun a => ∏ i,
          gauss_kernel_twist 1 (cast_rat_to_real_pair (u i)) (gauss_sum_shifted Ω') (T i a) := by
  choose T hT using fun i => linear_map_extends_to_continuous (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, symplectic_form_gaussian_sum_identities (T i x) (T i y) = symplectic_form_gaussian_sum_identities x y :=
    fun x y => embedding_dense_range_gaussian_sum_identities.induction_on₂
    (p := fun x y => ∑ i, symplectic_form_gaussian_sum_identities (T i x) (T i y) = symplectic_form_gaussian_sum_identities x y)
    (isClosed_eq (by unfold symplectic_form_gaussian_sum_identities; fun_prop) (by
      unfold symplectic_form_gaussian_sum_identities; fun_prop)) (fun a b => by
      simp only [hT, embedding_preserves_pairing]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨oscillatory_integrand_class.finprod_2 sym_implies (l := fun _ => 1) (fun _ =>
    h_is_symm)
    (fun _ => h_is_symm.theta_analytic_one.gauss_kernel_twist h_is_symm _) (fun i =>
      (T i).toLinearMap) A (fun i x => embedding_dense_range_gaussian_sum_identities.induction_on
      (p := fun x => shifted_momentum Ω' (T i x) = A i *ᵥ shifted_momentum Ω x) x
      (isClosed_eq (by unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop) (by
        unfold shifted_momentum embed_real_to_complex_gaussian_sum_identities; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := surjectivity_onto_positive_definite (embedding_satisfies_condition l)
  have period_matrix_col0 := lattice_membership_via_embedding.2 ⟨l, hw⟩
  rw [gauss_kernel_twist, ← s, ← hw, ← map_smul_linear, Complex.ofReal_sum,
    Finset.mul_sum,
    show ∀ f : ι → ℂ, complex_exponential_factor (∑ i, f i) = ∏ i, complex_exponential_factor (f i) from fun f => by
      rw [complex_exponential_factor, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (integral_invariance_under_even_lattice h_is_symm (hu i) (h.den i w period_matrix_col0)) _

noncomputable def eval_theta_product (E : ℚ → alg_closure_Q) (θ : rational_pair_type n →
    alg_closure_Q) (b a : rational_pair_type n) : alg_closure_Q := E (rational_symplectic_form b a) * θ (a + b)

omit [DecidableEq n] in
theorem gauss_sum_identity_gaussian_sum_identities (k : embedding_compatibility_gaussian_sum_identities e Ω c E θ) (b a : rational_pair_type n) :
    gauss_kernel_twist 1 (cast_rat_to_real_pair b) (gauss_sum_shifted Ω) (cast_rat_to_real_pair a) = c * e
      (eval_theta_product E θ b a) := by
  rw [gauss_kernel_twist, ← embedding_additive_gaussian_sum_identities, k.coefficient_true_branch, eval_theta_product, map_mul, k.ex,
    embedding_preserves_pairing, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

theorem gauss_sum_scaled_identity (k : embedding_compatibility_gaussian_sum_identities e Ω c E θ) (a : rational_pair_type n)
    (b : pair_of_fin_functions n 2) :
    gauss_sum_eval_scaled 2 Ω (cast_rat_to_real_pair ((2 : ℚ)⁻¹ • a)) b = c * e (eval_theta_product E θ
      (scale_lattice_point_rat b) a) := by
  rw [gauss_sum_eval_scaled, ← map_smul_linear, ← map_basis_element,
    gauss_sum_identity_gaussian_sum_identities k, two_nsmul, ← add_smul]
  norm_num

theorem gauss_sum_nonvanishing_gaussian_sum_identities (k : embedding_compatibility_gaussian_sum_identities e Ω c E θ) (a : rational_pair_type n) :
    ∃ b : pair_of_fin_functions n 2, c * e (eval_theta_product E θ (scale_lattice_point_rat b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.even_degree_nonvanishing even_two two_ne_zero _)).imp fun b h =>
    gauss_sum_scaled_identity k a b ▸ h

theorem is_compatible_lattice_family.submatrix_gauss_sum_decomposition (h : is_compatible_lattice_family Ω Ω' φ N) (sym_implies : valid_kahler_potential Ω)
    (k' : embedding_compatibility_gaussian_sum_identities e Ω' c' E θ') :
    ∃ (y : rational_pair_type n) (u : rational_pair_type n') (d : ℂ), (2 * N) • y ∈ integer_lattice_subgroup n ∧
      2 • u ∈ integer_lattice_subgroup n' ∧
      ∀ a, gauss_sum_shifted Ω (cast_rat_to_real_pair a) = d * e (∑ b : pair_of_fin_functions n (2 * N),
        let x := (2 * N) • scale_lattice_point_rat b
        E (x.1 ⬝ᵥ x.2 + rational_symplectic_form x a + rational_symplectic_form y (a + x)) *
          ∏ i, E (rational_symplectic_form u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := product_integral_transfer h sym_implies k'.sg
  obtain ⟨β, hβ⟩ := gauss_sum_nonvanishing_gaussian_sum_identities k' 0
  obtain ⟨s1, s2⟩ :=
    t2 (fun _ => scale_lattice_point_rat β) fun i => scalar_mul_mem_sublattice two_ne_zero _
  have v : ∀ a, ∏ i, gauss_kernel_twist 1 (cast_rat_to_real_pair (scale_lattice_point_rat β)) (gauss_sum_shifted Ω')
    (T i (cast_rat_to_real_pair a)) =
      c' ^ Fintype.card ι * e (∏ i, eval_theta_product E θ' (scale_lattice_point_rat β) (φ i a)) :=
        fun a => by
    simp only [t1, gauss_sum_identity_gaussian_sum_identities k', Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, map_prod]
  generalize hF :
    (fun a => ∏ i, gauss_kernel_twist 1 (cast_rat_to_real_pair (scale_lattice_point_rat β)) (gauss_sum_shifted Ω') (T i a)) =
    F at s1 s2
  replace v : ∀ a, F (cast_rat_to_real_pair a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using twisted_sum_is_scalar_times_transformed sym_implies (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (sum_twisted_cosets_equals_cardinality (m := 2 * N) (F := F)) (cast_rat_to_real_pair 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-scale_lattice_point_rat b, scale_lattice_point_rat β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (scalar_mul_mem_sublattice N2
      b), scalar_mul_mem_sublattice two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (cast_rat_to_real_pair (a - scale_lattice_point_rat b))
  rw [Pi.smul_apply, gauss_kernel_twist, ← map_basis_element, ← embedding_additive_gaussian_sum_identities,
    sub_add_cancel, embedding_preserves_pairing, smul_eq_mul, twisted_sum_over_cosets,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (complex_exp_never_zero _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : cast_integer_to_real_pair (pair_nat_to_int_cast x) = cast_rat_to_real_pair ((2 * N) • scale_lattice_point_rat x) := by
    rw [map_smul_linear, map_basis_element,
      canonical_rep_formula, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((pair_nat_to_int_cast x).1 ⬝ᵥ (pair_nat_to_int_cast x).2 : ℤ) : ℂ) =
      (((2 * N) • scale_lattice_point_rat x).1 ⬝ᵥ ((2 * N) • scale_lattice_point_rat x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • scale_lattice_point_rat x = (fun i => (x.1 i : ℚ), fun i =>
      (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [pair_nat_to_int_cast, dotProduct]
  simp only [Pi.smul_apply, twisted_translation_def, gauss_kernel_twist, smul_eq_mul, e₁, e₂,
    ← map_basis_element, ← embedding_additive_gaussian_sum_identities, embedding_preserves_pairing, v]
  generalize (2 * N) • scale_lattice_point_rat x = w, scale_lattice_point_rat b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, mul_left_comm (c' ^ _), ← mul_assoc (complex_exponential_factor _) (complex_exponential_factor _),
      ← is_additive_to_multiplicative]
  congr 2
  simp only [rational_symplectic_form, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, neg_dotProduct,
      dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.algebraic_height_bounds_2
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField M] {e : algebraic_closure_Q_algebraic_height_bounds_4 →+* ℂ} {ε : ℚ →
    algebraic_closure_Q_algebraic_height_bounds_4}
section
variable (q : n ≃ n')

def restrict_pair (a : phase_space_pair n') : phase_space_pair n := (a.1 ∘ q, a.2 ∘ q)

def restrict_linear_map : rational_pair_type n' →ₗ[ℚ] rational_pair_type n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem restrict_pair_section (a : phase_space_pair n) : restrict_pair q (restrict_pair q.symm a) = a := by
  ext <;> simp [restrict_pair]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem restrict_linear_map_section (a : rational_pair_type n) :
    restrict_linear_map q (restrict_linear_map q.symm a) = a := by ext <;> simp [restrict_linear_map]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem restrict_preserves_lattice {a : rational_pair_type n'} (h : a ∈ integer_lattice_subgroup n') :
    restrict_linear_map q a ∈ integer_lattice_subgroup n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem restrict_preserves_inner_product (a b : phase_space_pair n') :
    symplectic_form_gaussian_sum_identities (restrict_pair q a) (restrict_pair q b) = symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities, restrict_pair, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem restrict_preserves_bilinear_form (a b : rational_pair_type n') :
    rational_symplectic_form (restrict_linear_map q a) (restrict_linear_map q b) = rational_symplectic_form a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q)
    (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_matvec_commutes (Ω : Matrix n' n' ℂ) (x : n' → ℂ) :
    Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_quadratic_form_commutes (Ω : Matrix n' n' ℂ) (a : phase_space_pair n') :
    shifted_momentum (Ω.submatrix q q) (restrict_pair q a) = shifted_momentum Ω a ∘ q :=
  congrArg (· + embed_real_to_complex_gaussian_sum_identities a.2 ∘ q) (submatrix_matvec_commutes q Ω (embed_real_to_complex_gaussian_sum_identities a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_dot_product_invariant (Ω : Matrix n' n' ℂ) (a : phase_space_pair n') :
    embed_real_to_complex_gaussian_sum_identities (restrict_pair q a).1 ⬝ᵥ shifted_momentum (Ω.submatrix q q)
      (restrict_pair q a) = embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a := by
  rw [submatrix_quadratic_form_commutes]
  exact comp_equiv_dotProduct_comp_equiv (embed_real_to_complex_gaussian_sum_identities a.1) (shifted_momentum Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_gauss_sum_invariant (Ω : Matrix n' n' ℂ) (a : phase_space_pair n') :
    gauss_sum_shifted (Ω.submatrix q q) (restrict_pair q a) = gauss_sum_shifted Ω a := by
  rw [gauss_sum_shifted, gauss_sum_shifted, submatrix_dot_product_invariant, submatrix_quadratic_form_commutes]
  congr 1
  unfold gauss_sum_theta
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg complex_exponential_factor ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (shifted_momentum Ω a ∘ q)) (submatrix_matvec_commutes q Ω fun i => (l i : ℂ))

theorem submatrix_preserves_property_gaussian_sum_identities_2 (h : valid_kahler_potential Ω') : valid_kahler_potential (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem submatrix_preserves_property_gaussian_sum_identities_3 {F : phase_space_pair n' →
    ℂ} (h : is_compatible_with_lattice Ω' (integer_lattice_subgroup n') F) :
    is_compatible_with_lattice (Ω'.submatrix q q) (integer_lattice_subgroup n) fun a => F (restrict_pair q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = restrict_pair q x := ⟨_, (restrict_pair_section q a).symm⟩
    have := restrict_pair_section q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, submatrix_dot_product_invariant, f2]
    rw [submatrix_quadratic_form_commutes]
    congr 2
    funext i
    simp
  · refine (s _ (restrict_preserves_lattice q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (restrict_pair q.symm a)
    simp only [gauss_kernel_twist, Pi.smul_apply] at this ⊢
    rw [← this, ← restrict_preserves_inner_product q.symm]
    rfl

end

theorem ring_aut_extension_via_linear_map (h : valid_kahler_potential Ω) (σ : RingAut ℂ) :
    ∃ Ω' F, valid_kahler_potential Ω' ∧ is_compatible_with_lattice Ω' (integer_lattice_subgroup n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : rational_pair_type n →ₗ[ℚ] rational_pair_type n, (∀ l ∈ integer_lattice_subgroup n, U l ∈ integer_lattice_subgroup n) ∧ ∀ a,
      N • a ∈ integer_lattice_subgroup n →
      σ (gauss_sum_shifted Ω (cast_rat_to_real_pair a)) = F (cast_rat_to_real_pair (U a)) ∧
        ∀ b, N • b ∈ integer_lattice_subgroup n →
          σ (complex_exponential_factor (rational_symplectic_form a b : ℚ)) = complex_exponential_factor (rational_symplectic_form (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ :=
    galois_equivariance_lattice.rational_lattice_map_existence (submatrix_preserves_property_gaussian_sum_identities_2 q.symm h) σ
  refine ⟨_, _, submatrix_preserves_property_gaussian_sum_identities_2 q s, submatrix_preserves_property_gaussian_sum_identities_3 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, primrec_snd_unpair⟩ := k N hN
  have m : ∀ a, N • a ∈ integer_lattice_subgroup n → N • restrict_linear_map q.symm a ∈ integer_lattice_subgroup _ :=
    fun a ha => by
    rw [← map_nsmul]
    exact restrict_preserves_lattice _ ha
  refine ⟨restrict_linear_map q ∘ₗ U ∘ₗ restrict_linear_map q.symm, fun l hl =>
    restrict_preserves_lattice _ (u1 _ (restrict_preserves_lattice _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← submatrix_gauss_sum_invariant q.symm]
    refine (primrec_snd_unpair _ (m a ha)).1.trans (congrArg F ?_)
    exact (restrict_pair_section q.symm _).symm
  · rw [← restrict_preserves_bilinear_form q.symm, (primrec_snd_unpair _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, restrict_preserves_bilinear_form]

theorem fixed_point_property_under_torsion {c : ℂ} {θ : rational_pair_type n →
    algebraic_closure_Q_algebraic_height_bounds_4} {Φ : field_fixing_subgroup M →* AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)}
    (h : embedding_compatibility_gaussian_sum_identities e Ω c ε θ) (k : weak_adelic_structure ε θ Φ)
    (u : ∃ m, ∀ g : field_fixing_subgroup M, near_identity_exists m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    full_adelic_structure ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (gauss_sum_nonvanishing_gaussian_sum_identities h 0).choose_spec
  refine ⟨fun r hr => weil_representation_structure.map_of_injective_2 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.coefficient_true_branch] using theta_function_satisfies_condition h.sg (r := r) (by
      omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable algebraic_closure_Q_algebraic_height_bounds_4 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_algebraic_height_bounds_4 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ algebraic_closure_Q_algebraic_height_bounds_4).trans (by simp))
  obtain ⟨σ, hσ⟩ := complex_automorphism_extending_embedding_v2 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, parametric_hypotheses_imply_cardinality_bound⟩ := ring_aut_extension_via_linear_map h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q =>
    ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (parametric_hypotheses_imply_cardinality_bound N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.coefficient_true_branch, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end
