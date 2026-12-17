import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Proofs.lattice_gaussian_sum_bounds
import Proofs.theta_function_identities_2

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (pair_of_fin_functions (Fin g) r → ℂ)}

theorem monoid_action_preserves_cone.multiset_nil : monoid_action_preserves_cone (1 : End ℂ (pair_of_fin_functions (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem monoid_action_preserves_cone.mul (h : monoid_action_preserves_cone M) (h' : monoid_action_preserves_cone M') :
    monoid_action_preserves_cone (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem monoid_action_preserves_cone.cone_property_norm_preserving (z : r ≠ 0) (h : monoid_action_preserves_cone M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem monoid_action_preserves_cone.cone_property_nonvanishing (h : monoid_action_preserves_cone M) {y}
    (k : quadradic_density_property (M y · ≠ 0)) : quadradic_density_property (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem cone_set_finite_bound (z : r ≠ 0) :
    {M : End ℂ (pair_of_fin_functions (Fin g) r → ℂ) | monoid_action_preserves_cone M}.Finite ∧
    {M : End ℂ (pair_of_fin_functions (Fin g) r → ℂ) | monoid_action_preserves_cone M}.ncard ≤
      (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (pair_of_fin_functions (Fin g) r → pair_of_fin_functions (Fin g) r × Fin (2 * r ^ 2)) →
    End ℂ (pair_of_fin_functions (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (pair_of_fin_functions (Fin g) r → ℂ) | monoid_action_preserves_cone M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem monoid_action_preserves_cone.cone_property_has_left_inverse (z : r ≠ 0) (h : monoid_action_preserves_cone M) :
    ∃ M', monoid_action_preserves_cone M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, monoid_action_preserves_cone (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ monoid_action_preserves_cone.multiset_nil
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (cone_set_finite_bound z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).cone_property_norm_preserving z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem lattice_injection (z : r ≠ 0) {b b' : pair_of_fin_functions (Fin g) r}
    (h : scale_lattice_point_rat b' - scale_lattice_point_rat b ∈ integer_lattice_subgroup (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := mem_iff_pair_decomposition.1 h
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem scaled_embedding_in_lattice (b : pair_of_fin_functions (Fin g) r) (z : r ≠ 0) :
    r • scale_lattice_point_rat b ∈ integer_lattice_subgroup (Fin g) := by
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine mem_iff_pair_decomposition.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [integer_pair_to_rational_pair, scale_lattice_point_rat] <;> field_simp

theorem root_of_unity_power_cone_integer_matrix (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) :
    complex_exponential_factor q ^ (2 * m) = 1 := by
  rw [← complex_exp_even_integer k, complex_exponential_factor, complex_exponential_factor, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem cone_transform_theta_relation (d : 2 ∣ r) (z : r ≠ 0) (T : rational_pair_type (Fin g) →
    rational_pair_type (Fin g)) (φ : rational_pair_type (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ integer_lattice_subgroup _ ↔ m • (T a' - T a) ∈ integer_lattice_subgroup _)
      (h₂ : 2 • T 0 ∈ integer_lattice_subgroup _)
    (h₃ : ∀ a, r • a ∈ integer_lattice_subgroup _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, valid_kahler_potential Ω → ∃ (Ω' : _) (c : ℂ), valid_kahler_potential Ω' ∧ c ≠ 0 ∧ ∀ a,
      gauss_sum_shifted Ω' (cast_rat_to_real_pair a) = c * complex_exponential_factor (φ a) * gauss_sum_shifted Ω (cast_rat_to_real_pair (T a))) :
    ∃ M : End ℂ (pair_of_fin_functions (Fin g) r → ℂ), monoid_action_preserves_cone M ∧ ∀ Ω Ω' (c : ℂ),
      valid_kahler_potential Ω →
      (∀ a, gauss_sum_shifted Ω' (cast_rat_to_real_pair a) = c * complex_exponential_factor (φ a) * gauss_sum_shifted Ω (cast_rat_to_real_pair (T a))) →
        cone_gaussian_eval r Ω' = c • M (cone_gaussian_eval r Ω) := by
  have t : ∀ b : pair_of_fin_functions (Fin g) r, r • T (scale_lattice_point_rat b) ∈ integer_lattice_subgroup (Fin g) :=
    fun b => by
    have e1 := (h₁ 0 (scale_lattice_point_rat b) r).1 (by
      rw [sub_zero]; exact scaled_embedding_in_lattice b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ integer_lattice_subgroup (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => decomposition_of_torsion_free z (t b)
  have k : ∀ b b' (m : ℕ), m • (scale_lattice_point_rat b' - scale_lattice_point_rat b) ∈ integer_lattice_subgroup _ ↔
    m • (scale_lattice_point_rat (π b') - scale_lattice_point_rat (π b)) ∈ integer_lattice_subgroup _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (mem_iff_pair_decomposition.2 ⟨_,
        rfl⟩) (mem_iff_pair_decomposition.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => lattice_injection z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : pair_of_fin_functions (Fin g) r → ℚ := fun b =>
    φ (scale_lattice_point_rat b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - rational_symplectic_form (integer_pair_to_rational_pair (l b))
      (scale_lattice_point_rat (π b)))
  let M : End ℂ (pair_of_fin_functions (Fin g) r → ℂ) :=
    LinearMap.pi fun b => complex_exponential_factor (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), valid_kahler_potential Ω →
    (∀ a, gauss_sum_shifted Ω' (cast_rat_to_real_pair a) = c * complex_exponential_factor (φ a) * gauss_sum_shifted Ω (cast_rat_to_real_pair (T a))) →
      cone_gaussian_eval r Ω' = c • M (cone_gaussian_eval r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (cone_gaussian_eval r Ω) b = complex_exponential_factor (ψ b) * cone_gaussian_eval r Ω (π b) := rfl
    rw [Pi.smul_apply, this, cone_gaussian_eval, cone_gaussian_eval, h, hl, embedding_additive_gaussian_sum_identities,
      map_lattice_element, gaussian_shift_formula_gaussian_sum_identities s, ← map_lattice_element, bilinear_form_compatibility_gaussian_sum_identities]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, is_additive_to_multiplicative]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => complex_exponential_factor (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (scaled_embedding_in_lattice b z)
    obtain ⟨v, frame_derivative_formula⟩ :=
      mem_iff_pair_decomposition.1 (scaled_embedding_in_lattice (π b) z)
    have : r * rational_symplectic_form (integer_pair_to_rational_pair (l b)) (scale_lattice_point_rat (π b)) =
      ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * rational_symplectic_form (integer_pair_to_rational_pair (l b)) (scale_lattice_point_rat (π b)) = rational_symplectic_form
        (integer_pair_to_rational_pair (l b)) (r • scale_lattice_point_rat (π b)) := by
        rw [rational_symplectic_form, rational_symplectic_form, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
          dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, frame_derivative_formula]
      simp [rational_symplectic_form, integer_pair_to_rational_pair, dotProduct]
    refine root_of_unity_power_cone_integer_matrix _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r *
      ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem summable_theta_exponent (h : valid_kahler_potential Ω) (z : Fin g → ℂ) :
    Summable fun l : Fin g → ℤ =>
      complex_exponential_factor ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)) := by
  obtain ⟨c, c₀, hc⟩ := posdef_l1_squared_bound h.2
  exact Summable.of_norm_bounded (summable_exp_neg_abs_sum.mul_left _) fun l =>
    gaussian_sum_coefficient_bound_gaussian_sum_identities (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by
      rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := z)
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l

def split_coord_equiv (i : Fin g) : {m : Fin g → ℤ // m i = 0} × ℤ ≃ (Fin g → ℤ) where
  toFun p := p.1.1 + Pi.single i p.2
  invFun l := (⟨l - Pi.single i (l i), by simp⟩, l i)
  left_inv p := by ext <;> simp [p.1.2]
  right_inv l := by simp

theorem symmetric_matrix_single_col (h : Ω.IsSymm) (i : Fin g) (x : Fin g → ℂ) :
    x ⬝ᵥ Ω *ᵥ Pi.single i 1 = (Ω *ᵥ x) i := by
  rw [symmetric_bilinear_form_swap h, single_one_dotProduct]

theorem theta_decomposition (h : valid_kahler_potential Ω) (z : Fin g → ℂ) (i : Fin g) :
    gauss_sum_theta Ω z = ∑' m : {m : Fin g → ℤ // m i = 0},
    complex_exponential_factor ((fun j => (m.1 j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (Ω *ᵥ fun j => (m.1 j : ℂ)) i) (Ω i i) := by
  rw [gauss_sum_theta, ← (split_coord_equiv i).tsum_eq]
  refine ((split_coord_equiv i).summable_iff.2 (summable_theta_exponent h z)).tsum_prod.trans
    (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : (fun j => (split_coord_equiv i (m, k) j : ℂ)) = (fun j =>
    (m.1 j : ℂ)) + (k : ℂ) • Pi.single i 1 := by
    ext j
    by_cases e : j = i <;> simp [split_coord_equiv, e]
  rw [Function.comp_apply, e, jacobiTheta₂_term, complex_exponential_factor, complex_exponential_factor, ← Complex.exp_add]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct,
    symmetric_matrix_single_col h.1, single_one_dotProduct, smul_eq_mul, two_nsmul, Pi.add_apply,
      Pi.smul_apply]
  simp only [mulVec_single_one, col_apply]
  congr 1
  push_cast
  ring

theorem diagonal_entry_transform (s : valid_kahler_potential Ω) (i : Fin g) :
    ∃ (Ω' : _) (c : ℂ), valid_kahler_potential Ω' ∧ ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ ∀ a : phase_space_pair (Fin g),
    gauss_sum_shifted Ω' a = c * gauss_sum_shifted Ω (Function.update a.1 i (a.2 i),
      Function.update a.2 i (-a.1 i)) := by
  obtain ⟨τ, t⟩ : ∃ τ, τ = Ω i i := ⟨_, rfl⟩
  have τ₁ : 0 < τ.im := t ▸ s.2.diag_pos (i := i)
  have τ₀ : τ ≠ 0 := by
    rintro rfl
    simp at τ₁
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℂ, e = Pi.single i 1 := ⟨_, rfl⟩
  have e₁ : ∀ x, x ⬝ᵥ e = x i := fun x => by rw [he, dotProduct_single_one]
  have e₁' : ∀ x, e ⬝ᵥ x = x i := fun x => by rw [he, single_one_dotProduct]
  have e₂ : ∀ x, x ⬝ᵥ Ω *ᵥ e = (Ω *ᵥ x) i := fun x => by rw [he, symmetric_matrix_single_col s.1]
  have e₃ : e i = 1 := by simp [he]
  have e₄ : (Ω *ᵥ e) i = τ := by simp [he, t]
  obtain ⟨W, w⟩ :
    ∃ W, W = Ω - τ⁻¹ • vecMulVec (Ω *ᵥ e - e) (Ω *ᵥ e - e) - (2 : ℂ) • vecMulVec e e := ⟨_, rfl⟩
  have w₁ : ∀ x, W *ᵥ x = Ω *ᵥ x - (((Ω *ᵥ x) i - x i) / τ) • (Ω *ᵥ e - e) - (2 * x i) • e :=
    fun x => by
    rw [w, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
      dotProduct_comm _ x, dotProduct_sub, e₂, e₁, e₁']
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    ring
  have w₂ : W i i = -1 / τ := by
    simp only [w, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply, e₃, e₄, ← t,
      smul_eq_mul]
    field_simp
    ring
  have y : W.IsSymm := by
    rw [IsSymm, w]
    simp only [transpose_sub, transpose_smul, transpose_vecMulVec, s.1.eq]
  have S : valid_kahler_potential W := by
    refine ⟨y, PosDef.of_dotProduct_mulVec_pos (IsHermitian.ext fun j k =>
      congrArg Complex.im (y.apply j k))
      fun x x₀ => ?_⟩
    have q : ∀ (A : Matrix (Fin g) (Fin g) ℂ) x,
      star x ⬝ᵥ A.map Complex.im *ᵥ x = (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ A *ᵥ embed_real_to_complex_gaussian_sum_identities x).im :=
      fun A x => by rw [dot_product_im_of_real_complex, imag_part_omega_map, star_trivial]
    obtain ⟨l, hl⟩ : ∃ l, (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x) i = x i - l * τ :=
      ⟨(x i - (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x) i) / τ, by field_simp; ring⟩
    have c : embed_real_to_complex_gaussian_sum_identities (x + l.re • Pi.single i 1) = embed_real_to_complex_gaussian_sum_identities x + (l.re : ℂ) • e := by
      ext j
      by_cases e : j = i <;> simp [embed_real_to_complex_gaussian_sum_identities, he, e]
    have k : star x ⬝ᵥ W.map Complex.im *ᵥ x = star (x + l.re • Pi.single i 1) ⬝ᵥ Ω.map Complex.im
      *ᵥ
        (x + l.re • Pi.single i 1) + l.im ^ 2 * τ.im := by
      rw [q, q, c, w₁]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct,
        dotProduct_sub, e₁, e₁', e₂, e₄, hl, smul_eq_mul, show embed_real_to_complex_gaussian_sum_identities x i = x i from rfl,
          sub_sub_cancel_left, neg_div,
        mul_div_cancel_right₀ _ τ₀, Pi.add_apply, Pi.smul_apply]
      simp
      ring
    rw [k]
    by_cases b : l.im = 0
    · rw [b, sq, mul_zero, zero_mul, add_zero]
      refine s.2.dotProduct_mulVec_pos fun z => x₀ ?_
      rw [z, torus_map_zero, eq_comm, add_eq_zero_iff_eq_neg] at c
      have : l = l.re := Complex.ext rfl (by simpa using b)
      rw [c, ← this, mulVec_neg, mulVec_smul, Pi.neg_apply, Pi.smul_apply, e₄, smul_eq_mul,
        eq_sub_iff_add_eq,
        neg_add_cancel, eq_comm, Complex.ofReal_eq_zero] at hl
      have := congrFun z i
      simp only [Pi.add_apply, hl, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zero_add,
        Pi.zero_apply] at this
      simpa [this] using z
    · have := s.2.posSemidef.dotProduct_mulVec_nonneg (x + l.re • Pi.single i 1)
      positivity
  have c₀ : (-Complex.I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [τ₀]
  have coefficient_true_branch : ∀ z, gauss_sum_theta W (z - (z i / τ) • (Ω *ᵥ e - e)) =
      (-Complex.I * τ) ^ (1 / 2 : ℂ) * complex_exponential_factor (z i ^ 2 / τ) * gauss_sum_theta Ω z := fun z => by
    rw [theta_decomposition S _ i, theta_decomposition s _ i, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have m₀ : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
    generalize (fun j => (m.1 j : ℂ)) = m at m₀
    rw [w₂, ← t, jacobiTheta₂_functional_equation _ τ, w₁]
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, e₁, e₂, e₃, e₄, m₀, smul_eq_mul,
      two_nsmul,
      Pi.sub_apply, Pi.smul_apply, complex_exponential_factor]
    generalize (-Complex.I * τ) ^ (1 / 2 : ℂ) = c at c₀
    have : ∀ a b d j : ℂ, c * a * (b * (1 / c * d * j)) = a * b * d * j :=
      fun _ _ _ _ => by field_simp
    rw [this, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> field_simp <;> ring
  refine ⟨W, _, S, ?_, c₀, fun a => ?_⟩
  · rw [← norm_pow, ← Complex.cpow_nat_mul, ← t]
    simp
  have p₁ : embed_real_to_complex_gaussian_sum_identities (Function.update a.1 i (a.2 i)) = embed_real_to_complex_gaussian_sum_identities a.1 +
    (embed_real_to_complex_gaussian_sum_identities a.2 i - embed_real_to_complex_gaussian_sum_identities a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [embed_real_to_complex_gaussian_sum_identities, he, e]
  have p₂ : embed_real_to_complex_gaussian_sum_identities (Function.update a.2 i (-a.1 i)) = embed_real_to_complex_gaussian_sum_identities a.2 -
    (embed_real_to_complex_gaussian_sum_identities a.2 i + embed_real_to_complex_gaussian_sum_identities a.1 i) • e := by
    ext j
    by_cases e : j = i <;> simp [embed_real_to_complex_gaussian_sum_identities, he, e]
  simp only [gauss_sum_shifted, shifted_momentum, p₁, p₂]
  generalize embed_real_to_complex_gaussian_sum_identities a.1 = p
  generalize embed_real_to_complex_gaussian_sum_identities a.2 = q
  obtain ⟨z, hz⟩ : ∃ z, z = Ω *ᵥ (p + (q i - p i) • e) + (q - (q i + p i) • e) := ⟨_, rfl⟩
  have z₁ : z i = (Ω *ᵥ p) i - p i + (q i - p i) * τ := by
    simp only [hz, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, e₃, e₄,
      smul_eq_mul]
    ring
  have z₂ : W *ᵥ p + q = z - (z i / τ) • (Ω *ᵥ e - e) := by
    rw [z₁, add_div, mul_div_cancel_right₀ _ τ₀, w₁, hz, mulVec_add, mulVec_smul]
    module
  rw [← hz, z₂, coefficient_true_branch, mul_assoc, mul_left_comm, ← mul_assoc (complex_exponential_factor _), ← is_additive_to_multiplicative]
  congr 3
  simp only [add_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, e₁, e₁', e₂,
    smul_eq_mul, z₁]
  field_simp
  ring

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end
