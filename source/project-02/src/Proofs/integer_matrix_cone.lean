import Mathlib.Data.Rat.Star
import Proofs.cone_monoid_action_bounds

open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def all_integer_coordinates (x : Fin g → ℚ) : Prop := ∀ i, ∃ k : ℤ, x i = k

theorem cone_pair_iff_all_integer {a : rational_pair_type (Fin g)} :
    a ∈ integer_lattice_subgroup (Fin g) ↔ all_integer_coordinates a.1 ∧ all_integer_coordinates a.2 := by
  rw [mem_iff_pair_decomposition]
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨fun i => ⟨l.1 i, rfl⟩, fun i => ⟨l.2 i, rfl⟩⟩
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v frame_derivative_formula using h2
    exact ⟨(u, v), Prod.ext (funext hu) (funext frame_derivative_formula)⟩

theorem integer_matrix_preserves_integer_vector (A : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℚ} (h : all_integer_coordinates x) :
    all_integer_coordinates (A.map Int.cast *ᵥ x) := by
  choose u hu using h
  exact fun i => ⟨∑ j, A i j * u j, by simp [mulVec, dotProduct, hu]⟩

theorem integer_vector_add_closed {x y : Fin g → ℚ} (h : all_integer_coordinates x) (h' : all_integer_coordinates y) :
    all_integer_coordinates (x + y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a + b, by simp [e, e']⟩

theorem integer_vector_sub_closed {x y : Fin g → ℚ} (h : all_integer_coordinates x) (h' : all_integer_coordinates y) :
    all_integer_coordinates (x - y) := fun i => by
  obtain ⟨a, e⟩ := h i
  obtain ⟨b, e'⟩ := h' i
  exact ⟨a - b, by simp [e, e']⟩

theorem integer_matrix_map_commutes_with_mul {R : Type} [CommRing R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    ((A * B).map Int.cast : Matrix _ _ R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem int_matrix_inverse_map_cast {R : Type} [CommRing R] {A B : Matrix (Fin g) (Fin g) ℤ}
    (h : A * B = 1) :
    (A.map Int.cast * B.map Int.cast : Matrix _ _ R) = 1 := by
  rw [← integer_matrix_map_commutes_with_mul, h, Matrix.map_one _ Int.cast_zero Int.cast_one]

theorem int_matrix_mulvec_preserves_predicate {A B : Matrix (Fin g) (Fin g) ℤ} (h : B * A = 1) {x : Fin g →
    ℚ} :
    all_integer_coordinates x ↔ all_integer_coordinates (A.map Int.cast *ᵥ x) := by
  refine ⟨integer_matrix_preserves_integer_vector A, fun k => ?_⟩
  have := integer_matrix_preserves_integer_vector B k
  rwa [mulVec_mulVec, int_matrix_inverse_map_cast h, one_mulVec] at this

theorem map_cast_rational_to_real_commutes_mulvec (A : Matrix (Fin g) (Fin g) ℤ) (x : Fin g → ℚ) :
    embed_real_to_complex_gaussian_sum_identities (fun i => ((A.map Int.cast *ᵥ x : Fin g → ℚ) i : ℝ)) = A.map Int.cast *ᵥ
      embed_real_to_complex_gaussian_sum_identities fun i => x i := by
  funext i; simp [embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]

theorem congruent_quadratic_form_is_positive_definite (s : valid_kahler_potential Ω) {U W : Matrix (Fin g) (Fin g) ℤ}
    (h : W * U = 1) :
    valid_kahler_potential ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, s.1.eq, Matrix.mul_assoc]
  · have e : ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
        (U.map Int.cast : Matrix _ _ ℝ)ᴴ * Ω.map Complex.im * U.map Int.cast := by
      ext i j
      simp [Matrix.mul_apply, Finset.sum_mul]
    rw [e]
    refine s.2.conjTranspose_mul_mul_same fun x y k => ?_
    have := congrArg ((W.map Int.cast : Matrix _ _ ℝ) *ᵥ ·) k
    simpa only [mulVec_mulVec, int_matrix_inverse_map_cast h, one_mulVec] using this

theorem congruence_preserves_complex_quadratic_form {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1) (h' : U * W = 1)
    (z : Fin g → ℂ) :
    gauss_sum_theta ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ((U.map Int.cast)ᵀ *ᵥ z) = gauss_sum_theta Ω
      z := by
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := ⟨(U *ᵥ ·), (W *ᵥ ·),
    fun x => by simp only [mulVec_mulVec, h, one_mulVec],
    fun x => by simp only [mulVec_mulVec, h', one_mulVec]⟩
  unfold gauss_sum_theta
  rw [← e.tsum_eq (fun l : Fin g → ℤ =>
    complex_exponential_factor ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z)))]
  refine tsum_congr fun l => ?_
  have k : (fun i => (e l i : ℂ)) = U.map Int.cast *ᵥ fun i => (l i : ℂ) := by
    funext i; simp [e, mulVec, dotProduct]
  rw [k, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_add,
    dotProduct_mulVec, vecMul_transpose]

theorem congruence_preserves_gauss_sum {U W : Matrix (Fin g) (Fin g) ℤ} (h : W * U = 1)
    (h' : U * W = 1)
    (a : rational_pair_type (Fin g)) : gauss_sum_shifted ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (cast_rat_to_real_pair a) =
      gauss_sum_shifted Ω (cast_rat_to_real_pair (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  have k : shifted_momentum ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) (cast_rat_to_real_pair a) =
    (U.map Int.cast)ᵀ *ᵥ
      shifted_momentum Ω (cast_rat_to_real_pair (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) := by
    simp only [shifted_momentum, cast_rat_to_real_pair, map_cast_rational_to_real_commutes_mulvec]
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← transpose_map (M := U),
      int_matrix_inverse_map_cast h2, one_mulVec]
  unfold gauss_sum_shifted
  rw [k, congruence_preserves_complex_quadratic_form h h', dotProduct_mulVec, vecMul_transpose]
  simp only [cast_rat_to_real_pair, map_cast_rational_to_real_commutes_mulvec]

theorem congruence_preserves_lattice_scaling (d : 2 ∣ r) (z : r ≠ 0) (s : valid_kahler_potential Ω)
    {U : Matrix (Fin g) (Fin g) ℤ} (u : IsUnit U) :
    valid_kahler_potential ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) ∧
      ∃ M, monoid_action_preserves_cone M ∧ cone_gaussian_eval r ((U.map Int.cast)ᵀ * Ω * U.map Int.cast) = M
        (cone_gaussian_eval r Ω) := by
  obtain ⟨W, h', h⟩ := isUnit_iff_exists.1 u
  have h2 : Uᵀ * Wᵀ = 1 := by rw [← transpose_mul, h, transpose_one]
  refine ⟨congruent_quadratic_form_is_positive_definite s h, ?_⟩
  obtain ⟨M, m, k⟩ := cone_transform_theta_relation d z (fun a : rational_pair_type (Fin g) =>
    (U.map Int.cast *ᵥ a.1, Wᵀ.map Int.cast *ᵥ a.2)) (fun _ => 0)
    (fun a a' m => by
      simp only [cone_pair_iff_all_integer, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul, ← mulVec_smul,
        ← int_matrix_mulvec_preserves_predicate h, ← int_matrix_mulvec_preserves_predicate h2])
    (by
      simp only [Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact nsmul_mem (zero_mem _) _)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => ⟨_, 1, congruent_quadratic_form_is_positive_definite s h, one_ne_zero, fun a => by
      simp [congruence_preserves_gauss_sum h h', complex_exp_zero]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by
    simp [congruence_preserves_gauss_sum h h', complex_exp_zero]).trans (one_smul _ _)⟩

theorem symmetric_matrix_quadratic_form_parity_cone_integer_matrix {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (l : Fin g → ℤ) :
    ∃ k : ℤ, l ⬝ᵥ B *ᵥ l = l ⬝ᵥ B.diag + 2 * k := by
  have : ((l ⬝ᵥ B *ᵥ l - l ⬝ᵥ B.diag : ℤ) : ZMod 2) = 0 := by
    have sq : ∀ x : ZMod 2, x * x = x := by decide
    have ad : ∀ x : ZMod 2, x + x = 0 := by decide
    have e : ∑ p : Fin g × Fin g, (if p.1 = p.2 then 0 else
        (l p.1 : ZMod 2) * (B p.1 p.2 * l p.2)) = 0 := by
      refine Finset.sum_ninvolution Prod.swap (fun p => ?_) (fun p k e => k ?_) (by simp) (by simp)
      · by_cases q : p.1 = p.2
        · simp [q]
        · simp only [Prod.fst_swap, Prod.snd_swap, ite_eq_right q, ite_eq_right (Ne.symm q)]
          rw [b.apply p.1 p.2]
          convert ad _ using 2
          ring
      · exact ite_eq_left (congrArg Prod.snd e)
    rw [Fintype.sum_prod_type] at e
    rw [← e]
    simp only [dotProduct, mulVec, Int.cast_sub, Int.cast_sum, Int.cast_mul, diag_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, sub_eq_iff_eq_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ite_eq_left rfl, zero_add, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j k => (ite_eq_right (Finset.ne_of_mem_erase k).symm).symm
    · rw [mul_left_comm, sq, mul_comm]
  obtain ⟨k, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact ⟨k, by push_cast at e; linarith⟩

theorem add_symmetric_integer_preserves_positive_definite (s : valid_kahler_potential Ω) {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    valid_kahler_potential (Ω + B.map Int.cast) := by
  refine ⟨s.1.add (b.map _), ?_⟩
  convert s.2 using 1
  ext i j
  simp

theorem shift_quadratic_form_by_symmetric_integer {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) (z : Fin g → ℂ) :
    gauss_sum_theta (Ω + B.map Int.cast) z = gauss_sum_theta Ω (z + fun i => (B i i : ℂ) / 2) := by
  unfold gauss_sum_theta
  refine tsum_congr fun l => ?_
  obtain ⟨k, e⟩ := symmetric_matrix_quadratic_form_parity_cone_integer_matrix b l
  have e' : (fun i => (l i : ℂ)) ⬝ᵥ B.map Int.cast *ᵥ (fun i => (l i : ℂ)) =
      (fun i => (l i : ℂ)) ⬝ᵥ (2 • fun i => (B i i : ℂ) / 2) + 2 * k := by
    have := congrArg (Int.cast : ℤ → ℂ) e
    simp only [dotProduct, mulVec, Int.cast_add, Int.cast_sum, Int.cast_mul, diag_apply,
      Int.cast_ofNat] at this
    simp only [dotProduct, mulVec, map_apply, this, two_smul, Pi.add_apply, add_halves]
  rw [add_mulVec, dotProduct_add, dotProduct_add, e', smul_add, dotProduct_add, dotProduct_add,
    ← mul_one (complex_exponential_factor (_ + (_ + _))), ← complex_exp_even_integer k, ← is_additive_to_multiplicative]
  congr 1
  ring

theorem gauss_sum_shift_by_symmetric_integer {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm)
    (a : rational_pair_type (Fin g)) :
    gauss_sum_shifted (Ω + B.map Int.cast) (cast_rat_to_real_pair a) = complex_exponential_factor ((-(a.1 ⬝ᵥ fun i =>
      (B i i : ℚ) / 2) : ℚ) : ℂ) *
      gauss_sum_shifted Ω (cast_rat_to_real_pair (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2)) := by
  have k : shifted_momentum Ω (cast_rat_to_real_pair (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i =>
    (B i i : ℚ) / 2)) =
      shifted_momentum (Ω + B.map Int.cast) (cast_rat_to_real_pair a) + fun i => (B i i : ℂ) / 2 := by
    funext i
    simp [shifted_momentum, cast_rat_to_real_pair, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, add_mul,
      Finset.sum_add_distrib, add_assoc]
  unfold gauss_sum_shifted
  rw [k, shift_quadratic_form_by_symmetric_integer b, ← mul_assoc, ← is_additive_to_multiplicative, dotProduct_add]
  congr 2
  simp [cast_rat_to_real_pair, embed_real_to_complex_gaussian_sum_identities, dotProduct]

theorem add_symmetric_preserves_lattice_scaling (d : 2 ∣ r) (z : r ≠ 0) (s : valid_kahler_potential Ω)
    {B : Matrix (Fin g) (Fin g) ℤ} (b : B.IsSymm) :
    valid_kahler_potential (Ω + B.map Int.cast) ∧ ∃ M, monoid_action_preserves_cone M ∧
      cone_gaussian_eval r (Ω + B.map Int.cast) = M (cone_gaussian_eval r Ω) := by
  refine ⟨add_symmetric_integer_preserves_positive_definite s b, ?_⟩
  obtain ⟨M, m, k⟩ := cone_transform_theta_relation d z (fun a : rational_pair_type (Fin g) =>
    (a.1, B.map Int.cast *ᵥ a.1 + a.2 + fun i => (B i i : ℚ) / 2))
    (fun a => -(a.1 ⬝ᵥ fun i => (B i i : ℚ) / 2))
    (fun a a' m => by
      simp only [cone_pair_iff_all_integer, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      refine and_congr_right fun h => ?_
      have h' := integer_matrix_preserves_integer_vector B h
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, ← mulVec_sub, smul_add, ← mulVec_smul]
      exact ⟨integer_vector_add_closed h', fun k => by simpa using integer_vector_sub_closed k h'⟩)
    (cone_pair_iff_all_integer.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨B i i, by simp; ring⟩⟩)
    (fun a h => by
      obtain ⟨t, rfl⟩ := d
      choose u hu using (cone_pair_iff_all_integer.1 h).1
      refine ⟨-∑ i, t * u i * B i i, ?_⟩
      simp only [dotProduct, Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hu, mul_neg,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring)
    (fun Ω s => ⟨_, 1, add_symmetric_integer_preserves_positive_definite s b, one_ne_zero, fun a => by
      rw [gauss_sum_shift_by_symmetric_integer b, one_mul]⟩)
  exact ⟨M, m, (k Ω _ 1 s fun a => by rw [gauss_sum_shift_by_symmetric_integer b, one_mul]).trans (one_smul _ _)⟩

theorem diagonal_entry_scaling_factor (d : 2 ∣ r) (z : r ≠ 0) (s : valid_kahler_potential Ω)
    (i : Fin g) : ∃ (Ω' : _) (c : ℂ) (M : _), valid_kahler_potential Ω' ∧ monoid_action_preserves_cone M ∧
    ‖c‖ ^ 2 = ‖Ω i i‖ ∧ c ≠ 0 ∧ cone_gaussian_eval r Ω' = c • M (cone_gaussian_eval r Ω) := by
  have e : ∀ a : rational_pair_type (Fin g), cast_rat_to_real_pair (Function.update a.1 i (a.2 i),
    Function.update a.2 i (-a.1 i)) =
      (Function.update (cast_rat_to_real_pair a).1 i ((cast_rat_to_real_pair a).2 i),
        Function.update (cast_rat_to_real_pair a).2 i (-(cast_rat_to_real_pair a).1 i)) := by
    intro a
    ext j <;> by_cases q : j = i <;> simp [cast_rat_to_real_pair, q]
  obtain ⟨M, m, k⟩ := cone_transform_theta_relation d z (fun a : rational_pair_type (Fin g) =>
    (Function.update a.1 i (a.2 i), Function.update a.2 i (-a.1 i))) (fun _ => 0)
    (fun a a' m => by
      simp only [cone_pair_iff_all_integer, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · simpa [q] using h2 i
        · simpa [q] using h1 j
        · obtain ⟨t, e⟩ := h1 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h2 j
      · rintro ⟨h1, h2⟩
        constructor <;> intro j <;> by_cases q : j = i
        · obtain ⟨t, e⟩ := h2 i
          exact ⟨-t, by simp [q] at e ⊢; linarith⟩
        · simpa [q] using h1 j
        · simpa [q] using h1 i
        · simpa [q] using h2 j)
    (cone_pair_iff_all_integer.2 ⟨fun i => ⟨0, by simp⟩, fun i => ⟨0, by simp⟩⟩)
    (fun _ _ => ⟨0, by simp⟩)
    (fun Ω s => by
      obtain ⟨Ω', c, s', -, c0, k⟩ := diagonal_entry_transform s i
      exact ⟨Ω', c, s', c0, fun a => by simp [k, e, complex_exp_zero]⟩)
  obtain ⟨Ω', c, s', c1, c0, k'⟩ := diagonal_entry_transform s i
  exact ⟨Ω', c, M, s', m, c1, c0, k Ω Ω' c s fun a => by simp [k', e, complex_exp_zero]⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end
