import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Proofs.symplectic_phase_space

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix Topology Filter

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

theorem is_additive_to_multiplicative (s t : ℂ) : complex_exponential_factor (s + t) = complex_exponential_factor s * complex_exponential_factor t := by
  unfold complex_exponential_factor; rw [mul_add, exp_add]

theorem complex_exp_zero : complex_exponential_factor 0 = 1 := by simp [complex_exponential_factor]

theorem complex_exp_never_zero (t : ℂ) : complex_exponential_factor t ≠ 0 := exp_ne_zero _

theorem complex_exp_integer (N : ℤ) : complex_exponential_factor N = (-1 : ℂ) ^ N := by
  unfold complex_exponential_factor; rw [mul_comm, exp_int_mul, exp_pi_mul_I]

theorem complex_exp_even_integer (N : ℤ) : complex_exponential_factor (2 * N) = 1 := by
  unfold complex_exponential_factor
  rw [← exp_int_mul_two_pi_mul_I N]; congr 1; ring

theorem complex_exp_sum_eq_prod {α : Type} (s : Finset α) (t : α → ℂ) :
    complex_exponential_factor (∑ i ∈ s, t i) = ∏ i ∈ s, complex_exponential_factor (t i) := by
  unfold complex_exponential_factor; rw [Finset.mul_sum, exp_sum]

theorem complex_exp_norm_gaussian_sum_identities (t : ℂ) : ‖complex_exponential_factor t‖ = Real.exp (-(Real.pi * t.im)) := by
  unfold complex_exponential_factor; rw [norm_exp]; congr 1; simp

theorem complex_exp_differentiable_gaussian_sum_identities : Differentiable ℂ complex_exponential_factor := by
  unfold complex_exponential_factor; fun_prop

omit [Fintype n] [DecidableEq n] in
theorem complex_map_additive (a b : n → ℝ) :
    embed_real_to_complex_gaussian_sum_identities (a + b) = embed_real_to_complex_gaussian_sum_identities a + embed_real_to_complex_gaussian_sum_identities b := by
  funext i; simp [embed_real_to_complex_gaussian_sum_identities]

omit [Fintype n] [DecidableEq n] in
theorem complex_map_neg (a : n → ℝ) : embed_real_to_complex_gaussian_sum_identities (-a) = -embed_real_to_complex_gaussian_sum_identities a := by
  funext i; simp [embed_real_to_complex_gaussian_sum_identities]

omit [Fintype n] [DecidableEq n] in
theorem complex_map_smul (c : ℝ) (a : n → ℝ) :
    embed_real_to_complex_gaussian_sum_identities (c • a) = (c : ℂ) • embed_real_to_complex_gaussian_sum_identities a := by
  funext i; simp [embed_real_to_complex_gaussian_sum_identities]

omit [DecidableEq n] in
theorem complex_map_dot_product (a b : n → ℝ) :
    embed_real_to_complex_gaussian_sum_identities a ⬝ᵥ embed_real_to_complex_gaussian_sum_identities b = ((a ⬝ᵥ b : ℝ) : ℂ) := by
  simp [embed_real_to_complex_gaussian_sum_identities, dotProduct]

omit [DecidableEq n] in
theorem bilinear_form_additive_gaussian_sum_identities (a b : phase_space_pair n) :
    shifted_momentum Ω (a + b) = shifted_momentum Ω a + shifted_momentum Ω b := by
  simp only [shifted_momentum, Prod.fst_add, Prod.snd_add, complex_map_additive, mulVec_add]; abel

omit [DecidableEq n] in
theorem bilinear_form_neg (a : phase_space_pair n) : shifted_momentum Ω (-a) = -shifted_momentum Ω a := by
  simp only [shifted_momentum, Prod.fst_neg, Prod.snd_neg, complex_map_neg, mulVec_neg]; abel

omit [DecidableEq n] in
theorem bilinear_form_smul_gaussian_sum_identities (c : ℝ) (a : phase_space_pair n) :
    shifted_momentum Ω (c • a) = (c : ℂ) • shifted_momentum Ω a := by
  simp only [shifted_momentum, Prod.smul_fst, Prod.smul_snd, complex_map_smul, mulVec_smul, smul_add]

omit [DecidableEq n] in
theorem symmetric_bilinear_form_swap (h : Ω.IsSymm) (x y : n → ℂ) :
    x ⬝ᵥ Ω *ᵥ y = y ⬝ᵥ Ω *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

omit [DecidableEq n] in
theorem symmetric_bilinear_form_product_rule (h : Ω.IsSymm) (a b : phase_space_pair n) :
    embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω b = embed_real_to_complex_gaussian_sum_identities b.1 ⬝ᵥ shifted_momentum Ω a + symplectic_form_gaussian_sum_identities a
      b := by
  simp only [shifted_momentum, dotProduct_add, symplectic_form_gaussian_sum_identities, complex_map_dot_product]
  rw [symmetric_bilinear_form_swap h (embed_real_to_complex_gaussian_sum_identities a.1), dotProduct_comm b.1 a.2]
  push_cast; ring

omit [DecidableEq n] in
theorem symplectic_form_antisymm (a b : phase_space_pair n) : symplectic_form_gaussian_sum_identities b a = -symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities]; rw [dotProduct_comm b.1, dotProduct_comm b.2]; ring

omit [DecidableEq n] in
theorem symplectic_form_add_left_gaussian_sum_identities (a b c : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities (a + b) c = symplectic_form_gaussian_sum_identities a c + symplectic_form_gaussian_sum_identities b c := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem symplectic_form_add_right_gaussian_sum_identities (a b c : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities a (b + c) = symplectic_form_gaussian_sum_identities a b + symplectic_form_gaussian_sum_identities a c := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem symplectic_form_smul_left_gaussian_sum_identities (c : ℝ) (a b : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities (c • a) b = c * symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symplectic_form_smul_right_gaussian_sum_identities (c : ℝ) (a b : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities a (c • b) = c * symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem symplectic_form_of_lattice_pair (l l' : (n → ℤ) × (n → ℤ)) :
    symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) (cast_integer_to_real_pair l') =
      ((l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) : ℝ) := by
  simp [symplectic_form_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct]

omit [DecidableEq n] in
theorem dot_product_im_of_real_complex (x : n → ℝ) (z : n → ℂ) :
    (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ z).im = x ⬝ᵥ fun i => (z i).im := by
  simp [embed_real_to_complex_gaussian_sum_identities, dotProduct]

omit [DecidableEq n] in
theorem imag_part_omega_map (x : n → ℝ) :
    (fun i => ((Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x) i).im) = Ω.map im *ᵥ x := by
  funext i; simp [embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]

omit [DecidableEq n] in
theorem gaussian_sum_shift_lattice (h : Ω.IsSymm) (z : n → ℂ) (l : (n → ℤ) × (n → ℤ)) :
    gauss_sum_theta Ω (z + shifted_momentum Ω (cast_integer_to_real_pair l)) =
      complex_exponential_factor (-(embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ
        (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 + 2 • z))) * gauss_sum_theta Ω z := by
  unfold gauss_sum_theta
  conv_rhs => rw [← (Equiv.addRight l.1).tsum_eq]
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← is_additive_to_multiplicative]
  have e1 : (fun i => (((Equiv.addRight l.1) m i : ℤ) : ℂ)) =
      (fun i => (m i : ℂ)) + embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 := by
    funext i; simp [embed_real_to_complex_gaussian_sum_identities, cast_integer_to_real_pair]
  have e2 : (fun i => (m i : ℂ)) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).2 = ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    simp [embed_real_to_complex_gaussian_sum_identities, cast_integer_to_real_pair, dotProduct]
  rw [e1]
  have eval_rename_sum_inr_eq_aeval_map : (fun i => (m i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i =>
    (m i : ℂ)) + 2 • (z + shifted_momentum Ω (cast_integer_to_real_pair l))) =
      (-(embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 ⬝ᵥ (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1 + 2 • z)) +
      ((fun i => (m i : ℂ)) + embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1) ⬝ᵥ
        (Ω *ᵥ ((fun i => (m i : ℂ)) + embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1) + 2 • z)) + 2 *
          ((m ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [← e2]
    simp only [shifted_momentum, two_smul, mulVec_add, dotProduct_add, add_dotProduct]
    rw [symmetric_bilinear_form_swap h (embed_real_to_complex_gaussian_sum_identities (cast_integer_to_real_pair l).1) (fun i => (m i : ℂ))]
    ring
  rw [eval_rename_sum_inr_eq_aeval_map, is_additive_to_multiplicative, complex_exp_even_integer, mul_one]

omit [DecidableEq n] in
theorem gaussian_sum_negation (z : n → ℂ) : gauss_sum_theta Ω (-z) = gauss_sum_theta Ω z := by
  unfold gauss_sum_theta
  rw [← (Equiv.neg (n → ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  have e1 : (fun i => (((Equiv.neg (n → ℤ)) m i : ℤ) : ℂ)) = -(fun i => (m i : ℂ)) := by
    funext i; simp
  rw [e1]
  congr 1
  simp only [two_smul, mulVec_neg, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg]

theorem summable_exp_neg_abs_sum : Summable fun l : n → ℤ => Real.exp (-∑ i, |(l i : ℝ)|) := by
  have h1 : Summable fun k : ℤ => Real.exp (-|(k : ℝ)|) := by
    apply Summable.of_nat_of_neg <;> simpa using Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := ∏ _i : n, ∑' k : ℤ, Real.exp (-|(k : ℝ)|))
    (fun l => (Real.exp_pos _).le) fun s => ?_
  set t : Finset ℤ := s.biUnion fun l => Finset.univ.image l with ht
  have hs : s ⊆ Fintype.piFinset fun _ : n => t := by
    intro l hl
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  calc ∑ l ∈ s, Real.exp (-∑ i, |(l i : ℝ)|)
      ≤ ∑ l ∈ Fintype.piFinset fun _ : n => t, Real.exp (-∑ i, |(l i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ _i : n, ∑ k ∈ t, Real.exp (-|(k : ℝ)|) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun _ _ => h1.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

omit [DecidableEq n] in
theorem posdef_l1_squared_bound {Y : Matrix n n ℝ} (h : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : n → ℝ, c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
  have hc : Continuous fun x : n → ℝ => x ⬝ᵥ Y *ᵥ x := by
    simp only [dotProduct, mulVec]; fun_prop
  obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_forall_le' (a := 0)
    hc.continuousOn fun x hx => by
      have : x ≠ 0 := by rintro rfl; simp at hx
      simpa using h.dotProduct_mulVec_pos this
  set N : ℝ := Fintype.card n + 1 with hN
  have valuation_bound_submodule : 0 < N := by positivity
  refine ⟨c / N ^ 2, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  have poly_f : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 := hc (‖x‖⁻¹ • x) (by simp [norm_smul, poly_f.ne'])
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
  have h2 : c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Y *ᵥ x := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖)
    refine this.trans (le_of_eq ?_)
    field_simp
  have h3 : ∑ i, |x i| ≤ N * ‖x‖ := by
    calc ∑ i, |x i| ≤ ∑ _i : n, ‖x‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm x i
      _ = Fintype.card n * ‖x‖ := by simp
      _ ≤ _ := by rw [hN]; nlinarith
  have h4 : (∑ i, |x i|) ^ 2 ≤ (N * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) h3 2
  calc c / N ^ 2 * (∑ i, |x i|) ^ 2 ≤ c / N ^ 2 * (N * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := h2

omit [DecidableEq n] in
theorem dot_product_bound_by_linf (x y : n → ℝ) {R : ℝ} (h : ∀ i, |y i| ≤ R) :
    |x ⬝ᵥ y| ≤ R * ∑ i, |x i| := by
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

omit [DecidableEq n] in
theorem gaussian_sum_coefficient_bound_gaussian_sum_identities {Y : Matrix n n ℝ} {c R : ℝ} (c0 : 0 < c)
    (hY : ∀ x : n → ℝ, 2 * c * (∑ i, |x i|) ^ 2 ≤ x ⬝ᵥ Y *ᵥ x)
    (sym_implies : ∀ i j, |(Ω i j).im - Y i j| ≤ c) {z : n → ℂ} (hz : ∀ i, |(z i).im| ≤ R) (l : n → ℤ) :
    ‖complex_exponential_factor ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))‖ ≤
      Real.exp (Real.pi * ((2 * R + 1) ^ 2 / (4 * c))) * Real.exp (-∑ i, |(l i : ℝ)|) := by
  set x : n → ℝ := fun i => l i with hx
  have e : (fun i => (l i : ℂ)) = embed_real_to_complex_gaussian_sum_identities x := by funext i; simp [embed_real_to_complex_gaussian_sum_identities, hx]
  rw [e, complex_exp_norm_gaussian_sum_identities, ← Real.exp_add, Real.exp_le_exp]
  change _ ≤ _ + -∑ i, |x i|
  set s := ∑ i, |x i| with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x + 2 • z)).im =
      x ⬝ᵥ Y *ᵥ x + x ⬝ᵥ (Ω.map im - Y) *ᵥ x + 2 * x ⬝ᵥ fun i => (z i).im := by
    rw [two_smul, dotProduct_add, dotProduct_add, add_im, add_im, dot_product_im_of_real_complex,
      dot_product_im_of_real_complex,
      imag_part_omega_map, sub_mulVec, dotProduct_sub]
    ring
  have h1 := hY x
  have h2 : |x ⬝ᵥ (Ω.map im - Y) *ᵥ x| ≤ c * s * s := by
    refine dot_product_bound_by_linf _ _ fun i => ?_
    change |(Ω.map im - Y) i ⬝ᵥ x| ≤ _
    rw [dotProduct_comm]
    exact dot_product_bound_by_linf _ _ fun j => by simpa using sym_implies i j
  have h3 : |x ⬝ᵥ fun i => (z i).im| ≤ R * s := dot_product_bound_by_linf _ _ hz
  have h4 : s - (2 * R + 1) ^ 2 / (4 * c) ≤ c * s ^ 2 - 2 * R * s := by
    have : 0 ≤ (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) := by positivity
    have e : (2 * c * s - (2 * R + 1)) ^ 2 / (4 * c) =
      c * s ^ 2 - (2 * R + 1) * s + (2 * R + 1) ^ 2 / (4 * c) := by field_simp; ring
    rw [e] at this; linarith
  have h5 : s - (2 * R + 1) ^ 2 / (4 * c) ≤
    (embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x + 2 • z)).im := by
    rw [e2]
    have := (abs_le.1 h2).1
    have := (abs_le.1 h3).1
    rw [← hs] at h1
    nlinarith
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have := mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
  nlinarith

end multivariate_polynomial_homogeneous.gaussian_sum_identities

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
section
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r : ℕ} {e : ℚ →
    k} {θ : rational_pair_type n → k}

def lattice_symplectic_bilinear_form (n : Type) [Fintype n] : rational_pair_type n →ₗ[ℚ] rational_pair_type n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ rational_symplectic_form
  (fun a b c => by simp only [rational_symplectic_form, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
  (fun s a b => by
    simp only [rational_symplectic_form, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
  (fun a b c => by simp only [rational_symplectic_form, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
  fun s a b => by
    simp only [rational_symplectic_form, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem lattice_form_coerces_to_bilinear (a b : rational_pair_type n) :
    rational_symplectic_form a b = lattice_symplectic_bilinear_form n a b := rfl

omit [DecidableEq n] in
theorem pairing_is_antisymmetric (a b : rational_pair_type n) :
    lattice_symplectic_bilinear_form n a b = -lattice_symplectic_bilinear_form n b a := by
  simp only [← lattice_form_coerces_to_bilinear, rational_symplectic_form, dotProduct_comm a.1,
    dotProduct_comm a.2]; ring

def mk_lattice_elem (z : (n → ℤ) × (n → ℤ)) : rational_pair_type n := (fun i => z.1 i, fun i => z.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_lattice_iff_mk {l : rational_pair_type n} :
    l ∈ integer_lattice_subgroup n ↔ ∃ z, l = mk_lattice_elem z := by
  simp only [integer_lattice_subgroup, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff,
    AddSubgroup.mem_zmultiples_iff, zsmul_one]
  constructor
  · rintro ⟨h1, h2⟩
    choose a ha using h1
    choose b hb using h2
    exact ⟨(a, b), Prod.ext (funext fun i => (ha i).symm) (funext fun i => (hb i).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem scalar_mul_eq_mk {m : ℕ} (hm : m ≠ 0) (b : pair_of_fin_functions n m) :
    m • scale_lattice_point_rat b = mk_lattice_elem (fun i => b.1 i, fun i => b.2 i) := by
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  ext i <;> simp [scale_lattice_point_rat, mk_lattice_elem] <;> field_simp

omit [Fintype n] [DecidableEq n] in
theorem scalar_mul_mem_sublattice {m : ℕ} (hm : m ≠ 0) (b : pair_of_fin_functions n m) :
    m • scale_lattice_point_rat b ∈ integer_lattice_subgroup n :=
  mem_lattice_iff_mk.2 ⟨_, scalar_mul_eq_mk hm b⟩

omit [Fintype n] [DecidableEq n] in
theorem r_sq_smul_mem_sublattice {a : rational_pair_type n} (h : r • a ∈ integer_lattice_subgroup n) :
    r ^ 2 • a ∈ integer_lattice_subgroup n := by
  rw [sq, mul_smul]
  exact nsmul_mem h r

omit [Fintype n] [DecidableEq n] in
theorem exists_mod_reduction {m : ℕ} (hm : m ≠ 0) {z : (n → ℤ) × (n → ℤ)} {β : rational_pair_type n}
    (h : m • β = mk_lattice_elem z) :
    ∃ b : pair_of_fin_functions n m, β - scale_lattice_point_rat b ∈ integer_lattice_subgroup n ∧ ∀ i,
      ((b.1 i : ℕ) : ℤ) = z.1 i % m ∧
      ((b.2 i : ℕ) : ℤ) = z.2 i % m := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have m1 : (0 : ℤ) < m := by omega
  let f : ℤ → Fin m := fun a => ⟨(a % m).toNat, by have := Int.emod_lt_of_pos a m1; omega⟩
  have hf : ∀ a, ((f a : ℕ) : ℤ) = a % m := fun a => Int.toNat_of_nonneg (Int.emod_nonneg _ m1.ne')
  have k : ∀ (a : ℤ) (x : ℚ), m * x = a → x - ((f a : ℕ) : ℚ) / m = (a / m : ℤ) := fun a x h => by
    have := congrArg (Int.cast : ℤ → ℚ) ((congrArg (· + m * (a / m)) (hf a)).trans
      (Int.emod_add_mul_ediv a m))
    push_cast at this
    field_simp
    linear_combination h - this
  refine ⟨(fun i => f (z.1 i), fun i => f (z.2 i)), mem_lattice_iff_mk.2
    ⟨(fun i => z.1 i / m, fun i => z.2 i / m), ?_⟩, fun i => ⟨hf _, hf _⟩⟩
  ext i
  · exact k _ _ (by simpa [mk_lattice_elem] using congrFun (congrArg Prod.fst h) i)
  · exact k _ _ (by simpa [mk_lattice_elem] using congrFun (congrArg Prod.snd h) i)

def gauss_sum_factor (e : ℚ → k) (θ : rational_pair_type n → k) (A β : rational_pair_type n) : k :=
  e (rational_symplectic_form β A) * θ (A + β)

variable (h : weil_representation_structure r e θ)
include h

theorem e_zero_eq_one_gaussian_sum_identities : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem e_never_zero_gaussian_sum_identities_2 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((h.add t (-t)).symm.trans (by rw [add_neg_cancel, e_zero_eq_one_gaussian_sum_identities h]))

theorem e_product_to_sum_gaussian_sum_identities {J : Type} (s : Finset J) (f : J → ℚ) :
    ∏ j ∈ s, e (f j) = e (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero_eq_one_gaussian_sum_identities h]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, h.add, ih]

theorem e_two_mul_int_eq_one_gaussian_sum_identities (z : ℤ) : e (2 * z) = 1 := by
  have h2 : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  induction z with
  | zero => simp [e_zero_eq_one_gaussian_sum_identities h]
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, mul_add, mul_one, h.add, ih, h2, mul_one]
  | pred i ih =>
    have := h.add (2 * ((-i - 1 : ℤ) : ℚ)) 2
    rw [h2, mul_one, show 2 * ((-i - 1 : ℤ) : ℚ) + 2 = 2 * ((-i : ℤ) : ℚ) by
      push_cast; ring] at this
    rw [← this, ih]

theorem gauss_sum_factor_neg (A β : rational_pair_type n) :
    gauss_sum_factor e θ (-A) (-β) = gauss_sum_factor e θ A β := by
  rw [gauss_sum_factor, gauss_sum_factor, ← neg_add, h.even, lattice_form_coerces_to_bilinear,
    lattice_form_coerces_to_bilinear]
  simp

theorem gauss_sum_factor_zero_left (β : rational_pair_type n) : gauss_sum_factor e θ 0 β = θ β := by
  rw [gauss_sum_factor, lattice_form_coerces_to_bilinear, map_zero, e_zero_eq_one_gaussian_sum_identities h, zero_add, one_mul]

theorem gauss_sum_factor_equiv_up_to_scalar {β β' : rational_pair_type n} (hl : β - β' ∈ integer_lattice_subgroup n) :
    ∃ u, u ≠ 0 ∧ ∀ A, gauss_sum_factor e θ A β = u * gauss_sum_factor e θ A β' := by
  obtain ⟨l, rfl⟩ : ∃ l, β = β' + l := ⟨β - β', by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨e (l.1 ⬝ᵥ l.2 + rational_symplectic_form β' l), e_never_zero_gaussian_sum_identities_2 h _, fun A => ?_⟩
  rw [gauss_sum_factor, gauss_sum_factor, ← add_assoc, h.almost_everywhere_main_result _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [lattice_form_coerces_to_bilinear, map_add, LinearMap.add_apply, pairing_is_antisymmetric l A]
  congr 2
  ring

theorem gauss_sum_decomposition_gaussian_sum_identities (hr : r ≠ 0) (h₀ : (r : k) ≠ 0) {J : Type} [Fintype J]
    (left_kernel_of_one_minus_eps : Fintype.card J = 2 * r)
    (β : J → rational_pair_type n) (h₁ : ∀ j, r ^ 2 • β j ∈ integer_lattice_subgroup n) (h₂ : r • ∑ j,
      β j ∈ integer_lattice_subgroup n) :
    ∃ (κ : pair_of_fin_functions n r → k) (ι : pair_of_fin_functions n r → J → pair_of_fin_functions n (r ^ 2)),
      ∀ (A : J → rational_pair_type n) (B : rational_pair_type n),
      ∑ j, A j = r • B → ∏ j, gauss_sum_factor e θ (A j) (β j) = ∑ b, κ b * ∏ j,
        gauss_sum_factor e θ (A j - B) (scale_lattice_point_rat (ι b j)) := by
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  obtain ⟨c, hc⟩ := h.exists_beta_product_norm_inequality
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = r • δ := ⟨(r : ℚ)⁻¹ • ∑ j, β j, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ poly_f]⟩
  have : ∀ (b : pair_of_fin_functions n r) j, ∃ i : pair_of_fin_functions n (r ^ 2), ∃ u, ∀ A,
      gauss_sum_factor e θ A (β j - δ + scale_lattice_point_rat b) = u * gauss_sum_factor e θ A
        (scale_lattice_point_rat i) := fun b j => by
    obtain ⟨z, hz⟩ :=
      mem_lattice_iff_mk.1
      (show r ^ 2 • (β j - δ + scale_lattice_point_rat b) ∈ integer_lattice_subgroup n by
      rw [smul_add, smul_sub]
      exact add_mem (sub_mem (h₁ j) (by
        rwa [sq, mul_smul,
          ← hδ])) (r_sq_smul_mem_sublattice (scalar_mul_mem_sublattice hr b)))
    obtain ⟨i, h1, -⟩ := exists_mod_reduction (pow_ne_zero 2 hr) hz
    obtain ⟨u, -, hu⟩ := gauss_sum_factor_equiv_up_to_scalar h h1
    exact ⟨i, u, hu⟩
  choose ι u hu using this
  refine ⟨fun b => ((r : k) ^ Fintype.card n)⁻¹ * e (c b - rational_symplectic_form (scale_lattice_point_rat b)
    (r • δ)) * ∏ j, u b j, ι,
    fun A B hA => ?_⟩
  let q := (Fintype.equivFinOfCardEq left_kernel_of_one_minus_eps).symm
  have s1 : ∀ (A : J → rational_pair_type n) B, ∑ j, A j = r • B → ∑ j, (A j - B) = -(r • B) :=
    fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(r • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := hc fun i => A (q i) - B + (β (q i) - δ)
  rw [q.sum_comp fun j => A j - B + (β j - δ), s2] at e1
  rw [q.prod_comp fun j => θ (A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)))] at e1
  simp only [fun b => q.prod_comp fun j =>
    θ (A j - B + (β j - δ) + scale_lattice_point_rat (m := r) b)] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (r : ℚ)⁻¹ • -(r • (B + δ)) = A j + β j := fun j => by
    rw [smul_neg, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ poly_f]
    abel
  simp only [e2] at e1
  simp only [gauss_sum_factor, Finset.prod_mul_distrib, e_product_to_sum_gaussian_sum_identities h]
  rw [← (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ h₀)).2 e1.symm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have eval_rename_sum_inr_eq_aeval_map := Finset.prod_congr (rfl : (Finset.univ : Finset J) = _) fun j _ => hu b j (A j - B)
  simp only [gauss_sum_factor, Finset.prod_mul_distrib, e_product_to_sum_gaussian_sum_identities h,
    ← add_assoc] at eval_rename_sum_inr_eq_aeval_map
  simp only [add_sub_assoc'] at eval_rename_sum_inr_eq_aeval_map ⊢
  rw [mul_assoc _ (∏ j, u b j), ← eval_rename_sum_inr_eq_aeval_map]
  have bounded_rational_projection_from_linear_map : ∑ j, rational_symplectic_form (β j) (A j) + (c b + rational_symplectic_form (scale_lattice_point_rat b)
    (-(r • (B + δ)))) =
      c b - rational_symplectic_form (scale_lattice_point_rat b) (r • δ) + ∑ j,
        rational_symplectic_form (β j - δ + scale_lattice_point_rat b) (A j - B) := by
    simp only [lattice_form_coerces_to_bilinear, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, left_kernel_of_one_minus_eps]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [mul_left_comm, ← mul_assoc (e _), ← h.add, bounded_rational_projection_from_linear_map, h.add]
  ring

end

end multivariate_polynomial_homogeneous.gaussian_sum_identities
