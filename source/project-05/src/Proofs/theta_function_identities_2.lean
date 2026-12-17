import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Star
import Mathlib.Topology.Separation.CompletelyRegular
import Proofs.complex_exp_properties

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure theta_function_product_identity (E : ℚ → k) (θ : rational_pair_type n → k) : Prop where
  left_mult_conjugation : weil_representation_structure 2 E θ
  exists_beta_product_norm_inequality : ∀ a : Fin 4 → rational_pair_type n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : pair_of_fin_functions n 2, E (rational_symplectic_form (scale_lattice_point_rat b) (∑ j, a j)) * ∏ i,
      θ (a i + scale_lattice_point_rat b)

def dyadic_torsion_element (a : rational_pair_type n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ integer_lattice_subgroup n

def theta_nonvanishing_on_torsion (θ : rational_pair_type n → k) : Prop :=
  ∀ a, dyadic_torsion_element a → ∃ b, 2 • b ∈ integer_lattice_subgroup n ∧ θ (a + b) ≠ 0

def quadradic_density_property (P : pair_of_fin_functions n r → Prop) : Prop :=
  ∀ b : pair_of_fin_functions n r, ∃ b', 4 • (scale_lattice_point_rat b' - scale_lattice_point_rat b) ∈ integer_lattice_subgroup n ∧
  P b'

def matrix_periodicity_condition {R : Type} [CommRing R] (e : R →+* ℂ) (y : pair_of_fin_functions n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ valid_kahler_potential Ω ∧ ∀ b,
    gauss_sum_shifted Ω (cast_rat_to_real_pair (scale_lattice_point_rat b)) = c * e (y b)

def p_adic_maximal_valuation {p : ℕ} [Fact p.Prime] (ε : alg_closure_Q →+* PadicAlgCl p) (y : pair_of_fin_functions n r →
    alg_closure_Q) : Prop :=
  quadradic_density_property fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

section
variable {l : ℕ} (m : Fin l → pair_of_fin_functions (Fin g) r) (f : Fin l → Fin g → ℤ)

def quadratic_form_sum_theta_function_identities (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def theta_sum_with_matrix (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with quadratic_form_sum_theta_function_identities m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def vanishing_implies_product_vanishing (ζ : k) (D : ℕ) (N : ℕ∞) (y : pair_of_fin_functions (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → pair_of_fin_functions (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * theta_sum_with_matrix m ζ M = 0) → ∑ m, x m * ∏ j,
      y (m j) = 0

def fin_fun_equiv_fin_pow (g r : ℕ) : pair_of_fin_functions (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : rational_pair_type n → k} {a a' b b' : rational_pair_type n}

theorem scalar_beta_factorization (E : ℚ →
    k) {β : rational_pair_type n} (h : 4 • β ∈ integer_lattice_subgroup n) : ∃ (i : pair_of_fin_functions n 4) (t : ℚ),
    ∀ θ, weil_representation_structure 2 E θ → ∀ A, gauss_sum_factor E θ A β = E t * gauss_sum_factor E θ A
      (scale_lattice_point_rat i) := by
  obtain ⟨z, hz⟩ := mem_lattice_iff_mk.1 h
  obtain ⟨i, hl, -⟩ := exists_mod_reduction four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = scale_lattice_point_rat i + l := ⟨β - scale_lattice_point_rat i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + rational_symplectic_form (scale_lattice_point_rat i) l, fun θ h A => ?_⟩
  rw [gauss_sum_factor, gauss_sum_factor, ← add_assoc, h.almost_everywhere_main_result _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [lattice_form_coerces_to_bilinear, map_add, LinearMap.add_apply, pairing_is_antisymmetric l A]
  congr 2
  ring

theorem double_beta_in_set {β : rational_pair_type n} (h : 2 • β ∈ integer_lattice_subgroup n) :
    4 • β ∈ integer_lattice_subgroup n := r_sq_smul_mem_sublattice h

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open Matrix Polynomial
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : rational_pair_type n →
    k}
  {u u' φ : AddMonoid.End (rational_pair_type n ⧸ integer_lattice_subgroup n)} {m m' q : ℕ}
variable (h : theta_function_product_identity E θ) (t : (2 : k) ≠ 0) (s : theta_nonvanishing_gaussian_sum_identities 2 θ)
include h
include s

theorem nonvanishing_coefficient_theta_function_identities (a : rational_pair_type n) : ∃ i, weil_summand 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := scalar_beta_factorization E (double_beta_in_set m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.left_mult_conjugation (4 • a)).symm.trans_ne
    (mul_ne_zero (e_never_zero_gaussian_sum_identities_2 h.left_mult_conjugation _) o))⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : rational_pair_type n → k} {a a' b b' : rational_pair_type n}

theorem dyadic_torsion_element.tag_negate (h : dyadic_torsion_element a) : dyadic_torsion_element (-a) :=
  h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

end

section

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def cone_gaussian_eval (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : pair_of_fin_functions (Fin g) r) : ℂ :=
  gauss_sum_shifted Ω (cast_rat_to_real_pair (scale_lattice_point_rat b))

def special_point_set (g r : ℕ) : Set (pair_of_fin_functions (Fin g) r → ℂ) :=
  {y | ∃ (Ω : _) (c : ℂ), valid_kahler_potential Ω ∧ c ≠ 0 ∧ y = c • cone_gaussian_eval r Ω}

structure monoid_action_preserves_cone (M : End ℂ (pair_of_fin_functions (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (pair_of_fin_functions (Fin g) r)) (ε : pair_of_fin_functions (Fin g) r → ℂ),
    (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (scale_lattice_point_rat b' - scale_lattice_point_rat b) ∈ integer_lattice_subgroup _ →
      4 • (scale_lattice_point_rat (π b') - scale_lattice_point_rat (π b)) ∈ integer_lattice_subgroup _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ special_point_set g r, M y ∈ special_point_set g r

def positive_definite_bound (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  valid_kahler_potential Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def bounded_cone_matrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  positive_definite_bound (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def analytic_decomposition_cone_integer_matrix (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, valid_kahler_potential Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = complex_exponential_factor (t / r ^ 2) ^ N * φ (complex_exponential_factor (t / r ^ 2))

abbrev bivariate_poly_equivalence (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def reconstruct_matrix_from_params (u : bivariate_poly_equivalence g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def cone_twist_function (r : ℕ) (u : bivariate_poly_equivalence g) : pair_of_fin_functions (Fin g) r → ℂ :=
  Complex.exp u.1 • cone_gaussian_eval r (reconstruct_matrix_from_params u)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem has_sum_of_products {α : Type} {l : ℕ} {a : Fin l → α → ℝ} {s : Fin l → ℝ} (h : ∀ j,
    HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    have e : ((fun f : Fin (l + 1) → α => ∏ j, a j (f j)) ∘ Fin.consEquiv fun _ => α) =
        fun p => a 0 p.1 * ∏ j : Fin l, a j.succ (p.2 j) := funext fun p => by
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e]
    exact this

theorem geometric_series_bound_cone_integer_matrix (K : ℕ) (c : ℤ) :
    HasSum (fun k : ℤ => 3 * ((K : ℝ) / (K + 1)) ^ (k + c).natAbs) (3 * (2 * K + 1)) := by
  have k₀ : (0 : ℝ) < K + 1 := by positivity
  have a := hasSum_geometric_of_lt_one (r := (K : ℝ) / (K + 1)) (by positivity) (by
    rw [div_lt_one k₀]; linarith)
  have b : HasSum (fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      ((1 - (K : ℝ) / (K + 1))⁻¹ + (1 - (K : ℝ) / (K + 1))⁻¹ * (K / (K + 1))) :=
    HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      (by simpa only [Int.natAbs_natCast] using a) (by
      have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      simpa only [e, pow_succ] using a.mul_right ((K : ℝ) / (K + 1)))
  refine HasSum.mul_left _ ?_
  have e : (1 - (K : ℝ) / (K + 1))⁻¹ = K + 1 := by
    field_simp
    ring
  rw [e, mul_div_cancel₀ _ k₀.ne', show (K : ℝ) + 1 + K = 2 * K + 1 by ring] at b
  have := (Equiv.addRight c).hasSum_iff.2 b
  simpa only [Function.comp_def, Equiv.coe_addRight] using this

theorem gaussian_by_geometric_bound {K : ℕ} (z : K ≠ 0) (k : ℤ) (a : ℝ) :
    Real.exp (-((k + a) * (k + a) / K)) ≤ 3 * ((K : ℝ) / (K + 1)) ^ (k + round a).natAbs := by
  have k₁ : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have k₀ : (0 : ℝ) < K := by linarith
  have b : Real.exp (-(1 / K)) ≤ (K : ℝ) / (K + 1) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have c : (((k + round a).natAbs : ℕ) : ℝ) - 1 ≤ (k + a) * (k + a) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, ← abs_mul_abs_self (k + a)]
    have u := abs_sub_round a
    have v := abs_sub (k + a) (a - round a)
    rw [show k + a - (a - round a) = (k : ℝ) + round a by ring] at v
    nlinarith [sq_nonneg (|k + a| - 1 / 2)]
  generalize (k + round a).natAbs = N at c ⊢
  calc _ ≤ Real.exp (1 + N * -(1 / K)) := by
        rw [Real.exp_le_exp]
        have := div_le_div_of_nonneg_right c k₀.le
        have d : 1 / (K : ℝ) ≤ 1 := by rwa [div_le_one k₀]
        rw [sub_div] at this
        rw [mul_neg, mul_one_div]
        linarith
    _ ≤ _ := by
        rw [Real.exp_add, Real.exp_nat_mul]
        gcongr
        exact Real.exp_one_lt_three.le

theorem cone_function_norm_bound {K : ℕ} (h : positive_definite_bound K Ω) (a : phase_space_pair (Fin g))
    {μ : ℝ} (m : ∀ l : Fin g → ℤ,
    μ ≤ ((fun i => (l i : ℝ)) + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ ((fun i => (l i : ℝ)) + a.1)) :
    ‖gauss_sum_shifted Ω a‖ ≤ Real.exp (-μ) * (8 * K + 8) ^ g := by
  have z : Fin g → K ≠ 0 := fun i e => by
    have := h.2 (Pi.single i 1)
    simp [e] at this
    linarith
  rw [gauss_sum_shifted, gauss_sum_theta, ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((has_sum_of_products fun j =>
    geometric_series_bound_cone_integer_matrix K (round (a.1 j))).mul_left (Real.exp (-μ)))
    fun l => ?_).trans ?_
  · set x : Fin g → ℝ := fun i => l i with hx
    have e : (fun i => (l i : ℂ)) = embed_real_to_complex_gaussian_sum_identities x := by funext i; simp [embed_real_to_complex_gaussian_sum_identities, hx]
    have e₂ : (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a + embed_real_to_complex_gaussian_sum_identities x ⬝ᵥ
      (Ω *ᵥ embed_real_to_complex_gaussian_sum_identities x + 2 • shifted_momentum Ω a)).im =
        (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      rw [← imag_part_omega_map, ← dot_product_im_of_real_complex, complex_map_additive]
      simp only [shifted_momentum, two_smul, mulVec_add, dotProduct_add, add_dotProduct,
        symmetric_bilinear_form_swap h.1.1 (embed_real_to_complex_gaussian_sum_identities a.1) (embed_real_to_complex_gaussian_sum_identities x),
        complex_map_dot_product, Complex.add_im, Complex.ofReal_im]
      ring
    rw [e, ← is_additive_to_multiplicative, complex_exp_norm_gaussian_sum_identities, e₂]
    have m₁ := m l
    rw [← hx] at m₁
    have m₂ := h.2 (x + a.1)
    have m₃ : 0 ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      simpa using h.1.2.posSemidef.dotProduct_mulVec_nonneg (x + a.1)
    have m₄ : (x + a.1) ⬝ᵥ (x + a.1) / K ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) :=
      div_le_of_le_mul₀ (by positivity) m₃ (by rwa [mul_comm])
    calc _ ≤ Real.exp (-μ + -((x + a.1) ⬝ᵥ (x + a.1) / K)) := by
          rw [Real.exp_le_exp]
          nlinarith [Real.two_le_pi]
      _ ≤ _ := by
          rw [Real.exp_add, dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
          gcongr with i
          exact gaussian_by_geometric_bound (z i) (l i) (a.1 i)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    linarith [K.cast_nonneg (α := ℝ)]

theorem cone_section_norm_bound {K : ℕ} (h : positive_definite_bound K Ω) :
    ‖cone_gaussian_eval r Ω‖ ≤ (8 * K + 8) ^ g := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simpa [cone_gaussian_eval] using cone_function_norm_bound h (cast_rat_to_real_pair (scale_lattice_point_rat b))
    (μ := 0) fun l => h.1.2.posSemidef.dotProduct_mulVec_nonneg _

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

section
open Module Matrix
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def shifted_integer_matrix (l : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℝ :=
  .of fun i j => 2 * (l i j : ℝ) + if j = i then 1 else 0

theorem shifted_integer_matrix_det_is_unit (l : Fin g → Fin g → ℤ) : IsUnit (shifted_integer_matrix l).det := by
  let Z : Matrix (Fin g) (Fin g) ℤ := .of fun i j => 2 * l i j + if j = i then 1 else 0
  have h1 : shifted_integer_matrix l = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    simp [shifted_integer_matrix, Z]
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix Z = 1 := by
    ext i j
    have : (2 : ZMod 2) = 0 := rfl
    simp [Z, Matrix.one_apply, this, eq_comm]
  have h3 : Z.det ≠ 0 := by
    intro h
    have := (Int.castRingHom (ZMod 2)).map_det Z
    rw [h2, h] at this
    simp at this
  rw [h1, ← RingHom.map_det, isUnit_iff_ne_zero]
  simpa using h3

theorem cauchy_schwarz_positive_form_cone_integer_matrix {Y : Matrix (Fin g) (Fin g) ℝ} (s : Y.IsSymm) (p : ∀ x,
    0 ≤ x ⬝ᵥ Y *ᵥ x) {u v : Fin g → ℝ} {B : ℝ}
    (hu : u ⬝ᵥ Y *ᵥ u ≤ B) (boolean_component_weight : v ⬝ᵥ Y *ᵥ v ≤ B) : |u ⬝ᵥ Y *ᵥ v| ≤ B := by
  have c : v ⬝ᵥ Y *ᵥ u = u ⬝ᵥ Y *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  have a := p (u + v)
  have b := p (u - v)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    c] at a b
  rw [abs_le]
  constructor <;> linarith

theorem imaginary_part_matrix_symmetric (s : valid_kahler_potential Ω) : (Ω.map Complex.im).IsSymm := s.1.map _

theorem imaginary_part_matrix_pos_semi_def (s : valid_kahler_potential Ω) (x : Fin g → ℝ) :
    0 ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x := by
  simpa using s.2.posSemidef.dotProduct_mulVec_nonneg x

theorem imaginary_part_uniform_bound_cone_integer_matrix (g K : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ Ω : Matrix (Fin g) (Fin g) ℂ, positive_definite_bound K Ω →
    (∀ i, ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ B) → ∀ i j, |(Ω i j).im| ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K * B)
  let S : Finset (Fin g → Fin g → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let f : (Fin g → Fin g → ℤ) × Fin g × Fin g → ℝ := fun p =>
    ∑ b, (∑ a, |(shifted_integer_matrix p.1)⁻¹ p.2.1 a| * B) * |(shifted_integer_matrix p.1)⁻¹ p.2.2 b|
  obtain ⟨C, hC⟩ := ((S ×ˢ Finset.univ).finite_toSet.image f).bddAbove
  refine ⟨C, fun Ω h H i j => ?_⟩
  choose l hl using H
  have hl' : ∀ i, shifted_integer_matrix l i ⬝ᵥ Ω.map Complex.im *ᵥ shifted_integer_matrix l i ≤ B := hl
  have hS : l ∈ S := by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a b
    have h1 := (h.2 (shifted_integer_matrix l a)).trans (mul_le_mul_of_nonneg_left (hl' a) (Nat.cast_nonneg K))
    have h2 : shifted_integer_matrix l a b * shifted_integer_matrix l a b ≤ shifted_integer_matrix l a ⬝ᵥ shifted_integer_matrix l a :=
      Finset.single_le_sum (f := fun b => shifted_integer_matrix l a b * shifted_integer_matrix l a b) (fun _ _ =>
        mul_self_nonneg _)
        (Finset.mem_univ b)
    have h3 : shifted_integer_matrix l a b * shifted_integer_matrix l a b ≤ N := h2.trans (h1.trans hN)
    simp only [shifted_integer_matrix, of_apply] at h3
    split_ifs at h3
    · have : (2 * l a b + 1) * (2 * l a b + 1) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
    · have : (2 * l a b + 0) * (2 * l a b + 0) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
  refine le_trans ?_ (hC ⟨(l, i, j), by simp [hS], rfl⟩)
  set Y := Ω.map Complex.im with hY
  have e : Y = (shifted_integer_matrix l)⁻¹ * (shifted_integer_matrix l * Y * (shifted_integer_matrix l)ᵀ) * ((shifted_integer_matrix l)⁻¹)ᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ (shifted_integer_matrix_det_is_unit l),
      Matrix.one_mul, Matrix.mul_assoc,
      ← transpose_mul, nonsing_inv_mul _ (shifted_integer_matrix_det_is_unit l), transpose_one, Matrix.mul_one]
  have q : ∀ a b, |(shifted_integer_matrix l * Y * (shifted_integer_matrix l)ᵀ) a b| ≤ B := fun a b => by
    have : (shifted_integer_matrix l * Y * (shifted_integer_matrix l)ᵀ) a b = shifted_integer_matrix l a ⬝ᵥ Y *ᵥ shifted_integer_matrix l b := by
      rw [Matrix.mul_assoc]; rfl
    rw [this]
    exact cauchy_schwarz_positive_form_cone_integer_matrix (imaginary_part_matrix_symmetric h.1) (imaginary_part_matrix_pos_semi_def h.1) (hl' a)
      (hl' b)
  have : (Ω i j).im = Y i j := rfl
  rw [this, e, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, transpose_apply]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (q a b) (abs_nonneg _)

theorem cone_large_norm_implies_small_quadratic_form (d : 8 ∣ r) (z : r ≠ 0) {K : ℕ}
    (h : positive_definite_bound K Ω) {η μ : ℝ}
    (m : Real.exp (-μ) * (8 * K + 8) ^ g < η) (k : quadradic_density_property fun b =>
      η ≤ ‖cone_gaussian_eval r Ω b‖) (i : Fin g) :
    ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ 64 * μ := by
  obtain ⟨t, rfl⟩ := d
  have t0 : 0 < t := by omega
  obtain ⟨b, hb, hη⟩ :=
    k (fun j => if j = i then ⟨t, by omega⟩ else ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)
  have h1 : ∀ j, ∃ n : ℤ, 8 * (cast_rat_to_real_pair (scale_lattice_point_rat b)).1 j = 2 *
    (n : ℝ) + if j = i then 1 else 0 := fun j => by
    obtain ⟨n, hn⟩ := hb.1 j (Set.mem_univ _)
    refine ⟨n, ?_⟩
    have diagonal_torus_element_root_group_frobenius : (t : ℚ) ≠ 0 := by positivity
    have : 8 * (scale_lattice_point_rat b).1 j = 2 * (n : ℚ) + if j = i then 1 else 0 := by
      simp only [zsmul_eq_mul, mul_one, Prod.smul_fst, Prod.fst_sub, Pi.smul_apply,
        Pi.sub_apply] at hn
      rw [hn]
      generalize (scale_lattice_point_rat b).1 j = x
      simp only [scale_lattice_point_rat]
      split_ifs
      · simp; field_simp; ring
      · simp; ring
    have h2 := congrArg (Rat.cast : ℚ → ℝ) this
    simp only [cast_rat_to_real_pair]
    split_ifs at h2 ⊢ <;> exact_mod_cast h2
  choose n hn using h1
  by_contra H
  push Not at H
  refine absurd (hη.trans (cone_function_norm_bound h (cast_rat_to_real_pair (scale_lattice_point_rat b))
    (μ := μ) fun l => ?_)) (not_le.2 m)
  have := (H fun j => 4 * l j + n j).le
  have e : (fun j => 2 * ((4 * l j + n j : ℤ) : ℝ) + if j = i then 1 else 0) =
      (8 : ℝ) • ((fun i => (l i : ℝ)) + (cast_rat_to_real_pair (scale_lattice_point_rat b)).1) := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, hn]
    push_cast
    ring
  rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  linarith

theorem cone_large_norm_compact_set (g : ℕ) (d : 8 ∣ r) (z : r ≠ 0) {η : ℝ} (e : 0 < η) :
    ∃ C : Set (Matrix (Fin g) (Fin g) ℂ),
    IsCompact C ∧ (∀ Ω ∈ C, valid_kahler_potential Ω) ∧ ∀ Ω, bounded_cone_matrix Ω → (quadradic_density_property fun b =>
      η ≤ ‖cone_gaussian_eval r Ω b‖) → Ω ∈ C := by
  set K := 2 * (g + 1) ^ g
  obtain ⟨μ, m⟩ : ∃ μ : ℝ, Real.exp (-μ) * (8 * K + 8) ^ g < η := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((8 * K + 8 : ℝ) ^ g)).eventually
      (gt_mem_nhds (by simpa using e))
    exact this.exists
  obtain ⟨C, hC⟩ := imaginary_part_uniform_bound_cone_integer_matrix g K (64 * μ)
  refine ⟨{Ω | (∀ i j, Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)) ∧ Ωᵀ = Ω ∧
    ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}, ?_, ?_, ?_⟩
  · have c : IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | ∀ i j,
      Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)} :=
      isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
        isCompact_closedBall (0 : ℂ) (1 + C)
    refine c.inter_right (IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) ?_)
    have : IsClosed (⋂ x : Fin g → ℝ,
        {Ω : Matrix (Fin g) (Fin g) ℂ | x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}) :=
      isClosed_iInter fun x => isClosed_le continuous_const (by
        simp only [dotProduct, mulVec, map_apply]
        fun_prop)
    rw [← Set.ofPred_forall] at this
    exact this
  · rintro Ω ⟨-, s, p⟩
    have s' : Ω.IsSymm := s
    refine ⟨s', Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact s'.map _
    · have h1 : 0 < x ⬝ᵥ x := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hx
      simp only [star_trivial]
      exact pos_of_mul_pos_left (h1.trans_le ((p x).trans_eq (mul_comm _ _))) (Nat.cast_nonneg K)
  · intro Ω h k
    refine ⟨fun i j => ?_, h.1.1.1, h.1.2⟩
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (h.2 i j) (hC Ω h.1 (cone_large_norm_implies_small_quadratic_form d z h.1 m k) i j))

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership.Cone

end

end

end
