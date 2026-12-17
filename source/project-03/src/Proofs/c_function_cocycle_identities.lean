import Proofs.theta_function_lattice_4
import Proofs.standard_etale_chart
import Proofs.gaussian_class_analytic

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}
namespace c_function_identities

section
variable {G : Type} [AddCommGroup G] {c : G → ℂ} (c0 : ∀ a, c a ≠ 0)
  (q : ∀ a b, c (a + b) * c (a - b) * c 0 ^ 2 = c a ^ 2 * c b ^ 2)
include c0 q

theorem pow (a b : G) (n : ℕ) : c (a + n • b) = (c (a + b) / c (a - b)) ^ n * c (a - n • b) := by
  have poly_f := div_ne_zero (c0 (a + b)) (c0 (a - b))
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [one_nsmul, pow_one, div_mul_cancel₀ _ (c0 _)]
  | more n h1 h2 =>
    have e1 := q (a + (n + 1) • b) b
    have e2 := q (a - (n + 1) • b) b
    rw [show a + (n + 1) • b + b = a + (n + 2) • b by simp only [succ_nsmul]; abel,
      show a + (n + 1) • b - b = a + n • b by simp only [succ_nsmul]; abel, h1, h2] at e1
    rw [show a - (n + 1) • b + b = a - n • b by simp only [succ_nsmul]; abel,
      show a - (n + 1) • b - b = a - (n + 2) • b by simp only [succ_nsmul]; abel] at e2
    generalize c (a + b) / c (a - b) = r at *
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero n poly_f) (c0 (a - n • b)))
      (pow_ne_zero 2 (c0 0))) ?_
    linear_combination e1 - r ^ (2 * n + 2) * e2

theorem c_function_even (a : G) : c (-a) = c a := by
  have e := q 0 a
  rw [zero_add, zero_sub] at e
  refine mul_right_cancel₀ (mul_ne_zero (c0 a) (pow_ne_zero 2 (c0 0))) ?_
  linear_combination e

theorem c_smul_formula (b : G) (n : ℕ) : c (n • b) = (c b / c 0) ^ n ^ 2 * c 0 := by
  have z := c0 0
  have poly_f := div_ne_zero (c0 b) z
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [z]
  | more n h1 h2 =>
    have e := q ((n + 1) • b) b
    rw [← succ_nsmul, show (n + 1) • b - b = n • b by rw [succ_nsmul, add_sub_cancel_right], h1, h2,
      ← div_mul_cancel₀ (c b) z] at e
    simp only [mul_div_cancel_right₀ _ z] at e
    generalize c b / c 0 = r at *
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (n ^ 2) poly_f) (pow_ne_zero 3 z)) ?_
    linear_combination e

theorem combined_construction {ρ : G → G → ℂ} {L : AddSubgroup G} (r₁ : ∀ a a' b, ρ (a + a') b = ρ a b * ρ a' b)
    (r₂ : ∀ a b, ρ a b * ρ b a = 1) (r₃ : ∀ a, ρ a a = 1)
    (affine_transform : ∀ a, ∀ l ∈ L, c (a + l) = ρ a l * c a) {n : ℕ} {a b : G} (ha : (n * (4 * n)) • a ∈ L)
    (hb : (n * (4 * n)) • b ∈ L) : c ((4 * n) • a) = c 0 ∧ ρ ((4 * n) • a) ((4 * n) • b) = 1 := by
  have poly_f : ∀ a b, ρ a b ≠ 0 := fun a b => left_ne_zero_of_mul_eq_one (r₂ a b)
  have z : ∀ b, ρ 0 b = 1 := fun b => mul_left_cancel₀ (poly_f 0 b) (by rw [← r₁, add_zero, mul_one])
  have p1 : ∀ (k : ℕ) a b, ρ (k • a) b = ρ a b ^ k := fun k a b => by
    induction k with
    | zero => rw [zero_nsmul, z, pow_zero]
    | succ k ih => rw [succ_nsmul, r₁, ih, pow_succ]
  have p2 : ∀ (k : ℕ) a b, ρ a (k • b) = ρ a b ^ k := fun k a b => by
    rw [eq_inv_of_mul_eq_one_left (r₂ a _), p1, eq_inv_of_mul_eq_one_left (r₂ a b), inv_pow]
  have term_neg_x : ∀ a b, ρ a (-b) = ρ b a := fun a b => by
    rw [eq_inv_of_mul_eq_one_left (r₂ a _), inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [← r₁, neg_add_cancel, z])
  generalize hK : n * (4 * n) = K at ha hb
  constructor
  · have e1 := affine_transform 0 _ ha
    have e2 := affine_transform a _ ha
    rw [zero_add, z, one_mul, c_smul_formula c0 q, mul_eq_right₀ (c0 0)] at e1
    rw [p2, r₃, one_pow, one_mul, ← succ_nsmul', c_smul_formula c0 q, ← eq_div_iff (c0 0),
      show (K + 1) ^ 2 = K ^ 2 + 2 * K + 1 by ring, pow_succ, pow_add, e1, one_mul,
      mul_eq_right₀ (div_ne_zero (c0 a) (c0 0))] at e2
    rw [c_smul_formula c0 q, show (4 * n) ^ 2 = 2 * K * 2 by rw [← hK]; ring, pow_mul, e2, one_pow, one_mul]
  · have k : ∀ a b, K • b ∈ L → ρ a b ^ K = (c (a + b) / c (a - b)) ^ K * ρ b a ^ K :=
      fun a b hb => by
        have e := pow c0 q a b K
        rw [affine_transform a _ hb, sub_eq_add_neg a (K • b), affine_transform a _ (neg_mem hb), term_neg_x, p1, p2,
          ← mul_assoc] at e
        exact mul_right_cancel₀ (c0 a) e
    have e1 := k a b hb
    have e2 := k b a ha
    rw [add_comm b, ← neg_sub a, c_function_even c0 q] at e2
    have eval_rename_sum_inr_eq_aeval_map : ρ a b ^ K * ρ b a ^ K = 1 := by rw [← mul_pow, r₂, one_pow]
    rw [p1, p2, ← pow_mul, show 4 * n * (4 * n) = K * 4 by rw [← hK]; ring, pow_mul]
    generalize ρ a b ^ K = x, ρ b a ^ K = y, (c (a + b) / c (a - b)) ^ K = t at *
    have bounded_rational_projection_from_linear_map : x * x = y * y := by linear_combination x * e1 - y * e2
    linear_combination x ^ 2 * bounded_rational_projection_from_linear_map + (x * y + 1) * eval_rename_sum_inr_eq_aeval_map

end

theorem weighted_homogeneous_eval_scaling_c_function_identities {J : Type} [Fintype J] {P : MvPolynomial (J ⊕ J) ℂ}
    (h : P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) (2, 2))
    (f : ℂ →+* ℂ) (s t : ℂ) (x y : J → ℂ) : P.eval₂ f (Sum.elim (s • x) (t • y)) =
      s ^ 2 * t ^ 2 * P.eval₂ f (Sum.elim x y) := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e := h (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp [Prod.fst_sum, Prod.snd_sum] at e1 e2
  simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e1, e2]
  ring

section
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem relation_sum_backward (f : ℂ →+* ℂ) {v : E → J → ℂ} (h : ∀ i, Differentiable ℂ (v · i))
    (P : MvPolynomial J ℂ) : Differentiable ℂ fun x => P.eval₂ f (v x) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.fun_mul (h i)

theorem boltzmann_factor {W : Set E} {p q : E → J → ℂ} {c : E → ℂ} (hp : ∀ i, DifferentiableOn ℂ (p · i) W)
    (hq : ∀ i, DifferentiableOn ℂ (q · i) W) (h₀ : ∀ z ∈ W, q z ≠ 0)
    (h : ∀ z ∈ W, p z = c z • q z) : DifferentiableOn ℂ c W := fun x hx => by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h₀ x hx)
  have k : ∀ z ∈ W, q z i ≠ 0 → c z = p z i * (q z i)⁻¹ := fun z hz n => by
    rw [h z hz, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ n]
  refine ((hp i x hx).fun_mul ((hq i x hx).fun_inv hi)).congr_of_eventuallyEq ?_ (k x hx hi)
  filter_upwards [self_mem_nhdsWithin, (hq i x hx).continuousWithinAt.eventually_ne hi] using k

end

theorem mem_implies_exists_l {a : V (Fin g)} (h : a ∈ polarization_lattice g) : ∃ l, a = energy_vector l := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [energy_vector]⟩
  | add x y _ _ hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l + l', by ext <;> simp [energy_vector]⟩
  | neg x _ hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨-l, by ext <;> simp [energy_vector]⟩

noncomputable def prod_basis_fun_def (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem linear_map_from_subgroup {Γ : AddSubgroup (V (Fin g) × V (Fin g))} (h : ∀ a, ∃ a', (a, a') ∈ Γ) {K : ℕ}
    (hK : K ≠ 0) : ∃ U : V (Fin g) →ₗ[ℝ] V (Fin g), ∀ a, K • a ∈ polarization_lattice g → (a, U a) ∈ Γ := by
  have K0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK
  choose m hm using fun i => h ((K : ℝ)⁻¹ • prod_basis_fun_def g i)
  refine ⟨(prod_basis_fun_def g).constr ℝ fun i => (K : ℝ) • m i, fun a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_implies_exists_l ha
  have e : energy_vector l = ∑ i, Sum.elim l.1 l.2 i • prod_basis_fun_def g i :=
    ((prod_basis_fun_def g).sum_repr _).symm.trans (Finset.sum_congr rfl fun i _ => by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      rcases i with i | i <;> simp [prod_basis_fun_def, energy_vector])
  rw [e, ← Nat.cast_smul_eq_nsmul ℝ, ← eq_inv_smul_iff₀ K0] at hl
  convert sum_mem fun i (_ : i ∈ Finset.univ) => zsmul_mem (hm i) (Sum.elim l.1 l.2 i) using 1
  refine Prod.ext ?_ ?_ <;> simp only [hl, Finset.smul_sum, smul_comm (K : ℝ)⁻¹, map_sum, map_zsmul,
    map_smul, Module.Basis.constr_basis, Prod.smul_mk, Prod.fst_sum, Prod.snd_sum, inv_smul_smul₀ K0,
    smul_inv_smul₀ K0]

theorem bilinear_c_function_identities (z z' y y' : Fin g → ℂ) :
    hermitian_form_bilinear H (z + z') (y + y') = hermitian_form_bilinear H z y + hermitian_form_bilinear H z y' + hermitian_form_bilinear H z' y + hermitian_form_bilinear H z' y' := by
  simp only [hermitian_form_bilinear, star_add, mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem hermitian_symmetry_c_function_identities (h : H.IsHermitian) (z y : Fin g → ℂ) : hermitian_form_bilinear H y z = starRingEnd ℂ (hermitian_form_bilinear H z y) := by
  rw [hermitian_form_bilinear, hermitian_form_bilinear, starRingEnd_apply, ← star_dotProduct_star, star_star, star_mulVec, h.eq,
    dotProduct_mulVec]

theorem gaussians_is_gaussian (sym_implies : symmetric_positive_definite_imaginary Ω) (h : H.IsHermitian)
    (k : ∀ a b, (hermitian_form_bilinear H (affine_transform Ω a) (affine_transform Ω b)).im = 16 * sym a b) : ∃ f : (Fin g → ℂ) → ℂ,
      Differentiable ℂ f ∧ ∀ a, f (affine_transform Ω a) = hermitian_form_bilinear H (affine_transform Ω a) (affine_transform Ω a) +
        32 * Complex.I * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a) := by
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  let v : (Fin g → ℂ) → Fin g → ℂ := fun y => star y ᵥ* H + (32 * Complex.I) • embed_real_to_complex_complex_exponential_fundamentals (P.symm y).1
  have e : ∀ a b, v (P b) ⬝ᵥ P a = hermitian_form_bilinear H (P a) (P b) + 32 * Complex.I * (embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ P a) :=
    fun a b => by simp [v, hermitian_form_bilinear, dotProduct_mulVec]
  have alternating_dot_product : ∀ y z, v y ⬝ᵥ z = v z ⬝ᵥ y := fun y z => by
    obtain ⟨b, rfl⟩ := P.surjective y
    obtain ⟨a, rfl⟩ := P.surjective z
    have e1 := Complex.sub_conj (hermitian_form_bilinear H (P a) (P b))
    have e2 : embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a.1 = embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals b.1 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, sym_implies.1.eq, dotProduct_comm]
    have eval_rename_sum_inr_eq_aeval_map : ((sym a b : ℝ) : ℂ) = embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b.2 - embed_real_to_complex_complex_exponential_fundamentals b.1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals a.2 := by
      simp [sym, embed_real_to_complex_complex_exponential_fundamentals, dotProduct, mul_comm]
    rw [e, e, hermitian_symmetry_c_function_identities h (P a)]
    rw [hP] at e1 ⊢
    rw [k] at e1
    push_cast at e1
    simp only [affine_transform, dotProduct_add] at e1 ⊢
    linear_combination e1 + 32 * Complex.I * e2 + 32 * Complex.I * eval_rename_sum_inr_eq_aeval_map
  refine ⟨fun z => ∑ i, z i * (v (Pi.single i 1) ⬝ᵥ z), ?_, fun a => ?_⟩
  · simp only [dotProduct]
    fun_prop
  · rw [← hP, ← e]
    simp only [alternating_dot_product (Pi.single _ 1), dotProduct_single, mul_one]
    exact dotProduct_comm _ _

end c_function_identities

end group_action_lifting.T
