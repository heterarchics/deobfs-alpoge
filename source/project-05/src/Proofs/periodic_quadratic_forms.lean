import Proofs.gauss_sum_nonvanishing
import Proofs.quadratic_form_lattice_matrix

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : phase_space_pair ν → ℂ}

structure periodic_function_structure (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : phase_space_pair ν → ℂ) : Prop where
  gaussians_is_gaussian : oscillatory_integrand_class Ω k F
  period : ∀ l, gauss_kernel_twist k ((N : ℝ) • cast_integer_to_real_pair l) F = F

omit [DecidableEq ν] in
theorem arithmetic_identity (h : Ω.IsSymm) (a : phase_space_pair ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ embed_real_to_complex_gaussian_sum_identities a.2 =
      embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • shifted_momentum Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + embed_real_to_complex_gaussian_sum_identities a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + embed_real_to_complex_gaussian_sum_identities a.1 := by
    funext i; simp [embed_real_to_complex_gaussian_sum_identities, two_mul]
  rw [e₁, e₂, shifted_momentum]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    symmetric_bilinear_form_swap h (embed_real_to_complex_gaussian_sum_identities a.1) L]
  ring

omit [DecidableEq ν] in
theorem equals_matrix_quadratic_forms (h : valid_kahler_potential Ω) (a : phase_space_pair ν) (b : pair_of_fin_functions ν N) :
    lift_to_away_den N Ω a b = gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted Ω) a := by
  simp only [lift_to_away_den, param_matrix, of_apply, gauss_kernel_twist, gaussian_sum_kernel, gauss_sum_shifted, gauss_sum_theta, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← is_additive_to_multiplicative]
  exact tsum_congr fun l => by rw [arithmetic_identity h.1 (a + scale_lattice_point b) fun i => l i]

theorem nonzero_matrix_quadratic_forms_3 (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0) (a : phase_space_pair ν) :
    lift_to_away_den N Ω a ≠ 0 := by
  have e : lift_to_away_den N Ω a = gauss_sum_eval_scaled N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [equals_matrix_quadratic_forms h, gauss_sum_eval_scaled, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.even_degree_nonvanishing hN N₀ _

theorem is_periodic (h : valid_kahler_potential Ω) (hN : Even N) (b : pair_of_fin_functions ν N) :
    periodic_function_structure N Ω 1 fun a => lift_to_away_den N Ω a b := by
  simp only [equals_matrix_quadratic_forms h]
  refine ⟨by simpa using h.theta_analytic_one.gauss_kernel_twist h (scale_lattice_point
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := canonical_rep_times_m_is_embedding b
  obtain ⟨j, hj⟩ := hN
  have e := theta_shift_lattice_formula h (scale_lattice_point b) a ((N : ℤ) • l)
  rw [lattice_map_smul_gaussian_sum_identities, Int.cast_natCast, bilinear_smul_right,
    ← bilinear_smul_left (scale_lattice_point b), hu, bilinear_on_lattice_components,
    ← integer_power_neg_one] at e
  rw [gauss_kernel_twist, e, ← mul_assoc, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative,
    periodic_mod_two (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), complex_exp_zero, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace periodic_function_structure

section
omit [DecidableEq ν]

theorem const (c : ℂ) : periodic_function_structure N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [complex_exp_zero]⟩, fun l => funext fun a => by
    simp [gauss_kernel_twist, complex_exp_zero]⟩

theorem zero_2 : periodic_function_structure N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [gauss_kernel_twist]⟩

theorem mul (hF : periodic_function_structure N Ω k F) (hG : periodic_function_structure N Ω k' G) :
    periodic_function_structure N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.gaussians_is_gaussian
  obtain ⟨g, g₁, g₂⟩ := hG.gaussians_is_gaussian
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, is_additive_to_multiplicative]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [gauss_kernel_twist, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, is_additive_to_multiplicative]
    ring

theorem finset_prod_x {α : Type} (s : Finset α) {d : α → ℕ} {F : α → phase_space_pair ν → ℂ} (hF : ∀ i ∈ s,
    periodic_function_structure N Ω (d i) (F i)) :
    periodic_function_structure N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : periodic_function_structure N Ω k F) (n : ℕ) : periodic_function_structure N Ω (n * k) (F ^ n) := by
  simpa using finset_prod_x (Finset.range n) fun _ _ => hF

end

theorem add (hF : periodic_function_structure N Ω k F) (hG : periodic_function_structure N Ω k G) : periodic_function_structure N Ω k (F + G) :=
  ⟨hF.gaussians_is_gaussian.add hG.gaussians_is_gaussian, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [gauss_kernel_twist, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : phase_space_pair ν → σ → ℂ} (hx : ∀ v,
    periodic_function_structure N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      periodic_function_structure N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) zero_2 fun d hd => ?_
  have := (const (Q.coeff d)).mul (finset_prod_x d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem product_nonzero_weighted_homogeneous_algebra (h : valid_kahler_potential Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    phase_space_pair ν → ℂ}
    (hF : ∀ i ∈ s, periodic_function_structure N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).gaussians_is_gaussian.mul_T_ne_zero h (finset_prod_x s fun j hj => hF j (by simp [hj])).gaussians_is_gaussian (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem plus_two_bounded_by_l (h : valid_kahler_potential Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → phase_space_pair ν → ℂ}
    (hF : ∀ i, periodic_function_structure N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.linear_independent_theta_bound (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).gaussians_is_gaussian
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst, complex_map_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [gauss_kernel_twist, smul_add, bilinear_smul_left, bilinear_smul_right]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end periodic_function_structure

theorem homogeneous_composition_bound (h : valid_kahler_potential Ω) (hN : Even N) {σ : Type} (f : σ →
    pair_of_fin_functions ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : periodic_function_structure N Ω k fun a => eval (lift_to_away_den N Ω a ∘ f) Q :=
  periodic_function_structure.eval (w := 1) (fun v => is_periodic h hN (f v)) hQ

theorem product_nonzero_composition (h : valid_kahler_potential Ω) (hN : Even N) {σ : Type} (f : σ →
    pair_of_fin_functions ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (lift_to_away_den N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (lift_to_away_den N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (lift_to_away_den N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (homogeneous_composition_bound h hN f hQ).gaussians_is_gaussian.mul_T_ne_zero h
    (homogeneous_composition_bound h hN f hQ').gaussians_is_gaussian
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : phase_space_pair ν → ℂ}

structure periodic_invariant_structure (m : ℕ) (Ω : Matrix ν ν ℂ) (G : phase_space_pair ν → ℂ) : Prop where
  gaussians_is_gaussian : oscillatory_integrand_class Ω 1 G
  period : ∀ l, gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) G = G
  h_periodic_invariance : ∀ u, gauss_kernel_twist 1 (cast_integer_to_real_pair (u, 0)) G = G

theorem translation_commute (l l' : (ν → ℤ) × (ν → ℤ)) (G : phase_space_pair ν → ℂ) :
    gauss_kernel_twist 1 (cast_integer_to_real_pair l) (gauss_kernel_twist 1 (cast_integer_to_real_pair l') G) = gauss_kernel_twist 1
      (cast_integer_to_real_pair l') (gauss_kernel_twist 1 (cast_integer_to_real_pair l) G) := by
  rw [gaussian_integral_composition, gaussian_integral_composition, add_comm,
    bilinear_antisymmetric (cast_integer_to_real_pair l), bilinear_on_lattice_components,
    periodic_mod_two (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem periodic_invariant_structure.periodic_invariant_second_component_zero [NeZero m] (hG : periodic_invariant_structure m Ω G) (h : valid_kahler_potential Ω)
    (hm : Even m) {b : pair_of_fin_functions ν m}
    (hb : twisted_sum_over_cosets b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := twisted_sum_is_scalar_times_transformed h hm hG.gaussians_is_gaussian hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : gauss_kernel_twist 1 (cast_integer_to_real_pair (Pi.single i 1, 0)) (twisted_sum_over_cosets b G) = twisted_sum_over_cosets b G := by
    rw [twisted_sum_over_cosets, translation_sum_compat]
    exact Finset.sum_congr rfl fun c _ => by
      rw [twisted_translation_def, translation_smul_compat, translation_smul_compat,
        translation_commute, hG.h_periodic_invariance]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [gauss_kernel_twist, Pi.smul_apply, theta_shift_lattice_formula h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair (Pi.single i 1, 0)) w) * complex_exponential_factor
    (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← is_additive_to_multiplicative, Complex.ofReal_one, one_mul, add_neg_cancel, complex_exp_zero]
  obtain ⟨z, hz⟩ :=
    unit_character_implies_integer (r := symplectic_form_gaussian_sum_identities (scale_lattice_point b)
    (cast_integer_to_real_pair (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - complex_exponential_factor ((2 * symplectic_form_gaussian_sum_identities (scale_lattice_point b)
      (cast_integer_to_real_pair (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * gauss_kernel_twist 1 (scale_lattice_point b) (gauss_sum_shifted Ω) w * e₂))
  rw [lattice_map_first_basis_is_id] at hz
  simp only [symplectic_form_gaussian_sum_identities, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    scale_lattice_point] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem periodic_invariant_structure.quadratic_func_zero_at_zero (hG : periodic_invariant_structure m Ω G) (hG' : periodic_invariant_structure m Ω G')
    (h : valid_kahler_potential Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (pair_of_fin_functions ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_twisted_cosets_equals_cardinality (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := twisted_sum_is_scalar_times_transformed h hm hG.gaussians_is_gaussian hG.period b
  have hP : ∀ u : ν → ℤ, twisted_sum_over_cosets b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [twisted_sum_over_cosets, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : phase_space_pair ν) + cast_integer_to_real_pair (pair_nat_to_int_cast d) =
        (fun i => (((u + (m : ℤ) • (pair_nat_to_int_cast d).1) i : ℤ) : ℝ) / m, fun i =>
          ((pair_nat_to_int_cast d).2 i : ℝ)) := by
      ext i
      · simp only [cast_integer_to_real_pair, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [cast_integer_to_real_pair]
    simp only [twisted_translation_def, gauss_kernel_twist, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (sum_twisted_cosets_equals_cardinality (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := twisted_sum_is_scalar_times_transformed h hm hG'.gaussians_is_gaussian hG'.period b'
  have e : ((fun i => ((pair_nat_to_int_cast b').1 - (pair_nat_to_int_cast b).1) i / m,
    0) : phase_space_pair ν) + scale_lattice_point b = 0 + scale_lattice_point b' := by
    ext i
    · simp [scale_lattice_point, pair_nat_to_int_cast, sub_div]
    · simp [scale_lattice_point, hG.periodic_invariant_second_component_zero h hm hb, hG'.periodic_invariant_second_component_zero h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((pair_nat_to_int_cast b').1 - (pair_nat_to_int_cast b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, gauss_kernel_twist, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (complex_exp_never_zero _)] at e'
  rw [hc', Pi.smul_apply, gauss_kernel_twist, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem periodic_function_structure.growth_bound_implies_periodic_invariant (hF : periodic_function_structure N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    periodic_invariant_structure (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : phase_space_pair ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • cast_integer_to_real_pair l →
      (gauss_kernel_twist 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [gauss_kernel_twist, symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.gaussians_is_gaussian
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : shifted_momentum Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • shifted_momentum
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [shifted_momentum, complex_map_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, complex_map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [cast_integer_to_real_pair]
    · simp only [cast_integer_to_real_pair, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [cast_integer_to_real_pair]

theorem periodic_function_structure.nonzero_at_lattice_point_divisibility (hF : periodic_function_structure N Ω k F) (h : valid_kahler_potential Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (scaled_lattice_vector_matrix_quadratic_forms_3 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : valid_kahler_potential ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 h hN N₀ 0)
  have hF' := (is_periodic h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.growth_bound_implies_periodic_invariant N₀ k₀).quadratic_func_zero_at_zero (hF'.growth_bound_implies_periodic_invariant N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem periodic_function_structure.nonzero_at_lattice_point_factorial (hF : periodic_function_structure N Ω k F) (h : valid_kahler_potential Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (scaled_lattice_vector_matrix_quadratic_forms_3 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := is_periodic h hN b
    exact ((hF.mul hb').nonzero_at_lattice_point_divisibility h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.gaussians_is_gaussian.mul_T_ne_zero h hb'.gaussians_is_gaussian F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.nonzero_at_lattice_point_divisibility h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem slice_weighted_homogeneous_bound (h : valid_kahler_potential Ω) (hN : Even N)
    {H : MvPolynomial (ρ × pair_of_fin_functions ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → phase_space_pair ν) (i : ρ) :
    periodic_function_structure N Ω (d i) fun t => eval (fun v => lift_to_away_den N Ω (Function.update a i t v.1) v.2) H := by
  refine periodic_function_structure.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases boolean_component_weight : v.1 = i
    · simpa [boolean_component_weight] using is_periodic h hN v.2
    · simpa [boolean_component_weight, Ne.symm boolean_component_weight] using periodic_function_structure.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem weight_bounded_by_total_degree {H : MvPolynomial (ρ × pair_of_fin_functions ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem weighted_homogeneous_nonvanishing_instance : weighted_homogeneous_nonvanishing_matrix_quadratic_forms_4 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → phase_space_pair (Fin g),
      (∀ i ∈ s, a i = scaled_lattice_vector_matrix_quadratic_forms_3 M (l i)) ∧ eval (fun v => lift_to_away_den N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => slice_weighted_homogeneous_bound h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (periodic_function_structure.finset_prod_x S sec).nonzero_at_lattice_point_factorial h hN M₀ hM
        ((Finset.sum_le_sum fun H m => weight_bounded_by_total_degree (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (periodic_function_structure.product_nonzero_weighted_homogeneous_algebra h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
          simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end matrix_quadratic_forms

end
