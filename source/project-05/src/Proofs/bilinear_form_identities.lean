import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Proofs.gaussian_sum_bilinear_identities

section

open multivariate_polynomial_homogeneous.analytic_divisibility_contour
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex Matrix Topology

theorem four_term_functional_equation_extension {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have one_le_I1 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have three_le_two_pow_I1 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have choice_I2_lower_bound : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have choice_alpha_exponential_bound : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := choice_I2_lower_bound (x + y) x a (by simpa using b)
    have q := choice_I2_lower_bound (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have choice_lower_bound : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨derivation_pair_in_closure, total_scale⟩, power_p_minus_one_in_closure⟩, four_vector_interleave⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (one_le_I1 0)).inter_of_isOpen_right (d2 t) (three_le_two_pow_I1 t)).nonempty
    have a := choice_alpha_exponential_bound _ _ derivation_pair_in_closure total_scale
    have b := choice_alpha_exponential_bound _ _ power_p_minus_one_in_closure four_vector_interleave
    have c := choice_alpha_exponential_bound _ _ derivation_pair_in_closure power_p_minus_one_in_closure
    have d := choice_alpha_exponential_bound _ _ total_scale four_vector_interleave
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, choice_lower_bound, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, choice_lower_bound, choice_alpha_exponential_bound _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem zero_set_complement_dense {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    differentiable_on_implies_analytic_on_nhd_analytic_divisibility_contour isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

omit [DecidableEq n] in
theorem bilinear_form_add_left_gaussian_sum_identities_2 (a b c : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities (a + b) c = symplectic_form_gaussian_sum_identities a c + symplectic_form_gaussian_sum_identities b c := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem bilinear_form_add_right_gaussian_sum_identities (a b c : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities a (b + c) = symplectic_form_gaussian_sum_identities a b + symplectic_form_gaussian_sum_identities a c := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem bilinear_form_smul_left_gaussian_sum_identities_2 (r : ℝ) (a b : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities (r • a) b = r * symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem bilinear_form_smul_right_gaussian_sum_identities_2 (r : ℝ) (a b : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities a (r • b) = r * symplectic_form_gaussian_sum_identities a b := by
  simp only [symplectic_form_gaussian_sum_identities, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem bilinear_form_antisymmetric_gaussian_sum_identities_2 (a b : phase_space_pair n) :
    symplectic_form_gaussian_sum_identities a b = - symplectic_form_gaussian_sum_identities b a := by
  simp only [symplectic_form_gaussian_sum_identities]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem bilinear_form_zero_right_gaussian_sum_identities (a : phase_space_pair n) : symplectic_form_gaussian_sum_identities a 0 = 0 := by simp [symplectic_form_gaussian_sum_identities]

theorem neg_one_pow_sq_eq_one_gaussian_sum_identities (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem theta_shift_transformation_gaussian_sum_identities (h : valid_kahler_potential Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : phase_space_pair n) :
    gauss_sum_shifted Ω (y + cast_integer_to_real_pair l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * complex_exponential_factor
      (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l) y : ℝ)) * gauss_sum_shifted Ω y := by
  have := congrFun (h.theta_shift_sign l) y
  simp only [gauss_kernel_twist, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← is_additive_to_multiplicative]
  simp [complex_exp_zero]

theorem theta_four_product_integral_identity (h : valid_kahler_potential Ω) {a b c d : phase_space_pair n}
    (hs : a + b + c + d = 0) :
    oscillatory_integrand_class Ω 1 fun x => gauss_sum_shifted Ω ((1 / 2 : ℝ) • x + a) * gauss_sum_shifted Ω
      ((1 / 2 : ℝ) • x + b) *
      gauss_sum_shifted Ω ((1 / 2 : ℝ) • x + c) * gauss_sum_shifted Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have := oscillatory_integrand_class.finset_prod_x (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => gauss_kernel_twist 1 (![a, b, c, d] i) (gauss_sum_shifted Ω)) (fun i =>
      h.theta_analytic_one.gauss_kernel_twist h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, bilinear_form_smul_left_gaussian_sum_identities_2,
        bilinear_form_smul_right_gaussian_sum_identities_2, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, gauss_kernel_twist, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : complex_exponential_factor (symplectic_form_gaussian_sum_identities a y) * complex_exponential_factor (symplectic_form_gaussian_sum_identities b y) * complex_exponential_factor
    (symplectic_form_gaussian_sum_identities c y) * complex_exponential_factor (symplectic_form_gaussian_sum_identities d y) = 1 := by
    rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← bilinear_form_add_left_gaussian_sum_identities_2, ← bilinear_form_add_left_gaussian_sum_identities_2, ← bilinear_form_add_left_gaussian_sum_identities_2, hs, bilinear_form_antisymmetric_gaussian_sum_identities_2,
      bilinear_form_zero_right_gaussian_sum_identities]
    simp [complex_exp_zero]
  linear_combination (-(gauss_sum_shifted Ω (y + a) * gauss_sum_shifted Ω (y + b) * gauss_sum_shifted Ω
    (y + c) * gauss_sum_shifted Ω (y + d))) * e

theorem theta_product_expansion_even (h : valid_kahler_potential Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : phase_space_pair n} (hs : a + b + c + d = 0) :
    ∃ e : pair_of_fin_functions n m → ℂ, ∀ x : phase_space_pair n, ∑ i, e i * gauss_sum_eval_scaled m Ω x i =
      gauss_sum_shifted Ω ((m / 2 : ℝ) • x + a) * gauss_sum_shifted Ω ((m / 2 : ℝ) • x + b) *
      gauss_sum_shifted Ω ((m / 2 : ℝ) • x + c) * gauss_sum_shifted Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.decompose_f_as_coset_sum hm h0 (theta_four_product_integral_identity h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • cast_integer_to_real_pair l) =
        (1 / 2 : ℝ) • x + cast_integer_to_real_pair ((k : ℤ) • l) := by
      ext i <;> simp [cast_integer_to_real_pair] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • cast_integer_to_real_pair l = (2 : ℝ) • cast_integer_to_real_pair ((k : ℤ) • l) := by
      ext i <;> simp [cast_integer_to_real_pair] <;> ring
    simp only [gauss_kernel_twist, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have eval_rename_sum_inr_eq_aeval_map : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at eval_rename_sum_inr_eq_aeval_map
    subst eval_rename_sum_inr_eq_aeval_map
    simp only [add_right_comm y (cast_integer_to_real_pair l'), theta_shift_transformation_gaussian_sum_identities h]
    have s := neg_one_pow_sq_eq_one_gaussian_sum_identities (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : complex_exponential_factor ((1 : ℝ) * symplectic_form_gaussian_sum_identities ((2 : ℝ) • cast_integer_to_real_pair l') ((2 : ℝ) • y)) * complex_exponential_factor
      (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l') (y + a) : ℝ)) *
        complex_exponential_factor (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l') (y + b) : ℝ)) * complex_exponential_factor
          (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l') (y + c) : ℝ)) *
        complex_exponential_factor (-(symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l') (y + d) : ℝ)) = 1 := by
      have z : symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l') a + symplectic_form_gaussian_sum_identities
        (cast_integer_to_real_pair l') b + symplectic_form_gaussian_sum_identities (cast_integer_to_real_pair l') c + symplectic_form_gaussian_sum_identities
        (cast_integer_to_real_pair l') d = 0 := by
        rw [← bilinear_form_add_right_gaussian_sum_identities, ← bilinear_form_add_right_gaussian_sum_identities, ← bilinear_form_add_right_gaussian_sum_identities, hs,
          bilinear_form_zero_right_gaussian_sum_identities]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← is_additive_to_multiplicative, ← complex_exp_zero]
      congr 1
      simp only [bilinear_form_add_right_gaussian_sum_identities, bilinear_form_smul_left_gaussian_sum_identities_2, bilinear_form_smul_right_gaussian_sum_identities_2]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (gauss_sum_shifted Ω (y + a) * gauss_sum_shifted Ω (y + b) * gauss_sum_shifted Ω
      (y + c) * gauss_sum_shifted Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section

open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : alg_closure_Q →+* ℂ}

open Matrix in
theorem theta_function_transformation_law_gaussian_sum_identities {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : phase_space_pair n → ℂ} (h : valid_kahler_potential Ω) (h' : valid_kahler_potential Ω') (hm : Even m)
      (hF : oscillatory_integrand_class Ω 1 F) (hF' : oscillatory_integrand_class Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F = F) (hl' : ∀ l,
      gauss_kernel_twist 1 ((m : ℝ) • cast_integer_to_real_pair l) F' = F')
    (T : phase_space_pair n →ₗ[ℝ] phase_space_pair n) (Λ : AddSubgroup (phase_space_pair n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (cast_integer_to_real_pair l) = cast_integer_to_real_pair (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (cast_integer_to_real_pair l) = (m : ℝ) • cast_integer_to_real_pair l' → ∃ l'',
      cast_integer_to_real_pair l = (m : ℝ) • cast_integer_to_real_pair l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (complex_exponential_factor (symplectic_form_gaussian_sum_identities a b)) = complex_exponential_factor (symplectic_form_gaussian_sum_identities (T a) (T b)))
    (h₅ : ∀ l, cast_integer_to_real_pair l ∈ Λ) (h₆ : ∀ b : pair_of_fin_functions n m, scale_lattice_point b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (gauss_sum_shifted Ω a) = d * gauss_sum_shifted Ω' (T a) := by
  have k : (Fintype.card (pair_of_fin_functions n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_twisted_cosets_equals_cardinality (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := twisted_sum_is_scalar_times_transformed h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := canonical_rep_times_m_is_embedding b
  have hu' : (m : ℝ) • T (scale_lattice_point b) = cast_integer_to_real_pair (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := generalized_twisted_sum_is_scalar h' hm hF' hl' hu'
  choose r hr using fun c : pair_of_fin_functions n m => shift_decomposition_mod_m (m := m)
    (pair_nat_to_int_cast c + (2 : ℤ) • U (pair_nat_to_int_cast c))
  choose w hw using fun c => hr c 0
  simp only [show pair_nat_to_int_cast (0 : pair_of_fin_functions n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (pair_nat_to_int_cast c + (-1 : ℤ) • pair_nat_to_int_cast c') (w c + (-1 : ℤ) • w c') (by
      rw [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities]
      push_cast
      module)
    rw [← Int.cast_natCast, ← lattice_map_smul_gaussian_sum_identities] at hl
    exact coset_representative_unique_mod_shift (l := l) (by rw [← embedding_injective_gaussian_sum_identities_3 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (gauss_sum_shifted Ω a) = c * c₁ * gauss_sum_shifted Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - scale_lattice_point b))
    have e' := congrFun hc' (T (a - scale_lattice_point b))
    rw [generalized_twisted_sum, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => complex_exponential_factor (-2 * symplectic_form_gaussian_sum_identities (T (scale_lattice_point b))
        (cast_integer_to_real_pair (pair_nat_to_int_cast c))) • twisted_translation_def (pair_nat_to_int_cast c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (twisted_term_mod_shift_invariance hm hl' hu' (pair_nat_to_int_cast (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [twisted_sum_over_cosets, twisted_translation_def, gauss_kernel_twist, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (complex_exp_never_zero (symplectic_form_gaussian_sum_identities (T (scale_lattice_point b))
      (T (a - scale_lattice_point b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (pair_nat_to_int_cast l))
    rw [map_neg, map_add, bilinear_neg_left, bilinear_neg_left, bilinear_add_left_gaussian_sum_identities,
      bilinear_add_left_gaussian_sum_identities, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), integer_power_neg_one,
      map_zpow₀, map_neg,
      map_one, ← integer_power_neg_one,
        periodic_mod_two (s := ((pair_nat_to_int_cast l + (2 : ℤ) • U (pair_nat_to_int_cast l)).1 ⬝ᵥ
        (pair_nat_to_int_cast l + (2 : ℤ) • U (pair_nat_to_int_cast l)).2 :
          ℤ)) (t := ((pair_nat_to_int_cast l).1 ⬝ᵥ (pair_nat_to_int_cast l).2 : ℤ))
        ((pair_nat_to_int_cast l).1 ⬝ᵥ (U (pair_nat_to_int_cast l)).2 + (U (pair_nat_to_int_cast l)).1 ⬝ᵥ
          (pair_nat_to_int_cast l).2 + 2 * ((U (pair_nat_to_int_cast l)).1 ⬝ᵥ (U (pair_nat_to_int_cast l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end
