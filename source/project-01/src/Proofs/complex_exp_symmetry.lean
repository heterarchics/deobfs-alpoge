import Proofs.complex_exp_symmetry_2

namespace ring_automorphism_lifting.K

open Complex Matrix Topology

theorem fractal_function_is_character_on_dense_open {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have one_le_I1 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have one_le_two_pow_nat : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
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
    obtain ⟨z, ⟨⟨term_one_x, total_scale⟩, power_p_minus_one_in_closure⟩, four_vector_interleave⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (one_le_I1 0)).inter_of_isOpen_right (d2 t) (one_le_two_pow_nat t)).nonempty
    have a := choice_alpha_exponential_bound _ _ term_one_x total_scale
    have b := choice_alpha_exponential_bound _ _ power_p_minus_one_in_closure four_vector_interleave
    have c := choice_alpha_exponential_bound _ _ term_one_x power_p_minus_one_in_closure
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

theorem nonzero_set_dense_for_nonvanishing_holomorphic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_on_nhd_of_differentiable isOpen_univ hf.differentiableOn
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

theorem complex_exp_additive_to_multiplicative (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem complex_exp_nonzero (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem complex_exp_at_zero : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem sym_add_left_complex_exponential_fundamentals_2 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem sym_add_right_complex_exponential_fundamentals_2 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem sym_smul_left_complex_exponential_fundamentals_2 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_smul_right_complex_exponential_fundamentals_2 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem sym_antisymm (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem sym_zero_right (a : V n) : sym a 0 = 0 := by simp [sym]

theorem neg_one_pow_sq_eq_one_complex_exponential_fundamentals (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem gaussian_shift_identity_complex_exponential_fundamentals (h : symmetric_positive_definite_imaginary Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    relation_data_fast_growing_bounds_algebraic Ω (y + lattice_span l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (lattice_span l) y : ℝ)) * relation_data_fast_growing_bounds_algebraic Ω y := by
  have := congrFun (h.gaussian_shift_on_base l) y
  simp only [sqrt_eight_lambda_eta, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← complex_exp_additive_to_multiplicative]
  simp [complex_exp_at_zero]

theorem four_gaussian_product_integral (h : symmetric_positive_definite_imaginary Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    structure_differentiable_at_zero Ω 1 fun x => relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x + a) * relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x + b) *
      relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x + c) * relation_data_fast_growing_bounds_algebraic Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have := structure_differentiable_at_zero.prod_2 (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => sqrt_eight_lambda_eta 1 (![a, b, c, d] i) (relation_data_fast_growing_bounds_algebraic Ω)) (fun i => h.c_prime_is_valid.sqrt_eight_lambda_eta h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, sym_smul_left_complex_exponential_fundamentals_2,
        sym_smul_right_complex_exponential_fundamentals_2, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, sqrt_eight_lambda_eta, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← sym_add_left_complex_exponential_fundamentals_2, ← sym_add_left_complex_exponential_fundamentals_2, ← sym_add_left_complex_exponential_fundamentals_2, hs, sym_antisymm,
      sym_zero_right]
    simp [complex_exp_at_zero]
  linear_combination (-(relation_data_fast_growing_bounds_algebraic Ω (y + a) * relation_data_fast_growing_bounds_algebraic Ω (y + b) * relation_data_fast_growing_bounds_algebraic Ω (y + c) * relation_data_fast_growing_bounds_algebraic Ω (y + d))) * e

theorem four_gaussian_even_decomposition (h : symmetric_positive_definite_imaginary Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : extended_index_type_sieve_bilinear_intersection_axioms n m → ℂ, ∀ x : V n, ∑ i, e i * to_int_finsupp m Ω x i =
      relation_data_fast_growing_bounds_algebraic Ω ((m / 2 : ℝ) • x + a) * relation_data_fast_growing_bounds_algebraic Ω ((m / 2 : ℝ) • x + b) *
      relation_data_fast_growing_bounds_algebraic Ω ((m / 2 : ℝ) • x + c) * relation_data_fast_growing_bounds_algebraic Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.matrix_image hm h0 (four_gaussian_product_integral h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • lattice_span l) =
        (1 / 2 : ℝ) • x + lattice_span ((k : ℤ) • l) := by
      ext i <;> simp [lattice_span] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • lattice_span l = (2 : ℝ) • lattice_span ((k : ℤ) • l) := by
      ext i <;> simp [lattice_span] <;> ring
    simp only [sqrt_eight_lambda_eta, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have phi_preserves_sum_condition : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at phi_preserves_sum_condition
    subst phi_preserves_sum_condition
    simp only [add_right_comm y (lattice_span l'), gaussian_shift_identity_complex_exponential_fundamentals h]
    have s := neg_one_pow_sq_eq_one_complex_exponential_fundamentals (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • lattice_span l') ((2 : ℝ) • y)) * ex (-(sym (lattice_span l') (y + a) : ℝ)) *
        ex (-(sym (lattice_span l') (y + b) : ℝ)) * ex (-(sym (lattice_span l') (y + c) : ℝ)) *
        ex (-(sym (lattice_span l') (y + d) : ℝ)) = 1 := by
      have z : sym (lattice_span l') a + sym (lattice_span l') b + sym (lattice_span l') c + sym (lattice_span l') d = 0 := by
        rw [← sym_add_right_complex_exponential_fundamentals_2, ← sym_add_right_complex_exponential_fundamentals_2, ← sym_add_right_complex_exponential_fundamentals_2, hs, sym_zero_right]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_additive_to_multiplicative, ← complex_exp_at_zero]
      congr 1
      simp only [sym_add_right_complex_exponential_fundamentals_2, sym_smul_left_complex_exponential_fundamentals_2, sym_smul_right_complex_exponential_fundamentals_2]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (relation_data_fast_growing_bounds_algebraic Ω (y + a) * relation_data_fast_growing_bounds_algebraic Ω (y + b) * relation_data_fast_growing_bounds_algebraic Ω (y + c) * relation_data_fast_growing_bounds_algebraic Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ring_automorphism_lifting.K
