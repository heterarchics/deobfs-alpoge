import Proofs.gaussian_class_analytic
import Proofs.periodic_function_fourier

namespace ring_automorphism_lifting.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace periodic_function_fourier

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in box_set 0, ex (-(k * (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x) + 2 * (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x))) * F (a, x)

structure functional_equation_property_periodic_function_fourier (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + int_to_real_embedding_periodic_function_fourier m) = ex (k * (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ int_to_complex_embedding_periodic_function_fourier m)) * F (a, x)
  p₂ : ∀ x m, F (int_to_real_embedding_periodic_function_fourier m, x) = ex (-(k * (int_to_complex_embedding_periodic_function_fourier m ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x))) * F (0, x)

omit [DecidableEq n] in
theorem dot_product_coe_complex_periodic_function_fourier (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals b := by simp [dotProduct, embed_real_to_complex_complex_exponential_fundamentals]

omit [DecidableEq n] in
theorem eigenvalue_vanishing_implies_condition {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, alg_ev_map k (energy_vector l) F = (-1 : ℂ) ^ e l • F) : functional_equation_property_periodic_function_fourier k F := by
  have l1 (m : n → ℤ) : energy_vector (0, m) = (0, int_to_real_embedding_periodic_function_fourier m) := by ext i <;> simp [energy_vector, int_to_real_embedding_periodic_function_fourier]
  have q_times_H1_times_exp_le_H1_pi (m : n → ℤ) : energy_vector (m, 0) = (int_to_real_embedding_periodic_function_fourier m, 0) := by ext i <;> simp [energy_vector, int_to_real_embedding_periodic_function_fourier]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, alg_ev_map, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, dot_product_coe_complex_periodic_function_fourier, comp_int_map, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← ex_add_periodic_function_fourier, dotProduct_comm]
    simp [ex_zero]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, alg_ev_map, q_times_H1_times_exp_le_H1_pi, sym] at this
    simp only [zero_dotProduct, sub_zero, dot_product_coe_complex_periodic_function_fourier, comp_int_map, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← ex_add_periodic_function_fourier]
    simp [ex_zero]

theorem co_gaussian_formula (h : symmetric_positive_definite_imaginary Ω) (hF : structure_differentiable_at_zero Ω k F) (hi : functional_equation_property_periodic_function_fourier k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) + 2 * (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  have p (z : n → ℂ) (m : n → ℤ) : f (z + int_to_complex_embedding_periodic_function_fourier m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, affine_transform, add_periodic_function_fourier, comp_int_map, ← add_assoc] at this
    rw [dotProduct_add _ _ (int_to_complex_embedding_periodic_function_fourier m), mul_add, ex_add_periodic_function_fourier, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, affine_transform] using mul_left_cancel₀ (ex_never_zero_periodic_function_fourier _) (mul_left_cancel₀ (ex_never_zero_periodic_function_fourier _) this)
  have c := const (h := fun z => ex (-(2 * (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ z))) * f z)
    (analytic_on_nhd_of_differentiable isOpen_univ (Differentiable.differentiableOn (by
      refine (ex_differentiable.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, ex_add_periodic_function_fourier, ← mul_neg _ (_ ⬝ᵥ int_to_complex_embedding_periodic_function_fourier m),
        ← dotProduct_neg, show -int_to_complex_embedding_periodic_function_fourier m = int_to_complex_embedding_periodic_function_fourier (-m) from funext fun i => by simp [int_to_complex_embedding_periodic_function_fourier], ex_dot_product_int_eq_one, mul_one])
    (Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a)
  simp only [co, e, affine_transform, zero_periodic_function_fourier, mulVec_zero, zero_dotProduct, mul_zero, zero_add, ex_zero, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← ex_add_periodic_function_fourier, ← ex_add_periodic_function_fourier]
  simp only [dotProduct_add]
  ring_nf

theorem vanishing_at_zero_implies_zero {k : ℕ} (hk : k ≠ 0) (h : symmetric_positive_definite_imaginary Ω) (hF : structure_differentiable_at_zero Ω k F) (hi : functional_equation_property_periodic_function_fourier k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have drop_first_var_aeval : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) drop_first_var_aeval
      have := Int.emod_nonneg (l i) drop_first_var_aeval.ne'
      omega⟩
    have e : int_to_complex_embedding_periodic_function_fourier l = int_to_complex_embedding_periodic_function_fourier (fun i => r i) + (k : ℂ) • int_to_complex_embedding_periodic_function_fourier fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) drop_first_var_aeval.ne'), Int.emod_add_mul_ediv]
      simp only [int_to_complex_embedding_periodic_function_fourier, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := co_gaussian_formula h hF hi (int_to_real_embedding_periodic_function_fourier fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← ex_add_periodic_function_fourier, e, comp_int_map, zero_periodic_function_fourier]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.continuous_2
  have := maps_to_zero (g := fun x => ex (-(k * (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, add_periodic_function_fourier, comp_int_map, dotProduct_add, ← mul_assoc, ← ex_add_periodic_function_fourier, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := co_gaussian_formula h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← ex_add_periodic_function_fourier, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (ex_never_zero_periodic_function_fourier _)

omit [DecidableEq n] in
theorem dual_lift_on_sum {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem functional_equation_property_periodic_function_fourier.finsum_x {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, functional_equation_property_periodic_function_fourier k (F i)) (g : α → ℂ) :
    functional_equation_property_periodic_function_fourier k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem linear_combination_periodic_function_fourier_3 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, structure_differentiable_at_zero Ω k (F i)) (g : α → ℂ) :
    structure_differentiable_at_zero Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (structure_differentiable_at_zero Ω k) (fun _ _ => structure_differentiable_at_zero.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem satisfies_at_k1 (h : symmetric_positive_definite_imaginary Ω) : functional_equation_property_periodic_function_fourier 1 (gaussian_lattice_product Ω) := eigenvalue_vanishing_implies_condition (fun _ => id) h.gaussian_shift_on_base

theorem co_one_formula (h : symmetric_positive_definite_imaginary Ω) (a : n → ℝ) : co 1 (gaussian_lattice_product Ω) a 0 = ex (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) := by
  have z : int_to_complex_embedding_periodic_function_fourier (0 : n → ℤ) = 0 := funext fun i => by simp [int_to_complex_embedding_periodic_function_fourier]
  have e (l : n → ℤ) (x : n → ℝ) : ex (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ (Ω *ᵥ int_to_complex_embedding_periodic_function_fourier l + 2 • embed_real_to_complex_complex_exponential_fundamentals x)) =
      ex (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ Ω *ᵥ int_to_complex_embedding_periodic_function_fourier l) * ex (2 * (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x)) := by
    rw [dotProduct_add, ex_add_periodic_function_fourier, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x))‖ = 1 := by
    rw [← comp_int_map, ← dot_product_coe_complex_periodic_function_fourier, ex, norm_exp]
    simp
  have shift_two_3 (l : n → ℤ) : ‖ex (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ Ω *ᵥ int_to_complex_embedding_periodic_function_fourier l)‖ =
      Real.exp (-(Real.pi * (int_to_real_embedding_periodic_function_fourier l ⬝ᵥ Ω.map im *ᵥ int_to_real_embedding_periodic_function_fourier l))) := by
    rw [ex, norm_exp]
    simp [int_to_complex_embedding_periodic_function_fourier, int_to_real_embedding_periodic_function_fourier, dotProduct, mulVec]
  have h1 : co 1 (gaussian_lattice_product Ω) 0 0 = 1 := by
    simp only [co, gaussian_lattice_product, scaled_width_nnreal, affine_transform, zero_periodic_function_fourier, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, ex_zero, one_mul]
    change ∫ x in box_set 0, ∑' l : n → ℤ, ex (int_to_complex_embedding_periodic_function_fourier l ⬝ᵥ (Ω *ᵥ int_to_complex_embedding_periodic_function_fourier l + 2 • embed_real_to_complex_complex_exponential_fundamentals x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, shift_two_3, measureReal_def, atom_2] using gaussian_summable_posdef h.2)]
    simp only [integral_const_mul, greedy_orthogonal_outside]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, ex_zero]
  rw [co_gaussian_formula h h.gaussians_is_gaussian (satisfies_at_k1 h), h1]
  simp [z]

theorem has_deriv_at_exp_composite {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end periodic_function_fourier

open periodic_function_fourier

theorem symmetric_positive_definite_imaginary.nonzero_complex_exponential_fundamentals (h : symmetric_positive_definite_imaginary Ω) : gaussian_lattice_product Ω ≠ 0 := by
  intro e
  have := co_one_formula h 0
  rw [e] at this
  exact ex_never_zero_periodic_function_fourier _ (this.symm.trans (by simp [co]))

theorem symmetric_positive_definite_imaginary.dim_le_s_of_adic_system (h : symmetric_positive_definite_imaginary Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, structure_differentiable_at_zero Ω k (F i))
    (hl : ∀ i l, alg_ev_map k (energy_vector l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have choice_I2_lower_bound := fun i => eigenvalue_vanishing_implies_condition (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (vanishing_at_zero_implies_zero hk h (linear_combination_periodic_function_fourier_3 hF g) (functional_equation_property_periodic_function_fourier.finsum_x choice_I2_lower_bound g) fun r => by
        rw [dual_lift_on_sum fun i => (hF i).continuous_2]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem symmetric_positive_definite_imaginary.unique_2 (h : symmetric_positive_definite_imaginary Ω) {F : V n → ℂ} (hF : structure_differentiable_at_zero Ω 1 F)
    (hl : ∀ l, alg_ev_map 1 (energy_vector l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • gaussian_lattice_product Ω := by
  have h1 : ∀ i : Fin 2, structure_differentiable_at_zero Ω 1 (![F, gaussian_lattice_product Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.gaussians_is_gaussian⟩
  have h2 : ∀ i : Fin 2, functional_equation_property_periodic_function_fourier 1 (![F, gaussian_lattice_product Ω] i) :=
    Fin.forall_fin_two.2 ⟨eigenvalue_vanishing_implies_condition (fun _ => id) hl, satisfies_at_k1 h⟩
  have := vanishing_at_zero_implies_zero (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, gaussian_lattice_product Ω] i)
    (by rw [Nat.cast_one]; exact linear_combination_periodic_function_fourier_3 h1 _) (by rw [Nat.cast_one]; exact functional_equation_property_periodic_function_fourier.finsum_x h2 _) fun r => by
      rw [Nat.cast_one, dual_lift_on_sum fun i => (h1 i).continuous_2,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [co_one_formula h, zero_periodic_function_fourier, ex_zero]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem symmetric_positive_definite_imaginary.determines_omega (h : symmetric_positive_definite_imaginary Ω) (h' : symmetric_positive_definite_imaginary Ω') {c : ℂ} (k : gaussian_lattice_product Ω = c • gaussian_lattice_product Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ Ω *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) = c * ex (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ Ω' *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) := by
    rw [← co_one_formula h, ← co_one_formula h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [zero_periodic_function_fourier, ex_zero] using (e 0).symm
  refine sub_eq_zero.1 (product_upper_set (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ (Ω - Ω') *ᵥ embed_real_to_complex_complex_exponential_fundamentals a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show embed_real_to_complex_complex_exponential_fundamentals (t • a) = (t : ℂ) • embed_real_to_complex_complex_exponential_fundamentals a from funext fun i => by simp [embed_real_to_complex_complex_exponential_fundamentals]] at this
    refine mul_right_cancel₀ (ex_never_zero_periodic_function_fourier (((t : ℂ) • embed_real_to_complex_complex_exponential_fundamentals a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • embed_real_to_complex_complex_exponential_fundamentals a))) ?_
    rw [one_mul, ← ex_add_periodic_function_fourier, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (has_deriv_at_exp_composite (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem deriv_vanishes_under_constant_ratio {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, symmetric_positive_definite_imaginary (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => gaussian_lattice_product (W u) a) τ = c * gaussian_lattice_product (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * scaled_width_nnreal (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have derivation_pair_in_closure : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have cone_eval_polynomial_analytic : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_on_nhd_of_differentiable o (ex_differentiable.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 derivation_pair_in_closure j)))).mul (analytic_on_holomorphic_function_solution o w derivation_pair_in_closure fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, embed_real_to_complex_complex_exponential_fundamentals a.1, embed_real_to_complex_complex_exponential_fundamentals a.2) (1, 0)) = fun a => c * gaussian_lattice_product (W τ) a :=
    Continuous.ext_on rational_points_dense_complex_exponential_fundamentals ((continuous_partial_derivative cone_eval_polynomial_analytic).comp_continuous
      (f := fun a : V n => (τ, embed_real_to_complex_complex_exponential_fundamentals a.1, embed_real_to_complex_complex_exponential_fundamentals a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).gaussians_is_gaussian.continuous_2)
      fun a ha => (has_deriv_at_analytic_partial cone_eval_polynomial_analytic hτ (embed_real_to_complex_complex_exponential_fundamentals a.1, embed_real_to_complex_complex_exponential_fundamentals a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ D *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) = c := by
    have d1 := differentiate_integral_analytic_periodic_function_fourier hU cone_eval_polynomial_analytic (p := fun x => (embed_real_to_complex_complex_exponential_fundamentals a, embed_real_to_complex_complex_exponential_fundamentals x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x) + 2 * (int_to_complex_embedding_periodic_function_fourier 0 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ W u *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) (embed_real_to_complex_complex_exponential_fundamentals a ⬝ᵥ D *ᵥ embed_real_to_complex_complex_exponential_fundamentals a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_at_exp_composite d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => co_one_formula (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (gaussian_lattice_product (W τ)) a 0 = _ at d3
    rw [co_one_formula (h τ hτ)] at d3
    exact (mul_right_cancel₀ (ex_never_zero_periodic_function_fourier _) d3).symm
  have c0 : c = 0 := by simpa [zero_periodic_function_fourier] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (product_upper_set s fun a => by simpa [c0] using e2 a) i) j

end ring_automorphism_lifting.K
