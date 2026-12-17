import Proofs.galois_trace_form_section
import Proofs.uniform_height_bounds_3

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K MvPolynomial Height Module Matrix

variable {g k N M m q q' d H : ℕ} {ι : Type} {Ω : Matrix (Fin g) (Fin g) ℂ} {ψ ψ' : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem periodic_eigenform_structure.homogeneous_poly_eval (h : ∀ l, periodic_eigenform_structure M Ω q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) :
    periodic_eigenform_structure M Ω (n * q) fun a => MvPolynomial.eval (ψ · a) Q := by
  refine periodic_eigenform_structure.eval (w := fun _ => q) (x := fun a l => ψ l a) h fun d hd => ?_
  rw [← hQ hd]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]

theorem periodic_eigenform_structure.vanishing_on_nonzero_set (sym_implies : symmetric_positive_definite_imaginary Ω) (h : ∀ l, periodic_eigenform_structure M Ω q (ψ l)) (hE : periodic_eigenform_structure M Ω q' E) (E₀ : E ≠ 0)
    {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) (zero : ∀ a, E a ≠ 0 → MvPolynomial.eval (ψ · a) Q = 0) (a) :
    MvPolynomial.eval (ψ · a) Q = 0 := by
  by_contra ha
  refine (homogeneous_poly_eval h hQ).c_prime_is_valid.mul_T_ne_zero sym_implies hE.c_prime_is_valid (Function.ne_iff.2 ⟨a, ha⟩) E₀ (funext fun b => ?_)
  exact mul_eq_zero.2 (or_iff_not_imp_right.2 (zero b))

theorem periodic_eigenform_structure.injective_map_on_support (sym_implies : symmetric_positive_definite_imaginary Ω) (h : ∀ l, periodic_eigenform_structure M Ω q (ψ l)) (hE : periodic_eigenform_structure M Ω q' E) (E₀ : E ≠ 0)
    {S : Set (V (Fin g))} (hS : ∀ a, E a ≠ 0 → a ∈ S) : homogeneous_vanishing_height.noetherian_property_homogeneous_vanishing_height fun (a : S) l => ψ l a := by
  intro τ _ H hH
  have := Fintype.ofFinite τ
  choose n hn using fun t => (hH t).1
  have sec (t) := homogeneous_poly_eval h (hn t)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ((prod_2 Finset.univ fun t _ => sec t).c_prime_is_valid.mul_T_ne_zero sym_implies hE.c_prime_is_valid
    (weighted_homogeneous_prod_nonvanishing sym_implies Finset.univ (fun t _ => sec t) fun t _ => (hH t).2.elim fun a ha => Function.ne_iff.2 ⟨a, ha⟩) E₀)
  rw [Pi.mul_apply, Finset.prod_apply] at ha
  exact ⟨⟨a, hS a (right_ne_zero_of_mul ha)⟩,
    fun t => Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul ha) t (Finset.mem_univ t)⟩

theorem periodic_eigenform_structure.existence_nonzero_homogeneous_vanishing (sym_implies : symmetric_positive_definite_imaginary Ω) (h : ∀ l, periodic_eigenform_structure M Ω q (ψ l)) (M₀ : M ≠ 0) (hM : Even M) (q₀ : q ≠ 0)
    (f : Option (Option (Fin g)) → ι) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous (tower_exponent_bound_matrix_quadratic_forms g (M * q)) ∧
      ∀ a, MvPolynomial.eval ((ψ · a) ∘ f) Q = 0 := by
  obtain ⟨P, hP, hi⟩ := homogeneous_vanishing_height.linear_independent_homogeneous_option_polynomials (κ := Option (Fin g)) (((g + 1) * (M * q) ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hP
  refine homogeneous_vanishing_height.dependent_eval_yields_common_vanishing_polynomial _ hP hi fun hi => ?_
  have e := nat_exp_growth_bound sym_implies hM M₀ (by positivity) (fun u => homogeneous_poly_eval (ψ := ψ ∘ f) (fun l => h (f l)) (hP u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin] at e
  refine e.not_gt (lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero))
  rw [pow_succ' (_ ^ g), mul_comm (_ ^ g), ← mul_pow]
  refine Nat.pow_le_pow_left ?_ g
  generalize ((g + 1) * (M * q) ^ 2) ^ g = t
  calc (g + 1) * t * q * M ^ 2 ≤ (g + 1) * t * q ^ 2 * M ^ 2 := by
        gcongr
        exact Nat.le_self_pow two_ne_zero q
    _ = _ := by ring

theorem periodic_eigenform_structure.proportional_evaluation_maps (sym_implies : symmetric_positive_definite_imaginary Ω) (M₀ : M ≠ 0) (h : ∀ l, periodic_eigenform_structure M Ω q (ψ l))
    (h' : ∀ l, periodic_eigenform_structure M Ω q (ψ' l)) (ne : ∀ a, ∃ l, ψ l a ≠ 0)
    (cross : ∀ a, IsRat a → ∀ l l', ψ' l a * ψ l' a = ψ' l' a * ψ l a) : ∃ t : ℂ, ψ' = t • ψ := by
  replace cross (a l l') : ψ' l a * ψ l' a = ψ' l' a * ψ l a :=
    congrFun (Continuous.ext_on rational_points_dense_complex_exponential_fundamentals ((h' l).c_prime_is_valid.continuous_2.mul (h l').c_prime_is_valid.continuous_2)
      ((h' l').c_prime_is_valid.continuous_2.mul (h l).c_prime_is_valid.continuous_2) fun a ha => cross a ha l l') a
  choose c hc using ne
  obtain ⟨t, ht⟩ : ∃ t : V (Fin g) → ℂ, ∀ a l, ψ' l a = t a * ψ l a :=
    ⟨fun a => ψ' (c a) a / ψ (c a) a, fun a l => by rw [div_mul_eq_mul_div, ← cross, mul_div_cancel_right₀ _ (hc a)]⟩
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  have diff : Differentiable ℂ (t ∘ P.symm) := fun z => by
    obtain ⟨f, hf, e⟩ := (h (c (P.symm z))).c_prime_is_valid
    obtain ⟨f', hf', e'⟩ := (h' (c (P.symm z))).c_prime_is_valid
    have back (w) : affine_transform Ω (P.symm w) = w := hP ▸ P.apply_symm_apply w
    have f₀ : f z ≠ 0 := back z ▸ right_ne_zero_of_mul (e _ ▸ hc (P.symm z))
    refine ((hf' z).mul ((hf z).inv f₀)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuous.continuousAt.eventually_ne f₀] with w hw
    have := ht (P.symm w) (c (P.symm z))
    rw [e, e', back, mul_left_comm] at this
    exact (eq_mul_inv_iff_mul_eq₀ hw).2 (mul_left_cancel₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _) this).symm
  have cont : Continuous t := by simpa [Function.comp_def] using diff.continuous.comp P.continuous
  have period (a l) : t (a + (M : ℝ) • lattice_span l) = t a := by
    refine mul_right_cancel₀ (hc a) ?_
    rw [← ht, ← congrFun ((h' _).period l) a, sqrt_eight_lambda_eta, ht, ← congrFun ((h _).period l) a, sqrt_eight_lambda_eta, mul_left_comm]
  have bound := ((isCompact_closedBall (0 : V (Fin g)) M).image cont).isBounded.subset
    (s := Set.range (t ∘ P.symm)) (by
      rintro _ ⟨z, rfl⟩
      have M₁ : (0 : ℝ) < M := Nat.cast_pos.2 M₀.bot_lt
      have key (x : ℝ) : ‖x + M * ((-⌊x / M⌋ : ℤ) : ℝ)‖ ≤ M := by
        have h₁ := (le_div_iff₀ M₁).1 (Int.floor_le (x / M))
        have h₂ := (div_lt_iff₀ M₁).1 (Int.lt_floor_add_one (x / M))
        rw [Int.cast_neg]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine ⟨_, mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨?_, ?_⟩), period (P.symm z)
        (fun i => -⌊(P.symm z).1 i / M⌋, fun i => -⌊(P.symm z).2 i / M⌋)⟩ <;>
        exact (pi_norm_le_iff_of_nonneg M₁.le).2 fun i => key _)
  refine ⟨t 0, funext fun l => funext fun a => (ht a l).trans ?_⟩
  rw [show t a = t 0 by simpa using diff.apply_eq_apply_of_bounded bound (P a) (P 0)]
  rfl

theorem diophantine_approximation_data_matrix_quadratic_forms.height_bound_existence_matrix_quadratic_forms_3 (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d)
    (H : ℕ) : ∃ j < height_bound_computation g N d H, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := roots_bounded_by_polynomial_list (bounded_integer_lists_iterated ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  by_contra! low
  simp only [height_bound_computation, ← hB] at low
  obtain ⟨f, free⟩ := existence_algebraic_independence o.symm_implies N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.eval_zero_iff_homogeneous hN N₀ hom.rename_isHomogeneous
    (Nat.add_le_add_left ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.polarization_condition_dual_rational_subgroup j
  obtain ⟨l, hl, l₀, root⟩ := integer_relation_from_height_bound (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((quotient_mul_height_bound (o.y j) (f u) (f none)).trans
      (hB ▸ mul_height_from_log_height ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

omit [NumberField K] [NumberField L] in
private theorem section_data_structure.eval_zero_iff_homogeneous (X : section_data_structure K L g k N m) {P : ι → MvPolynomial (Fin m) ℂ}
    (hP : ∀ v, (P v).IsHomogeneous d) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (z : ∀ j : ℕ, eval (fun v => eval (X.form · (j • X.a)) (P v)) Q = 0) (x) :
    eval (fun v => eval (X.form · x) (P v)) Q = 0 := by
  have e (y : Fin m → ℂ) : eval y (aeval P Q) = eval (fun v => eval y (P v)) Q := comp_aeval_apply P (aeval y) Q
  simpa only [e] using X.dense _ _ (hQ.aeval P hP) (by simpa only [e] using z) x

theorem section_data_structure.main_construction_with_trace (X : section_data_structure K L g k N m) (N₀ : N ≠ 0) (hN : Even N) :
    ∃ (o : diophantine_approximation_data_matrix_quadratic_forms g N L) (D : section_structure K L X.Ω (2 * k) N), o.Ω = X.Ω ∧ o.i = X.i ∧
      (∀ j, o.y j = X.matrix *ᵥ (algebraMap K L ∘ X.z j)) ∧
      (∀ η, quadratic_log_height_bound X.z η → o.subquadratic_height_growth (finrank K L * η)) ∧
      (∀ (j : ℕ) (s : L ≃ₐ[K] L), residue_pair_def X.i (s ∘ o.y j) fun b => D.form s b (j • X.a)) ∧
      ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
        (∀ j : ℕ, eval (D.trace X.i δ · (j • X.a)) Q = 0) → ∀ x, eval (D.trace X.i δ · x) Q = 0 := by
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let P (s : L ≃ₐ[K] L) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) : MvPolynomial (Fin m) ℂ :=
    ∑ l, C (X.factor * X.i (s (X.matrix b l))) * MvPolynomial.X l
  have hP (s b) : (P s b).IsHomogeneous 1 := .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _
  have one (b x) : eval (X.form · x) (P 1 b) = evaluation_2 N X.Ω ((N : ℝ) • x) b := by
    simp [P, X.multivariate_polynomial_negative_sum_product, Finset.mul_sum, mul_assoc]
  have h_factor_ne_zero : X.factor ≠ 0 := fun z => nonvanishing_of_nonzero_coefficients X.symm_implies hN N₀ ((N : ℝ) • 0) (funext fun b => by
    rw [X.multivariate_polynomial_negative_sum_product, z, zero_mul, Pi.zero_apply])
  have rep (j : ℕ) (s : L ≃ₐ[K] L) : residue_pair_def X.i (s ∘ (X.matrix *ᵥ (algebraMap K L ∘ X.z j)))
      fun b => eval (X.form · (j • X.a)) (P s b) := by
    obtain ⟨κ, infinite_place_coefficient_data, e⟩ := X.polarization_condition_dual_rational_subgroup j
    refine ⟨_, mul_ne_zero h_factor_ne_zero infinite_place_coefficient_data, funext fun b => ?_⟩
    simp only [e, P, map_sum, map_mul, eval_C, eval_X, Pi.smul_apply, Function.comp_apply, smul_eq_mul, mulVec,
      dotProduct, AlgEquiv.commutes, Finset.mul_sum, RingHom.comp_apply]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨⟨X.Ω, (N : ℝ) • X.a, X.i, fun j => X.matrix *ᵥ (algebraMap K L ∘ X.z j), X.symm_implies, fun j => ?_,
    fun Q n hQ z x => ?_⟩, ⟨fun s b x => eval (X.form · x) (P s b), fun s b => ?_, one⟩, rfl, rfl, fun j => rfl,
    fun η hη ε ε₀ => ?_, rep, fun κ δ Q n hQ => ?_⟩
  · have := rep j 1
    simp only [one, smul_comm (N : ℝ) j] at this
    exact this
  · have := X.eval_zero_iff_homogeneous (hP 1) hQ (by simpa only [one, smul_comm (N : ℝ)] using z) ((N : ℝ)⁻¹ • x)
    simpa only [one, smul_inv_smul₀ N₁] using this
  · simpa only [one_mul] using periodic_eigenform_structure.homogeneous_poly_eval X.isSection (hP s b)
  · have D₀ : (0 : ℝ) < finrank K L := Nat.cast_pos.2 finrank_pos
    have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
    have sq := ((Filter.tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop
      (half_pos ε₀)
    filter_upwards [hη (ε / 2 / finrank K L) (by positivity), sq.eventually_ge_atTop
      (totalWeight L * Real.log (Nat.card (Fin m)) + logHeight fun p : _ × _ => X.matrix p.1 p.2)] with j h₁ h₂
    have e := number_field_discriminant_height_bounds.height_axiom_structure.log_height_ratio_invariant (algebraMap K L) (X.z j)
    rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm, ← div_div, div_left_inj' d₀.ne', div_eq_iff D₀.ne'] at e
    refine (logHeight_linearMap_apply_le (fun p : _ × _ => X.matrix p.1 p.2) _).trans ?_
    refine (add_le_add h₂ (e.trans_le (mul_le_mul_of_nonneg_right h₁ D₀.le))).trans_eq ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  · let R (v : κ × ((L ≃ₐ[K] L) → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N)) := ∑ u : L ≃ₐ[K] L, C (X.i (u (δ v.1))) * ∏ s, P (u * s) (v.2 s)
    have := X.eval_zero_iff_homogeneous (P := R) (d := ∑ _s : L ≃ₐ[K] L, 1)
      (fun v => .sum _ _ _ fun u _ => (IsHomogeneous.prod _ _ _ fun s _ => hP _ _).C_mul _) hQ
    simp only [R, map_sum, map_mul, map_prod, eval_C] at this
    exact this

end matrix_quadratic_forms_2
