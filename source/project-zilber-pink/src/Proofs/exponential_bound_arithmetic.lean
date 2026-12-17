import Proofs.schwarz_lemma_hypothesis
import Proofs.derivation_fraction_ring_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

section
variable {a b : ℝ} {n m : ℕ}
def exp_bound_exponential_bounds_separability_subfields (a : ℝ) (n : ℕ) : Prop := 0 ≤ a ∧ (n : ℝ) ≤ Real.exp a
theorem exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound (h : (n : ℝ) ≤ a) : exp_bound_exponential_bounds_separability_subfields a n := ⟨n.cast_nonneg.trans h, by linarith [Real.add_one_le_exp a]⟩
theorem exp_bound_exponential_bounds_separability_subfields.le (h : exp_bound_exponential_bounds_separability_subfields a n) (l : m ≤ n) : exp_bound_exponential_bounds_separability_subfields a m := ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩
theorem exp_bound_exponential_bounds_separability_subfields.mul (h : exp_bound_exponential_bounds_separability_subfields a n) (h' : exp_bound_exponential_bounds_separability_subfields b m) : exp_bound_exponential_bounds_separability_subfields (a + b) (n * m) :=
  ⟨add_nonneg h.1 h'.1, by rw [Nat.cast_mul, Real.exp_add]; exact mul_le_mul h.2 h'.2 m.cast_nonneg (Real.exp_pos _).le⟩
theorem exp_bound_exponential_bounds_separability_subfields.pow (h : exp_bound_exponential_bounds_separability_subfields a n) (u : (m : ℝ) ≤ b) : exp_bound_exponential_bounds_separability_subfields (b * a) (n ^ m) := ⟨mul_nonneg (m.cast_nonneg.trans u) h.1, by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ n.cast_nonneg h.2 m).trans ((Real.exp_nat_mul a m).ge.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u h.1)))⟩
theorem exp_bound_exponential_bounds_separability_subfields.add (h : exp_bound_exponential_bounds_separability_subfields a n) (h' : exp_bound_exponential_bounds_separability_subfields b m) : exp_bound_exponential_bounds_separability_subfields (a + b + 1) (n + m) := ⟨by linarith [h.1, h'.1], by
  have u := Real.exp_le_exp.2 (le_add_of_nonneg_right h'.1 : a ≤ a + b)
  have v := Real.exp_le_exp.2 (le_add_of_nonneg_left h.1 : b ≤ a + b)
  rw [Nat.cast_add, Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (a + b), h.2, h'.2]⟩
theorem exp_bound_exponential_bounds_separability_subfields.iterate_R_ge_two (h : exp_bound_exponential_bounds_separability_subfields a n) : exp_bound_exponential_bounds_separability_subfields (a + 2 + 1) (n + 2) := h.add (.of_exists_and_bound (by simp))
theorem exp_bound_exponential_bounds_separability_subfields.bounded_factorial_instance (h : (n : ℝ) ≤ a) : exp_bound_exponential_bounds_separability_subfields (a * a) n.factorial := ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound h).pow h).le n.factorial_le_pow
theorem exp_bound_exponential_bounds_separability_subfields.integer_bounded_by_99 (h : exp_bound_exponential_bounds_separability_subfields a n) : bounded_integral_element_conjecture_hypothesis_coercions a n := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n), fun σ => by simpa using h.2⟩
end
section
variable {A A' κ : Type} {Y : Set A} {ω : A → κ → ℂ} {y : A} {B B' : ℝ} {k e e' Q Q' : ℕ} {a : A → ℂ} {t : Fin e → ℂ} {f : ℂ} {x : κ → ℂ}
theorem surj_on_preserves_algebraic_independence {Y' : Set A'} {π : A' → A} {y : A'} (m : Set.MapsTo π Y' Y ∧ Set.SurjOn π Y' Y) (h : vector_entries_in_subalgebra Y' (fun x => ω (π x)) y) :
    vector_entries_in_subalgebra Y ω (π y) := ⟨m.1 h.1, fun R z _ u => let ⟨x, v, w⟩ := m.2 u; w ▸ h.2 R z x v⟩
theorem subset_of_algebraic_indep_closure (h : vector_entries_in_subalgebra Y ω y) : Y ⊆ matrix_quadratic_form_bounds.F.unit_avoidance_subset Y ω algebraic_closure_Q_in_C y := fun x u => ⟨u, by
  rintro _ ⟨k, P, -, c, rfl⟩ z
  obtain ⟨q, rfl⟩ := countability_and_automorphisms.lift algebraic_closure_Q_in_C.toSubring P c
  exact (eval_map _ _ q).trans (h.2 q ((eval_map _ _ q).symm.trans z) x u)⟩
theorem map_int_to_rat {c : ℂ} (h : IsIntegral ℤ c) : c ∈ algebraic_closure_Q_in_C := mem_algebraicClosure_iff'.2 h.tower_top
theorem transform_preserves_nonvanishing_and_bounds_height (h : triangular_group_structure Q x f) (l : Q ≤ Q') : triangular_group_structure Q' x f :=
  let ⟨R, a, b, c, d⟩ := h; ⟨R, a, b.trans l, fun m => ⟨(c m).1.trans l, (c m).2⟩, d⟩
theorem single_generator_satisfies_condition (i j : κ) (n : x j ≠ 0) (h : x j * f = x i) (l : 0 < Q) : triangular_group_structure Q x f := by
  refine (submodule_span_and_algebraicity.theta3_eq_iff_orbit _ _ _).2 ⟨.C (x j) * .X + .C (-x i), fun z => n ?_, le_trans (Polynomial.natDegree_linear_le (a := x j) (b := -x i)) l,
    fun m => submodule_span_and_algebraicity.nat_poly_bound_growth_bound_predicates (a := 1) (submodule_span_and_algebraicity.one_mem_V _) l ?_, by simp [h]⟩
  · simpa using congrArg (Polynomial.coeff · 1) z
  rw [pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs
  exacts [submodule_span_and_algebraicity.mem_V_of_t x j, Submodule.zero_mem _, Submodule.neg_mem _ (submodule_span_and_algebraicity.mem_V_of_t x i), Submodule.zero_mem _]
def LT_condition_structure (t : Fin e → ℂ) : Subfield ℂ := (algebraicClosure (main_structure_holds t) ℂ).toSubfield
theorem membership_iff_integral_over_tuple : f ∈ LT_condition_structure t ↔ IsIntegral (main_structure_holds t) f := mem_algebraicClosure_iff'
theorem tuple_range_le_generated_subfield : main_structure_holds t ≤ LT_condition_structure t := fun f h => membership_iff_integral_over_tuple.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : main_structure_holds t)))
theorem tuple_element_in_range (j) : t j ∈ main_structure_holds t := le_sup_right (a := algebraic_closure_Q_in_C) (Subfield.subset_closure ⟨j, rfl⟩)
theorem algebraic_closure_in_generated_subfield (h : f ∈ algebraic_closure_Q_in_C) : f ∈ LT_condition_structure t := tuple_range_le_generated_subfield (le_sup_left (a := algebraic_closure_Q_in_C) h)
theorem integral_over_subfield_stays_in_generated {F : Subfield ℂ} (l : F ≤ LT_condition_structure t) (h : IsIntegral F f) : f ∈ LT_condition_structure t :=
  membership_iff_integral_over_tuple.2 (isIntegral_trans (A := algebraicClosure (main_structure_holds t) ℂ) f (h.map_of_comp_eq (Subfield.inclusion l) (.id _) rfl))
theorem root_of_poly_with_integral_coeffs_in_subfield {R : Polynomial (MvPolynomial κ ℂ)} (n : R.map (eval x) ≠ 0) (c : ∀ m μ, (R.coeff m).coeff μ ∈ algebraic_closure_Q_in_C) (h : ∀ j, x j ∈ LT_condition_structure t)
    (z : R.eval₂ (eval x) f = 0) : f ∈ LT_condition_structure t := by
  obtain ⟨P, p⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (LT_condition_structure t) ℂ) (R.map (eval x))).2 fun m =>
    ⟨⟨_, eval_mem (fun μ _ => algebraic_closure_in_generated_subfield (c m μ)) h⟩, (Polynomial.coeff_map (eval x) m).symm⟩)
  exact integral_over_subfield_stays_in_generated le_rfl (IsAlgebraic.isIntegral ⟨P, fun o => n (by rw [← p, o, Polynomial.map_zero]), by
    rw [← Polynomial.eval_map_algebraMap, p, Polynomial.eval_map, z]⟩)
theorem normalize_first_entry {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) (j) : (Fin.cons 1 (ratio_sequence s) : Fin (e + 1) → ℂ) j = s j / s 0 :=
  j.cases (div_self n).symm fun _ => rfl
theorem eq_integer_lift {r : ℕ} {A : Fin (e + 1) → Fin r → ℂ} (h : ∀ j i, A j i ∈ algebraic_closure_Q_in_C) (z : Fin r → ℂ) {s : Fin (e + 1) → ℂ}
    (u : ∀ j, s j = ∑ i, A j i * z i) (n : s 0 ≠ 0) : (∀ i, z i / s 0 ∈ apply_group_element_at_index z) ∧ (∀ j, ratio_sequence s j ∈ apply_group_element_at_index z) ∧
      apply_group_element_at_index z = main_structure_holds (ratio_sequence s) ⊔ .closure (.range (z · / s 0)) := by
  have v : ∀ j c, (∀ i, z i / c ∈ apply_group_element_at_index z) → s j / c ∈ apply_group_element_at_index z := fun j c k => by
    rw [u, Finset.sum_div]
    exact sum_mem fun i _ => (mul_div_assoc (A j i) _ c).symm ▸ mul_mem (le_sup_left (a := algebraic_closure_Q_in_C) (h j i)) (k i)
  have a : ∀ i, z i / s 0 ∈ apply_group_element_at_index z := fun i => inv_div (s 0) (z i) ▸ inv_mem (v 0 _ fun k =>
    le_sup_right (a := algebraic_closure_Q_in_C) (Subfield.subset_closure ⟨(k, i), rfl⟩))
  refine ⟨a, fun j => v _ _ a, le_antisymm (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans' (Subfield.closure_le.2 ?_)))
    (sup_le (sup_le le_sup_left (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_))⟩ <;> rintro _ ⟨p, rfl⟩
  exacts [show z p.1 / z p.2 ∈ _ from div_div_div_cancel_right₀ n (z p.1) (z p.2) ▸
    div_mem (Subfield.subset_closure ⟨p.1, rfl⟩) (Subfield.subset_closure ⟨p.2, rfl⟩), v _ _ a, a p]
theorem twisted_discriminant (d : Fin e → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) :
    (Matrix.of fun i j => d i (ratio_sequence s j)).det = log_ratio_expr s (fun j a => d a (s j)) / s 0 ^ (e + 1) := by
  have := submodule_mul_closed (s 0)⁻¹ (fun a => d a (s 0)⁻¹) s fun j a => d a (s j)
  simp only [← smul_eq_mul, ← Derivation.leibniz] at this
  rw [generator_in_submodule_one _ _ fun a => by simp [n], ← Matrix.det_transpose] at this
  simpa [n, div_eq_inv_mul, ratio_sequence, Matrix.transpose] using this
theorem dual_rep (h : e' = e) (d : Fin e' → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} {s' : Fin (e' + 1) → ℂ} (n : s 0 ≠ 0) (n' : s' 0 ≠ 0)
    {J W W' l l' : ℂ} {w w' : ℕ} (u : log_ratio_expr (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => d a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (u' : log_ratio_expr s' (fun j a => d a (s' j)) = W') (v : l * W ^ w ≠ 0) (v' : W' ≠ 0) : ∃ δ, Dual (ratio_sequence s') δ ∧
      l' ^ w / l ^ w' * (J ^ w * s 0) ^ w' / s' 0 ^ w = ((Matrix.of fun i j => δ i (ratio_sequence s (Fin.cast h j))).det ^ w /
        (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) ^ w' * (l' * W' ^ w' / s' 0 ^ (w' * (e' + 1) + 1)) ^ w := by
  subst h
  have p := (twisted_discriminant d n).trans (congrArg (· / _) u)
  have p' := (twisted_discriminant d n').trans (congrArg (· / _) u')
  generalize hT : (Matrix.of fun i j => d i (ratio_sequence s' j)) = T at p'
  have q : ∀ x : Fin e' → ℂ, (Matrix.of fun a j => (∑ i, T⁻¹ a i • d i) (x j)) = T⁻¹ * Matrix.of fun i j => d i (x j) := fun x =>
    Matrix.ext fun a j => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => T⁻¹ a i • d i) _) _).trans (by simp [Matrix.mul_apply])
  refine ⟨fun a => ∑ i, T⁻¹ a i • d i, fun a j => (congrFun₂ (q _) a j).trans ?_, ?_⟩
  · rw [hT, Matrix.nonsing_inv_mul _ (p'.trans_ne (div_ne_zero v' (pow_ne_zero _ n'))).isUnit, Matrix.one_apply]
  · have := left_ne_zero_of_mul v
    have := right_ne_zero_of_mul v
    simp only [Fin.cast_eq_self]
    rw [q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', p, p', pow_succ (s 0) (_ * _), pow_succ (s' 0) (_ * _), pow_mul', pow_mul' (s' 0)]
    have := pow_ne_zero (e' + 1) n
    have := pow_ne_zero (e' + 1) n'
    generalize s 0 ^ (e' + 1) = a at *
    generalize s' 0 ^ (e' + 1) = a' at *
    simp only [mul_pow, div_pow, inv_pow]
    rw [pow_right_comm W' w', pow_right_comm a' w']
    generalize W ^ w = b at *
    field_simp
variable [Fintype κ]
theorem monotonicity_in_bound (h : structure_ambient_group_axioms Y B k a ω) (l : B ≤ B') : structure_ambient_group_axioms Y B' k a ω :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q, r, fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem singleton_index_property (h : structure_ambient_group_axioms Y B k a ω) (m : y ∈ Y) (ρ : ℂ) (u : f = ρ ^ k * a y) (v : ∀ j, x j = ρ * ω y j) :
    structure_ambient_group_axioms (Set.univ : Set Unit) B k (fun _ => f) fun _ => x := by
  obtain ⟨P, p, q, r, s⟩ := h
  rw [u, funext v]
  exact (algebraic_closure_elimination.algebraic_closure_main_theorem _ _ _ _ B 0 k 1 (fun _ => a y) (fun _ => ω y) (fun _ => x) one_pos ⟨P, p, q, fun _ _ => r y m, s⟩).2.2.2.2 fun _ => ρ
theorem extend_property_to_index_set (v : vector_entries_in_subalgebra Y (fun x (o : Option κ) => o.elim (a x) (ω x)) y) (h : structure_ambient_group_axioms (Set.univ : Set Unit) B k (fun _ => a y) fun _ => ω y) :
    structure_ambient_group_axioms Y B k a ω := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨F, rfl⟩ := (optionEquivLeft ℂ κ).surjective P
  obtain ⟨R, u⟩ := countability_and_automorphisms.lift algebraic_closure_Q_in_C.toSubring F fun μ => map_int_to_rat (optionEquivLeft_coeff_some_coeff_none ℂ κ μ F ▸ (q _).2 _)
  have w : ∀ x, (optionEquivLeft ℂ κ F).eval₂ (eval (ω x)) (a x) = aeval (R := algebraic_closure_Q_in_C) (fun o : Option κ => o.elim (a x) (ω x)) R := fun x =>
    (Polynomial.eval_map _ _).symm.trans ((optionEquivLeft_elim_eval ℂ κ _ _ F).symm.trans (u ▸ eval_map _ _ R))
  exact ⟨_, p, q, fun x m => (w x).trans (v.2 R ((w y).symm.trans (r () trivial)) x m), s⟩
theorem scaled_function_membership {d : ℂ} (h : structure_ambient_group_axioms Y B k (fun _ => d * f) ω) (m : y ∈ Y) (n : d ≠ 0 ∧ bounded_integral_element_conjecture_hypothesis_coercions B' d) (u : ∀ j, ω y j ∈ LT_condition_structure t) : f ∈ LT_condition_structure t :=
  let ⟨_, p, q, r, _⟩ := h
  inv_mul_cancel_left₀ n.1 f ▸ mul_mem (inv_mem (algebraic_closure_in_generated_subfield (map_int_to_rat n.2.1))) (root_of_poly_with_integral_coeffs_in_subfield (p.map _).ne_zero (fun m μ => map_int_to_rat ((q m).2 μ)) u (r y m))
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {P P' : vec_2 D.n ℝ → Prop} {β : Fin (derivation_as_end D) → vec_2 D.n ℂ} {cd : vec_2 D.n ℝ → Fin (derivation_as_end D) → ℂ} {σ : Type} {U : vec_2 D.n ℝ → σ → ℂ}
def separable_property (D : data_bundle_almost_complex_lattice_automorphic) (P : vec_2 D.n ℝ → Prop) : Prop := ∃ (ι : Type) (_ : Countable ι) (F : ι → vec_2 D.n ℝ → ℂ), (∀ i, D.smooth_decay_condition (F i)) ∧
  ∀ y ∈ D.X, (∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0) → P y
theorem separable_property.tower_le_prod (h : separable_property D P) (h' : separable_property D P') : separable_property D fun y => P y ∧ P' y :=
  let ⟨_, _, F, a, b⟩ := h; let ⟨_, _, F', a', b'⟩ := h'
  ⟨_, inferInstance, Sum.elim F F', Sum.rec a a', fun y m u => ⟨b y m fun i => u (.inl i), b' y m fun i => u (.inr i)⟩⟩
theorem separable_from_vanishing_family {ι : Type} [Countable ι] [Countable σ] {U : ι → vec_2 D.n ℝ → σ → ℂ} (h : ∀ i o, D.smooth_decay_condition (U i · o)) :
    separable_property D fun y => ∀ i, vector_entries_in_subalgebra D.X (U i) y :=
  have := countability_and_automorphisms.box_theta_transform; have := countability_and_automorphisms.countable_mv_polynomial σ algebraic_closure_Q_in_C
  ⟨ι × MvPolynomial σ algebraic_closure_Q_in_C, inferInstance, fun p x => aeval (U p.1 x) p.2, fun p => mvPoly_eval_analytic _ (h p.1) p.2,
    fun _ m u i => ⟨m, fun R => u (i, R)⟩⟩
theorem separable_from_vanishing [Countable σ] (h : ∀ o, D.smooth_decay_condition (U · o)) : separable_property D (vector_entries_in_subalgebra D.X U) :=
  let ⟨ι, c, F, a, b⟩ := separable_from_vanishing_family (U := fun _ : Unit => U) fun _ => h; ⟨ι, c, F, a, fun y m u => b y m u ()⟩
theorem separable_property.ex (c : local_chart_structure_nonvanishing_interpolation D β cd) (h : separable_property D P) : ∃ y, P y := let ⟨_, _, F, a, b⟩ := h; let ⟨y, m, u⟩ := c.common_zero_exists_for_analytic_family F a; ⟨y, b y m u⟩
theorem shift_deriv [Fintype σ] (standard_derivative_on_ratfunc : derivations_extend_to_transcendence_basis) (c : local_chart_structure_nonvanishing_interpolation D β cd) (h : ∀ o, D.smooth_decay_condition (U · o)) {y} (v : vector_entries_in_subalgebra D.X U y) (i) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ o, d (U y o) = prime_span_is_prime D (β i) (U · o) y := by
  classical
  let φ : MvPolynomial σ algebraic_closure_Q_in_C →+* ℂ := eval₂Hom algebraic_closure_Q_in_C.subtype (U y)
  let d : MvPolynomial σ algebraic_closure_Q_in_C →+ ℂ := .mk' (fun P => ∑ o, φ (pderiv o P) * prime_span_is_prime D (β i) (U · o) y) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have k : φ.rangeRestrict.toAddMonoidHom.ker ≤ d.ker := fun P z => by
    have := c.directional_deriv_congr (f := fun x => eval (U x) (map algebraic_closure_Q_in_C.subtype P)) (g := fun x => eval (U x) 0) (fun x m =>
      (eval_map _ _ P).trans ((v.2 P (congrArg Subtype.val z) x m).trans (map_zero _).symm)) v.1 i
    rw [c.directional_deriv_polynomial_chain_rule h _ v.1, c.directional_deriv_polynomial_chain_rule h _ v.1] at this
    simp only [pderiv_map, eval_map, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  obtain ⟨d', e⟩ : ∃ d' : φ.range →+ ℂ, ∀ P, d' (φ.rangeRestrict P) = d P :=
    ⟨φ.rangeRestrict.toAddMonoidHom.liftOfSurjective φ.rangeRestrict_surjective ⟨d, k⟩,
      φ.rangeRestrict.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨d, k⟩⟩
  obtain ⟨δ, u⟩ := standard_derivative_on_ratfunc _ φ.range.subtype d' Subtype.val_injective (φ.rangeRestrict_surjective.forall₂.2 fun P Q => by
    rw [← map_mul, e, e, e]
    show ∑ _, _ = φ P * ∑ _, _ + φ Q * ∑ _, _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  refine ⟨δ, fun o => (congrArg δ (eval₂Hom_X' _ _ o).symm).trans ((u (φ.rangeRestrict (X o))).trans ((e _).trans ?_))⟩
  show ∑ _, _ = _
  simp [pderiv_X, Pi.single_apply, apply_ite φ]

end almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
