import Proofs.val_residue_properties
import Proofs.valuation_invariant_lifts
import Proofs.torsion_height_bounds_4
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 MvPolynomial height_comparison_framework
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def box_bound_with_bool (K : Type) [Field K] (de B : ℕ) : Prop :=
  ∀ (f : coprime_homogeneous_pair K de) (T : Finset (Option K)), (∀ x ∈ T, is_periodic_point_height_comparison_framework f x) → T.card ≤ B
omit [NumberField K] in
theorem eigenvalue_cardinality_bound {de B : ℕ} (pp : box_bound_with_bool K de B) (f : coprime_homogeneous_pair K de) {A : Set (Option K)} (hA : A.Finite)
    (h : ∀ x ∈ A, ∃ x' ∈ A, ∃ c : K, f.base_tag_true (option_to_vector x) = c • option_to_vector x') (V : Finset (alg_closure K))
    (hV : ∀ c ∈ V, ∃ a, some a ∈ A ∧ algebraMap K _ a = c) : V.card ≤ B := by
  classical
  choose! g g1 c g2 using h
  have c0 : ∀ x ∈ A, c x ≠ 0 := fun x hx e => by
    have h1 := g2 x hx
    rw [e, zero_smul] at h1
    have h2 : ∀ F, eval (option_to_vector x) F = 0 → aeval (up (option_to_vector x)) F = 0 := fun F s =>
      (algHom_commutes_aeval_derivation_conductor_valuation (Algebra.ofId K (alg_closure K)) _ F).symm.trans ((map_eq_zero _).2 s)
    refine (f.lie_module_property (up (option_to_vector x)) fun s => ?_).elim (· (h2 _ (congrFun h1 0))) (· (h2 _ (congrFun h1 1)))
    rcases x with _ | x
    exacts [one_ne_zero ((map_eq_zero _).1 (congrFun s 0)), one_ne_zero ((map_eq_zero _).1 (congrFun s 1))]
  have it : ∀ x ∈ A, ∀ n, g^[n] x ∈ A ∧ ∃ s : K, s ≠ 0 ∧ f.base_tag_true^[n] (option_to_vector x) = s • option_to_vector (g^[n] x) := by
    intro x hx n
    induction n with
    | zero => exact ⟨hx, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨a, s, s0, e⟩ := ih
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
      refine ⟨g1 _ a, s ^ de * c _, mul_ne_zero (pow_ne_zero _ s0) (c0 _ a), ?_⟩
      rw [mul_smul, ← g2 _ a]
      exact _root_.funext (Fin.forall_fin_two.2 ⟨aeval_smul_homogeneous_valuation_ring_hom_properties_8 f.is_homogeneous_3 s _, aeval_smul_homogeneous_valuation_ring_hom_properties_8 f.is_homogeneous_2 s _⟩)
  choose! a a1 a2 using hV
  rw [← Finset.card_image_of_injOn (f := fun c => some (a c)) (s := V) fun c hc c' hc' e => by
    rw [← a2 c hc, Option.some.inj e, a2 c' hc']]
  refine pp f _ fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨m, n, lt, e⟩ := hA.exists_lt_map_eq_of_forall_mem fun n => (it _ (a1 b hb) n).1
  obtain ⟨s, s0, e1⟩ := (it _ (a1 b hb) m).2
  obtain ⟨t, t0, e2⟩ := (it _ (a1 b hb) n).2
  exact ⟨m, n, lt, t * s⁻¹, mul_ne_zero t0 (inv_ne_zero s0), by rw [e1, e2, e, mul_smul, inv_smul_smul₀ s0]⟩

section
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
theorem existence_of_special_element_valuation_homogeneous_polynomials_3 (P : valuation_ring_structure k 2) (O : surjective_valuation_structure k P.Φ) : ∃ x, is_minimal_regular_neg O x :=
  let ⟨_, h⟩ := finite_set_not_all_valuations {O}
  (valuation_log_sup P (Finset.notMem_singleton.1 h)).imp fun _ e => e.1
theorem valuation_attaches_negative_integer (P : valuation_ring_structure k 2) (O : surjective_valuation_structure k P.Φ) (l : ℕ) (h : 1 - (l : ℤ) < alg_hom_eval k P.Φ) : ∃ a, is_regular_at_valuation_homogeneous_polynomials_3 O a ∧ O.to_fin_conversion a = -l :=
  let ⟨_, hx⟩ := existence_of_special_element_valuation_homogeneous_polynomials_3 P O
  by_contra fun n => (distance_p1X_2L hx fun a _ r e => n ⟨a, r, e⟩).not_gt h
def no_valuation_minus_one (P : valuation_ring_structure k 2) : Prop := ∀ (O : surjective_valuation_structure k P.Φ) a, is_regular_at_valuation_homogeneous_polynomials_3 O a → O.to_fin_conversion a ≠ -1
theorem genus_two_when_valuation_minus_one_exists {P : valuation_ring_structure k 2} (h : ¬ no_valuation_minus_one P) : alg_hom_eval k P.Φ = 2 := by
  by_contra n
  exact h fun O a r e => n (transcendence_degree_equals_two ⟨r, by omega, fun _ _ _ => by omega⟩ e)
theorem element_with_valuation_minus_one {P : valuation_ring_structure k 2} (h : ¬ no_valuation_minus_one P) (O : surjective_valuation_structure k P.Φ) : ∃ x, is_minimal_regular_neg O x ∧ O.to_fin_conversion x = -1 :=
  let ⟨a, r, e⟩ := valuation_attaches_negative_integer P O 1 (by rw [genus_two_when_valuation_minus_one_exists h]; norm_num)
  ⟨a, ⟨r, by omega, fun _ _ _ => by omega⟩, e⟩
theorem separating_element_for_two_orders {P : valuation_ring_structure k 2} (h : ¬ no_valuation_minus_one P) {v₀ v₁ : surjective_valuation_structure k P.Φ} (ne : v₀ ≠ v₁) : ∃ u, is_minimal_regular_neg v₁ u ∧ v₁.to_fin_conversion u = -1 ∧
    v₀.to_fin_conversion u = 1 ∧ ∀ v, v ≠ v₀ → v ≠ v₁ → v.to_fin_conversion u = 0 := by
  classical
  obtain ⟨x, h1, h2⟩ := element_with_valuation_minus_one h v₁
  obtain ⟨c, hc⟩ := v₀.valuation_shift_to_positive (h1.reg _ ne)
  obtain ⟨a1, a2, a0⟩ := h1.sub_2 c
  obtain ⟨T, t1, t2⟩ := valuation_sum_equals_degree_derivation_conductor_valuation (k := k) (x - algebraMap k _ c)
  rw [v₀.le_valuation_iff_int a0] at hc
  rw [a1.reg.frame_sum_formula, a2, h2] at t2
  have := Finset.single_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v₀).2 hc)
  refine ⟨_, a1, a2.trans h2, by omega, fun v b b' => ((regular_iff_valuation_bound v le_rfl).1 (a1.reg v b')).eq_or_lt.elim Eq.symm fun l => ?_⟩
  have := Finset.add_le_sum (fun w hw => ((t1 w).1 hw).le) ((t1 v).2 l) ((t1 v₀).2 hc) b
  omega
theorem nonsingular_derivative_elliptic {P : valuation_ring_structure k 2} (n : no_valuation_minus_one P) {O : surjective_valuation_structure k P.Φ} {x y : P.Φ} {p q r : k} (hx : is_minimal_regular_neg O x) (h2 : O.to_fin_conversion x = -2)
    (h3 : O.to_fin_conversion y = -3) (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (a : k)
    (derivation_pair_in_closure : a ^ 3 + p * a ^ 2 + q * a + r = 0) : 3 * a ^ 2 + 2 * p * a + q ≠ 0 := fun total_scale => by
  have y_is_nonzero : y ≠ 0 := fun e => by simp [e] at h3
  have quotient_eval_jacobian_determinant := congrArg (algebraMap k P.Φ) derivation_pair_in_closure
  have flattening_exists := congrArg (algebraMap k P.Φ) total_scale
  simp only [map_add, map_mul, map_pow, map_ofNat, map_zero] at quotient_eval_jacobian_determinant flattening_exists
  obtain ⟨-, valuation_dependent_determinant, schwarz_form_and_metric_smoothness⟩ := hx.sub_2 a
  have id : (y / (x - algebraMap k P.Φ a)) ^ 2 = x - algebraMap k P.Φ (-p - 2 * a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 schwarz_form_and_metric_smoothness)]
    simp only [map_sub, map_mul, map_neg, map_ofNat]
    linear_combination e + quotient_eval_jacobian_determinant + (x - algebraMap k P.Φ a) * flattening_exists
  refine n O (y / (x - algebraMap k P.Φ a)) (fun u hu => (regular_iff_valuation_bound u le_rfl).2 ?_) (by rw [O.valuation_div_eq_sub y_is_nonzero schwarz_form_and_metric_smoothness]; omega)
  have := (regular_iff_valuation_bound u le_rfl).1 ((hx.sub_2 (-p - 2 * a)).1.reg u hu)
  rw [← id, u.order_of_power_lower_bound] at this
  omega
theorem additive_function_constant {Φ : Type} [Field Φ] [Algebra k Φ] [transcendental_extension_class_derivation_conductor_valuation k Φ] {a b : Φ} (O : surjective_valuation_structure k Φ) (a0 : a ≠ 0) (index_three : b ≠ 0)
    (h : ∀ v, v ≠ O → v.to_fin_conversion a = v.to_fin_conversion b) : ∃ c : k, c ≠ 0 ∧ a = algebraMap k Φ c * b := by
  have h1 : is_regular_at_valuation_homogeneous_polynomials_3 O (a / b) := fun v fatou_component => (regular_iff_valuation_bound v le_rfl).2 (by rw [v.valuation_div_eq_sub a0 index_three, h v fatou_component, sub_self])
  have h2 := is_regular_at_valuation_homogeneous_polynomials_3.le (O := O) (a := b / a) fun v fatou_component => (regular_iff_valuation_bound v le_rfl).2 (by rw [v.valuation_div_eq_sub index_three a0, h v fatou_component, sub_self])
  obtain ⟨c, e⟩ := h1.const (by rw [O.valuation_div_eq_sub index_three a0] at h2; rw [O.valuation_div_eq_sub a0 index_three]; omega)
  exact ⟨c, fun s => div_ne_zero a0 index_three (by rw [e, s, map_zero]), by rw [← e, div_mul_cancel₀ _ index_three]⟩
end

variable {P P' : valuation_ring_structure (alg_closure K) 2} {f : E291425.injective_polynomial_tuple (alg_closure K) 2}
theorem stabilizer_of_fixed_point.gt_degree_membership {O : surjective_valuation_structure (alg_closure K) P.Φ} (hO : stabilizer_of_fixed_point P O) {σ : alg_closure K ≃ₐ[K] alg_closure K} {τ : P.Φ →+* P.Φ} (t : diagram_energy_bounds P σ τ) {y : P.Φ}
    (h : is_regular_at_valuation_homogeneous_polynomials_3 O y) : is_regular_at_valuation_homogeneous_polynomials_3 O (τ y) := fun v fatou_component => h (t.comap_valuation v) fun e => fatou_component (surjective_valuation_structure.eq_of_le_and_rev_le fun u hu => by
  obtain ⟨u, rfl⟩ := t.automorphism_surjective u
  rw [hO.upper_tail_sup t, ← e]
  exact hu)

theorem coefficients_fixed_by_galois (d : set_closed_under_vanishing_equivalence P') (n' : no_valuation_minus_one P') {O : surjective_valuation_structure (alg_closure K) P'.Φ} {x y : P'.Φ} {p q r : alg_closure K} (mv_poly_int_to_complex_reindex : stabilizer_of_fixed_point P' O)
    (hx : FiniteDimAlgebraicClosure P' O x) (h2 : O.to_fin_conversion x = -2) (hy : is_regular_at_valuation_homogeneous_polynomials_3 O y) (h3 : O.to_fin_conversion y = -3)
    (e : y ^ 2 = x ^ 3 + algebraMap _ _ p * x ^ 2 + algebraMap _ _ q * x + algebraMap _ _ r) (σ : alg_closure K ≃ₐ[K] alg_closure K) :
    σ p - p = 0 ∧ σ q - q = 0 ∧ σ r - r = 0 := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have y_is_nonzero : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨τ, t⟩ := d σ
  have e' := congrArg τ e
  simp only [map_add, map_mul, map_pow, t.1, hx.2 σ τ t] at e'
  have large_exponent_constant : (τ y - y) * (τ y + y) = algebraMap _ _ (σ p - p) * x ^ 2 + ((σ q - q) • x + algebraMap _ _ (σ r - r)) := by
    simp only [Algebra.smul_def, map_sub]
    linear_combination e' - e
  generalize σ p - p = p', σ q - q = q', σ r - r = r' at large_exponent_constant
  have degree_formula_local_embedding_approximation : O.valuation_bound_by_exp (q' • x + algebraMap _ _ r') (-2) := ((h2 ▸ O.at_valuation x).smul q').add ((O.algebraMap_val_nonneg r').mono (by omega))
  have unit_shift_lemma : p' ≠ 0 → O.to_fin_conversion ((τ y - y) * (τ y + y)) = -4 := fun s => by
    have s1 := O.valuation_mul_eq_add_valuation_log_properties ((map_ne_zero (algebraMap _ P'.Φ)).2 s) (pow_ne_zero 2 x0)
    rw [O.valuation_algebra_map_eq_zero, O.order_of_power_lower_bound, h2] at s1
    rw [large_exponent_constant, (val_add_preserves_valuation (mul_ne_zero ((map_ne_zero _).2 s) (pow_ne_zero 2 x0)) (degree_formula_local_embedding_approximation.mono (by omega))).2]
    omega
  have pair_four_eq_neg : (τ y - y) * (τ y + y) = 0 := by_contra fun s => by
    have r1 : is_regular_at_valuation_homogeneous_polynomials_3 O (τ y - y) := fun v fatou_component => (mv_poly_int_to_complex_reindex.gt_degree_membership t hy v fatou_component).sub_2 (hy v fatou_component)
    have r2 : is_regular_at_valuation_homogeneous_polynomials_3 O (τ y + y) := fun v fatou_component => (mv_poly_int_to_complex_reindex.gt_degree_membership t hy v fatou_component).add (hy v fatou_component)
    have degree_bound_s : O.valuation_bound_by_exp y (-3) := h3 ▸ O.at_valuation y
    have g1 := (regular_iff_valuation_bound O (by omega)).1 (((mv_poly_int_to_complex_reindex.upper_tail_sup t _ _).2 degree_bound_s).sub_2 degree_bound_s)
    have g2 := (regular_iff_valuation_bound O (by omega)).1 (((mv_poly_int_to_complex_reindex.upper_tail_sup t _ _).2 degree_bound_s).add degree_bound_s)
    have eta2_over_eta3_cubed : ¬ (O.valuation_bound_by_exp (τ y - y) (-2) ∧ O.valuation_bound_by_exp (τ y + y) (-2)) := fun z => by
      have derivation_pair_in_closure := (z.2.sub_2 z.1).smul (2 : alg_closure K)⁻¹
      rw [add_sub_sub_cancel, ← two_smul (alg_closure K), inv_smul_smul₀ two_ne_zero, O.le_valuation_iff_int y_is_nonzero] at derivation_pair_in_closure
      omega
    rw [regular_iff_valuation_bound O (by omega), regular_iff_valuation_bound O (by omega)] at eta2_over_eta3_cubed
    have analytic_zeta_polynomial_dependence_result := O.valuation_mul_eq_add_valuation_log_properties (left_ne_zero_of_mul s) (right_ne_zero_of_mul s)
    have := n' O _ r1
    have := n' O _ r2
    have := r1.le
    have := r2.le
    by_cases z : p' = 0
    · rw [z, map_zero, zero_mul, zero_add] at large_exponent_constant
      rw [← large_exponent_constant, O.le_valuation_iff_int s] at degree_formula_local_embedding_approximation
      omega
    · have := unit_shift_lemma z
      omega
  have pair_five_eq_inv : p' = 0 := by_contra fun s => by simpa [pair_four_eq_neg] using unit_shift_lemma s
  rw [pair_four_eq_neg, pair_five_eq_inv, map_zero, zero_mul, zero_add] at large_exponent_constant
  have bounded_isotropic_set_cardinality : q' = 0 := by_contra fun s => by simpa [← large_exponent_constant] using (hx.1.regular_add_scalar s r').1.neg
  exact ⟨pair_five_eq_inv, bounded_isotropic_set_cardinality, by simpa [bounded_isotropic_set_cardinality] using large_exponent_constant.symm⟩

theorem discriminant_nonzero_implies_splitting_data (p q r : K) (h : ∀ a : alg_closure K, a ^ 3 + algebraMap K _ p * a ^ 2 + algebraMap K _ q * a + algebraMap K _ r = 0 →
    3 * a ^ 2 + 2 * algebraMap K _ p * a + algebraMap K _ q ≠ 0) : ∃ ψ : coprime_homogeneous_pair K 4, ψ.base_tag_true ![1, 0] = ![1, 0] ∧
      ∀ a, ψ.base_tag_true ![a, 1] = ![(3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (p + 2 * a),
        4 * (a ^ 3 + p * a ^ 2 + q * a + r)] := by
  have hm := fun (c : K) (i j : ℕ) => ((isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 j)).C_mul c
  refine ⟨⟨_, _, (((hm 1 4 0).add (hm (-2 * q) 2 2)).add (hm (-8 * r) 1 3)).add (hm (q ^ 2 - 4 * p * r) 0 4),
    (((hm 4 3 1).add (hm (4 * p) 2 2)).add (hm (4 * q) 1 3)).add (hm (4 * r) 0 4), fun v v0 => ?_⟩,
    by simp [coprime_homogeneous_pair.base_tag_true], fun a => ?_⟩
  · by_contra z
    simp only [not_or, not_not, map_add, map_mul, aeval_C, map_pow, aeval_X, map_ofNat, map_neg, map_sub, map_one] at z
    have v1 : v 1 ≠ 0 := fun s => v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [s] using z.1, s⟩))
    obtain ⟨a, ha⟩ : ∃ a, v 0 = a * v 1 := ⟨_, (div_mul_cancel₀ _ v1).symm⟩
    rw [ha] at z
    exact h a (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : alg_closure K) ≠ 0) (pow_ne_zero 4 v1)) (by linear_combination z.2))
      ((pow_eq_zero_iff two_ne_zero).1 (mul_left_cancel₀ (pow_ne_zero 4 v1)
        (by linear_combination z.1 + (algebraMap K (alg_closure K) p + 2 * a) * z.2)))
  · simp only [coprime_homogeneous_pair.base_tag_true, map_add, map_mul (eval _), eval_C, map_pow (eval _), eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · congr 1
      ring

theorem degree4_cover_fiber_cardinality_bound {B : ℕ} (pp : box_bound_with_bool K 4 B) (o : Over f P' P) (d : set_closed_under_vanishing_equivalence P') (n' : no_valuation_minus_one P') (n : no_valuation_minus_one P)
    (hχ : 0 ≤ alg_hom_eval (alg_closure K) P'.Φ) (w : surjective_valuation_structure (alg_closure K) P.Φ) (S : Finset (surjective_valuation_structure (alg_closure K) P'.Φ))
    (hS : ∀ v ∈ S, stabilizer_of_fixed_point P' v ∧ project_2 o.φ v = w) : S.card ≤ 2 * (B + 1) + 1 := by
  classical
  by_contra sigma_tendsto_at_top
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  obtain ⟨mv_poly_int_to_complex_reindex, rfl⟩ := hS O hO
  have c1 := Finset.pred_card_le_card_erase (s := S) (a := O)
  obtain ⟨x₀, x1, C0prime_lower_bound⟩ := valuation_attaches_negative_integer P' O 2 (by omega)
  obtain ⟨y₀, parameter_y_at_least_one, y2⟩ := valuation_attaches_negative_integer P' O 3 (by omega)
  obtain ⟨x, hx, n0_cubed_le_n⟩ := coefficient_existence mv_poly_int_to_complex_reindex ⟨x1, by omega, fun a s s' => by have := n' O a s; omega⟩ C0prime_lower_bound.ge (S.erase O)
    (Finset.notMem_erase _ _) (by omega) fun v fatou_component => (hS v (Finset.mem_of_mem_erase fatou_component)).1
  have h2 : O.to_fin_conversion x = -2 := by have := n' O x hx.1.reg; have := hx.1.neg; omega
  obtain ⟨y, p, q, r, hy, h3, e⟩ := padic_valuation_approximation hx.1 h2 parameter_y_at_least_one y2
  have fx := coefficients_fixed_by_galois d n' mv_poly_int_to_complex_reindex hx h2 hy h3 e
  obtain ⟨p, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) p).2 fun σ => sub_eq_zero.1 (fx σ).1
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) q).2 fun σ => sub_eq_zero.1 (fx σ).2.1
  obtain ⟨r, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) r).2 fun σ => sub_eq_zero.1 (fx σ).2.2
  obtain ⟨ψ, q_bracket_bound, pm_identity⟩ := discriminant_nonzero_implies_splitting_data p q r (nonsingular_derivative_elliptic n' hx.1 h2 h3 e)
  obtain ⟨z, hz⟩ := existence_of_special_element_valuation_homogeneous_polynomials_3 P (project_2 o.φ O)
  obtain ⟨V, eval_subst_valuation, gl_lift_valuation_cover⟩ := hx.1.from_sum_elim_card_bound n0_cubed_le_n (S.erase O) (Finset.notMem_erase _ _)
    (n := B) (by omega)
  obtain ⟨A, hA, spec_inclusion_localization⟩ : ∃ A : Set K, (∀ a, a ∈ A ↔ ∃ v, project_2 o.φ v = project_2 o.φ O ∧ set_indicator_representation v x (algebraMap K _ a)) ∧ A.Finite :=
    ⟨{a | ∃ v, project_2 o.φ v = project_2 o.φ O ∧ set_indicator_representation v x (algebraMap K _ a)}, fun _ => Iff.rfl,
      ((pullback_fiber_finite o.φ (project_2 o.φ O)).biUnion fun v _ => Set.Subsingleton.finite
        (s := {a : K | set_indicator_representation v x (algebraMap K _ a)}) fun c a c' b => (algebraMap K (alg_closure K)).injective
          (set_indicator_representation.eq (v := v) (a := x) a b)).subset fun a ⟨v, s, t⟩ => Set.mem_iUnion₂.2 ⟨v, s, t⟩⟩
  refine eval_subst_valuation.not_ge (eigenvalue_cardinality_bound pp ψ ((spec_inclusion_localization.image some).insert none) ?_ V fun c hc => ?_)
  · rintro _ (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨none, .inl rfl, 1, q_bracket_bound.trans (one_smul _ _).symm⟩
    by_cases c0 : a ^ 3 + p * a ^ 2 + q * a + r = 0
    · exact ⟨none, .inl rfl, (3 * a ^ 2 + 2 * p * a + q) ^ 2, (pm_identity a).trans (by simp [c0, option_to_vector])⟩
    have four_element_fin_vector := mul_ne_zero (by norm_num : (4 : K) ≠ 0) c0
    obtain ⟨v, hv', ha'⟩ := (hA a).1 ha
    obtain ⟨h, Q, a', large_exponent_constant, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg, pair_five_eq_inv, bounded_isotropic_set_cardinality⟩ := diophantine_composition_error_bound n' hx.1 h2 hy h3 e ha' fun s => c0
      ((algebraMap K (alg_closure K)).injective (by simpa only [map_add, map_mul, map_pow, map_zero] using s))
    have ackermann_7_realization := valuation_preservation_under_map o.φ large_exponent_constant (z := z) (by rw [hv']; exact hz)
      (by have := n _ z hz.reg; have := hz.neg; rw [hv']; omega) hv'.symm unit_shift_lemma pair_four_eq_neg
    obtain ⟨b, hb⟩ : ∃ b, 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 :=
      ⟨(3 * a ^ 2 + 2 * p * a + q) ^ 2 / (4 * (a ^ 3 + p * a ^ 2 + q * a + r)) - 2 * a - p, by
        rw [sub_add_cancel, sub_add_cancel, mul_div_cancel₀ _ four_element_fin_vector]⟩
    obtain rfl : a' = algebraMap K _ b := by
      have s := congrArg (algebraMap K (alg_closure K)) hb
      have s0 := (map_ne_zero (algebraMap K (alg_closure K))).2 four_element_fin_vector
      simp only [map_add, map_mul, map_pow, map_ofNat] at s s0
      exact add_right_cancel (add_right_cancel (mul_left_cancel₀ s0 (bounded_isotropic_set_cardinality.trans s.symm)))
    refine ⟨some b, .inr ⟨b, (hA b).2 ⟨Q, ackermann_7_realization.trans hv', pair_five_eq_inv⟩, rfl⟩,
      4 * (a ^ 3 + p * a ^ 2 + q * a + r), (pm_identity a).trans ?_⟩
    rw [← hb]
    simp [option_to_vector]
    ring
  · obtain ⟨v, fatou_component, s⟩ := gl_lift_valuation_cover c hc
    obtain ⟨a, b⟩ := hS v (Finset.mem_of_mem_erase fatou_component)
    obtain ⟨c, rfl⟩ := hx.val d a s
    exact ⟨c, .inr ⟨c, (hA c).2 ⟨v, b, s⟩, rfl⟩, rfl⟩

theorem fiber_card_bound_degree2 {B : ℕ} (pp : box_bound_with_bool K 2 B) (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (alg_closure K)) F) (o : Over f P' P)
    (d' : set_closed_under_vanishing_equivalence P') (d : set_closed_under_vanishing_equivalence P) (n' : ¬ no_valuation_minus_one P') (n : ¬ no_valuation_minus_one P) {v₀ v₁ : surjective_valuation_structure (alg_closure K) P'.Φ} (ne : v₀ ≠ v₁)
    (h₀ : ∀ v, project_2 o.φ v = project_2 o.φ v₀ → v = v₀) (h₁ : ∀ v, project_2 o.φ v = project_2 o.φ v₁ → v = v₁) (w : surjective_valuation_structure (alg_closure K) P.Φ)
    (S : Finset (surjective_valuation_structure (alg_closure K) P'.Φ)) (hS : ∀ v ∈ S, stabilizer_of_fixed_point P' v ∧ project_2 o.φ v = w) :
    S.card ≤ 2 * B + 1 := by
  classical
  by_contra sigma_tendsto_at_top
  have off : ∀ {s}, (∀ v, project_2 o.φ v = project_2 o.φ s → v = s) → s ∉ S ∧ top_index o.φ s = rank_in_subset o.φ := fun {s} h =>
    ⟨fun hs => sigma_tendsto_at_top ((Finset.card_le_one.2 fun a ha b hb => (h a ((hS a ha).2.trans (hS s hs).2.symm)).trans
      (h b ((hS b hb).2.trans (hS s hs).2.symm)).symm).trans (by omega)), by
      rw [← sum_reindex_interval_to_range o.φ (project_2 o.φ s), Finset.sum_eq_single_of_mem s (mem_pullback_fiber_finset_iff.2 rfl)
        fun v fatou_component e => absurd (h v (mem_pullback_fiber_finset_iff.1 fatou_component)) e]⟩
  have e2 : 2 ≤ rank_in_subset o.φ := by
    have a := Finset.card_le_card (show S ⊆ fiber_of_p o.φ w from fun v fatou_component => mem_pullback_fiber_finset_iff.2 (hS v fatou_component).2)
    have b := Finset.card_nsmul_le_sum (fiber_of_p o.φ w) (top_index o.φ) 1 fun v _ => valuation_scaling_factor_pos _ v
    rw [sum_reindex_interval_to_range, smul_eq_mul] at b
    omega
  have un : ∀ v, v ≠ v₀ → v ≠ v₁ → top_index o.φ v = 1 := fun v a b => by
    have s := valuation_conductor_inequality o.φ {v, v₀, v₁}
    have := valuation_scaling_factor_pos o.φ v
    rw [Finset.sum_insert (by simp [a, b]), Finset.sum_pair ne, (off h₀).2, (off h₁).2, genus_two_when_valuation_minus_one_exists n, genus_two_when_valuation_minus_one_exists n'] at s
    omega
  obtain ⟨O, hO⟩ := Finset.card_pos.1 (show 0 < S.card by omega)
  have n0 := fun v fatou_component => ne_of_mem_of_not_mem (a := v) fatou_component (off h₀).1
  have n1 := fun v fatou_component => ne_of_mem_of_not_mem (a := v) fatou_component (off h₁).1
  obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4, h_snd_bound⟩ : ∃ u, is_minimal_regular_neg v₁ u ∧ v₁.to_fin_conversion u = -1 ∧ v₀.to_fin_conversion u = 1 ∧
      (∀ v, v ≠ v₀ → v ≠ v₁ → v.to_fin_conversion u = 0) ∧ set_indicator_representation O u 1 := by
    obtain ⟨u, u1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, u4⟩ := separating_element_for_two_orders n' ne
    have u0 : u ≠ 0 := fun e => by simp [e] at primrec_snd_unpair
    obtain ⟨c, hc : set_indicator_representation O u c⟩ := O.valuation_shift_to_positive (u1.reg O (n1 O hO))
    have c0 : c ≠ 0 := fun e => by
      rw [e, map_zero_index_is_bot, O.le_valuation_iff_int u0, u4 O (n0 O hO) (n1 O hO)] at hc
      omega
    have s : ∀ v : surjective_valuation_structure (alg_closure K) P'.Φ, v.to_fin_conversion (algebraMap _ _ c⁻¹ * u) = v.to_fin_conversion u := fun v => by
      rw [v.valuation_mul_eq_add_valuation_log_properties ((map_ne_zero _).2 (inv_ne_zero c0)) u0, v.valuation_algebra_map_eq_zero, zero_add]
    exact ⟨_, by simpa only [Algebra.smul_def, map_zero, add_zero] using (u1.regular_add_scalar (inv_ne_zero c0) 0).1, (s _).trans primrec_snd_unpair,
      (s _).trans witt_vector_generator_root_height_bounds_3_2, fun v a b => (s v).trans (u4 v a b), inv_mul_cancel₀ c0 ▸ (val_is_residue_at_algebraMap O c⁻¹).mul hc⟩
  have u0 : u ≠ 0 := fun e => by simp [e] at primrec_snd_unpair
  obtain ⟨z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave⟩ := separating_element_for_two_orders n fun e => ne (h₁ _ e)
  obtain ⟨c, c0, hc⟩ := additive_function_constant v₁ ((map_ne_zero o.φ).2 fun e => by simp [e] at total_scale : o.φ z ≠ 0)
    (pow_ne_zero (rank_in_subset o.φ) u0) fun v b => by
      rw [valuation_pullback_formula, v.order_of_power_lower_bound]
      by_cases a : v = v₀
      · rw [a, power_p_minus_one_in_closure, witt_vector_generator_root_height_bounds_3_2, (off h₀).2]
      · rw [four_vector_interleave _ (mt (h₀ v) a) (mt (h₁ v) b), u4 v a b, mul_zero, mul_zero]
  have relative_trdeg_of_embeddings : ∀ v ∈ S, ∀ ζ, set_indicator_representation v u ζ → ζ ^ rank_in_subset o.φ = 1 := fun v fatou_component ζ s => by
    have a := (val_is_residue_at_algebraMap O c).mul (h_snd_bound.pow (rank_in_subset o.φ))
    rw [← hc, set_indicator_representation, ← o.φ.commutes, ← map_sub, valuation_unit_equiv, (hS O hO).2, ← (hS v fatou_component).2, ← valuation_unit_equiv, map_sub,
      o.φ.commutes, hc, one_pow] at a
    exact mul_left_cancel₀ c0 (((val_is_residue_at_algebraMap v c).mul (s.pow _)).eq a)
  have product_gaussian_measure : ∀ σ τ', diagram_energy_bounds P' σ τ' → τ' u = u ∨ τ' u * u = 1 := fun σ τ' t' => by
    obtain ⟨τ, t⟩ := d σ
    have t0 := (map_ne_zero τ').2 u0
    have a : ∀ v, v ≠ v₀ → v ≠ v₁ → v.to_fin_conversion (τ' u) = 0 := fun v a b => by
      obtain ⟨s, hs⟩ := t.automorphism_surjective (project_2 o.φ v).pair_AD_satisfies
      have s1 : v.to_fin_conversion (τ' (o.φ s)) = _ := valuation_pullback_formula o.φ (t'.comap_valuation v) s
      rw [independent_family_Z hf o t' t, hs, valuation_pullback_formula, un v a b, surjective_valuation_structure.log_valuation_of_preimage_eq_one] at s1
      have s2 : top_index o.φ (t'.comap_valuation v) = 1 := by
        exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) s1.symm
      exact u4 (t'.comap_valuation v) (fun e => by rw [e, (off h₀).2] at s2; omega) fun e => by rw [e, (off h₁).2] at s2; omega
    have b : set_indicator_representation O (τ' u) 1 := by
      have s := ((hS O hO).1.upper_tail_sup t' _ _).2 h_snd_bound
      rwa [map_sub, t'.1, map_one σ] at s
    have one : ∀ {s s' : P'.Φ}, set_indicator_representation O s 1 → set_indicator_representation O s' 1 → v₀.to_fin_conversion s = v₀.to_fin_conversion s' →
        (∀ v, v ≠ v₀ → v ≠ v₁ → v.to_fin_conversion s = v.to_fin_conversion s') → s = s' := fun p p' q q' => by
      obtain ⟨c, -, e⟩ := additive_function_constant v₁ (p.mem_and_inv_mem_implies_reduction_nonzero one_ne_zero).1 (p'.mem_and_inv_mem_implies_reduction_nonzero one_ne_zero).1 fun v fatou_component =>
        (eq_or_ne v v₀).elim (fun e => e ▸ q) fun e => q' v e fatou_component
      have := (e ▸ p).eq ((val_is_residue_at_algebraMap O c).mul p')
      rw [e, ← mul_one c, ← this, map_one, one_mul]
    have e1 : set_indicator_representation O 1 1 := by simp [set_indicator_representation]
    by_cases x₀ : t'.comap_valuation v₀ = v₀
    · exact .inl (one b h_snd_bound (congrArg (surjective_valuation_structure.to_fin_conversion · u) x₀) fun v p q => (a v p q).trans (u4 v p q).symm)
    by_cases x₁ : t'.comap_valuation v₀ = v₁
    · refine .inr (one (by simpa using b.mul h_snd_bound) e1 ?_ fun v p q => by rw [v.valuation_mul_eq_add_valuation_log_properties t0 u0, a v p q, u4 v p q]; simp)
      rw [v₀.valuation_mul_eq_add_valuation_log_properties t0 u0, show v₀.to_fin_conversion (τ' u) = _ from congrArg (surjective_valuation_structure.to_fin_conversion · u) x₁, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2]; simp
    · have s := one b e1 ((u4 _ x₀ x₁).trans v₀.valuation_zero_eq_zero_valuation_log_properties.symm) fun v p q => (a v p q).trans v.valuation_zero_eq_zero_valuation_log_properties.symm
      simp [(map_eq_one_iff τ' τ'.injective).1 s] at primrec_snd_unpair
  have hm := fun (c : K) (i : Fin 2) => (isHomogeneous_X_pow (R := K) i 2).C_mul c
  let ψ : coprime_homogeneous_pair K 2 := ⟨_, _, (hm 1 0).add (hm (-2) 1), hm 1 1, fun v v0 => by
    by_contra z
    rw [not_or, not_not, not_not] at z
    have v1 : v 1 = 0 := by simpa using z.2
    exact v0 (_root_.funext (Fin.forall_fin_two.2 ⟨by simpa [v1] using z.1, v1⟩))⟩
  obtain ⟨V, eval_subst_valuation, gl_lift_valuation_cover⟩ := u1.from_sum_elim_card_bound (m := 1) primrec_snd_unpair.ge S (off h₁).1 (n := 2 * B) (by omega)
  have z0 : ∀ {ζ : alg_closure K}, ζ ^ rank_in_subset o.φ = 1 → ζ ≠ 0 := fun s e => by simp [e, zero_pow (conductor_positive_derivation_conductor_valuation o.φ).ne'] at s
  have kernel_vanishes_on_range_complement : ∀ ζ ∈ V, ζ ≠ 0 := fun ζ h => let ⟨v, a, b⟩ := gl_lift_valuation_cover ζ h; z0 (relative_trdeg_of_embeddings v a ζ b)
  refine eval_subst_valuation.not_ge ((Finset.card_le_mul_card_image (f := fun ζ => ζ + ζ⁻¹) V 2 fun b hb => ?_).trans
    (Nat.mul_le_mul_left 2 (eigenvalue_cardinality_bound pp ψ
      (A := some '' (algebraMap K (alg_closure K) ⁻¹' ((fun ζ => ζ + ζ⁻¹) '' {ζ | ζ ^ rank_in_subset o.φ = 1})))
      (((((Polynomial.nthRootsFinset (rank_in_subset o.φ) (1 : alg_closure K)).finite_toSet.subset fun ζ s =>
        (Polynomial.mem_nthRootsFinset (conductor_positive_derivation_conductor_valuation o.φ) 1).2 s).image _).preimage (algebraMap K _).injective.injOn).image _)
      ?_ _ fun b hb => ?_)))
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    refine (Finset.card_le_card (t := {ζ, ζ⁻¹}) fun ξ s => ?_).trans Finset.card_le_two
    obtain ⟨s1, s2⟩ := Finset.mem_filter.1 s
    rw [Finset.mem_insert, Finset.mem_singleton, ← sub_eq_zero, ← sub_eq_zero (b := ζ⁻¹), ← mul_eq_zero]
    linear_combination ξ * s2 + mul_inv_cancel₀ (kernel_vanishes_on_range_complement ζ h) - mul_inv_cancel₀ (kernel_vanishes_on_range_complement ξ s1)
  · rintro _ ⟨a, ⟨ζ, s, e⟩, rfl⟩
    refine ⟨_, ⟨a ^ 2 - 2, ⟨ζ ^ 2, (pow_right_comm _ _ _).trans (by rw [s, one_pow]), ?_⟩, rfl⟩, 1, by
      simp [ψ, coprime_homogeneous_pair.base_tag_true, option_to_vector, sub_eq_add_neg]⟩
    rw [map_sub, map_pow, map_ofNat, ← e]
    linear_combination -2 * mul_inv_cancel₀ (z0 s)
  · obtain ⟨ζ, h, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨v, fatou_component, s : set_indicator_representation v u ζ⟩ := gl_lift_valuation_cover ζ h
    obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (ζ + ζ⁻¹)).2 fun σ => by
      obtain ⟨τ, t⟩ := d' σ
      have s1 := ((hS v fatou_component).1.upper_tail_sup t _ _).2 s
      rw [map_sub, t.1] at s1
      rw [map_add, map_inv₀]
      rcases product_gaussian_measure σ τ t with q | q
      · rw [q] at s1
        rw [set_indicator_representation.eq s1 s]
      · rw [eq_inv_of_mul_eq_one_left ((set_indicator_representation.mul s1 s).eq (by simp [q, set_indicator_representation])), inv_inv, add_comm]
    exact ⟨a, ⟨a, ⟨ζ, relative_trdeg_of_embeddings v fatou_component ζ s, e.symm⟩, rfl⟩, e⟩

end
end height_chain_conjectures.C
