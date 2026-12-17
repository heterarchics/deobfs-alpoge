import Proofs.countability_automorphism_extension

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.W.homogeneous_polynomial_dehomogenization
open MvPolynomial MeasureTheory countability_and_automorphisms
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

variable {e : ℕ} {R : Type} [CommRing R]
def eval_option_to_var : MvPolynomial (Fin (e + 1)) R →ₐ[R] MvPolynomial (Fin e) R := aeval (Fin.cons 1 X)
theorem drop_first_monomial (ν : Fin (e + 1) →₀ ℕ) (c : R) : eval_option_to_var (monomial ν c) = monomial ν.tail c := by
  rw [eval_option_to_var, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_succ, monomial_eq, Finsupp.prod_pow]
  simp [Finsupp.tail_apply]
theorem eval2_drop_first_commutes (φ : R →+* ℂ) (x : Fin e → ℂ) (p : MvPolynomial (Fin (e + 1)) R) :
    eval₂Hom φ x (eval_option_to_var p) = eval₂Hom φ (Fin.cons 1 x) p := by
  refine DFunLike.congr_fun (ringHom_ext (f := (eval₂Hom φ x).comp eval_option_to_var.toRingHom) (fun c => ?_) fun i => ?_) p
  · simp [eval_option_to_var]
  · cases i using Fin.cases <;> simp [eval_option_to_var]
theorem wt {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {ν : Fin (e + 1) →₀ ℕ} (hν : ν ∈ p.support) :
    ν 0 + ∑ i, ν.tail i = d := by
  simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Finsupp.tail_apply] using h (mem_support_iff.1 hν)
theorem drop_first_total_degree_bound {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) : (eval_option_to_var p).totalDegree ≤ d := by
  rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun ν hν => ?_
  rw [drop_first_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, ← wt h hν]
  exact Nat.le_add_left _ _
theorem eval_option_coeff {p : MvPolynomial (Fin (e + 1)) R} {d : ℕ} (h : p.IsHomogeneous d) {μ : Fin (e + 1) →₀ ℕ} (hμ : μ ∈ p.support) :
    (eval_option_to_var p).coeff μ.tail = p.coeff μ := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν kernel_nonzero => ?_, drop_first_monomial, coeff_monomial, if_pos rfl]
  rw [drop_first_monomial, coeff_monomial, if_neg fun ht => kernel_nonzero ?_]
  have h1 := wt h hν
  have h2 := wt h hμ
  rw [ht] at h1
  rw [← Finsupp.cons_tail ν, ← Finsupp.cons_tail μ, ht, show ν 0 = μ 0 by omega]

theorem imaginary_axis_bound {p : MvPolynomial (Fin (e + 1)) ℂ} {d : ℕ} (h : p.IsHomogeneous d) {M : ℝ}
    (hM : ∀ x : Fin e → ℂ, ‖x‖ ≤ 1 → ‖eval (Fin.cons 1 x) p‖ ≤ M) (x : Fin (e + 1) → ℂ) : ‖eval x p‖ ≤ M * ‖x‖ ^ d := by
  have sc : ∀ (z : ℂ) (y : Fin e → ℂ), ‖y‖ ≤ 1 → ‖eval (fun i => z * (Fin.cons 1 y : Fin (e + 1) → ℂ) i) p‖ ≤ M * ‖z‖ ^ d := by
    intro z y hy
    rw [show eval _ p = z ^ d * eval _ p from scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) h z _, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM y hy) (by positivity)
  by_cases x0 : x = 0
  · have := sc 0 0 (by simp)
    simp only [zero_mul, norm_zero] at this
    rw [x0, norm_zero]
    exact this
  have height_zero_real : 0 < ‖x‖ := norm_pos_iff.2 x0
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun z => eval (Fin.cons z (Fin.tail x)) p)
    (Metric.isBounded_ball (x := 0) (r := ‖x‖)) (Differentiable.diffContOnCl (by
      simp only [eval_eq_eval_mv_eval']; exact Polynomial.differentiable _)) (C := M * ‖x‖ ^ d) (z := x 0) (fun z hz => by
      rw [frontier_ball _ height_zero_real.ne', mem_sphere_zero_iff_norm] at hz
      have z0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ height_zero_real)
      have h1 := sc z (fun i => x i.succ / z) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        rw [norm_div, hz, div_le_one height_zero_real]; exact norm_le_pi_norm x _)
      rw [hz] at h1
      refine le_of_eq_of_le (congrArg (fun y => ‖eval y p‖) (funext fun i => ?_)) h1
      cases i using Fin.cases <;> simp [Fin.tail, mul_div_cancel₀, z0])
    (by rw [closure_ball _ height_zero_real.ne', mem_closedBall_zero_iff]; exact norm_le_pi_norm x 0)
  simpa using this

theorem ultralimit {τ ρ K : ℝ} (height_zero_real : 0 ≤ ρ) (h : ∀ N : ℕ, τ ^ N ≤ K * ρ ^ N) : τ ≤ ρ := by
  rcases height_zero_real.eq_or_lt with rfl | height_zero_real
  · simpa using h 1
  by_contra hn
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt K ((one_lt_div height_zero_real).2 (not_le.1 hn))
  rw [div_pow, lt_div_iff₀ (pow_pos height_zero_real N)] at hN
  exact absurd (h N) (not_le.2 hN)

theorem loc_product_form_transfer (aut : matrix_quadratic_form_bounds.F.structural_axioms) (matrix_int_to_zmod : polynomial_norm_bound_patching_and_fixed_points) (tb : zero_set_measure_bound) : matrix_determinant_diophantine_approximation.schanuel_type_statement := by
  intro e
  obtain ⟨c, hc⟩ := matrix_int_to_zmod e
  refine ⟨|c|, fun t k B a ht hi hO hM => ?_⟩
  have ht' : AlgebraicIndependent algebraic_closure_Q_in_C t := ht.algebraicClosure
  obtain ⟨n, P, hP⟩ := exists_monic_homogeneous_family_for_integrality aut t ht' k a hi
  have := box_theta_transform
  have := countable_mv_polynomial (Fin e) algebraic_closure_Q_in_C
  obtain ⟨m1, -, double_poly_map, -, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := hP 1
  have ev : ∀ (σ : ℂ →+* ℂ) x τ, ((P 1).map (map algebraic_closure_Q_in_C.subtype)).eval₂ (eval₂Hom σ x) τ =
      (P 1).eval₂ (eval₂Hom (σ.comp algebraic_closure_Q_in_C.subtype) x) τ := fun σ x τ => by
    rw [Polynomial.eval₂_map]
    exact congrArg (fun f => (P 1).eval₂ f τ) (RingHom.ext fun p => eval₂_map _ _ _ p)
  refine ⟨(P 1).map (map algebraic_closure_Q_in_C.subtype), m1.map _, fun m => ?_, fun _ _ => (ev (RingHom.id ℂ) _ _).trans (by simpa using ad_J_is_idempotent_cubed),
    fun σ x τ hτ => ?_⟩
  · rw [Polynomial.coeff_map, m1.natDegree_map]
    refine ⟨by simpa using (double_poly_map m).map algebraic_closure_Q_in_C.subtype, fun μ => ?_⟩
    rw [coeff_map]
    by_cases hμ : μ ∈ ((P 1).coeff m).support
    swap
    · rw [notMem_support_iff.1 hμ, map_zero]; exact isIntegral_zero
    refine main_theorem_direct t ht' _ fun O hG => ?_
    have h1 := (IsAlgClosed.splits ((P 1).map (eval₂Hom algebraic_closure_Q_in_C.subtype (Fin.cons 1 t)))).mem_lift_of_roots_mem_range (m1.map _)
      O.subtype fun z hz => by
        obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := galois_division_valuation z ((Polynomial.eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hz))
        exact ⟨⟨ψ a, hO _ (valuation_subring_comap_invariant hG ψ p1 p2)⟩, (pow_one _).symm.trans two_pow_le_ack_three⟩
    obtain ⟨y, hy⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 h1 m
    rw [Polynomial.coeff_map, ← eval2_drop_first_commutes] at hy
    have h2 := (hG (map algebraic_closure_Q_in_C.subtype (eval_option_to_var ((P 1).coeff m))) (fun ν => by rw [coeff_map]; exact (_ : algebraic_closure_Q_in_C).2) 1).1
      (by rw [one_mul, eval_map]; exact (show _ = eval₂ _ _ _ from hy) ▸ y.2) μ.tail
    rwa [one_mul, coeff_map, eval_option_coeff (double_poly_map m) hμ] at h2
  obtain ⟨S, s1, s2⟩ := hM σ
  rw [ev] at hτ
  set σ' := σ.toRingHom.comp algebraic_closure_Q_in_C.subtype with hσ
  have cancellation_mod_three : 2 * volume (S ∪ {x : Fin e → ℂ | ‖x‖ ≤ 1 ∧ ¬Function.Injective (eval₂Hom σ' x)}) ≤ 1 :=
    le_trans (mul_le_mul' le_rfl ((measure_union_le _ _).trans (by rw [null tb σ', add_zero]))) (by simpa using s1)
  refine ultralimit (K := (n + 1) * n) (by positivity) fun N => ?_
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound, -, triple_product_cubic_bound⟩ := hP N
  have h1 := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ square_cubic_bound hτ
  rw [← Polynomial.eval_map, Polynomial.map_expand, Polynomial.expand_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Finset.sum_range_succ, n1.coeff_natDegree, map_one, one_mul, add_comm] at h1
  have product_bound_cubic_analytic_iteration_bounds : ((P N).natDegree : ℝ) ≤ n := by exact_mod_cast shift_two
  rw [← norm_pow, mul_assoc]
  refine (scaled_power_adjoin_integral.factorization_exponent_stability_result _ id _ _ (n * (Real.exp (B + |c| * k) * ‖x‖ ^ k) ^ N) _ (by positivity) (fun m hm => Finset.mem_range.1 hm)
    (fun m hm => ?_) h1).trans (by rw [Finset.card_range]; gcongr)
  have h2 := hc (map σ' (eval_option_to_var ((P N).coeff m))) _ ((Real.exp B ^ N) ^ ((P N).natDegree - m) * (P N).natDegree.choose m) cancellation_mod_three
    fun y one_le_y_x y2 => by
      obtain ⟨φ, hφ⟩ := pad_index_with_zeros aut (eval₂Hom algebraic_closure_Q_in_C.subtype t) (eval₂Hom σ' y) ht' (by_contra fun h => y2 (Or.inr ⟨one_le_y_x, h⟩))
      rw [eval_map, ← coe_eval₂Hom, eval2_drop_first_commutes, ← Polynomial.coeff_map]
      refine Polynomial.coeff_le_of_roots_le m n1 (IsAlgClosed.splits _) fun z hz => ?_
      obtain ⟨z, rfl⟩ := φ.surjective z
      obtain ⟨ψ, p1, p2, two_pow_le_ack_three⟩ := triple_product_cubic_bound z (φ.injective (by
        rw [map_zero, ← (Polynomial.isRoot_of_mem_roots hz).eq_zero, Polynomial.eval_map]
        refine (Polynomial.hom_eval₂ _ _ φ.toRingHom _).trans (congrArg (fun f => (P N).eval₂ f _) (RingHom.ext fun p => ?_))
        rw [RingHom.comp_apply, ← eval2_drop_first_commutes, ← eval2_drop_first_commutes]
        exact hφ _))
      have pow_four_le_two_pow : (ψ.trans φ) ∘ t = y := funext fun i => by simpa [p2] using hφ (X i)
      rw [← two_pow_le_ack_three, map_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (s2 (ψ.trans φ) (fun c hc => by simpa [p1 c hc, hσ] using hφ (C ⟨c, hc⟩))
        (pow_four_le_two_pow ▸ one_le_y_x) (pow_four_le_two_pow ▸ fun h => y2 (Or.inl h))) N
  have h3 := imaginary_axis_bound ((degree_triple m).map σ') (fun y hy => by
    have := h2 y hy
    rwa [eval_map, ← coe_eval₂Hom, eval2_drop_first_commutes, coe_eval₂Hom, ← eval_map] at this) x
  rw [eval_map] at h3
  refine h3.trans ?_
  have h4 : ((map σ' (eval_option_to_var ((P N).coeff m))).totalDegree : ℝ) ≤ (((P N).natDegree - m) * (k * N) : ℕ) :=
    Nat.cast_le.2 ((Finset.sup_mono (support_map_subset _ _)).trans (drop_first_total_degree_bound (degree_triple m)))
  have h5 : (((P N).natDegree.choose m : ℕ) : ℝ) ≤ n ^ ((P N).natDegree - m) := by
    rw [← Nat.choose_symm (Finset.mem_range.1 hm).le]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left shift_two _)
  have reduction_coordinate_height_dichotomy := Real.exp_le_exp.2 (mul_le_mul (le_abs_self c) h4 (Nat.cast_nonneg _) (abs_nonneg c))
  rw [id]
  generalize (P N).natDegree - m = d at h5 reduction_coordinate_height_dichotomy ⊢
  rw [mul_comm |c| (_ : ℕ), Real.exp_nat_mul] at reduction_coordinate_height_dichotomy
  calc _ ≤ Real.exp |c| ^ (d * (k * N)) * ((Real.exp B ^ N) ^ d * n ^ d) * ‖x‖ ^ (d * (k * N)) := by gcongr
    _ = _ := by rw [Real.exp_add, mul_comm |c|, Real.exp_nat_mul]; ring

end almost_complex_lattice_automorphic.W.homogeneous_polynomial_dehomogenization
