import Proofs.lattice_theta_automorphy
import Proofs.scaled_value_vanishing
import Proofs.galois_automorphism_descent
import Proofs.gauss_sum_nonvanishing
import Proofs.gaussian_sum_identities

section

open multivariate_polynomial_homogeneous.nullstellensatz_parametrization multivariate_polynomial_homogeneous.analytic_divisibility_contour
namespace multivariate_polynomial_homogeneous.differentiable_lattice_structure

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def weighted_monomial_product_differentiable_lattice_structure (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem weighted_monomial_scaling (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : weighted_monomial_product_differentiable_lattice_structure d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * weighted_monomial_product_differentiable_lattice_structure d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [weighted_monomial_product_differentiable_lattice_structure, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem finset_prod_differentiable_differentiable_lattice_structure {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem weighted_monomial_differentiable {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => weighted_monomial_product_differentiable_lattice_structure d β (τ z) (y z) (b z)) V :=
  ((finset_prod_differentiable_differentiable_lattice_structure _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure periodic_structure (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  slice_open_transcendence_lift : IsOpen A
  q_bounded_closed_is_compact : IsCompact D
  diff_on : DifferentiableOn ℂ τ A
  vanishing_on_invertible_R_matrices : Differentiable ℂ y
  block_to_move_alt : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  almost_everywhere_main_result : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def linear_combination_monomials_differentiable_lattice_structure (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * weighted_monomial_product_differentiable_lattice_structure d β (τ z) (y z) 1

theorem periodic_structure.monomial_combination_compact_bound (h : periodic_structure A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖linear_combination_monomials_differentiable_lattice_structure τ y d c z‖ ≤ C ^ d * ‖linear_combination_monomials_differentiable_lattice_structure τ y d c w‖ := by
  choose V b p eval_subst_valuation gl_lift_valuation_cover exponential_size_bound p1 product_le_exponential card_le_two_pow_threshold using h.loc
  choose K N K1 height_bound_implications K2 valuation_bounds using fun x => compact_max_bound_for_diff_function (eval_subst_valuation x) (gl_lift_valuation_cover x) (exponential_size_bound x)
    (product_le_exponential x x (gl_lift_valuation_cover x))
  obtain ⟨T, -, hT⟩ := h.q_bounded_closed_is_compact.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (height_bound_implications x)) ((eval_subst_valuation x).mem_nhds (gl_lift_valuation_cover x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (card_le_two_pow_threshold x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := h.block_to_move_alt z
  obtain ⟨γ, h_gamma_lt, h_intro_72⟩ := h.almost_everywhere_main_result l l1
  obtain ⟨x, x1, C0prime_lower_bound⟩ := Set.mem_iUnion₂.1 (hT q_times_H1_times_exp_le_H1_pi)
  obtain ⟨K', N', ceiling_quotient_formula, n1, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ :=
    compact_max_bound_for_diff_function ((isOpen_interior.inter (eval_subst_valuation x)).inter h.slice_open_transcendence_lift)
    ⟨C0prime_lower_bound, (h_intro_72 _).1.1 (by simpa using hz)⟩ ((exponential_size_bound x).mono fun _ h => h.1.2) (product_le_exponential x _ C0prime_lower_bound.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((exponential_size_bound x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := ceiling_quotient_formula.exists_bound_of_continuousOn (((exponential_size_bound x).continuousOn.mono
    fun w hw => (degree_formula_local_embedding_approximation w hw).1.1.2).inv₀ fun w hw => (degree_formula_local_embedding_approximation w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (h_gamma_lt.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have diff_on := h.diff_on
  have dp := p1 x
  have vanishing_on_invertible_R_matrices := h.vanishing_on_invertible_R_matrices
  have fourier_transform_sum_b_identity := exponential_size_bound x
  obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := unit_shift_lemma (linear_combination_monomials_differentiable_lattice_structure τ y d c) (DifferentiableOn.mono (by
    unfold linear_combination_monomials_differentiable_lattice_structure
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := valuation_bounds x (fun z => ∑ β, c β * weighted_monomial_product_differentiable_lattice_structure d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (degree_formula_local_embedding_approximation w period_matrix_col0).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * weighted_monomial_product_differentiable_lattice_structure d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * linear_combination_monomials_differentiable_lattice_structure τ y d c w := fun w a a' => by
    rw [(card_le_two_pow_threshold x w a a').2, linear_combination_monomials_differentiable_lattice_structure, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := weighted_monomial_scaling d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : linear_combination_monomials_differentiable_lattice_structure τ y d c z' = γ (z' - l) ^ d * linear_combination_monomials_differentiable_lattice_structure τ y d c (z' - l) := by
    rw [linear_combination_monomials_differentiable_lattice_structure, linear_combination_monomials_differentiable_lattice_structure, Finset.mul_sum, ← sub_add_cancel z' l, (h_intro_72 _).2.1,
      (h_intro_72 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := weighted_monomial_scaling d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 weight_vector_root_height_bounds_3_3, ?_⟩
  rw [e w (degree_formula_local_embedding_approximation w period_matrix_col0).1.1.2 (degree_formula_local_embedding_approximation w period_matrix_col0).2, e w' (K2 x w' weight_vector_root_height_bounds_3_3).1 (K2 x w' weight_vector_root_height_bounds_3_3).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (degree_formula_local_embedding_approximation w period_matrix_col0).2) _), ← inv_pow,
    ← norm_inv] at torsion_setup_w_four_eq_zero
  have a1 := hM w' weight_vector_root_height_bounds_3_3
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w period_matrix_col0
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have a_le_t_minus_invR_times_J_with_Q := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (between_points_inequality.trans (torsion_setup_w_four_eq_zero.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem periodic_structure.vanishing_on_finite_set (h : periodic_structure A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => linear_combination_monomials_differentiable_lattice_structure τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, linear_combination_monomials_differentiable_lattice_structure τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h.monomial_combination_compact_bound
  obtain ⟨δ, δ0, hδ⟩ := ceiling_quotient_formula.exists_cthickening_subset_open h.slice_open_transcendence_lift degree_formula_local_embedding_approximation
  obtain ⟨S, a1, a2, a3⟩ := ceiling_quotient_formula.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖linear_combination_monomials_differentiable_lattice_structure τ y d c z‖ ≤ 2 ^ (L * d) * ‖linear_combination_monomials_differentiable_lattice_structure τ y d c w‖ := by
    choose! N height_bound_implications C hC using unit_shift_lemma
    obtain ⟨T, t1, t2⟩ := (ceiling_quotient_formula.cthickening (r := δ)).elim_nhds_subcover N fun x hx => height_bound_implications x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, C0prime_lower_bound⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z C0prime_lower_bound).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans degree_formula_local_embedding_approximation, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := unit_shift_lemma u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have relation_monotone_zero_level : DifferentiableOn ℂ (linear_combination_monomials_differentiable_lattice_structure τ y d c) A := by
    have diff_on := h.diff_on
    have vanishing_on_invertible_R_matrices := h.vanishing_on_invertible_R_matrices
    unfold linear_combination_monomials_differentiable_lattice_structure
    fun_prop
  replace hL := hL d c
  clear hC
  generalize linear_combination_monomials_differentiable_lattice_structure τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := ceiling_quotient_formula.exists_isMaxOn ⟨k, hk⟩ (relation_monotone_zero_level.continuousOn.mono degree_formula_local_embedding_approximation).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 derivation_pair_in_closure)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g_at_base : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (relation_monotone_zero_level.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [g_at_base, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (total_scale hk) (by positivity)))
    (by
      simp only [g_at_base, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [g_at_base, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := total_scale hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem periodic_structure.algebraic_dependence_from_vanishing (h : periodic_structure A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.vanishing_on_finite_set
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => analytic_linear_combination_big_O_nullstellensatz_parametrization (fun β x =>
    weighted_monomial_product_differentiable_lattice_structure k β (τ x) (y x) 1) (a := a)
    (fun β => complex_valued_diff_implies_analytic h.slice_open_transcendence_lift (by
      have diff_on := h.diff_on
      have vanishing_on_invertible_R_matrices := h.vanishing_on_invertible_R_matrices
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have block_index_injection : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu residual_vector => ?_⟩
  · simpa [coeff_sum, coeff_monomial, block_index_injection.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k residual_vector) ?_
  rw [mul_zero, ← this, linear_combination_monomials_differentiable_lattice_structure, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, weighted_monomial_product_differentiable_lattice_structure, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ residual_vector (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end multivariate_polynomial_homogeneous.differentiable_lattice_structure

end

section

open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.differentiable_lattice_structure

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}

theorem lattice_membership_characterization_differentiable_lattice_structure {x : phase_space_pair (Fin g)} :
    x ∈ lattice_subgroup_generated_by_integer_cast g ↔ ∃ l, x = cast_integer_to_real_pair l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [cast_integer_to_real_pair]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [cast_integer_to_real_pair]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [cast_integer_to_real_pair]⟩

def lattice_to_module_hom (g : ℕ) : rational_pair_type (Fin g) →+ phase_space_pair (Fin g) :=
  AddMonoidHom.mk' cast_rat_to_real_pair fun a b => by ext <;> simp [cast_rat_to_real_pair]

theorem scalar_mult_lattice_equiv {n : ℕ} {a : rational_pair_type (Fin g)} :
    n • cast_rat_to_real_pair a ∈ lattice_subgroup_generated_by_integer_cast g ↔ n • a ∈ integer_lattice_subgroup _ := by
  rw [lattice_membership_via_embedding, ← lattice_membership_characterization_differentiable_lattice_structure]
  exact iff_of_eq (congrArg _ (map_nsmul (lattice_to_module_hom g) n a).symm)

theorem image_lattice_equiv {a : rational_pair_type (Fin g)} :
    cast_rat_to_real_pair a ∈ lattice_subgroup_generated_by_integer_cast g ↔ a ∈ integer_lattice_subgroup _ := by
      simpa using scalar_mult_lattice_equiv (n := 1)

theorem divisibility_lift_differentiable_lattice_structure {n : ℕ} (hn : n ≠ 0) {x : phase_space_pair (Fin g)}
    (h : n • x ∈ lattice_subgroup_generated_by_integer_cast g) : ∃ a, cast_rat_to_real_pair a = x := by
  obtain ⟨l, hl⟩ := lattice_membership_characterization_differentiable_lattice_structure.1 h
  exact surjectivity_onto_positive_definite ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem real_linear_map_rational_lift {U : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair
    (Fin g)} (h : ∀ l ∈ lattice_subgroup_generated_by_integer_cast g, U l ∈ lattice_subgroup_generated_by_integer_cast g) :
    ∃ U' : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g),
      (∀ a, cast_rat_to_real_pair (U' a) = U (cast_rat_to_real_pair a)) ∧ ∀ l ∈ integer_lattice_subgroup _,
      U' l ∈ integer_lattice_subgroup _ := by
  choose f hf using fun a : rational_pair_type (Fin g) => show ∃ b, lattice_to_module_hom g b = U (lattice_to_module_hom g a) by
    obtain ⟨m, m0, hm⟩ := lattice_scaling_exists a
    exact divisibility_lift_differentiable_lattice_structure m0 (map_nsmul U m _ ▸ h _
      (scalar_mult_lattice_equiv.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => embedding_injective_gaussian_sum_identities_2 (show lattice_to_module_hom g _ = lattice_to_module_hom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => image_lattice_equiv.1 ?_⟩
  exact (congrArg (· ∈ lattice_subgroup_generated_by_integer_cast g) (hf l)).mpr (h _ (image_lattice_equiv.2 hl))

theorem invariant_under_lattice_preserving_map (h : valid_kahler_potential Ω) {n : ℕ} (hn : n ≠ 0)
    {U : rational_pair_type (Fin g) →ₗ[ℚ] rational_pair_type (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ integer_lattice_subgroup _ → U a - a ∈ integer_lattice_subgroup _)
      {a : rational_pair_type (Fin g)} (ha : n • a ∈ integer_lattice_subgroup _) :
    gauss_sum_shifted Ω (cast_rat_to_real_pair (U a)) = gauss_sum_shifted Ω (cast_rat_to_real_pair a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := lattice_pair_bilinear_integer ha hμ
  have := (theta_function_satisfies_condition h one_ne_zero).almost_everywhere_main_result ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + rational_symplectic_form a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [rational_symplectic_form, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, periodic_mod_two (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), complex_exp_zero, one_mul]

end multivariate_polynomial_homogeneous.differentiable_lattice_structure

end

section

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.differentiable_lattice_structure

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : phase_space_pair (Fin g)} {n : ℕ}

theorem mem_lattice_iff_exists_l : a ∈ lattice_subgroup_generated_by_integer_cast g ↔ ∃ l, cast_integer_to_real_pair l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' cast_integer_to_real_pair fun _ _ =>
    lattice_map_additive_gaussian_sum_identities _ _).range.closure_eq a :)

noncomputable def lattice_basis_vectors (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem basis_vectors_in_lattice_differentiable_lattice_structure (i) : lattice_basis_vectors g i ∈ lattice_subgroup_generated_by_integer_cast g := by
  rcases i with i | i
  · exact mem_lattice_iff_exists_l.2 ⟨(Pi.single i 1, 0), by
      rw [lattice_map_first_basis_is_id]; ext j <;> simp [lattice_basis_vectors]⟩
  · exact mem_lattice_iff_exists_l.2 ⟨(0, Pi.single i 1), by
      rw [lattice_map_second_basis_is_id]; ext j <;> simp [lattice_basis_vectors]⟩

theorem lattice_le_of_basis_vectors {G : AddSubgroup (phase_space_pair (Fin g))} (h : ∀ i,
    lattice_basis_vectors g i ∈ G) : lattice_subgroup_generated_by_integer_cast g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_l.1 ha
  rw [← (lattice_basis_vectors g).sum_repr (cast_integer_to_real_pair l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [lattice_basis_vectors, cast_integer_to_real_pair, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [lattice_basis_vectors, cast_integer_to_real_pair, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem equiv_under_fixed_sigma (hσ : ∀ z ∈ M, σ (e z) = e z) :
    equiv_under_ring_aut j σ a a' ↔ additive_monoid_hom_to_obj.points_map_galois_scheme_definitions B _ (galois_embedding_fixed_on_base hσ) (j a) = j a' :=
  ⟨fun k => additive_monoid_hom_to_obj.ext k, fun k => congrArg additive_monoid_hom_to_obj.to_left_component k⟩

noncomputable def scaled_bilinear_form (g : ℕ) : LinearMap.BilinForm ℝ (phase_space_pair (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * symplectic_form_gaussian_sum_identities a b) (fun _ _ _ => by
    rw [bilinear_add_left_gaussian_sum_identities, mul_add])
    (fun _ _ _ => by rw [bilinear_smul_left, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [bilinear_add_right_gaussian_sum_identities, mul_add])
    fun _ _ _ => by rw [bilinear_smul_right, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (phase_space_pair (Fin g))}

theorem bilinear_form_ext_from_basis {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • lattice_basis_vectors g i) (m • lattice_basis_vectors g i') = A' (m • lattice_basis_vectors g i)
      (m • lattice_basis_vectors g i')) : A = A' :=
  LinearMap.ext_basis (lattice_basis_vectors g) (lattice_basis_vectors g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end multivariate_polynomial_homogeneous.differentiable_lattice_structure

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace multivariate_polynomial_homogeneous.differentiable_lattice_structure

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}

theorem lattice_elem_is_image {a : phase_space_pair (Fin g)} (h : a ∈ lattice_subgroup_generated_by_integer_cast g) :
    ∃ l, cast_integer_to_real_pair l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, embedding_of_zero_is_zero⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, lattice_map_additive_gaussian_sum_identities l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [cast_integer_to_real_pair]⟩

theorem lattice_maps_to_property (A : phase_space_pair (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    full_lattice ((lattice_subgroup_generated_by_integer_cast g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := lattice_elem_is_image ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (cast_integer_to_real_pair l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (cast_integer_to_real_pair l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, pair_zero_eq_encode_decode_state, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := lattice_map_surjective_via_span (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact pair_zero_eq_encode_decode_state (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem theta_function_transformation_differentiable_lattice_structure (h : valid_kahler_potential Ω) {l : phase_space_pair (Fin g)}
    (hl : l ∈ lattice_subgroup_generated_by_integer_cast g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, gauss_sum_full_term 4 Ω (z + shifted_momentum Ω l) = c z • gauss_sum_full_term 4 Ω z := by
  obtain ⟨l, rfl⟩ := lattice_elem_is_image hl
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  refine ⟨fun z =>
    (complex_exponential_factor (((4 : ℕ) : ℂ) ^ 2 * (embed_real_to_complex_gaussian_sum_identities (P.symm z + cast_integer_to_real_pair l).1 ⬝ᵥ P
      (P.symm z + cast_integer_to_real_pair l))))⁻¹ *
    (complex_exponential_factor (((4 : ℕ) : ℂ) ^ 2 * symplectic_form_gaussian_sum_identities (P.symm z) (cast_integer_to_real_pair l)) *
      complex_exponential_factor (((4 : ℕ) : ℂ) ^ 2 * (embed_real_to_complex_gaussian_sum_identities (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := complex_exp_differentiable_gaussian_sum_identities.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => complex_exp_never_zero _) ?_ <;>
      simp only [symplectic_form_gaussian_sum_identities, embed_real_to_complex_gaussian_sum_identities, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.gaussian_shift_even (m := 4) (by decide) a l
    rw [h.gaussian_expansion,
      h.gaussian_expansion, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (complex_exp_never_zero _)]

theorem galois_preserves_rank_two {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : weighted_homogeneous_polynomial_law_differentiable_lattice_structure 2 x) (σ : RingAut ℂ) :
    weighted_homogeneous_polynomial_law_differentiable_lattice_structure 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end multivariate_polynomial_homogeneous.differentiable_lattice_structure

end

end
