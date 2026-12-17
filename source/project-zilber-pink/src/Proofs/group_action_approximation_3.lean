import Proofs.nonsingular_submonoid_action

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.local_approximation_and_group_action
open Matrix Complex Metric Filter Topology
open W (height_growth_structure p_adic_norm_formula compatible_subring_structure symplectic_structure approx_pair_polynomial_approximation_bounds_2 covering_pair_data one_step_reduction)
open matrix_determinant_diophantine_approximation (evaluation_norm_bound coercion_difference real_part_of_2i_mu lie_algebra_padic_definitions domain_regular_axiom gl_n_over_l ackermann_growth_bounds_3 self_referential_bounded_existence_a heat_kernel_expansion polynomial_root_invariance bracket_structure)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up image_density_property)
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem single_mul_eq_submatrix {S : Set ℂ} {m w : ℂ} {δ : ℝ} (hn : S.Nonempty) (hm : m ≠ 0) (h : ∀ b ∈ S, ‖b‖ ≤ 2⁻¹ ∧ ‖b * m - w‖ ≤ δ) :
    ‖ite_choice S * m - w‖ ≤ 2 * δ := by
  have e : ∀ b, ‖b - w / m‖ * ‖m‖ = ‖b * m - w‖ := fun b => by rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hm]
  have := complex_signed_sup_close_to_center (w := w / m) (δ := δ / ‖m‖) hn fun b hb =>
    ⟨(h b hb).1, (le_div_iff₀ (norm_pos_iff.2 hm)).2 (e b ▸ (h b hb).2)⟩
  rwa [← mul_div_assoc, le_div_iff₀ (norm_pos_iff.2 hm), e] at this

section
variable {G X : Type} [Group G] [TopologicalSpace G] [MulAction G X] {e : ℕ} {d : Fin 2 → ℕ} {S : multiplicative_submultiplicative G X e d}
  {j : G → X → ℂ} {w : X → ℝ} (J : S.derivation_basis_structure j w)
include J
theorem multiplicative_submultiplicative.derivation_basis_structure.one_2 (x : X) : j 1 x = 1 := mul_left_cancel₀ (J.spectrum_ncard 1 x) (by simpa using (J.mul 1 1 x).symm)
theorem multiplicative_submultiplicative.derivation_basis_structure.action_preserves_membership (g : G) (x : X) : j g⁻¹ (g • x) = (j g x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← J.mul, inv_mul_cancel, J.one_2])
theorem multiplicative_submultiplicative.derivation_basis_structure.p_adic_norm_formula (g : G) (v : ℂ) (k : ℕ) : ‖v‖ * √(w (g • S.y) ^ k) = ‖v / j g S.y ^ k‖ := by
  have a : w S.y = 1 := le_antisymm (J.w_is_grade_zero _).2.1 (by simpa [S.imag_det_def] using (J.w_is_grade_zero S.y).2.2)
  rw [eq_inv_of_mul_eq_one_left ((J.fiber_norm_scaling g S.y).trans a), inv_pow, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_inv,
    Real.sqrt_sq (by positivity), norm_div, norm_pow, div_eq_mul_inv]
end

theorem jac_times_prod {gp : gl_n_over_l} {e : ℕ} {d : Fin 2 → ℕ} {S : multiplicative_submultiplicative (nonsingular_submonoid gp D) D.X e d} (hy : S.y = y0_in_domain_X D) (hq : ∀ x z, S.q x z = √(coercion_difference D x z))
    (J : S.derivation_basis_structure (fun g x => real_part_of_2i_mu D g x) fun x => inner_product_of_Z_up D x) {ι : Type} (l : ι → sq_matrix D.n ℝ) (f : ι → vec_2 D.n ℝ → ℂ) (k : ℕ) (r : ℝ)
    (B : ℂ) : ∃ Φ : bracket_structure D.n → ℂ, Measurable Φ ∧ (∀ g, ‖Φ g‖ ≤ 1) ∧ ∀ g : nonsingular_submonoid gp D, Φ g.1 = ite_choice {b | ∃ (a : ι) (x : D.X),
      (g • x).1 ∈ symplectic_structure D (l a) ∧ S.q S.y x < r ∧ f a (g • x).1 / real_part_of_2i_mu D g x ^ k / B = b} := by
  let mean_width : bracket_structure D.n → Set ℂ := fun g => {b | ∃ p : {p : ι × D.X // p.2.1 ∈ symplectic_structure D (l p.1)},
    g ∈ {g : bracket_structure D.n | √(coercion_difference D D.y₀ (of g *ᵥ p.1.2.1)) < r} ∧ f p.1.1 p.1.2 * real_part_of_2i_mu D (of g) p.1.2 ^ k / B = b}
  have co : Continuous (of : bracket_structure D.n → sq_matrix D.n ℝ) := continuous_id
  refine ⟨fun g => ite_choice (mean_width fun i j => (of g)⁻¹ i j), (measurable_section_map_of_open_continuous_cover (fun p => by
      have := (co.matrix_mulVec (continuous_const (y := p.1.2.1))).sub (continuous_const (y := D.y₀))
      exact isOpen_lt (this.dotProduct (continuous_const.matrix_mulVec this)).sqrt continuous_const) fun p =>
      (continuous_const.mul (((((continuous_const.matrix_mul (co.matrix_map continuous_ofReal)).matrix_mul
        continuous_const).matrix_mul continuous_const).add continuous_const).matrix_det.pow k)).div_const B).comp matrix_inv,
    fun _ => complex_signed_sup_bounded _, fun g => ?_⟩
  have i_e_anticommutation : (fun i j => (of g.1)⁻¹ i j : bracket_structure D.n) = (g⁻¹).1 := rfl
  refine (congrArg (fun m => ite_choice (mean_width m)) i_e_anticommutation).trans (congrArg ite_choice (Set.ext fun b => ?_))
  have e1 : ∀ x : D.X, √(coercion_difference D D.y₀ (of (g⁻¹).1 *ᵥ (g • x).1)) = S.q S.y x := fun x => by
    rw [hq, hy]; exact congrArg (fun z : D.X => √(coercion_difference D D.y₀ z)) (inv_smul_smul g x)
  have e2 : ∀ a (x : D.X), f a (g • x).1 * real_part_of_2i_mu D (of (g⁻¹).1) (g • x).1 ^ k = f a (g • x).1 / real_part_of_2i_mu D g x ^ k := fun a x => by
    rw [div_eq_mul_inv, ← inv_pow]; exact congrArg (_ * · ^ k) (J.action_preserves_membership g x)
  refine ⟨fun ⟨⟨⟨a, x⟩, hx⟩, p, q⟩ => ?_, fun ⟨a, x, hx, p, q⟩ =>
    ⟨⟨(a, g • x), hx⟩, (e1 x).trans_lt p, (congrArg (· / B) (e2 a x)).trans q⟩⟩
  obtain ⟨x, rfl⟩ : ∃ z, x = g • z := ⟨g⁻¹ • x, by simp⟩
  exact ⟨a, x, hx, (e1 x).symm.trans_lt p, (congrArg (· / B) (e2 a x)).symm.trans q⟩

theorem approximate_function (cn : image_density_property) (tr : lie_algebra_padic_definitions) (trace_norm_lt_one_implies_x_small : domain_regular_axiom) (gp : gl_n_over_l) (nu : ackermann_growth_bounds_3) (cl : self_referential_bounded_existence_a) (ap : heat_kernel_expansion) (pr : polynomial_root_invariance) : one_step_reduction :=
    fun D t η h1 h2 hη => by
  obtain ⟨e, d, S, μ, hy, hq, hN, hΛ, hA, hl, J, -⟩ :=
    closure_transfer_across_spans tr trace_norm_lt_one_implies_x_small gp nu cl (t := t) ⟨fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2, (y0_in_domain_X D).2⟩, h2⟩
  replace J := J cn
  obtain ⟨C, hC⟩ := pr D
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have etale_lifting : 2 ≤ ‖B‖ := by linarith [Real.one_le_exp S.c_i_nonzero.le]
  have e_base_sequence : 0 < ‖B‖ := by linarith
  have germ_valuation_axioms := norm_pos_iff.1 e_base_sequence
  obtain ⟨R, c₁, hR⟩ := hC (1 / 8 / ‖B‖) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := J.fin ap hη (R := |R| + 1) (by positivity) (ε := 1 / 12) (by norm_num)
  obtain ⟨c₂, h₂⟩ := eventually_near_zero_gives_reciprocal_squares hδ
  refine ⟨max (max c₁ c₂) ⌈C * ‖B‖⌉₊, fun k hk Γ Ω ι _ s l K f W hΓ _ hγ hf hK => ?_⟩
  rw [max_le_iff, max_le_iff] at hk
  obtain ⟨τ, t0, hτ, matrix_right_inverse, matrix_left_inverse⟩ := h₂ k hk.1.2
  rw [matrix_left_inverse] at W
  have tail_2 : ∀ g : nonsingular_submonoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have H := hτ k matrix_right_inverse {x | x.1 ∈ Ω} ι s (fun a => {x | x.1 ∈ symplectic_structure D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) (fun a x => f a x)
    ⟨fun a g hg x => (of_lb_and g hg x).trans (hΛ _ _).symm,
      fun a x hx => let ⟨h, m, e, c⟩ := W.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((tail_2 _).trans e), c⟩,
      fun h hh i => by
        obtain ⟨a, rfl, u, m, n, c⟩ := W.den h.1 h.2 (tail_2 h ▸ hh) i
        exact ⟨a, rfl, ⟨u, m⟩, (hN _ _).2 n, c⟩,
      fun h hh a b property_B_monotone_in_R block_extract_lower_right u hu v boolean_component_weight fa fb x hx q => by
        rw [hq, tail_2] at q
        obtain ⟨z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := W.fixed_point_approximation_with_spectral_bound h.1 h.2 (tail_2 h ▸ hh) a b property_B_monotone_in_R block_extract_lower_right ⟨u, u.2, (hN _ _).1 hu, by rw [← property_B_monotone_in_R]; exact fa⟩
          ⟨v, v.2, (hN _ _).1 boolean_component_weight, by rw [← block_extract_lower_right]; exact fb⟩ x.1 hx ⟨x.2, (Real.sqrt_le_iff.1 q).2⟩
        exact ⟨⟨z, total_scale⟩, W.sub a b integer_matrix_one, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, power_p_minus_one_in_closure⟩, hK a b z integer_matrix_one⟩,
      fun a => hl _ (hf a).1⟩ fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((hf a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.w_is_grade_zero x).1.le k)] at this
  obtain ⟨Φ, m1, double_poly_map, eval_theta⟩ := jac_times_prod hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, cone_u_mem⟩, double_submodule_via_product⟩ := hR k hk.1.1 Φ m1 double_poly_map
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (cone_u_mem y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m sym_implies => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    have := mul_le_mul_of_nonneg_right (double_submodule_via_product g.1 g.2).1 e_base_sequence.le
    rw [← tail_2, e] at this
    refine le_trans (le_of_eq ?_) (this.trans ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))))
    simp only [p_adic_norm_formula, norm_mul]; ring
  · let γ' : nonsingular_submonoid gp D := ⟨γ.1, (hΓ γ n).1⟩
    have key : ∀ a (g : nonsingular_submonoid gp D) (x : D.X), (((γ' * g) • x).1 ∈ symplectic_structure D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ symplectic_structure D (l a)) ∧
        ((g • x).1 ∈ symplectic_structure D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / real_part_of_2i_mu D (γ' * g).1 x ^ k =
          f a (g • x).1 / real_part_of_2i_mu D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := hγ ⟨γ, n⟩ a
      rw [mul_smul, show real_part_of_2i_mu D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨of_lb_and γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.spectrum_ncard γ' (g • x))))⟩
    have := (double_submodule_via_product γ.1 γ'.2).2.1 (fun g entropy_bound_m => (eval_theta (γ' * ⟨g, entropy_bound_m⟩)).trans ((eval_theta ⟨g, entropy_bound_m⟩).trans (congrArg ite_choice ?_)).symm) y m
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    obtain ⟨φ, p1, p2⟩ := H g fun x hx => sym_implies x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
    have lt : ∀ x : D.X, k * coercion_difference D D.y₀ x < R → S.q S.y x < (|R| + 1) * τ := fun x h => by
      rw [hq, hy]
      refine (Real.sqrt_lt' (by positivity)).2 (show coercion_difference D D.y₀ x < _ from ?_)
      have a1 := mul_lt_mul_of_pos_right h (pow_pos t0 2)
      rw [mul_right_comm, matrix_right_inverse, one_mul] at a1
      rw [mul_pow]
      exact a1.trans_le (mul_le_mul_of_nonneg_right (by nlinarith [le_abs_self R, abs_nonneg R]) (sq_nonneg τ))
    have bound_iterated := (double_submodule_via_product g.1 g.2).2.2 (fun x => φ (μ (D.co D.y₀ x)) / B) (2 * (1 / 12 / ‖B‖)) ⟨fun ξ => φ (μ ξ) * B⁻¹,
      (p1.comp μ.differentiableOn (by
        rintro _ ⟨x, ⟨a1, a2⟩, rfl⟩; exact ⟨⟨x, a1⟩, lt _ a2, hA _⟩)).mul_const _, fun _ _ => div_eq_mul_inv _ _⟩ fun g' m' h' => by
      obtain ⟨⟨a, x, q_bracket_bound, pm_identity⟩, ev_negation_identity⟩ := p2 ⟨g', m'⟩ (lt _ (by rwa [tail_2]))
      rw [show Φ (g.1 * g' : sq_matrix D.n ℝ) = _ from eval_theta (g * ⟨g', m'⟩)]
      refine single_mul_eq_submatrix ⟨_, a, x, q_bracket_bound, pm_identity, rfl⟩ (pow_ne_zero k (J.spectrum_ncard ⟨g', m'⟩ (y0_in_domain_X D))) ?_
      rintro _ ⟨a, x, q_bracket_bound, pm_identity, rfl⟩
      obtain ⟨four_arg_typed_product, field_extension_rational_function_closure⟩ := ev_negation_identity a x q_bracket_bound pm_identity
      rw [hA, tail_2, hy] at field_extension_rational_function_closure
      refine ⟨by rw [norm_div, div_le_iff₀ e_base_sequence]; linarith, ?_⟩
      rw [div_mul_eq_mul_div, ← sub_div, norm_div]
      exact div_le_div_of_nonneg_right field_extension_rational_function_closure e_base_sequence.le
    have k_leq_R_bound := ((p2 1 (by rw [one_smul, S.imag_det_def]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.imag_det_def]; positivity)).2
    have card_le_two_pow_T := (J.p_adic_norm_formula g (f a (g • S.y).1) k).symm.trans_le ((hf a).2 _ m)
    refine (J.p_adic_norm_formula g _ k).trans_le ?_
    rw [show real_part_of_2i_mu D (1 : nonsingular_submonoid gp D).1 S.y = 1 from J.one_2 _, one_pow, mul_one, mul_one, one_smul, hA] at k_leq_R_bound
    rw [← tail_2, show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at bound_iterated
    rw [show D.y₀ = S.y.1 from (congrArg Subtype.val hy).symm] at k_leq_R_bound
    simp only [Pi.sub_apply]
    generalize φ _ = P, real_part_of_2i_mu D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at *
    have block_matrix_assembly : ‖P / B‖ ≤ 1 := by
      rw [norm_div, div_le_one e_base_sequence]
      linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
    have le_two_pow_T : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := bound_iterated.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl block_matrix_assembly) (by positivity))).trans (le_of_eq (by ring)))
    rw [le_div_iff₀ e_base_sequence, ← norm_mul, sub_mul, div_mul_cancel₀ _ germ_valuation_axioms, div_mul_eq_mul_div] at le_two_pow_T
    rw [sub_div]
    linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
end almost_complex_lattice_automorphic.local_approximation_and_group_action
