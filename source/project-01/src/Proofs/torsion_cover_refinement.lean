import Proofs.span_descent_fixed_points
import Proofs.p_adic_norm_condition
import Proofs.symmetric_form_smul
import Proofs.rationality_periodicity_forms
import Proofs.theta_filter_torsion

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec ring_automorphism_lifting.K

variable {K : field_structure_def} [NumberField K] {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ}

omit [NumberField K] in
theorem abelian_variety_multiplicative_structure.covering_structure.cover_refinement_nine_torsion {F : abelian_variety_multiplicative_structure A e g} {X : abelian_variety_data g k _ _} (cover : F.covering_structure X) :
    ∃ Y : abelian_variety_data g (k * 9) _ _, F.covering_structure Y ∧ ∀ a, Y.map a = 0 → ∃ l, a = (9 : ℝ) • lattice_span l := by
  obtain ⟨⟨N, N₀, map⟩, act⟩ := cover
  let j := X.map.comp (DistribSMul.toAddMonoidHom (V (Fin g)) ((9 : ℕ) : ℝ)⁻¹)
  have up {a} (h : j a = 0) : X.map a = 0 := by
    rw [← scalar_cancel_natural (n := 9) (by decide) a, map_nsmul]
    exact smul_eq_zero_of_right 9 h
  refine ⟨⟨X.Ω, j, X.action, X.symm_implies, mul_ne_zero X.ne_zero (by decide), fun y => (X.surjective y).elim fun a h =>
    ⟨((9 : ℕ) : ℝ) • a, (congrArg X.map (inv_smul_smul₀ (by simp) a)).trans h⟩, fun a h => X.integral a (up h),
    fun l => .trans (congrArg X.map ?_) (X.exponent l), fun σ => (X.conjugate σ).imp fun G h => ⟨h.1, fun l o =>
      h.2.1 l (up o), fun n n₀ => (h.2.2 n n₀).imp fun U => .imp fun d u a o => ⟨(u _ ((congrArg X.map
        (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ a)), (u a (up o)).2.1, fun b q =>
          (u a (up o)).2.2 b (up q)⟩⟩⟩, ⟨⟨(9 : ℂ)⁻¹ • N, by simpa using N₀, fun a => (map _).trans (congrArg F.exp ?_)⟩,
    act⟩, fun a h => (X.integral _ h).imp fun l q => ((congrArg ((9 : ℝ) • ·) q).symm.trans (by simp)).symm⟩
  · change ((9 : ℕ) : ℝ)⁻¹ • (k * 9) • lattice_span l = _
    rw [smul_comm, mul_smul, scalar_cancel_natural (by decide)]
  · obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    change N.mulVec (affine_transform X.Ω (((9 : ℕ) : ℝ)⁻¹ • a)) = ((9 : ℂ)⁻¹ • N).mulVec (affine_transform X.Ω a)
    rw [← hP, map_smul, Matrix.smul_mulVec, ← Complex.coe_smul, Matrix.mulVec_smul]
    simp

open vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps in
theorem padic_max_norm_attainment.norm_inequality_torsion_action {M : galois_stabilizer_arithmetic.field_structure_def} {ε C Γ} [AddCommGroup C] {X : abelian_variety_data g (k * 9) C Γ} {Y : Ab M e ε (Fin g)}
    {p : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {a₀} (h : padic_max_norm_attainment ι Y.θ a₀) (t : p ≠ 3) (sym_implies : Y.Ω = X.Ω)
    (nine : ∀ a, X.map a = 0 → ∃ l, a = (9 : ℝ) • lattice_span l) {σ : Γ} {γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic} (hσ : ∀ z, σ.1 (e z) = e (γ z))
    (f : p_adic_power_condition ι 1 γ) (fix : ∀ (i : ℕ) y, 3 ^ i • y = 0 → X.action σ y = y) {n : ℕ} (n₀ : n ≠ 0) {a a' : pair_of_rational_vectors (Fin g)}
    (ha : X.map (n ^ 2 • replace_form a) = 0) (move : X.action σ (X.map (replace_form a)) = X.map (replace_form a')) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 9) :
    ‖ι (theta_term_vanishing_ideal_cone_geometry 9 ε Y.θ ((16 * n) • a) b - 1 * theta_term_vanishing_ideal_cone_geometry 9 ε Y.θ ((16 * n) • a') b)‖ < ‖ι (Y.θ a₀)‖ := by
  have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h.1)
  have c₀ : Y.c ≠ 0 := (nonvanishing_bilinear_form Y.ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul
  have one := K.epsilon_rational_value_norm_one (ε := ι) (K.period_lattice_transport Y.ex_mem_degree_sum)
  have no_eigenvalue_for_nonzero_scalar (m : ℕ) (x : pair_of_rational_vectors (Fin g)) : replace_form (m • x) = m • replace_form x := map_nsmul (AddMonoidHom.mk' replace_form additive_sigma_decomposition_and_lattice) m x
  have k₀ : 0 < 16 * k := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (left_ne_zero_of_mul X.ne_zero))
  have lt (i : Fin 9) : 16 * k * i < 16 * (k * 9) := mul_assoc 16 k 9 ▸ Nat.mul_lt_mul_of_pos_left i.2 k₀
  let b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * (k * 9)) := (fun i => ⟨_, lt (b.1 i)⟩, fun i => ⟨_, lt (b.2 i)⟩)
  have hb : scaled_y0 b' = scaled_y0 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul X.ne_zero)
    ext <;> simp only [scaled_y0, b'] <;> push_cast <;> field_simp
  have tb : X.sigma_eval_def b' = sqrt_eight_lambda_eta 1 (replace_form (project_to_tail b)) (relation_data_fast_growing_bounds_algebraic X.Ω) := by
    rw [show replace_form (project_to_tail b) = scaled_y0 b by ext <;> simp [scaled_y0, replace_form, project_to_tail], ← hb]
    refine if_pos fun l hl => ?_
    obtain ⟨l, rfl⟩ := nine l hl
    refine ⟨16 * ((approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1), ?_⟩
    rw [hb, approximation_hypotheses_valuation_definitions.eq_scaled_up, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
    push_cast
    ring
  obtain ⟨κ, coefficient_true_branch⟩ : ∃ κ, ∀ x, κ * relation_data_fast_growing_bounds_algebraic X.Ω (replace_form x) = e (Y.θ x / Y.θ a₀) := ⟨(Y.c * e (Y.θ a₀))⁻¹, fun x => by
    rw [← sym_implies, Y.ex_mem_degree_sum.coefficient_true_branch, map_div₀, inv_mul_eq_div, mul_div_mul_left _ _ c₀]⟩
  have le (x) : ‖ι (Y.θ x / Y.θ a₀)‖ ≤ 1 := by
    rw [map_div₀, norm_div]
    exact (div_le_one pos).2 (h.2 x).1
  let v (x) := ε (cross_term_matrix (project_to_tail b) x) * (Y.θ (x + project_to_tail b) / Y.θ a₀)
  have v₁ (x) : κ * X.sigma_eval_def b' (replace_form x) = e (v x) := by
    rw [tb, sqrt_eight_lambda_eta, mul_left_comm, ← additive_sigma_decomposition_and_lattice, coefficient_true_branch, sym_eq_inner_product, map_mul, Y.ex_mem_degree_sum.ex]
    simp
  have v₂ (x) : ‖ι (γ (v x) - v x)‖ < 1 := by
    simpa only [pow_one] using f (v x) (by simpa only [v, map_mul, norm_mul, one, one_mul] using le (x + project_to_tail b))
  obtain ⟨G, hG, law⟩ := X.equivariant_predicate_existence σ b'
  have value (m : ℕ) (x x' : pair_of_rational_vectors (Fin g)) (m₀ : m ≠ 0) (hx : X.map (m ^ 2 • replace_form x) = 0)
      (u : X.action σ (X.map (replace_form x)) = X.map (replace_form x')) : (σ.1 κ • G + -κ • X.sigma_eval_def b') (replace_form ((16 * m) • x')) =
        e (γ (v ((16 * m) • x)) - v ((16 * m) • x')) := by
    rw [map_sub, ← hσ, ← v₁, ← v₁, map_mul, no_eigenvalue_for_nonzero_scalar _ x, law m _ _ m₀ hx u, ← no_eigenvalue_for_nonzero_scalar]
    simp [sub_eq_add_neg]
  have add (x y : algebraic_closure_Q_galois_stabilizer_arithmetic) : ‖ι (x + y)‖ ≤ max ‖ι x‖ ‖ι y‖ := map_add ι x y ▸ IsUltrametricDist.norm_add_le_max _ _
  let R : Subring ℂ := Subring.map e
    { carrier := {q | ‖ι q‖ ≤ 1}
      mul_mem' := fun u w => by simpa using mul_le_one₀ u (norm_nonneg _) w
      one_mem' := by simp
      add_mem' := fun u w => (add _ _).trans (max_le u w)
      zero_mem' := by simp
      neg_mem' := by simp }
  let P : Submodule R ℂ :=
    { carrier := e '' {q | ‖ι q‖ < 1}
      add_mem' := by
        rintro _ _ ⟨x, u, rfl⟩ ⟨y, w, rfl⟩
        exact ⟨x + y, (add x y).trans_lt (max_lt u w), map_add e x y⟩
      zero_mem' := ⟨0, by simp, map_zero e⟩
      smul_mem' := by
        rintro ⟨_, x, u, rfl⟩ _ ⟨y, w, rfl⟩
        exact ⟨x * y, by simpa using mul_lt_one_of_nonneg_of_lt_one_right u (norm_nonneg _) w, map_mul e x y⟩ }
  have three : ‖(3 : PadicAlgCl p)‖ = 1 := padic_norm_of_coprime (mt (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1 t)
  have theta : X.is_theta_compatible (σ.1 κ • G + -κ • X.sigma_eval_def b') := by
    have u := hG.smul (σ.1 κ)
    have w := (X.satisfies_predicate b').smul (-κ)
    exact ⟨u.1.add w.1, fun l o => funext fun x =>
      (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (u.2 l o) x) (congrFun (w.2 l o) x))⟩
  obtain ⟨q, small, hq⟩ := theta.modular_form_even_weight.rationality_via_submodule (P := P) (κ := κ) X.symm_implies (Even.mul_right (by decide) _)
    (mul_ne_zero (by decide) X.ne_zero) (fun q => ⟨ε q, (one q).le, Y.ex_mem_degree_sum.ex q⟩)
    ⟨3⁻¹, by simp [map_ofNat, three], by simp [map_ofNat]⟩ (fun x hx => by
      obtain ⟨x, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation hx
      exact ⟨_, le x, (coefficient_true_branch x).symm⟩) (fun x hx => by
      obtain ⟨x, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation hx
      obtain ⟨y, y₁, y₂⟩ := (h.2 x).2
      obtain ⟨l, hl⟩ := integral_lattice_valuation.integral_iff_image_in_lattice.1 y₁
      refine ⟨l, _, ⟨Y.θ a₀ / Y.θ (x + y), by simp [y₂, pos.ne'], rfl⟩, ?_⟩
      rw [main_result_degree_four, ← hl, no_eigenvalue_for_nonzero_scalar, smul_comm, scalar_cancel_natural (by decide), ← additive_sigma_decomposition_and_lattice, coefficient_true_branch, ← map_mul, div_mul_div_cancel₀
        fun o => pos.ne' (by simpa [o] using y₂.symm), div_self h.1, map_one]) (fun i l => by
      have m₀ : 3 ^ i ≠ 0 := by positivity
      obtain ⟨x, hx⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation (x := (k * 9) • main_result_degree_four ((3 ^ i) ^ 2) l) ⟨(3 ^ i) ^ 2, ((k * 9 : ℕ) : ℤ) • l,
        by positivity, by rw [smul_comm, main_result_degree_four, smul_inv_smul₀ (by positivity), approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_natCast,
          Nat.cast_smul_eq_nsmul]⟩
      have o : X.map ((3 ^ i) ^ 2 • replace_form x) = 0 := by
        rw [hx, smul_comm, main_result_degree_four, scalar_cancel_natural (by positivity), X.exponent]
      refine ⟨_, v₂ _, (value _ x x m₀ o (fix (i * 2) _ (by rw [pow_mul, ← map_nsmul, o]))).symm.trans (congrArg _ ?_)⟩
      simp only [no_eigenvalue_for_nonzero_scalar, hx, main_result_degree_four, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      push_cast
      field_simp) (a := replace_form ((16 * (9 * n)) • a')) (by
      obtain ⟨m, m₀, hm⟩ := integral_lattice_valuation.norm_le_one_clears_denominator ((16 * (9 * n)) • a')
      exact ⟨m, _, m₀, by rw [Nat.cast_smul_eq_nsmul, ← no_eigenvalue_for_nonzero_scalar, (integral_lattice_valuation.integral_iff_image_in_lattice.1 hm).choose_spec]⟩)
  rw [value _ a a' (by positivity) (abelian_variety_data.map_smul_divisibility ha (pow_dvd_pow_of_dvd (dvd_mul_left n 9) 2)) move,
    e.injective.eq_iff, mul_left_comm, mul_smul, mul_smul 9] at hq
  have := (add q (-_)).trans_lt (max_lt small (by rw [map_neg, norm_neg]; exact v₂ (9 • (16 * n) • a)))
  rw [hq, ← sub_eq_add_neg, sub_sub_sub_cancel_left] at this
  rw [← div_lt_one pos, ← norm_div, ← map_div₀, one_mul, sub_div]
  simpa only [theta_term_vanishing_ideal_cone_geometry, mul_div_assoc] using this

open vanishing_ideal_cone_geometry generic_point_structure lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure group_action_lifting.T in
theorem abelian_variety_multiplicative_structure.covering_structure.galois_fixed_by_coprime_torsion {F : abelian_variety_multiplicative_structure A e g} {X : abelian_variety_data g k _ _} (cover : F.covering_structure X) {p : ℕ}
    [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} (t : p ≠ 3)
    (h : ∀ γ : stabilizer_of_intermediate_field K, p_adic_power_condition ι 1 γ.1 → ∀ (j : ℕ) (P : main_structure_unitary_approximation_setup A), 3 ^ j • P = 0 → γ • P = P) {γ : stabilizer_of_intermediate_field K}
    (f : p_adic_power_condition ι 1 γ.1) {N : ℕ} {P : main_structure_unitary_approximation_setup A} (n : ¬ p ∣ N) (o : N • P = 0) : γ • P = P := by
  obtain ⟨X, cover, nine⟩ := cover.cover_refinement_nine_torsion
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨T, T₀, map⟩ := cover.1
  obtain ⟨M, _, Y, π, b, sym_implies, hπ⟩ := existence_of_number_field_model (A := embed_real_vector A) (j := X.map) ⟨F.dim_eq, X.symm_implies, ⟨fun a z => mem_lattice_iff_exists_index.2
    (X.integral a z), _, X.ne_zero, fun l hl => (mem_lattice_iff_exists_index.1 hl).elim fun a q => q ▸ X.exponent a⟩, _, F.parameter, F.exp,
      T, ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩, T₀, map⟩ hε
  obtain ⟨m, m₀, hm⟩ := b.ker.2
  obtain ⟨a₀, -, bal⟩ := place_approximation_exp_bound (X := Y) (ι := ι) t fun τ f j y o => by
    obtain ⟨s, m, q, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m₀ 3 (by decide)
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_torsion_free ((Nat.prime_three.coprime_iff_not_dvd.2 q).pow_left j) ?_ ?_)
    · rw [smul_sub, ← map_nsmul, o, map_zero, sub_zero]
    rw [smul_sub, ← map_nsmul, sub_eq_zero]
    refine b.implies_4 τ (galois_stabilizer_arithmetic.project_x b.le τ) rfl (m • a) (m • a) (h (galois_stabilizer_arithmetic.project_x b.le τ) f (s + j) _
      ((π.map_nsmul _ _).symm.trans ?_))
    rw [pow_add, mul_smul, smul_comm _ m, ← mul_smul]
    exact hm _ ((QuotientAddGroup.eq_zero_iff (3 ^ j • a)).1 o)
  obtain ⟨σ, hσ⟩ := over_morphism_nonempty e γ.1
  let s : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) := ⟨σ, by
    rintro _ ⟨z, hz, rfl⟩
    rw [hσ, γ.2 z hz]⟩
  have act := cover.action_commutes_with_map_matrix_quadratic_forms_3 (σ := s) hσ
  have inj : Function.Injective (valuation_ring_structure.map A (i := algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e rfl) := axiom_bundle.map_injective_for_fields (embed_real_vector A) e rfl
  refine endomorphism_fixed_point_matrix_quadratic_forms (A := embed_real_vector A) (γ := γ) (mul_ne_zero m₀ (by decide : 16 ≠ 0)) (fun N P n o => ?_) N P n o
  have N₀ : N ≠ 0 := fun c => n (c ▸ dvd_zero _)
  obtain ⟨Q, rfl⟩ : ∃ Q, N • Q = P := (vanishing_ideal_cone_geometry.summand_weight K (embed_real_vector A) N N₀).1 P
  rw [← mul_smul] at o
  let δ : galois_stabilizer_arithmetic.stabilizer_of_intermediate_field K := γ
  have o' : (N * N) • δ • Q = 0 := by rw [smul_comm, o, smul_zero]
  obtain ⟨a', ha'⟩ := b.mvpoly_eq_sum_monomials_from_support _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o'⟩)
  obtain ⟨a, rfl⟩ := b.mvpoly_eq_sum_monomials_from_support Q (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, o⟩)
  have := hm _ (neg_mem (bal.torsion_bound_p_ne_3 t n (b.ker.1 (show π _ = 0 by
    rw [← smul_sub, smul_smul, mul_left_comm, mul_smul, map_nsmul, map_nsmul, map_sub, smul_sub, o, ha', o', sub_zero,
      smul_zero])) (bal.norm_inequality_torsion_action t sym_implies nine (σ := s) hσ f (fun i y z => by
        obtain ⟨R, rfl⟩ := axiom_bundle.torsion_element_lifts_kz_exponential_property (A := embed_real_vector A) (axiom_bundle.conclusion_implies_final summand_weight) rfl (by positivity) z
        exact (act R).trans (congrArg _ (h γ f i R (inj ((map_nsmul _ _ _).trans (z.trans (map_zero _).symm))))))
      N₀ (a := a) (a' := a') ((map_nsmul _ _ _).trans ((congrArg _ (hπ a).symm).trans (((axiom_bundle.valuation_ring_structure.map (embed_real_vector A) e
        rfl).map_nsmul _ _).symm.trans (by rw [pow_two, o, map_zero]; rfl))))
      ((congrArg _ (hπ a).symm).trans ((act (π a)).trans ((congrArg _ ha'.symm).trans (hπ a')))))))
  change _ • (δ • _ - _) = 0
  rwa [neg_sub, ← smul_sub, mul_smul, ← mul_smul m, map_nsmul, map_nsmul, map_sub, ha', smul_sub N,
    ← smul_comm δ] at this

end matrix_quadratic_forms_2
