import Proofs.quadratic_form_diophantine
import Proofs.invariant_submodule_exp
import Proofs.matrix_complex_differentiability

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.E
open Matrix Complex almost_complex_lattice_automorphic.L Metric Finset
open W (irreducibility_and_nonzero commutant_of_lie_element over_morphism_component_properties section_data isomorphism_intertwining symplectic_structure p_adic_norm_formula)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family inner_product_of_Z_up proj_second_component)
variable {D₁ D : data_bundle_almost_complex_lattice_automorphic} {g : Matrix (Fin D.n) (Fin D₁.n) ℝ} {g' : Matrix (Fin D₁.n) (Fin D.n) ℝ} {t P : sq_matrix D₁.n ℝ} {j : ℕ}
theorem full_rank_matrix_invertible {m n : ℕ} (e : m = n) {g : Matrix (Fin n) (Fin m) ℝ} (r : g.rank = m) :
    ∃ g' : Matrix (Fin m) (Fin n) ℝ, g * g' = 1 ∧ g' * g = 1 := by
  subst e
  obtain ⟨u, rfl⟩ := mulVec_injective_iff_isUnit.1 (full_column_rank_implies_injective_mulVec g r)
  exact ⟨_, u.mul_inv, u.inv_mul⟩
theorem max_bound_bounded_arithmetic_instances_3_2 {d : ℕ} {G : (Fin d → ℂ) → ℂ} (h : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (height_zero_real : 0 < r) (r1 : r < 1) : ∃ ζ : ℂ, ‖ζ‖ = r ∧
    ‖G 0‖ ^ Fintype.card (Fin d × Fin 4) ≤ ∏ p : Fin d × Fin 4, ‖G (Pi.single p.1 (I ^ p.2.1 * ζ))‖ := by
  obtain ⟨ζ, m, k⟩ := exists_mem_frontier_isMaxOn_norm (f := fun ζ : ℂ => ∏ p : Fin d × Fin 4, G (Pi.single p.1 (I ^ p.2.1 * ζ)))
    isBounded_ball ⟨0, mem_ball_self height_zero_real⟩ (DifferentiableOn.diffContOnCl_ball (U := ball 0 1) (.fun_finset_prod fun p _ => h.comp
      ((ContinuousLinearMap.single ℂ (fun _ => ℂ) p.1).differentiable.comp (differentiable_id.const_mul _)).differentiableOn
        fun ζ m => by simpa [Pi.norm_single] using m) (closedBall_subset_ball r1))
  rw [frontier_ball _ height_zero_real.ne'] at m
  exact ⟨ζ, mem_sphere_zero_iff_norm.1 m, by simpa [norm_prod] using k (subset_closure (mem_ball_self height_zero_real))⟩
theorem central_element_vanishes (s : irreducibility_and_nonzero D) {ω : sq_matrix D.n ℝ} (c : ∀ x, ω * ad D.L ℝ x = ad D.L ℝ x * ω) {v} (v0 : v ≠ 0) (e : ω *ᵥ int_to_rat_coe v = 0) : ω = 0 := by
  have := (s.2 (LinearMap.ker (ω.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _)) fun x y (m : ω *ᵥ int_to_rat_coe y = 0) =>
    show ω *ᵥ int_to_rat_coe _ = 0 by
      rw [show int_to_rat_coe (ad D.L ℚ x *ᵥ y) = ad D.L ℝ (int_to_rat_coe x) *ᵥ int_to_rat_coe y from funext fun i => by simp [int_to_rat_coe, ad, mulVec, dotProduct, Matrix.sum_apply],
        mulVec_mulVec, c, ← mulVec_mulVec, m, mulVec_zero]).resolve_left fun z => v0 (z.le e)
  ext a b
  have k : ω *ᵥ int_to_rat_coe (Pi.single b 1) = 0 := this.ge Submodule.mem_top
  rw [show int_to_rat_coe (Pi.single b 1) = Pi.single b 1 from funext fun i => by by_cases o : i = b <;> simp [int_to_rat_coe, o], mulVec_single_one] at k
  exact congrFun k a
theorem co_exp_ad_eq_xi (gp : gl_n_over_l) (hI : structure_involution_properties D₁ t D₁.y₀) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) {y} (m : y ∈ symplectic_structure D₁ t) :
    ∃ h, isomorphism_intertwining D₁ D₁ h ∧ IsUnit h ∧ h *ᵥ D₁.y₀ = y ∧ P * h = h * P ∧ ∀ x ∈ symplectic_structure D₁ t, h *ᵥ x ∈ symplectic_structure D₁ t := by
  obtain ⟨v, -, e, f⟩ := ((gp D₁).2.2.2.2 _ hI.2.2.2).2.2.1 y m.1
  have a := ((gp D₁).2.2.1 _ ((gp D₁).2.1 v)).1
  have u := (isUnit_iff_isUnit_det _).2 a.1.1
  have c : Commute t (ad D₁.L ℝ v) := (hI.1.1.2 v).trans (by rw [f t hI.1 m.2 hI.2.2.1])
  exact ⟨_, ⟨(rank_of_isUnit _ u).trans (Fintype.card_fin _), rfl, a.1.2, e ▸ m.1⟩, u, e.symm, Commute.exp_right (pc v),
    fun x k => ⟨a.2 x k.1, by rw [mulVec_mulVec, c.exp_right.eq, ← mulVec_mulVec, k.2]⟩⟩
section
variable (a : isomorphism_intertwining D₁ D g) (i : g * g' = 1) (i' : g' * g = 1)
include a i
theorem ad_equiv_transform (x) : ad D.L ℝ (g *ᵥ x) = g * ad D₁.L ℝ x * g' := by rw [a.2.2.1, Matrix.mul_assoc, i, mul_one]
omit a in
theorem quadratic_form_change_of_basis_matrix_norm_diophantine_bounds (Q : sq_matrix D.n ℝ) (B : Matrix (Fin D.n) (Fin j) ℝ) : (g' * B)ᵀ * (gᵀ * Q * g) * (g' * B) = Bᵀ * Q * B := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.mul_assoc g, Matrix.mul_assoc _ g, i,
    Matrix.one_mul, Matrix.mul_one]
include i'
theorem ad_congruence : gᵀ * transpose_relation D.L ℝ * g = transpose_relation D₁.L ℝ := matrix_bilinear_form_injective fun u v => by
  rw [← bilinear_form_matrix_pullback, ad_trace_bilinear_form, ad_trace_bilinear_form, ad_equiv_transform a i v, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a.2.2.1, trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, i', one_mul]
theorem bilinear_form_transform (x) : gᵀ * D.real_quadratic_operator (g *ᵥ x) * g = D₁.real_quadratic_operator x := by
  rw [data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, data_bundle_almost_complex_lattice_automorphic.real_quadratic_operator, ← ad_congruence a i i', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.add_mul, Matrix.mul_add g, Matrix.smul_mul, Matrix.mul_smul, sq, sq, Matrix.mul_assoc, ← a.2.2.1,
    ← Matrix.mul_assoc (ad _ _ _), ← a.2.2.1, Matrix.mul_assoc g, Matrix.one_mul, Matrix.mul_one]
theorem good_filter (s : irreducibility_and_nonzero D) (P0 : P ≠ 0) (pc : ∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) (w : g * P * g' ∈ Submodule.span ℝ (over_morphism_component_properties '' commutant_of_lie_element D))
    {S : Set (sq_matrix D.n ℤ)} (hS : (Submodule.span ℚ (frobenius_lift_framework.map_int_to_rat '' S) : Set (sq_matrix D.n ℚ)) = commutant_of_lie_element D) {y} {H : ℝ} (m : y ∈ D.X)
    (b : ∀ ω ∈ S, ∀ v, evaluation_norm_bound D y (ω.map Int.cast *ᵥ v) ≤ H * evaluation_norm_bound D y v) (k : ∀ v w, (v ⬝ᵥ transpose_relation D.L ℝ *ᵥ w) ^ 2 ≤ evaluation_norm_bound D y v * evaluation_norm_bound D y w)
    {B : Matrix (Fin D.n) (Fin (j + 1)) ℤ} (r : (B.map (Int.cast : ℤ → ℝ)).rank = j + 1)
    (h : ∀ l, zeta_first_n_coords (D.real_quadratic_operator y) (Bᵀ l) < 1 ∧ ∀ w, zeta_first_n_coords (D.real_quadratic_operator y) w ≤ H * zeta_first_n_coords (D.real_quadratic_operator y) (Bᵀ l) → ∃ z, w = B *ᵥ z) :
    let B' := g' * B.map (Int.cast : ℤ → ℝ)
    B'.rank = j + 1 ∧ B'ᵀ * transpose_relation D₁.L ℝ * B' = 0 ∧ (∃ A : sq_matrix (j + 1) ℝ, P * B' = B' * A) ∧ P * B' ≠ 0 := by
  have c : ∀ l, (B.map (Int.cast : ℤ → ℝ))ᵀ l = int_to_rat_coe (cast_vec_int_to_rat (Bᵀ l)) := fun l => funext fun _ => (Rat.cast_intCast _).symm
  have e : P * g' = g' * (g * P * g') := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, i', one_mul]
  refine ⟨(rank_le_width _).antisymm ?_, ?_, ?_, fun z => P0 ?_⟩
  · have := rank_mul_le_right g (g' * B.map (Int.cast : ℤ → ℝ))
    rwa [← Matrix.mul_assoc, i, Matrix.one_mul, r] at this
  · rw [← ad_congruence a i i', quadratic_form_change_of_basis_matrix_norm_diophantine_bounds i]
    ext l l'
    have := (k _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 D m _) (h l).1 (h l').1.le)
    refine (dotProduct_mulVec ((B.map Int.cast)ᵀ l) (transpose_relation D.L ℝ) ((B.map Int.cast)ᵀ l')).symm.trans ?_
    rw [c, c]
    rw [show int_to_rat_coe (cast_vec_int_to_rat (Bᵀ l)) ⬝ᵥ transpose_relation D.L ℝ *ᵥ int_to_rat_coe (cast_vec_int_to_rat (Bᵀ l')) = (Bᵀ l ⬝ᵥ transpose_relation D.L ℤ *ᵥ Bᵀ l' : ℤ) by
      simp [int_to_rat_coe, cast_vec_int_to_rat, dotProduct, mulVec, transpose_relation]] at this ⊢
    exact Int.cast_eq_zero.2 (Int.abs_lt_one_iff.1 ((sq_lt_one_iff_abs_lt_one _).1 (by exact_mod_cast this)))
  · let V := (LinearMap.range (mulLeftLinearMap (Fin (j + 1)) ℝ (B.map (Int.cast : ℤ → ℝ)))).comap
      (mulRightLinearMap (Fin D.n) ℝ (B.map (Int.cast : ℤ → ℝ)))
    have : Submodule.span ℚ (frobenius_lift_framework.map_int_to_rat '' S) ≤ (V.restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix := Submodule.span_le.2 (by
      rintro _ ⟨ω, o, rfl⟩
      choose z hz using fun l => (h l).2 (ω *ᵥ Bᵀ l) (by rw [zeta_first_n_coords, matrix_mul_cast_commutes]; exact b ω o _)
      refine ⟨(of z)ᵀ.map Int.cast, Matrix.ext fun l l' => ?_⟩
      simpa [mul_apply, mulVec, dotProduct, frobenius_lift_framework.map_int_to_rat] using congrArg (fun v => ((v l : ℤ) : ℝ)) (hz l').symm)
    obtain ⟨A, hA⟩ := Submodule.span_le (p := V).2 (by rintro _ ⟨ω, o, rfl⟩; exact this (hS.ge o)) w
    exact ⟨A, by rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc g']; exact congrArg _ hA.symm⟩
  have := central_element_vanishes s (ω := g * P * g') (fun x => by
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ad_equiv_transform a i]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc g' g, i', Matrix.one_mul]
    rw [← Matrix.mul_assoc P, pc, Matrix.mul_assoc]) (v := cast_vec_int_to_rat (Bᵀ 0)) (fun o => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun
      (full_column_rank_implies_injective_mulVec _ r (a₁ := Pi.single 0 1) (a₂ := 0) (by
        rw [mulVec_single_one, mulVec_zero]; exact (c 0).trans (o ▸ funext fun _ => Rat.cast_zero))) 0))) (by
    rw [← c, show _ *ᵥ _ = (g * P * g' * B.map (Int.cast : ℤ → ℝ))ᵀ 0 from rfl, Matrix.mul_assoc, Matrix.mul_assoc, z, Matrix.mul_zero]
    rfl)
  rw [← mul_one P, ← i', ← Matrix.mul_assoc, e, this, Matrix.mul_zero, Matrix.zero_mul]
end
theorem Q_to_B : main_theorem_hypotheses_growth_bounds_and_global_properties := fun tr norm_le_of_product_norm_le gp nu chart_existence_from_domain_regular entropy_bound_m is_rat_of cast_vec_int_to_rat D₁ t P submonoid_element_is_nonsingular tt ty hW P0 PP pc => by
  have hI : structure_involution_properties D₁ t D₁.y₀ := ⟨submonoid_element_is_nonsingular, tt, ty, mem_connectedComponentIn D₁.mem⟩
  obtain ⟨c₁, -, nu⟩ := nu D₁.n
  obtain ⟨c₂, -, chart_existence_from_domain_regular⟩ := chart_existence_from_domain_regular D₁.n
  obtain ⟨d, -, -, β, χ, ch⟩ := chart_existence_from_domain_regular D₁ le_rfl t _ hI
  obtain ⟨r, s, h_complexity_nn, height_zero_real, r1, s0, eta_pos, matrix_entry_bound_conjTranspose⟩ := is_rat_of D₁ t P hI hW PP pc c₂ d β χ ch
  obtain ⟨η, h_eta_ne_one, choose_property_2, eta_pos⟩ : ∃ η ≤ h_complexity_nn, η ≤ 1 ∧ 0 < η := ⟨_, min_le_left _ _, min_le_right _ _, lt_min eta_pos one_pos⟩
  obtain ⟨c₃, cast_vec_int_to_rat⟩ := cast_vec_int_to_rat D₁.n
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  choose K K1 lt using fun n => energy_vector entropy_bound_m n s0 eta_pos choose_property_2 T1
  choose m hm using fun n => monotone_nat_index entropy_bound_m n s0
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (K D₁.n) one_lt_two
  obtain ⟨C, hC⟩ := pow_unbounded_of_one_lt (2 * 2 ^ c₁ : ℝ) (Real.one_lt_exp_iff.2 (half_pos eta_pos))
  obtain ⟨c, hc⟩ : ∃ c, c = (a + c₃) * (D₁.n + 1) + m D₁.n * C * 2 := ⟨_, rfl⟩
  refine ⟨c, fun D g X Z k f h_remaining_16 reflection_fixes_v w dt kappa_injective hf b x h_d'_prop coefficient_true_branch => ?_⟩
  rw [reflection_fixes_v.2.1] at ha hc
  obtain ⟨-, S, hS, submatrix_2⟩ := cast_vec_int_to_rat D X reflection_fixes_v.2.1.ge h_remaining_16 dt
  have span_of_pair : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have h_main_conjunction := one_le_mul_of_one_le_of_one_le (K1 D.n) H1
  have variable_inl := (tr D₁ D g reflection_fixes_v).1.1
  have pd := fun y (u : y ∈ symplectic_structure D₁ t) => matrix_pos_def_on_domain D (variable_inl u.1)
  let α := fun y => property_z_monotone_in_R s (K D.n * (X + 2) ^ c₃) (D.real_quadratic_operator (g *ᵥ y))
  have h_alpha_le_one : ∀ y ∈ symplectic_structure D₁ t, 1 ≤ α y := fun y u => zeta_sum_lower_bound entropy_bound_m (pd y u) h_main_conjunction
  have embed_to_r_vector : ∀ x ∈ D.X, ∀ y ∈ D.X, coercion_difference D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.real_quadratic_operator y - D.real_quadratic_operator x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((matrix_pos_def_on_domain D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (matrix_pos_def_on_domain D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D reflection_fixes_v.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have theta_ratio_deriv_bound : ∀ D' g, isomorphism_intertwining D₁ D' g → ∀ a ∈ ball 0 1, coercion_difference D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ coercion_difference D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g reflection_fixes_v a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [coercion_difference, coercion_difference, ← mulVec_sub, ← mulVec_sub, (tr _ _ g reflection_fixes_v).2.1, (tr _ _ g reflection_fixes_v).2.1, ← ch.surj_onto_image.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.smooth_decay_condition f → (∀ y ∈ symplectic_structure D₁ t, p_adic_norm_formula D₁ k f y ≤ 1) → 0 < p_adic_norm_formula D₁ k f x → ∃ y ∈ symplectic_structure D₁ t, section_data D ((X + 2) ^ c) (g *ᵥ y) ∧
      p_adic_norm_formula D₁ k f x / α x ^ (C * (k + 1)) ≤ p_adic_norm_formula D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ p_adic_norm_formula D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine iterate_i_steps (Φ := fun y => p_adic_norm_formula D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (h_alpha_le_one y u))).trans
      (b y u)) (fun y u twisted_coeval_term => ?_) h_d'_prop (div_pos p (pow_pos (one_pos.trans_le (h_alpha_le_one x h_d'_prop)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, basis_matrices, h_gaussian_family, rfl, real_to_complex, paired_weight_bracket_h_e_op_o⟩ := co_exp_ad_eq_xi gp hI pc u
    have single_dot_prod : isomorphism_intertwining D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 h_gaussian_family)).trans reflection_fixes_v.1, reflection_fixes_v.2.1, fun x => by
      rw [Matrix.mul_assoc, basis_matrices.2.2.1, ← Matrix.mul_assoc, reflection_fixes_v.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ variable_inl u.1⟩
    obtain ⟨g', i, i'⟩ := full_rank_matrix_invertible reflection_fixes_v.2.1 single_dot_prod.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := h_gaussian_family.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← real_to_complex, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => paired_weight_bracket_h_e_op_o _ (ch.pt a v).1
    have satisfies_rationality_condition : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), h_mu_property (D₁.real_quadratic_operator x) (g' * B) = h_mu_property (D.real_quadratic_operator (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [h_mu_property, ← bilinear_form_transform single_dot_prod i i', quadratic_form_change_of_basis_matrix_norm_diophantine_bounds i, mulVec_mulVec, h_mu_property]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt D.n _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => twisted_coeval_term ⟨variable_inl u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.le.trans (pow_le_pow_left₀ two_pos.le span_of_pair a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 D (variable_inl u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := good_filter (j := j) (B := B) single_dot_prod i i' h_remaining_16 P0 pc w' hS (variable_inl u.1) (fun ω o => submatrix_2 ω o _ (variable_inl u.1))
        (fun v w => ((nu D reflection_fixes_v.2.1.ge _ (variable_inl u.1) _ (variable_inl u.1)).2.2.2.2.2.2.2 v w).2) r l
      matrix_entry_bound_conjTranspose ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (h_alpha_le_one y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := embed_to_r_vector _ (variable_inl u.1) _ (variable_inl u.1) (by simp [coercion_difference, evaluation_norm_bound])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [height_zero_real.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos eta_pos (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have jet_implies : ∀ F, D₁.smooth_decay_condition F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, one_le_I_one, one_le_two_pow_nat⟩ := ((norm_le_of_product_norm_le D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h basis_matrices).2.2.2.1 F).1 o)
      exact (one_le_I_one.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (one_le_two_pow_nat _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have ring_int_embedding := fun x v => ((norm_le_of_product_norm_le D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => kernel_power_identity D₁ k f x _ (ring_int_embedding x v) (norm_pos_iff.2 (ring_int_embedding _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := max_bound_bounded_arithmetic_instances_3_2 (((jet_implies f hf).fun_mul ((jet_implies _ (of_map_2 D₁ (proj_second_component D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(inner_product_of_Z_up D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) height_zero_real r1
    obtain ⟨p, l'⟩ := construct_submodule_family (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := theta_ratio_deriv_bound D _ single_dot_prod _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), embed_to_r_vector _ (variable_inl (fx _ (ms p ζ e)).1) _ (variable_inl u.1) (by simpa only [mulVec_mulVec] using o.1),
          embed_to_r_vector _ (variable_inl u.1) _ (variable_inl (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [satisfies_rationality_condition] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pos_def_congruence_full_rank (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show t_pow_r_eq D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (ring_int_embedding _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.surj_onto_image.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨one_le_I_one, -, one_le_two_pow_nat, -⟩ := nu D₁ le_rfl _ v _ u.1
        have positive_definite_preserved_by := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (one_le_two_pow_nat.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (quadratic_form_nonneg_matrix_determinant_diophantine_approximation_3 D₁ u.1 _)) ((add_le_add le_rfl
            (theta_ratio_deriv_bound _ h basis_matrices _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) one_le_I_one.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) positive_definite_preserved_by k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ p_adic_norm_formula D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((norm_le_of_product_norm_le D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [p_adic_norm_formula])
      (by simp [p_adic_norm_formula])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have edge_valuation_dichotomy := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (h_alpha_le_one x h_d'_prop)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (h_alpha_le_one y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (h_alpha_le_one x h_d'_prop))
      (hm D.n _ Z (X + Z + 2) _ (pd x h_d'_prop) h_main_conjunction (by linarith) edge_valuation_dichotomy (by linarith) coefficient_true_branch.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.E
