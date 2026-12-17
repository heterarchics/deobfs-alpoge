import Proofs.growth_bound_predicates
import Proofs.projection_split_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open fast_growing_bounds_algebraic.H fast_growing_bounds_algebraic.H.G
open fast_growing_bounds_algebraic.K (Sc sc_reaches_class count_in_set)
variable {s : Sc} {D : data_bundle_almost_complex_lattice_automorphic} {c c₁ c₂ i j : ℕ}
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra pos_sqrt_matrix uniform_ball conjugate_matrix_is_idempotent rat_matrix_det_mul times_matrix_equals_i_times neg_sqrt_mul_eigen_neg_one pos_sqrt_mul_eigen_one neg_sqrt_intertwines)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod hi_expand)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_int_cast_iff entrywise_bound_ofReal_iff exists_nat_ceil_dominates_power)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem ad_implies_e2_bounded_at_stages_6_and_8 {ξ : X → vec_2 D.n ℂ} (h : bounded_at_stage s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (bounded_at_stage s w 1 6 fun x => D.e2 (ξ x)) ∧ bounded_at_stage s w 1 8 fun x => h_lift_zmod (D.e2 (ξ x)) :=
  have := z.q_nonneg
  have : bounded_at_stage s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, pow_two]
    exact (bounded_at_stage.one_2.add h).add ((h.b_matrix_equality_from_gamma h).smul (2 : ℂ)⁻¹)
  ⟨this, ((bounded_at_stage.const z.derivation_vanishes_on_k0.2).b_matrix_equality_from_gamma this.transpose_2).b_matrix_equality_from_gamma (.const z.derivation_vanishes_on_k0.1)⟩
theorem pm_bounded_at_stage_6 {y : X → vec_2 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (bounded_at_stage s w 1 6 fun x => D.pm (y x)) ∧ bounded_at_stage s w 1 6 fun x => D.filter_add_step (y x) := by
  have := z.q_nonneg
  have e : ∀ y : vec_2 D.n ℝ, ‖unit_conjugate y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : bounded_at_stage s w 1 3 fun x => D.embed_right_real (y x) := .val_adjugate z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).sub_2 (h.b_matrix_equality_from_gamma h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.b_matrix_equality_from_gamma h)).smul (2 : ℂ)⁻¹).neg_2
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem product_smoothness_boost {y : X → vec_2 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → sq_matrix D.n ℂ} (k : bounded_at_stage s w m i v) (b : Bool) :
    bounded_at_stage s w m (i + 9) fun x => fromBlocks_2 (y x) (v x) b := by
  have := z.q_nonneg
  obtain ⟨a, c⟩ := pm_bounded_at_stage_6 z h
  cases b
  exacts [((a.b_matrix_equality_from_gamma k).r (bounded_at_stage.one_2.sub_2 a)).up _, (((bounded_at_stage.one_2.sub_2 c).b_matrix_equality_from_gamma k).r c).up _]
end
theorem x_25_property (ch : N.arc_relation_property) (property_N : N.structural_axioms) (twist_unit : Z s D) : predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_4 D (s.tower_10_pow_100 25) := by
  have := twist_unit.q_nonneg
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := ad_implies_e2_bounded_at_stages_6_and_8 twist_unit (bounded_at_stage.val_adjugate twist_unit (w := fun (p : vec_2 D.n ℝ × sq_matrix D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ shift_le_out p.2.2 p.2.1)
    fun p B b h => .inl (twist_unit.co _ h.1))
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := ad_implies_e2_bounded_at_stages_6_and_8 twist_unit (bounded_at_stage.val_adjugate twist_unit (w := fun (p : vec_2 D.n ℝ × (Bool → sq_matrix D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, shift_le_out p.2.2 (p.2.1 b)) fun p B b h => .inl (twist_unit.co _ h.1))
  have card_le_two_pow_T := product_smoothness_boost twist_unit (y := Prod.fst) (fun p B h => .inr h.2.1) ((bound_iterated.b_matrix_equality_from_gamma ((bounded_at_stage.wt fun _ _ h => h.2.2 false).add
    ((bounded_at_stage.one_2.sub_2 (pm_bounded_at_stage_6 twist_unit (y := fun _ => D.y₀) fun _ _ _ => .inl twist_unit.y0_in_domain_X).1).b_matrix_equality_from_gamma (.wt fun _ _ h => h.2.2 true)))).r k_leq_R_bound)
  have matrix_right_inverse := fun b => (product_smoothness_boost twist_unit (y := fun _ => D.y₀) (fun _ _ _ => .inl twist_unit.y0_in_domain_X)
    ((a2.b_matrix_equality_from_gamma (.wt fun _ _ h => entrywise_bound_ofReal_iff.2 h.2)).r a1) b).up 25
  have matrix_left_inverse := (((card_le_two_pow_T false).add (card_le_two_pow_T true)).smul 2).up 25
  unfold bounded_at_stage fast_growing_bounds_algebraic.H.growth_bound_def at matrix_right_inverse matrix_left_inverse
  beta_reduce at matrix_right_inverse matrix_left_inverse
  intro z
  have g : matrix_entrywise_polynomial_growth_bound (N.analytic_path_existence.polynomial_function_subalgebra _) fun ξ => D.e2 ξ := is_polynomial_function_analytic_geometry_and_lie_algebra.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((matrix_entrywise_polynomial_growth_bound.const (transpose_relation D.L ℂ)⁻¹).mul g.transpose_2).mul (matrix_entrywise_polynomial_growth_bound.const (transpose_relation D.L ℂ))).mul (matrix_entrywise_polynomial_growth_bound.const (z.map ofReal))).mul g
  have p : ∀ b, matrix_entrywise_polynomial_growth_bound (N.analytic_path_existence.polynomial_function_subalgebra _) fun ξ => fromBlocks_2 D.y₀ (h_lift_zmod (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((matrix_entrywise_polynomial_growth_bound.const _).mul v).mul (matrix_entrywise_polynomial_growth_bound.const _)) (((matrix_entrywise_polynomial_growth_bound.const _).mul v).mul (matrix_entrywise_polynomial_growth_bound.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ y0_in_domain_X).2 y h
  have u := (property_N D).1 _ (((property_N D).2.2 _ y0_in_domain_X).2.1 _ t1)
  have iterate_f_bound := (((property_N D).2.2 _ y0_in_domain_X).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (hi_expand u)] at iterate_f_bound
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((iterate_f_bound _).1 (bilinear_form_vanishes_implies_congruence h e)).1 ((iterate_f_bound _).1 (bilinear_form_vanishes_implies_congruence h e)).2),
    fun B μ b => ⟨fun q l => ad_orthogonality q (matrix_right_inverse l (y, z, μ) B b ⟨h, q⟩), fun q r => bilinear_form_bound_from_split ?_⟩⟩
  have := ad_orthogonality (r false) (matrix_left_inverse (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← transitive_via ((iterate_f_bound (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (h_lift_zmod _), mul_eq_one_comm.1 (hi_expand u), one_mul, mul_one]
  exact projection_split_residual y0_in_domain_X _
open Pointwise in
theorem at_25 (lv : F.theta_abelian_variety_heights) [sc_reaches_class s D.n 0] [sc_reaches_class s c₁ 9] [sc_reaches_class s c₂ 9] (hs : h_apply_property_3 D c₁) (hg : opaque_predicate_via_fin_product D.n c₂) : root_system_parameters s 25 (predicate_via_on_resultant_eval_hom_growth_bounds_and_matrix_sequences_5 D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : sc_reaches_class s e 12 := ⟨he ▸ count_in_set s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := sum_of_coefficients s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨count_in_set s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh boolean_component_weight τ hτ _ h0 hη hw => ?_⟩
  have upper_bound_x : approx_condition_A (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨homogeneous_poly_eval_bound_galois_valuation_analytic_structure, n, w, hn, h_wd_eq, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB boolean_component_weight upper_bound_x upper_bound_x
  have st : structure_involution_properties (ρ false) (ρ false) (double_coset_image (ρ false) (ρ false) A⁻¹ v) := fun γ => stab_closed_under_conjugation_by_group (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := ext_galois_basis h_wd_eq sp
  have s0 : Stab (diophantine_approx_class (τ false) (τ false)) (double_coset_image (ρ false) (ρ false) A⁻¹ v) := cast_image_submodule_extension _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact group_property_b_holds lv F st hτ y_in_stabilizer_set (by rw [h0]; exact zero_mem _) γ)
  have germ_valuation_axioms : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ germ_valuation_axioms (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ power_ge_self hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (bound_mono_real (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ (h_wd_eq i)).1 hBe a.1 a.2))
    (li.map' (p_adics_uncountable _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have action_preserves_C : Continuous fun t : Bool → vec_2 D.n ℝ => ad D.L ℝ (t false) :=
    (ad_linear_map_simultaneous_diagonalization_lie D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := vanishing_on_preconnected_set F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => diophantine_approx_class (t false) (t false)
      (int_to_real_matrix ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((action_preserves_C.matrix_mul continuous_const).sub (continuous_const.matrix_mul action_preserves_C)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (closure_of_range_is_span _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (cast_mem_image (sub ⟨i, rfl⟩))) (s0 _ (cast_mem_image (sub ⟨i, rfl⟩)))))
      simp only [bracket_sub_bilinear] at hs
      refine funext fun p => congrFun₂ (small li (iterated_bilinear_form_identity ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le germ_valuation_axioms) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := h_wd_eq i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact choice_q_H_pi_bound b hb, by rw [← m_divisible_by_three, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ _ (h_wd_eq i)).2 _ rfl
      have := mul_closed_in (mul_closed_in (entrywise_bound_int_cast_iff.2 (bound_mono_real bound_iterated hBe)) h1) (entrywise_bound_int_cast_iff.2 (bound_mono_real k_leq_R_bound hBe)) p q
      refine ((congrArg (fun A : sq_matrix D.n ℝ => ‖A p q‖) (norm_equivariance_of_mul lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ germ_valuation_axioms (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => cast_image_submodule_extension _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (cast_mem_image y_in_stabilizer_set))
end almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
