import Proofs.gl_n_integer_embedding
import Proofs.residue_existence_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.Ab
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Filter
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (matrix_entrywise_polynomial_growth_bound is_polynomial_function_analytic_geometry_and_lie_algebra pos_sqrt_matrix uniform_ball conjugate_matrix_is_idempotent rat_matrix_det_mul times_matrix_equals_i_times neg_sqrt_mul_eigen_neg_one pos_sqrt_mul_eigen_one neg_sqrt_intertwines)
open almost_complex_lattice_automorphic.N.conjugate_transpose_eigenvalue (h_lift_zmod hi_expand)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out sub_module_closure_inductive)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G (bound_mono_real mul_closed_in entrywise_bound_int_cast_iff entrywise_bound_ofReal_iff exists_nat_ceil_dominates_power)
variable {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ}

def fromBlocks_2 (y : vec_2 D.n ℝ) (v : sq_matrix D.n ℂ) : Bool → sq_matrix D.n ℂ
  | false => D.pm y * v * (1 - D.pm y)
  | true => (1 - D.filter_add_step y) * v * D.filter_add_step y
theorem transitive_via {u v : sq_matrix D.n ℂ} (h : D.good_matrix_predicate (u - v) y) : fromBlocks_2 y u = fromBlocks_2 y v := by
  rw [data_bundle_almost_complex_lattice_automorphic.good_matrix_predicate, mul_sub _ u, mul_sub _ u, sub_mul (_ * u), sub_mul (_ * u), sub_eq_zero, sub_eq_zero] at h
  exact funext (Bool.rec h.1 h.2)
theorem projection_split_residual (h : y ∈ D.X) (v : sq_matrix D.n ℂ) : D.good_matrix_predicate (v - (fromBlocks_2 y v false + (1 - D.pm y) * fromBlocks_2 y v true)) y := by
  have a : D.pm y * D.pm y = D.pm y := conjugate_matrix_is_idempotent (uniform_ball h)
  have b : D.filter_add_step y * D.filter_add_step y = D.filter_add_step y := pos_sqrt_mul_eigen_one (times_matrix_equals_i_times (uniform_ball h))
  have c : D.pm y * D.filter_add_step y = 0 := (neg_sqrt_mul_eigen_neg_one (rat_matrix_det_mul (uniform_ball h))).2
  have d : D.filter_add_step y * D.pm y = 0 := (neg_sqrt_intertwines (A := D.embed_right_real y) (X := pos_sqrt_matrix (D.embed_right_real y)) (by
    simp only [pos_sqrt_matrix, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, pow_two, mul_assoc])).symm.trans c
  simp only [data_bundle_almost_complex_lattice_automorphic.good_matrix_predicate, fromBlocks_2]
  generalize D.pm y = m at *
  generalize D.filter_add_step y = l at *
  constructor
  · linear_combination (norm := noncomm_ring) a * (1 - l) * v * l * (1 - m) - a * v * (1 - m) * (1 - m) - m * v * a
  · linear_combination (norm := noncomm_ring) m * v * c + d * v * (1 - m) * l - (b + d + (1 - l) * c) * v * l * l -
      (1 - l - m) * v * b
theorem bilinear_form_vanishes_implies_congruence (h : y ∈ D.X) {z : sq_matrix D.n ℝ} (e : diophantine_approx_class y y z = 0) : D.good_matrix_predicate (z.map ofReal) y := by
  have c : Commute (D.embed_right_real y) (z.map ofReal) := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]
    exact Commute.map (sub_eq_zero.1 e : Commute _ z) ofRealHom.mapMatrix
  have a : Commute (D.pm y) (z.map ofReal) := ((c.smul_left I).sub_left (c.pow_left 2)).smul_left _
  have b : Commute (D.filter_add_step y) (z.map ofReal) := (((c.smul_left I).add_left (c.pow_left 2)).smul_left _).neg_left
  rw [data_bundle_almost_complex_lattice_automorphic.good_matrix_predicate, a.eq, mul_assoc, mul_assoc, ← b.eq, ← mul_assoc (1 - _), mul_sub, sub_mul, mul_one, one_mul,
    show D.pm y * D.pm y = D.pm y from conjugate_matrix_is_idempotent (uniform_ball h), show D.filter_add_step y * D.filter_add_step y = D.filter_add_step y from pos_sqrt_mul_eigen_one (times_matrix_equals_i_times (uniform_ball h))]
  simp
theorem bilinear_form_bound_from_split {z : sq_matrix D.n ℝ} {μ : ℝ} (h : shift_le_out μ ((2 : ℂ) • (fromBlocks_2 y (z.map ofReal) false + fromBlocks_2 y (z.map ofReal) true))) :
    shift_le_out μ (diophantine_approx_class y y z) := fun i j => by
  have e : ∀ a w : sq_matrix D.n ℝ, (2 : ℂ) • (N.matrix_regularity_and_sqrt.mod_p_map (ofRealHom.mapMatrix a) * ofRealHom.mapMatrix w * (1 - N.matrix_regularity_and_sqrt.mod_p_map (ofRealHom.mapMatrix a)) +
      (1 - pos_sqrt_matrix (ofRealHom.mapMatrix a)) * ofRealHom.mapMatrix w * pos_sqrt_matrix (ofRealHom.mapMatrix a)) =
      ofRealHom.mapMatrix (a * w * a - a * a * w - w * a * a - a * a * w * a * a) + I • ofRealHom.mapMatrix (a * w - w * a) :=
    fun a w => by
    have := I_mul_I
    simp only [map_sub, map_mul, N.matrix_regularity_and_sqrt.mod_p_map, pos_sqrt_matrix, pow_two, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul, smul_mul_assoc,
      mul_smul_comm, mul_one, one_mul, mul_assoc]
    match_scalars <;> grind
  refine le_trans (le_of_eq ?_) ((abs_im_le_norm _).trans (h i j))
  simp only [fromBlocks_2, data_bundle_almost_complex_lattice_automorphic.pm, data_bundle_almost_complex_lattice_automorphic.filter_add_step, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ad_complex_lifts_real]
  refine Eq.trans ?_ (congrArg (fun A : sq_matrix D.n ℂ => |(A i j).im|) (e (ad D.L ℝ y) z)).symm
  rw [bracket_expand]
  generalize ad D.L ℝ y * z - z * ad D.L ℝ y = u
  generalize ad D.L ℝ y * z * ad D.L ℝ y - _ - _ - _ = u'
  simp
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ}
theorem mem_pow_mul_E {ξ : X → vec_2 D.n ℂ} (h : eventual_bound_exists w 1 fun x => ad D.L ℂ (ξ x)) :
    (eventual_bound_exists w 1 fun x => D.e2 (ξ x)) ∧ eventual_bound_exists w 1 fun x => h_lift_zmod (D.e2 (ξ x)) :=
  have : eventual_bound_exists w 1 fun x => D.e2 (ξ x) := by
    simp only [data_bundle_almost_complex_lattice_automorphic.e2, pow_two]
    exact ((eventual_bound_exists.const 1).add h).add ((h.b_matrix_equality_from_gamma h).smul _)
  ⟨this, ((eventual_bound_exists.const _).b_matrix_equality_from_gamma this.transpose_2).b_matrix_equality_from_gamma (.const _)⟩
theorem seq_E2_toM {y : X → vec_2 D.n ℝ} (h : eventual_bound_exists w 1 fun x => D.embed_right_real (y x)) {v : X → sq_matrix D.n ℂ} (k : eventual_bound_exists w m v) (b : Bool) :
    eventual_bound_exists w m fun x => fromBlocks_2 (y x) (v x) b := by
  have a := ((h.smul I).sub_2 (h.b_matrix_equality_from_gamma h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.b_matrix_equality_from_gamma h)).smul (2 : ℂ)⁻¹).neg_2
  simp only [← pow_two] at a c
  cases b
  exacts [(a.b_matrix_equality_from_gamma k).r ((eventual_bound_exists.const 1).sub_2 a), (((eventual_bound_exists.const 1).sub_2 c).b_matrix_equality_from_gamma k).r c]
end
theorem ad_orthogonality {R S : Type} [NormedField R] [Norm S] {z : sq_matrix D.n R} {A : sq_matrix D.n S} {K μ : ℝ} (h : shift_le_out μ z) (k : shift_le_out (K * |μ|) A) :
    shift_le_out (K * μ) A := fun i j => (k i j).trans_eq (by rw [abs_of_nonneg ((norm_nonneg _).trans (h i j))])

theorem paired_weight_bracket_h_e_op_o (chart_data_nonempty : group_action_analytic_solution.domain_topology_conditions) (ch : N.arc_relation_property) (property_N : N.structural_axioms) : smooth_function_bound_prop := fun D => by
  obtain ⟨c, -⟩ := chart_data_nonempty D
  obtain ⟨K, hK⟩ := (c.B.mulVecLin.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1).exists_norm_le
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ y ∈ D.X, ∀ B : ℝ, 2 ≤ B → ‖D.co D.y₀ y‖ ≤ |K| * B := fun y h B b =>
    ((hK _ ⟨_, (c.bij.2 y h).1, (c.bij.2 y h).2.2⟩).trans (le_abs_self K)).trans (le_mul_of_one_le_right (abs_nonneg K) (by linarith))
  have y0_in_domain_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := mem_pow_mul_E (eventual_bound_exists.val_adjugate (w := fun (p : vec_2 D.n ℝ × sq_matrix D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ shift_le_out p.2.2 p.2.1) _ fun p B b h => extract_witness_from_existential_bounded_field_degree_framework _ h.1 B b)
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := mem_pow_mul_E (eventual_bound_exists.val_adjugate (w := fun (p : vec_2 D.n ℝ × (Bool → sq_matrix D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, shift_le_out p.2.2 (p.2.1 b)) _ fun p B b h => extract_witness_from_existential_bounded_field_degree_framework _ h.1 B b)
  have card_le_two_pow_T := seq_E2_toM (y := Prod.fst) (eventual_bound_exists.val_adjugate 1 fun p B b h => (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i =>
    (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (h.2.1.trans_eq (one_mul B).symm)))
    ((bound_iterated.b_matrix_equality_from_gamma ((eventual_bound_exists.wt fun _ _ h => h.2.2 false).add ((eventual_bound_exists.const (1 - D.pm D.y₀)).b_matrix_equality_from_gamma (.wt fun _ _ h => h.2.2 true)))).r k_leq_R_bound)
  obtain ⟨k, matrix_right_inverse, matrix_left_inverse⟩ := ((eventually_all.2 fun b => (seq_E2_toM (y := fun _ => D.y₀) (.const _)
    ((a2.b_matrix_equality_from_gamma (.wt fun _ _ h => entrywise_bound_ofReal_iff.2 h.2)).r a1) b).ev).and (((card_le_two_pow_T false).add (card_le_two_pow_T true)).smul 2).ev).exists
  refine ⟨k, fun z => ?_⟩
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

theorem iterated_bilinear_form_identity (h : y ∈ D.X) (z : sq_matrix D.n ℝ) : (4 : ℝ) • diophantine_approx_class y y z =
    -(diophantine_approx_class y y (diophantine_approx_class y y (diophantine_approx_class y y (diophantine_approx_class y y (diophantine_approx_class y y z)))) + (5 : ℝ) • diophantine_approx_class y y (diophantine_approx_class y y (diophantine_approx_class y y z))) := by
  have k := (bounded_lattice_approximation.mem_limit_set_implies_in_domain h).1
  simp only [bracket_expand, ofNat_smul_eq_nsmul]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) (A * A + 4) * k * z - 5 * A * k * z * A - 10 * A * A * z * k + 10 * k * z * A * A +
    5 * A * z * A * k - z * (A * A + 4) * k
theorem small {V : Type} [AddCommGroup V] [Module ℝ V] {n : ℕ} {x : Fin n → V} (li : LinearIndependent ℝ x) {d : V →ₗ[ℝ] V}
    (p : ∀ z, (4 : ℝ) • d z = -(d (d (d (d (d z)))) + (5 : ℝ) • d (d (d z)))) {t : Fin n → Fin n → ℝ}
    (e : ∀ i, ∑ j, t i j • x j = d (x i)) {ε : ℝ} (b : ∀ i j, |t i j| ≤ ε) (hε : n * ε ≤ 1 / 2) (i : Fin n) : d (x i) = 0 := by
  let L := Fintype.linearCombination ℝ x
  let T := Fintype.linearCombination ℝ t
  have c : ∀ u, d (L u) = L (T u) := fun u => by
    change d (∑ i, u i • x i) = L (∑ i, u i • t i)
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, ← e]; rfl
  have s : ∀ u, ‖T u‖ ≤ ‖u‖ / 2 := fun u => by
    change ‖∑ j, u j • t j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖u‖ * ε) fun j _ => (norm_smul (u j) (t j)).trans_le
      (mul_le_mul (norm_le_pi_norm u j) ((pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (b j j))).2 (b j)) (norm_nonneg _)
        (norm_nonneg _))).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg u]
  have z : ∀ u, T u = 0 := fun u => norm_le_zero_iff.1 (by
    have := (congrArg norm ((injective_iff_map_eq_zero L).2 (fun u h => funext (Fintype.linearIndependent_iff.1 li u h))
      (show L ((4 : ℝ) • T u) = L (-(T (T (T (T (T u)))) + (5 : ℝ) • T (T (T u)))) by
        simp only [map_smul, map_neg, map_add, ← c]; exact p _))).trans_le ((norm_neg _).trans_le (norm_add_le _ _))
    rw [norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat] at this
    linarith [s (T u), s (T (T u)), s (T (T (T u))), s (T (T (T (T u)))), norm_nonneg (T u)])
  rw [show x i = L (Pi.single i 1) by simp [L], c, z, map_zero]
theorem vanishing_on_preconnected_set {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {u : X → E}
    (hu : Continuous u) {ε : ℝ} (hε : 0 < ε) (hz : ∀ t ∈ 𝒯, ‖u t‖ ≤ ε → u t = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ‖u t₀‖ ≤ ε) :
    ∀ t ∈ 𝒯, u t = 0 := fun t ht => hz t ht (not_lt.1 fun h => by
  obtain ⟨s, hs, e⟩ := hc.intermediate_value h₀ ht hu.norm.continuousOn ⟨h0, h.le⟩
  exact hε.ne' (e.symm.trans (norm_eq_zero.2 (hz s hs e.le))))
def p_adics_uncountable (n : ℕ) : sq_matrix n ℝ →ₗ[ℝ] Fin n × Fin n → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Pointwise in
theorem main_hypothesis_set_four_conjunction : main_hypothesis_set_4 := fun lv gram scaled_sum_in_span D => by
  obtain ⟨c₁, hs⟩ := scaled_sum_in_span D
  obtain ⟨c₂, hg⟩ := gram (Fin D.n × Fin D.n)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨c₃, h₃⟩ := exists_nat_ceil_dominates_power (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, fun G _ ρ 𝒯 A B F hA hB η v sh boolean_component_weight τ hτ _ h0 hη hw => ?_⟩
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
