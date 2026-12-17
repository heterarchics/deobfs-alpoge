import Proofs.analytic_ideal_germs
import Proofs.descent_approximation_framework
import Proofs.lie_algebra_nonsingular
import Proofs.bounded_integrality

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k w j : ℕ} {f : vec_2 D.n ℝ → ℂ} {Γ : Subgroup (gl_int D.n)} {κ : Type}

theorem X_in_W_level_set : symplectic_structure D (over_morphism_component_properties 1) = D.X := Set.ext fun y => and_iff_left (by
  rw [over_morphism_component_properties, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec])
theorem equivariant_function_characterization_filtered_ring_approximation : poly_degree_bound_structure D Γ 1 k f ↔ f ∈ D.tempered_analytic_functions ∧ good_tuple_structure_polynomial_representation_and_determinant_solvers.hensel_structure D Γ k f := by
  simp only [poly_degree_bound_structure, matrix_determinant_diophantine_approximation.cell_lifting_data, X_in_W_level_set, mul_one, one_mul, forall_const]; rfl
theorem meet_infimum_predicate_transfer (h : D.symplectic_change_of_basis M k f) : poly_degree_bound_structure D (D.tag_of M ⊓ D.tag_of 3) 1 k f := equivariant_function_characterization_filtered_ring_approximation.2 ⟨h.1, fun γ i => h.2 γ i.1⟩
theorem compatible_structure_canonical_family (lv : F.theta_abelian_variety_heights) (p : 0 < M) : filtration_pair D (D.tag_of M ⊓ D.tag_of 3) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have e : D.tag_of M ⊓ D.tag_of 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.tag_of 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((lv D M).1 γ).trans ((and_iff_right (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i)).trans (transfer_structure_congruence.congruent_mod_N_iff_map_zmod.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [filtration_pair, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]
theorem tower_one_lower_bound {D₀ : data_bundle_almost_complex_lattice_automorphic} {ι N X} (h : growth_param_conditions D₀) (b : theta_functoriality D₀ D ι N X) : growth_param_conditions D := by
  by_contra H
  obtain ⟨ω, a, q⟩ := h
  obtain ⟨l, hl⟩ := ι.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range ι.mulVecLin) = D₀.n from b.2.1, Module.finrank_fin_fun] at this
    omega))
  have trace_zero_sl2_subalgebra : ∀ v, ∃ x, ι *ᵥ x = v := fun v => (b.2.2.2.2.2.trans (Submodule.span_le (p := LinearMap.range ι.mulVecLin).2 (by
    rintro _ ⟨ω, x, a, rfl⟩
    by_contra n
    exact H ⟨ω, a, fun q e => n ⟨q • x, by simp [e, smul_mulVec]⟩⟩))) trivial
  have e1 : LinearMap.toMatrix' l * ι = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hl x
  generalize LinearMap.toMatrix' l = ι' at e1
  refine H ⟨ι * ω * ι', fun z => ext_iff_mulVec.2 fun v => ?_, fun r e => q r ?_⟩
  · obtain ⟨z, rfl⟩ := trace_zero_sl2_subalgebra z
    obtain ⟨v, rfl⟩ := trace_zero_sl2_subalgebra v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc ι', e1, one_mul,
      Matrix.mul_assoc (ad _ _ _), Matrix.mul_assoc _ ι', e1, Matrix.mul_one, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc,
      Matrix.mul_assoc, a z]
  · have := congrArg (ι' * · * ι) e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc ι' ι, e1, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using this
theorem homogeneous_mv_poly_bound {s : vec_2 D.n ℝ → κ → ℂ} (h : ∀ i, D.symplectic_change_of_basis M w (s · i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) :
    D.symplectic_change_of_basis M (w * j) fun y => eval (s y) Q :=
  ⟨eval_pair_in (𝓜 := symplectic_family_condition D) (fun i => (h i).1) Q, fun γ a y b => by
    beta_reduce
    rw [show s (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w • s y from funext fun i => (h i).2 γ a y b, solution_constraints.hom_preserves_smul q, pow_mul]; rfl⟩
theorem is_integral_adjoin {A : Type} {X : Set A} {r : ℕ} {s : A → κ → ℂ} {z : A → Fin r → ℂ} {f : A → ℂ} (h : Int X Set.univ (j * k) f s)
    (b : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous j → ∃ b, ∀ y ∈ X, eval (s y) Q = b ⬝ᵥ z y) : Int X Set.univ k f z := by
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h
  have : ∀ m, ∃ Q : MvPolynomial (Fin r) ℂ, (m = P.natDegree → Q = 1) ∧ Q.IsHomogeneous ((P.natDegree - m) * k) ∧
      ∀ y ∈ X, eval (z y) Q = eval (s y) (P.coeff m) := fun m => by
    rcases eq_or_ne m P.natDegree with rfl | n
    · exact ⟨1, fun _ => rfl, by simpa using MvPolynomial.isHomogeneous_one _ _, by simp [p1.coeff_natDegree]⟩
    have := (graded_finite_generation.homogeneous_submodule_map (fun i (x : X) => s x i) _).le ⟨_, (p2 m).1, rfl⟩
    rw [mul_left_comm, pow_mul] at this
    obtain ⟨Q, q_bracket_bound, pm_identity⟩ := (graded_finite_generation.homogeneous_submodule_map (fun i (x : X) => z x i) _).ge (pow_le_pow_left' ((graded_finite_generation.homogeneous_submodule_map _ j).ge.trans (by
      rintro _ ⟨Q, q, rfl⟩
      obtain ⟨b, hb⟩ := b Q q
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, funext fun x => (Finset.sum_apply _ _ _).trans
        ((hb x x.2).symm.trans (graded_finite_generation.aeval_eval_pointwise (fun i (x : X) => s x i) Q x).symm)⟩)) _ this)
    exact ⟨Q, fun e => (n e).elim, q_bracket_bound, fun y m => (graded_finite_generation.aeval_eval_pointwise (fun i (x : X) => z x i) Q ⟨y, m⟩).symm.trans
      ((congrFun pm_identity ⟨y, m⟩).trans (graded_finite_generation.aeval_eval_pointwise (fun i (x : X) => s x i) _ ⟨y, m⟩))⟩
  choose Q q_bracket_bound pm_identity ev_negation_identity using this
  have c : ∀ m, (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i)).coeff m =
      if m ≤ P.natDegree then Q m else 0 := fun m => by
    simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]
  generalize ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i) = P' at c
  have d1 : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m q => (c m).trans (if_neg q.not_ge)
  have d2 : P'.coeff P.natDegree = 1 := (c _).trans ((if_pos le_rfl).trans (q_bracket_bound _ rfl))
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d1 (d2.trans_ne one_ne_zero)
  refine ⟨P', Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ d1 d2, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [c, d]; split_ifs; exacts [pm_identity m, MvPolynomial.isHomogeneous_zero _ _ _]
  · rw [← two_pow_le_ack_three y m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, d]
    exact Finset.sum_congr rfl fun i q => by rw [c, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 q)), ev_negation_identity i y m]
theorem decay_estimate_outside_compact (cn : image_density_property) {ζ : vec_2 D.n ℝ → ℝ} (b : shift_le_out D k f) {a e : ℕ} (q : k * a = w * e) (e0 : e ≠ 0) (h : ∀ C : ℝ, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ y ∈ D.X \ jet_universe_contains_special_set (D.tag_of M) K, C ≤ ζ y * √(inner_product_of_Z_up D y ^ w)) {ε : ℝ} (p : 0 < ε) : ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ jet_universe_contains_special_set (D.tag_of M) K, ‖f y‖ ^ a ≤ ε * ζ y ^ e := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := h (1 + (1 + |C| ^ a) / ε)
  refine ⟨K, matrix_right_inverse, matrix_left_inverse, fun y m => ?_⟩
  have g := (c0 y m.1).1
  have h1 : ‖f y‖ ^ a * √(inner_product_of_Z_up D y ^ w) ^ e ≤ 1 + |C| ^ a := abs_le_of_sq_le_sq' (by
    rw [mul_pow, pow_right_comm, pow_right_comm _ e, Real.sq_sqrt (by positivity), ← pow_mul _ w, ← q, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((hC y m.1).trans (le_abs_self C)) a).trans (by nlinarith [pow_nonneg (abs_nonneg C) a]))
      (by positivity) |>.2
  have h2 := (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) e0).trans (pow_le_pow_left₀ (by positivity) (unit_shift_lemma y m) e)
  refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, ← div_le_iff₀' p]
  linarith
theorem dimension_equality_under_conditions (ch : N.arc_relation_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (c : chart_data_structure D) : derivation_as_end D = c.N := by
  rw [← graded_finite_generation.eval_top_equals_cN ch le_H_plus_one_times_pi c, data_bundle_almost_complex_lattice_automorphic.product_height, graded_finite_generation.mem_real_span_top, top_inf_eq]; rfl
theorem main_interpolation_existence (lv : F.theta_abelian_variety_heights) (fs : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (p : 0 < M) (d : 3 ∣ M) (w_is_grade_zero : 0 < w) {r : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (a : ∀ i, D.symplectic_change_of_basis M w (z · i))
    (b : ∀ k f, D.symplectic_change_of_basis M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) : ∃ s : vec_2 D.n ℝ → Fin (derivation_as_end D + 1) → ℂ,
      (∀ i, D.symplectic_change_of_basis M w (s · i)) ∧ is_good_basis D.X s ∧ (∀ Γ Y k f, filtration_pair D Γ Y → poly_degree_bound_structure D Γ 1 (w * k) f → Int D.X Set.univ k f s) ∧
        ∀ M' k f, 0 < M' → D.symplectic_change_of_basis M' (w * k) f → Int D.X Set.univ k f s := by
  obtain ⟨A, h1, h2⟩ := fs D M w r z p d w_is_grade_zero a b
  exact ⟨fun x => A *ᵥ z x, fun i => ⟨sum_preserves_S Finset.univ fun j => (symplectic_family_condition D).smul_mem (a j).1 (A i j), fun γ q y m => by
    beta_reduce
    rw [show z (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ w • z y from funext fun j => (a j).2 γ q y m, mulVec_smul]; rfl⟩, h1, h2,
      fun M' k f p q => h2 _ _ k f (compatible_structure_canonical_family lv p) (meet_infimum_predicate_transfer q)⟩

theorem pair_shift (ch : N.arc_relation_property) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (bp : existence_of_spanning_family_with_growth_bound)
    (fs : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (j_sigma_mul_epsilon_sigma : frame_orthogonality_property) (eigenvalue_bracket_orthogonality : divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation) (inverse_determinant_scalar : rank_transfer_property) (pr : compact_escape_bound) : extension_rank_statement := by
  intro w₀ p₀ D₀ y₀ t₀ wronskian_growth_bound n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := j_sigma_mul_epsilon_sigma n
  obtain ⟨c₃, H₃⟩ := inverse_determinant_scalar D₀ wronskian_growth_bound.exists_decomposition.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  obtain ⟨e, he⟩ : rho_structure fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := by pb
  refine ⟨e, (), trivial, fun D ι X t s_iota_equals_s_e_iota hn quarter_min _ M p d => ?_⟩
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨w, r₁, w_is_grade_zero, w_of_EE_identity, z₁, f₁, b₁⟩ := H₁ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := main_interpolation_existence lv fs p d w_is_grade_zero f₁ b₁
  replace H₂ := H₂ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 M w s p d w_is_grade_zero s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.symplectic_change_of_basis M' k (f i)) => H₃ D ι X _ _ k n f s_iota_equals_s_e_iota hn quarter_min (compatible_structure_canonical_family lv p) fun i => meet_infimum_predicate_transfer (a i)
  replace he := he (X + M + 2) (by omega)
  have n0_times_c0_cubed_bound : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have w_of_WEx_identity : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have fin2_to_int_embedding : ∀ k f, D.symplectic_change_of_basis M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ power_preserves_property_diagonalization_polynomial_relations (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.smooth_decay_condition fun _ => 1 := ((symplectic_family_condition D).one_mem).1
  refine ⟨⟨s_iota_equals_s_e_iota, p, d, w_of_WEx_identity, le_trans (add_le_add (Nat.mul_le_mul_right _ w_of_EE_identity) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => one_point_case_split_teichmuller_lift_aggregation (fun i => Fin.cons (z y i) fun p => prime_span_is_prime D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => is_integral_adjoin (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (homogeneous_mv_poly_bound s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (n0_times_c0_cubed_bound.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => decay_estimate_outside_compact cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C w_of_WEx_identity fin2_to_int_embedding) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul n0_times_c0_cubed_bound (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ w_of_EE_identity)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.symplectic_change_of_basis M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := section_value_nonzero mul_e2_eq_self p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact bounded_fn_mul (power_preserves_property_diagonalization_polynomial_relations (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v boolean_component_weight using fun p => group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c hc ce (β p)
    replace boolean_component_weight := fun p => (boolean_component_weight p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.smooth_decay_condition g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g tau_f_in_valuation_ring => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g tau_f_in_valuation_ring
      obtain ⟨l, hl⟩ := sp f a
      have g_inverse_lipschitz : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * prime_span_is_prime D (β p) (z · i) y := fun p => by
        rw [← pderiv_equals c tau_f_in_valuation_ring m, boolean_component_weight, ← e2 _ (b.2 p), ← boolean_component_weight, pderiv_equals c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((analytic_on_chart_iff c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (pderiv_equals c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, g_inverse_lipschitz, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (derivation_as_end D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((analytic_on_chart_iff c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, boolean_component_weight, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (decay_estimate_outside_compact cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (dimension_equality_under_conditions ch le_H_plus_one_times_pi c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C w_of_WEx_identity fin2_to_int_embedding) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := mul_e2_eq_self D M p d
    obtain ⟨k', -, triple_y_one_one_y_inv⟩ := b'.full
    have := equivariant_function_characterization_filtered_ring_approximation.1 (eigenvalue_bracket_orthogonality D _ _ 0 k f g φ s_iota_equals_s_e_iota (tower_one_lower_bound wronskian_growth_bound.exists_decomposition.2.1 quarter_min) (compatible_structure_canonical_family lv p) (meet_infimum_predicate_transfer ((zero_add k).symm ▸ a)) (meet_infimum_predicate_transfer b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (triple_y_one_one_y_inv 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, transfer_structure_congruence.set_antitone_in_M d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), solution_constraints.hom_preserves_smul p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ zero_mem_V).symm

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
