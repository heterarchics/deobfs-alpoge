import Proofs.equiv_positive_definite
import Proofs.bounded_lattice_approximation_2
import Proofs.exp_dominates_polynomial

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
open Matrix Complex almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H Filter Topology Metric
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out relation_path_of_length well_separated_set weight_ker_subgroup matrix_compatibility_under_map weight_exception_sum_bound size_bound_class int_to_complex_polynomial zero_t sub_module_closure_inductive fraction_ring_embedding cocycle_like_condition p_adic_valuation_bound_spectral_decomposition_core imaginary_unit_in_upper_half_plane exists_dominating_exponent)
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (bounded_coefficient_condition_bounded_growth_radical)
open almost_complex_lattice_automorphic.group_action_analytic_solution (main_structure_unitary_approximation_setup full_point approximation_structure_probabilistic_independence_bounds good_set_conditions fiber_action_on_point extend_action multiplicative_submultiplicative upper_triangle_function)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g : main_structure_unitary_approximation_setup} {d e : Type} [Fintype d] [Fintype e]

structure main_hypothesis_bundle_derivation_property_equivalence (c₀ : ℕ) (R : e7_structure D g) (h : MvPolynomial d ℂ) (S : Set (full_point g d e)) (Γ : Subgroup (multiplicative_submultiplicative g)) (A : Set Γ) (a : bounded_by_iterated g)
    (Y : ℝ) : Prop where
  two : 2 ≤ Y
  block_to_move_alt : good_set_conditions h S Γ ∧ IsConnected S
  four : ∀ γ ∈ Γ, ∀ j, congruent_mod_n 4 (R.ρ j γ).1.1 1
  gen : Submonoid.closure A = ⊤
  base : a.integral_at_top ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ ∀ t ∈ ball (0 : ℂ) a.R, ∃ p ∈ S, p.2.1 = a.β t
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, relation_path_of_length weight_split_data k a (a.map_submodule_by_linear γ.1)
  eq : ∀ γ ∈ A, ∀ j, Eqv D (Real.exp Y) (R.pt j (a.β 0)) (multiplicative_action_instance (R.ρ j γ).1 (R.pt j (a.β 0)))
  modular_form_norm_estimates : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ N, D.bound_predicate (R.pt false (a.β (m / Q))) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀

theorem conjugation_action_compatibility (α γ : D.tag_of 3) (y : vec_2 D.n ℝ) : multiplicative_action_instance (α * γ * α⁻¹).1 (multiplicative_action_instance α.1 y) = multiplicative_action_instance α.1 (multiplicative_action_instance γ.1 y) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, action_composition_group_action_height_bounds_2, action_composition_group_action_height_bounds_2, Subgroup.coe_inv, action_inv_right]
theorem gamma_in_level3_implies_L_property (γ : D.tag_of 3) : preserves_structure D.L D.y₀ γ.1 := (((L.field_property_instance D 3).1 γ.1).1 γ.2).1

def twisted_family_construction_derivation_property_equivalence (α : Bool → D.tag_of 3) (R : e7_structure D g) : e7_structure D g where
  pt j v := multiplicative_action_instance (α j).1 (R.pt j v)
  ρ j := (MulAut.conj (α j)).toMonoidHom.comp (R.ρ j)
  mem j v h := ⟨group_action_preserves_subset _ (R.mem j v h).1, fun γ => by rw [(R.mem j v h).2]; exact (conjugation_action_compatibility _ _ _).symm⟩
  analytic j := by
    obtain ⟨c⟩ := chart_data_nonempty D
    obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
    refine AnalyticOnNhd.congr g.op (fun v h => (group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations c.B.mulVecLin _).comp ((c.jet_implies _ (gamma_in_level3_implies_L_property (α j)) _
      (c.bij.2 _ (R.mem j v h).1).1).comp_of_eq ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations F _).comp (R.analytic j v h)) (hF _ (R.mem j v h).1))) fun v h => ?_
    simp only [Function.comp_apply, hF _ (R.mem j v h).1, (c.bij.2 _ (R.mem j v h).1).2.1]
    exact (c.bij.2 _ (group_action_preserves_subset _ (R.mem j v h).1)).2.2

theorem mod_four_characterization {n : ℕ} {x : sq_matrix n ℤ} : congruent_mod_n 4 x 1 ↔ ∃ z : sq_matrix n ℤ, x = 1 + 4 • z := by
  refine ⟨fun h => ?_, fun ⟨z, e⟩ i j => ⟨z i j, by rw [e, add_sub_cancel_left]; simp⟩⟩
  choose z hz using h
  exact ⟨of z, eq_add_of_sub_eq' (Matrix.ext fun a b => by rw [hz]; simp)⟩

variable {U : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} {Y : ℝ}
theorem action_preserves_subspace_and_rank (γ : D.tag_of 3) (h : D.compatible_tau_lie U y) : D.compatible_tau_lie (U.map (int_vec_to_rat γ.1).mulVecLin) (multiplicative_action_instance γ.1 y) ∧
    D.minimal_sub_object (multiplicative_action_instance γ.1 y) = (D.minimal_sub_object y).map (int_vec_to_rat γ.1).mulVecLin ∧ (D.stewart_theorem_identity U y → D.stewart_theorem_identity (U.map (int_vec_to_rat γ.1).mulVecLin) (multiplicative_action_instance γ.1 y)) := by
  have := L.f_property D D _ U y ((L.field_property_instance D 3).2 _ (gamma_in_level3_implies_L_property γ)) h
  rw [bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding] at this
  exact ⟨this.1, this.2.2.2⟩
theorem domain_equiv_map_iff (γ : D.tag_of 3) (h : unimodular_closure_property D U y) : unimodular_closure_property D (U.map (int_vec_to_rat γ.1).mulVecLin) (multiplicative_action_instance γ.1 y) := by
  obtain ⟨a, b, -⟩ := action_preserves_subspace_and_rank γ (L.strong_implies_weak_condition h.1)
  refine ⟨⟨a.1, a.2.1, bounded_lattice_approximation.span_membership_under_map h.1.2.2⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
  exact b ▸ ⟨_, h.2 x hx x' hx', L.parabolic_automorphism_structure.commutator_x (L.ad_int_equivariance (gamma_in_level3_implies_L_property γ)) x x'⟩
theorem action_preserves_bound_Y (γ : D.tag_of 3) : choice_admissibility D y Y → choice_admissibility D (multiplicative_action_instance γ.1 y) Y := fun ⟨U, X, h1, h2, h3, h4, h5⟩ =>
  let ⟨_, b, c⟩ := action_preserves_subspace_and_rank γ h2.1
  ⟨_, X, fun e => h1 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have := congrArg (L.gl_int_to_matrix_R ℚ γ.1⁻¹ *ᵥ ·) (show L.gl_int_to_matrix_R ℚ γ.1 *ᵥ x = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩)
    simpa only [mulVec_mulVec, (L.gl_int_to_matrix_R_inv γ.1).2, one_mulVec, mulVec_zero] using this), c h2, b ▸ Submodule.map_mono h3,
    bounded_lattice_approximation.map_preserves_dependence (gamma_in_level3_implies_L_property γ) h4, h5⟩

variable {c₀ : ℕ} {R : e7_structure D g} {h : MvPolynomial d ℂ} {S : Set (full_point g d e)} {Γ : Subgroup (multiplicative_submultiplicative g)} {A : Set Γ} {a : bounded_by_iterated g}
theorem main_hypothesis_bundle_derivation_property_equivalence.map_submodule_by_linear (P : main_hypothesis_bundle_derivation_property_equivalence c₀ R h S Γ A a Y) (α : Bool → D.tag_of 3) : main_hypothesis_bundle_derivation_property_equivalence c₀ (twisted_family_construction_derivation_property_equivalence α R) h S Γ A a Y :=
  ⟨P.two, P.block_to_move_alt, fun γ m j => (mod_four_characterization.1 (P.four γ m j)).elim fun z e => mod_four_characterization.2 ⟨(α j).1.1 * z * (α j).1⁻¹.1,
      (congrArg ((α j).1.1 * · * (α j).1⁻¹.1) e).trans (by
        simp only [mul_add, add_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc])⟩,
    P.gen, P.base, P.ch, fun γ m j => (congrArg (Eqv D _ _) (conjugation_action_compatibility _ _ _)).mpr (equiv_invariant_under_rotation (α j) (P.eq γ m j)),
    fun m Q a1 a2 a3 => (P.modular_form_norm_estimates m Q a1 a2 a3).imp fun _ ⟨⟨_, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩, block_matrix_assembly⟩ =>
      ⟨⟨_, (domain_equiv_map_iff (α false) ⟨bound_iterated, k_leq_R_bound⟩).1, (domain_equiv_map_iff (α false) ⟨bound_iterated, k_leq_R_bound⟩).2, bounded_lattice_approximation.map_preserves_dependence (gamma_in_level3_implies_L_property _) card_le_two_pow_T⟩, block_matrix_assembly⟩⟩
theorem pt_map_in_admissible_set (c : good_set_conditions h S Γ) {p : full_point g d e} (m : p ∈ S) : (R.pt · p.2.1) ∈ projected_sym_set R S :=
  ⟨subset_closure ⟨p, m, rfl⟩, fun j => (R.mem j _ (second_components_in_X_from_condition c p m)).1⟩
theorem main_hypothesis_bundle_derivation_property_equivalence.h_mu_property (P : main_hypothesis_bundle_derivation_property_equivalence c₀ R h S Γ A a Y) (height_bind_le : main_statement) : hypothesis_structure_nonzero_weights c₀ R Γ (projected_sym_set R S) A a Y :=
  ⟨P.two, height_bind_le D g R d e h S Γ P.block_to_move_alt.1 P.block_to_move_alt.2 P.four, P.gen, ⟨P.base.1, P.base.2.1, P.base.2.2.1, fun t m =>
    let ⟨_, a, b⟩ := P.base.2.2.2 t m; b ▸ pt_map_in_admissible_set P.block_to_move_alt.1 a⟩, P.ch, P.modular_form_norm_estimates⟩

theorem Z_satisfies_relation (c : good_set_conditions h S Γ) {b : d → ℂ} (hb : eval b h ≠ 0) : ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ (q' : approximation_structure_probabilistic_independence_bounds g e) (a : bounded_by_iterated g), (b, q') ∈ S ∧ a.integral_at_top ∧ a.β a.c = q'.1 ∧ ∃ t ∈ closedBall a.c (a.R / 2), a.β t = q.1 := by
  obtain ⟨r, hr, h1⟩ := local_analytic_section_number_theoretic_transfer c (second_components_in_X_from_condition c) hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨σ, han, opaque_X_property_from_group_data, e0⟩ := h1 _ hq (ball_subset_ball (by linarith) hw)
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  exact ⟨σ b, ⟨0, 2, fun t => (σ (b + t • (w - b))).1⟩, opaque_X_property_from_group_data b (mem_ball_self hr), ⟨two_pos, analytic_fst_projection (han.comp
    (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl), fun t ht => second_components_in_X_from_condition c _ (opaque_X_property_from_group_data _ (hl t ht))⟩,
    by simp, 1, by simp, by simpa using congrArg Prod.fst e0⟩

theorem nat_pow_le_exp {x V : ℝ} {n : ℕ} (x0 : 0 ≤ x) (h : n * x ≤ V) : (x + 1) ^ n ≤ Real.exp V :=
  (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n).trans (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h)

def main_approximation_theorem_number_theoretic_transfer : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (c₀ : ℕ), ∃ c : ℕ, ∀ (g : main_structure_unitary_approximation_setup) (R : e7_structure D g) (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (full_point g (Option d) e)) (Γ : Subgroup (multiplicative_submultiplicative g)), 2 ≤ X → size_bound_class X h →
  MvPolynomial.X none ∣ h → good_set_conditions (int_to_complex_polynomial h) S Γ → IsConnected S → (∀ γ ∈ Γ, ∀ j, congruent_mod_n 4 (R.ρ j γ).1.1 1) → finite_covering_number X S Γ →
  growth_and_diophantine_condition R c₀ X S → ∃ r y n β affine_transform T A a, hypothesis_data R (int_to_complex_polynomial h) S Γ X r y n β affine_transform T ∧ main_hypothesis_bundle_derivation_property_equivalence c₀ R (int_to_complex_polynomial h) S Γ A a (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : D.tag_of 3, ‖multiplicative_action_instance α.1 (R.pt false (a.β 0))‖ ≤ Real.exp (X ^ c)) ∧
    ∀ i j, Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) (multiplicative_action_instance (R.ρ j (T i)).1 (R.pt j (a.β 0))) ∧
      ∀ b, structure_good_function D (fun u => R.pt j (β i u).1) b → Eqv D (Real.exp (X ^ c)) (R.pt j (a.β 0)) b

theorem main_theorem_conjunction_fifteen_hypotheses (fiber_nonempty_under_nonvanishing : group_action_analytic_solution.galois_module_decomposition) (bp : matrix_quadratic_form_bounds.number_theoretic_transfer.bounded_finite_fiber_structure) (ind : matrix_quadratic_form_bounds.number_theoretic_transfer.interpolation_property) (us : analytic_equivalence_bound_instance) (main_analytic_bound_statement_derivation_property_equivalence : main_analytic_bound_statement_group_action_analytic_chart_data) (commutator_x : real_span_of_B) (combined_theorem_implication_instance : nilpotent_periodic_statement) (ch : arc_relation_property) : main_approximation_theorem_number_theoretic_transfer := by
  classical
  intro D c₀
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := main_analytic_bound_statement_derivation_property_equivalence
  obtain ⟨c₂, ch⟩ := ch D
  obtain ⟨c₃, hf⟩ := unit_factor_two us D
  obtain ⟨c₄, combined_theorem_implication_instance⟩ := combined_theorem_implication_instance D
  obtain ⟨c, hc⟩ := exists_dominating_exponent c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀
  refine ⟨c, fun g R d e _ _ X h S Γ hX log_height_upper_bound_height_bounds_and_monotonicity hz hS hcon h4 hO hA => ?_⟩
  have hH := second_components_in_X_from_condition hS
  obtain ⟨n1, shift_two⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, kernel_nonzero, hD, ho, hfin, hnon, hcard, hsep, log_height_rational_bound⟩ :=
    bp d h X hX log_height_upper_bound_height_bounds_and_monotonicity (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := kernel_nonzero a (mem_ball_self hε) I imaginary_unit_in_upper_half_plane
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have h_r_bound_le_qy : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, h_theta_param, hc0, hR, hk, has_deriv_at_smul_single, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg h_r_bound_le_qy))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (fiber_nonempty_under_nonvanishing _ _ e _ S Γ hS hcon.nonempty _ hb)
  have h_pow_le_pow_three : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, h_k_upper_2, hV2, hV4, poly_degree_bound⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at h_pow_le_pow_three hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have two_pow_le_ack_three : 0 ≤ c₄ * (2 * Z) := by positivity
    have pow_four_le_two_pow : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 shift_two ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have exp_product_bound_2 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have k_at_least_three : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact nat_pow_le_exp zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (extend_action γ p.2.1) = multiplicative_action_instance (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', relation_path_of_length weight_split_data k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ h_theta_param).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ h_theta_param).1 a' s).1.1).le) j
  obtain ⟨poly_family, h₀⟩ := has_deriv_at_smul_single 0 (mem_ball_self h_theta_param.1)
  obtain ⟨ε', hε', box_extension_bound⟩ := Z_satisfies_relation hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have kernel_nonzero_y := kernel_nonzero y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : zero_t r y I ∈ ball (zero_t r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨h_height_error_eq, commutator_in_r⟩ := commutator_x _ d e _ S Γ X r y hS hO kernel_nonzero_y
  obtain ⟨T₀, hT₀, hTS, h_open_cover_2⟩ := hO (zero_t r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, analytic_section_into_set S r y β ∧ β I = fiber_action_on_point γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', bound_iterated, k_leq_R_bound, t, card_le_two_pow_T, block_matrix_assembly⟩ := box_extension_bound _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := h_height_error_eq I imaginary_unit_in_upper_half_plane _ (hS.u_range_countable γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have eventually_property_c_at_top := equiv_invariant_under_rotation (R.ρ j γ) (hf g R a'' bound_iterated t card_le_two_pow_T j)
    rw [k_leq_R_bound, block_matrix_assembly, ← hact _ hq', ← hact _ hq, ← e0] at eventually_property_c_at_top
    rw [e1]
    exact equiv_monotone_scale (hm _ h₀ j) (hm _ (hS.u_range_countable γ hγ _ hq) j) k_at_least_three (equiv_trans_mul (by positivity) (by positivity) e2 eventually_property_c_at_top)
  choose β γ hγ hβ h_mem_dual h_beta_prop using h1
  have h2 := fun i => (commutator_in_r _ (hβ i)).2
  choose affine_transform T hT hp0 hpX hper using h2
  have hM := fun i j => combined_theorem_implication_instance (affine_transform i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.analytic j).comp (analytic_fst_projection (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, affine_transform, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, kernel_nonzero_y, hT₀, hβ, fun β' hβ' => ?_, h_height_error_eq, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨h_theta_param, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (has_deriv_at_smul_single t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ h_m_ne_zero_2 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I imaginary_unit_in_upper_half_plane
    obtain ⟨δ, hδ, hmem⟩ := h_open_cover_2 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (commutator_in_r _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [h_mem_dual, Equiv.symm_apply_apply, ← teichmuller_map_mul _ _ _ (hH _ hq), group_action_inverse_number_theoretic_transfer _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (extend_action δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact equiv_monotone_scale (hs₀ j) (group_action_preserves_subset _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (k_at_least_three.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := has_deriv_at_smul_single ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (log_height_rational_bound m Q hQ h_m_ne_zero_2)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := log_height_rational_bound 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 shift_two)⟩
  · have h_sym_in_implies := hm _ ((hβ i).2 I imaginary_unit_in_upper_half_plane) j
    have hp : ((affine_transform i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact nat_pow_le_exp (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨equiv_monotone_scale (hs₀ j) (group_action_preserves_subset _ (hs₀ j)) hVW (equiv_trans_mul (by positivity) hV0 (equiv_trans_mul hV0 hV0 (h_beta_prop i j) (equiv_monotone_scale h_sym_in_implies
      (group_action_preserves_subset _ h_sym_in_implies) hp (hM i j).2.2.2.1)) (equiv_invariant_under_rotation _ (equiv_symm_derivation_property_equivalence (h_beta_prop i j)))), fun b hb => equiv_monotone_scale (hs₀ j) hb.1 exp_product_bound_2
      (equiv_trans_mul hV0 hV0 (h_beta_prop i j) (equiv_monotone_scale h_sym_in_implies hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩

end almost_complex_lattice_automorphic.group_action_analytic_chart_data.rho_structure
