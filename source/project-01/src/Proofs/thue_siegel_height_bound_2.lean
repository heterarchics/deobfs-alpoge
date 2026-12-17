import Proofs.polynomial_growth_bounds_3
import Proofs.transcendence_valuation_bounds_2
import Proofs.prime_gap_discriminant_conjecture
import Proofs.transcendence_basis_transfer_7
import Proofs.bounded_height_bessel_bound
import Proofs.diophantine_approx_statement
import Proofs.valuation_comap_transfer_2
import Proofs.thue_siegel_growth_bounds
import Proofs.valuation_height_bounds_8
import Proofs.thue_siegel_bad_reduction
import Proofs.thue_siegel_height_bound
import Proofs.valuation_root_transfer
set_option autoImplicit false
noncomputable section
attribute [local irreducible] approximation_growth_bounds.E
section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation lattice_reindexing_linear_maps T_structure)
set_option maxHeartbeats 800000 in
theorem main_theorem_22_hypotheses : main_statement_univ → main_statement_part1 → main_statement_part2 → intermediate_field_generation → subgroup_bound_via_pairing → reduction_condition_transcendence_bounded_freeness → valuation_embedding_counting → analytic_growth_rate_existence → valuation_growth_ordering → cocycle_vanishing → solution_space_is_ideal → transcendence_basis_coefficient_relations → pair_containment_implies → cardinality_bound_via_normal_subgroup → cardinality_bound_union_of_parts_number_theoretic_transfer →
    galois_height_theory → not_implies_x → main_valuation_congruence_result → good_uniformization_hypotheses.s_unit_equation_bound → good_uniformization_hypotheses.group_action_analytic_cocycle → good_uniformization_hypotheses.galois_module_decomposition → bounded_height_statement := by
  intro h_intro_132 h_intro_var_49 h_intro_var_25 h_param_15 h_intro_var_3 transcendence_bounded_freeness_2 intro_hypothesis_6 h_intro_var_60 intro_var_2 cocycle_vanishing_2 h_intro_148 intro_hypothesis_4 deg_preserving_emb h_bound_16 h_param_16 h_intro_var_32 term_awfmmf h_param_11 hJ2 h_j_le_span monotone_growth_cond g M m n lv R₀ hR l_nonneg hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, h_intro_var_49⟩ := h_intro_var_49 g M m n lv R₀ hR l_nonneg hm₀ hn₀
  obtain ⟨c2, b₂, h_intro_var_25⟩ := h_intro_var_25 g M m n lv R₀ hR l_nonneg hm₀ hn₀
  obtain ⟨matrix_divisibility_implies_subspace_preservation, b₃, h_intro_132⟩ := h_intro_132 g c2 (Fin n) _ (hR.E 5) (approximation_growth_bounds.T_lower_bound_via_x 5 l_nonneg.1.g_le_b) b₂ (approximation_growth_bounds.T_lower_bound_via_x 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [approximation_growth_bounds.E_add_cancel] at b₃
  obtain ⟨_, h_param_15⟩ := h_param_15 g M m n lv.1 M0
  obtain ⟨_, cocycle_vanishing_2⟩ := cocycle_vanishing_2 g M m n lv
  refine ⟨(c1 + 1) * matrix_divisibility_implies_subspace_preservation + 1 + (c1 + 1) + M + matrix_divisibility_implies_subspace_preservation, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 17) b₁)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 17) b₃)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 17 l_nonneg.1.le.1)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 17) hR ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD morphism_evaluation_at_points matrix_det_norm_lower_bound ratio_le_sum_cross hN
  have valuation_shifted_count := hD.two
  have power_sum_product_bound : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨is_isomorphism_data, 𝒮, Γ, ρ, hC, s, hs, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := h_intro_var_49 L I c₀ t τ τ' S X Z T ξ ev N hD ((power_sum_product_bound (by omega)).trans morphism_evaluation_at_points)
  replace hC := hC.mono (power_sum_product_bound (Nat.le_add_right c1 1))
  have h_le_self_pow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, affine_transform, R, hP, hG⟩ := h_intro_132 (Fin m) (X ^ (c1 + 1) : ℕ) (rename_polynomial_with_factor is_isomorphism_data) 𝒮 Γ ρ (by exact_mod_cast valuation_shifted_count.trans h_le_self_pow)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) is_isomorphism_data, by simp [rename_polynomial_with_factor]⟩ hC.val_compatibility hC.hs hC.conn hC.main_existence_theorem_homogeneous_approximation_4 hC.four hC.bounded_cover
    (h_intro_var_25 L I c₀ S X Z T ξ ev N _ is_isomorphism_data 𝒮 Γ ρ hD.mod valuation_shifted_count h_le_self_pow hC)
  have hL := deg_preserving_emb g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ is_isomorphism_data 𝒮 Γ ρ r y k β affine_transform R hD hC hP
  have hκ : ∀ i, ∃ κ : multiplicative_submultiplicative g, (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ stab_u g M ∧ approx_mod_integer 32 κ.1 1 ∧
      ∃ b, rational_theta_series M (sym b) c₀ ≠ 0 ∧ structure_good_function (fun u => extract_bool_block false (β i u).1) b ∧
        structure_good_function (fun u => extract_bool_block true (β i u).1) (extend_action κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have exists_bounded_degree_polynomial_satisfying_property : ∀ i, ξ i ∈ integral_closure_with_rationals T := fun i => mem_of_int_mul hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := fin_succ_equiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, linear_recurrence_and_polynomial_bounds.valuation_val_mul ev (exists_bounded_degree_polynomial_satisfying_property _) (linear_recurrence_and_polynomial_bounds.aeval_in_over_ring _ exists_bounded_degree_polynomial_satisfying_property Q), hD.mod.ev_eq_z, e, zero_mul]
    exact (hC.val_compatibility.mem s hs).1 (by simp [int_to_complex_polynomial, rename_polynomial_with_factor, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq_z, e, linear_recurrence_and_polynomial_bounds.val_zero_eq_zero_cost_monotonicity_and_valuation_properties])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_self_pow)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (extract_bool_block false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ matrix_det_norm_lower_bound) ratio_le_sum_cross hN' with eval_homogeneous_scaling_integral_nullstellensatz | ⟨sc_reaches_class, h_class_reach, h_weight_4, hl⟩
  · left
    rw [s2'] at eval_homogeneous_scaling_integral_nullstellensatz
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := eval_homogeneous_scaling_integral_nullstellensatz
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨is_isomorphism_data, sc_reaches_class, hC.nd, hC.deg.trans (power_sum_product_bound (by omega)), h_class_reach, (exp_bound_polynomial valuation_shifted_count h_weight_4).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp s_eq_lam box_dim => ?_⟩
  have main_construction_height_bound_dynamical_systems : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (power_sum_product_bound (by omega))) box_dim
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s) →
      fraction_ring_embedding K matrix_divisibility_implies_subspace_preservation fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨spec_condition_a, c₁⟩ | t
    · obtain ⟨nat_index_eq, pair_two_eq_add, b, -, pair_three_eq_mul⟩ := hκ i h rfl
      refine (hl l lp s_eq_lam i).1 ⟨b, pair_three_eq_mul⟩ (fun e => S0 ?_) v'
      have h_in_transcendence_framework : extract_bool_block false s.2.1 ∈ good_uniformization_hypotheses.transcendence_flatness_framework g := (hC.matrix_factorization_consequence s hs).1.1
      have e2 : τ' = H_det_one (κ i).1 τ := by
        rw [← main_theorem_chain_2_main_implication_chains, ← s2', two_nat_definable, e]
        exact ((h_j_le_span g _).2 _ ((hJ2 g).2.2.2 _ _ h_in_transcendence_framework).1).2.1
      obtain ⟨-, _, hk⟩ := h_intro_var_32 g M lv c₀ (κ i) nat_index_eq fun a b => dvd_trans (by norm_num) (pair_two_eq_add a b)
      rw [← hD.mod.ev_eq_z, hD.ty.2.2.2.1, linear_recurrence_and_polynomial_bounds.val_map_sub ev (exists_bounded_degree_polynomial_satisfying_property _) (exists_bounded_degree_polynomial_satisfying_property _), hD.mod.ev_eq_z, hD.mod.ev_eq_z,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp s_eq_lam i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, membership_implies_cauchy, forall_D_C_R, hO, witness_exists_3⟩ := intro_var_2 n r y hP.pos hP.ind
  have uH := witness_exists_3.1
  obtain ⟨q₀, hq₀⟩ := monotone_growth_cond _ _ _ _ 𝒮 Γ hC.val_compatibility hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_p_equals_under_integers, hφ, hσ⟩ := h_intro_var_3 g M m n lv L I c₀ T ξ _ is_isomorphism_data 𝒮 Γ ρ l hb exists_bounded_degree_polynomial_satisfying_property hC lo _ hq₀ membership_implies_cauchy
  obtain ⟨eval2_vanishing_specialized, e1, -⟩ := hφ s hs
  have eT : (fun j => val eval2_vanishing_specialized (T j)) = fun j => val ev (T j) := funext fun j =>
    (fin_succ_equiv_apply (fun j => val eval2_vanishing_specialized (T j)) j).symm.trans (by rw [← e1.1, s1, fin_succ_equiv_apply])
  haveI := (cocycle_vanishing_2 L I c₀ S X Z T ξ ev N l G hD.mod valuation_shifted_count lp.pos ok).1
  have injectivity_condition_2 : ∀ a, G.U a ∈ integral_closure_with_rationals T ∧ G.U' a ∈ integral_closure_with_rationals T := fun a => by
    have := (h_param_15 L I c₀ S X Z T ξ ev N l G hD.mod valuation_shifted_count lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_of_int_mul p0 (by push_cast; exact this.1), mem_of_int_mul p0 (by push_cast; exact this.2)⟩
  have fiber_over_set : linear_recurrence_and_polynomial_bounds.Over (eval_ring_hom_transcendence_valuation_bounds_3 T) (MvPolynomial.X 0) (forall_D_C_R.comap G.j) := fun x => by
    have e : G.j (eval_ring_hom_transcendence_valuation_bounds_3 T x) = eval_ring_hom_transcendence_valuation_bounds_3 (fun i => upper_set r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_ring_hom_transcendence_valuation_bounds_3 T) = eval_ring_hom_transcendence_valuation_bounds_3 fun i => upper_set r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_p_equals_under_integers.1 (finSuccEquiv n i)
        rw [fin_succ_equiv_apply] at this
        simpa [eval_ring_hom_transcendence_valuation_bounds_3] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(term_awfmmf g M L ℂ G.j forall_D_C_R l v v 0 (eval_ring_hom_transcendence_valuation_bounds_3 T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (upper_set r y u₀, fiber_action_on_point γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.val_compatibility.E_element_sum_zero _ γ.2 _ ((hP.single_element i).2 u₀ uH)
  choose σ σa h_sigma_5 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), fiber_action_on_point (x * a).1 (β i u₀) = fiber_action_on_point x.1 (fiber_action_on_point a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.single_element i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), project_x (G.K T ξ) (σ i a) = project_x (G.K T ξ) (σ i' b) →
      project_x (G.K T ξ) (σ i (x * a)) = project_x (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) (h_sigma_5 _ _)] at e ⊢
    have pa := (hC.matrix_factorization_consequence _ (mem i a)).1
    have pb := (hC.matrix_factorization_consequence _ (mem i' b)).1
    simp only [F_b_relation, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.r_equivariance_under_sl2z x _ (mem i a)).1, (hC.r_equivariance_under_sl2z x _ (mem i a)).2, (hC.r_equivariance_under_sl2z x _ (mem i' b)).1,
      (hC.r_equivariance_under_sl2z x _ (mem i' b)).2]
    exact ⟨e.1, evaluation_respects_multiplication h_intro_var_32 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      evaluation_respects_multiplication h_intro_var_32 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, ideal_generation_bounds⟩ := exists_normal_finite_index_subgroup ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have h_lift_invariant : ∀ i (a : Γ), ∀ h ∈ H, project_x (G.K T ξ) (σ i (h * a)) = project_x (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) (h_sigma_5 _ _)]
    have pa := (hC.matrix_factorization_consequence _ (mem i a)).1
    simp only [F_b_relation, Prod.mk.injEq]
    rw [mul, (hC.r_equivariance_under_sl2z h _ (mem i a)).1, (hC.r_equivariance_under_sl2z h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := h_intro_var_32 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := h_intro_var_32 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (ideal_generation_bounds h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (ideal_generation_bounds h hh _)⟩
  obtain ⟨I₀, hI⟩ := determinant_normal_form fun ι : G.K T ξ →ₐ[kernel_sub T] L =>
    ∃ σ : L ≃ₐ[kernel_sub T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = project_x _ σ
  have hI' : (⋃ i, Set.range fun γ => project_x (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := transcendence_bounded_freeness_2 g M m n lv L I c₀ T ξ _ is_isomorphism_data 𝒮 Γ ρ l G hb exists_bounded_degree_polynomial_satisfying_property injectivity_condition_2 hC lp.pos ok hφ s' h1
      obtain rfl : upper_set r y u₀ = w := span_p_equals_under_integers.1.trans (by simpa only [linear_recurrence_and_polynomial_bounds.alg_equiv_fixes_T] using up.1.symm)
      obtain ⟨β', box_power, rfl⟩ := hP.geometric_bound_sequence u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' box_power
      exact ⟨i, ⟨γ, hγ⟩, (field_iso_eq_iff_index_eq G T ξ (h_sigma_5 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨weighted_summable_submodule, zmod_two⟩ := intro_hypothesis_6 n L T hb (G.K T ξ) _ I₀ fiber_over_set hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_sigma_5 i 1).2.1 I.z
    rw [this]; simpa using x0
  have tendsto_diff : ∀ i, forall_D_C_R.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ exponential_growth_rate (fun u => (β i u).2 I.z) s := fun i h => by
    have forall_measurable := (intro_hypothesis_4 g M m n lv L I c₀ T ξ _ is_isomorphism_data 𝒮 Γ ρ r y (β i) hb exists_bounded_degree_polynomial_satisfying_property hC (hP.single_element i)).1 I.z
    obtain ⟨s, -, h2⟩ := h_intro_var_60 _ r y _ forall_measurable ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (witness_exists_3.2.2 _ _ _ _ (constant_function_satisfies_analytic_and_growth r y).1 forall_measurable (constant_function_satisfies_analytic_and_growth r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have main_conclusion_gauss_sum_identities := fun i (γ : Γ) v' (h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1) =>
    h_param_11 g M m n lv L I c₀ t X T ξ _ is_isomorphism_data 𝒮 Γ ρ r y (β i) (affine_transform i) l (R i) γ (κ i) u₀ forall_D_C_R v v' hb exists_bounded_degree_polynomial_satisfying_property hD.ty x0 hC (hP.single_element i)
      witness_exists_3 (z0 i) lp main_construction_height_bound_dynamical_systems (hP.affine_transform i).1 (hP.affine_transform i).2.2 (hP.teichm_ller_lift i false).1 (hP.teichm_ller_lift i false).2 (hκ i (tendsto_diff i h))
  refine ⟨G, eval2_vanishing_specialized, forall_D_C_R.comap G.j, { hD with mod := { hD.mod with
      ev_eq_z := fun i => by rw [← e1.2.1 i, main_theorem_chain_3_main_implication_chains]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← main_theorem_chain_2_main_implication_chains]; exact e1.2.2,
    h_intro_148 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ is_isomorphism_data 𝒮 Γ ρ l G hD hC lp lo ok, fiber_over_set, fun drop_prefix_x s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := weighted_summable_submodule (project_x _ s')
    have e : place_type_measure_minkowski_constructions G T ξ (forall_D_C_R.comap G.j) (project_x _ s') = place_type_measure_minkowski_constructions G T ξ (forall_D_C_R.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := comap_valuation_transfer G T ξ term_awfmmf I (forall_D_C_R.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_valuation_transfer_with_j G T ξ term_awfmmf I forall_D_C_R (h_sigma_5 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((main_conclusion_gauss_sum_identities i γ v (b.1.1 (a.1.2 h))).1 drop_prefix_x))
  · obtain ⟨B, hB⟩ := determinant_normal_form fun ι : G.K T ξ →ₐ[kernel_sub T] L =>
      (place_type_measure_minkowski_constructions G T ξ (forall_D_C_R.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        matroid_structure_entropy_decomposition_determinant_2 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (place_type_measure_minkowski_constructions G T ξ (forall_D_C_R.comap G.j) ι) t
    have sat : truncation_cone_approximation (forall_D_C_R.comap G.j) B := fun ι h ι' h2 => by
      have e : place_type_measure_minkowski_constructions G T ξ (forall_D_C_R.comap G.j) ι = place_type_measure_minkowski_constructions G T ξ (forall_D_C_R.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_param_16 _ k K matrix_divisibility_implies_subspace_preservation (fun i => Set.range fun γ => project_x (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := zmod_two B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : matrix_divisibility_implies_subspace_preservation ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (kernel_sub T) (G.K T ξ) := by rw [f]; ring
          _ ≤ matrix_divisibility_implies_subspace_preservation * I₀.card * Module.finrank (kernel_sub T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : forall_D_C_R.valuation ((β i u₀).2 I.z) < 1
        · exact h_bound_16 Γ _ (fun γ => project_x (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K matrix_divisibility_implies_subspace_preservation H (eqv i i) (h_lift_invariant i) (fun a ha => (main_conclusion_gauss_sum_identities i a v' h).2
            ((comap_valuation_transfer_with_j G T ξ term_awfmmf I forall_D_C_R (h_sigma_5 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (tendsto_diff i h))
        · have : ((B : Set _) ∩ Set.range fun γ => project_x (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_valuation_transfer_with_j G T ξ term_awfmmf I forall_D_C_R (h_sigma_5 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := comap_valuation_transfer G T ξ term_awfmmf I (forall_D_C_R.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end matrix_quadratic_form_bounds.number_theoretic_transfer
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation lattice_reindexing_linear_maps T_structure)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
set_option maxHeartbeats 1600000 in
theorem auxiliary_bound_existence (n c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_104 R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (ball_norm_equivalence : n ≤ R₀) (toAffine_a2_eq_phi_a2 : c2 ≤ R₀) (toAffine_a3_eq_phi_a3 : matrix_divisibility_implies_subspace_preservation ≤ R₀) (toAffine_a4_eq_phi_a4 : four_element_fin_vector ≤ R₀) (h_6 : shifted_cl_index ≤ R₀) (toAffine_a6_eq_phi_a6 : main_result_104 ≤ R₀) :
    ∃ c : ℕ, c ≤ approximation_growth_bounds.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_104 → N ≤ (X + l) ^ four_element_fin_vector →
    main_upper_bound_expression n c2 shifted_cl_index X l ((X + l) ^ matrix_divisibility_implies_subspace_preservation) N ≤ X ^ c := by
  have hR₁ : approximation_growth_bounds.polynomial_growth _ (rel_n_e_definable n) := ((approximation_growth_bounds.polynomial_growth.const _).mul approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth).mul approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth
  have hK : approximation_growth_bounds.polynomial_growth _ (exponential_growth_bound_height_bound_thue_siegel n c2) := ((approximation_growth_bounds.polynomial_growth.const _).mul (hR₁.mul (((approximation_growth_bounds.polynomial_growth.const (n + 4)).add
    (((approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow c2).add (approximation_growth_bounds.polynomial_growth.const 1)).mul hR₁)).pow n))).add (approximation_growth_bounds.polynomial_growth.const 1)
  have hY : approximation_growth_bounds.polynomial_growth _ (threshold_bound_height_bound_thue_siegel n c2) := (((approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.add hK).pow c2).add (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow c2)).add approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth
  have hl : approximation_growth_bounds.polynomial_growth _ (fun X => threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_104) := hY.pow main_result_104
  have hW := (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.add hl).pow matrix_divisibility_implies_subspace_preservation
  have hN := (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.add hl).pow four_element_fin_vector
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (approximation_growth_bounds.polynomial_growth.const 2)).pow shifted_cl_index
  have hD := (approximation_growth_bounds.polynomial_growth.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.polynomial_growth.ex <| (((hN.mul hD).add (hN.mul (hE.add (approximation_growth_bounds.polynomial_growth.const 1)))).add
    (((approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.mul (hE.add (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.mul hD))).add approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth).add hl)).add (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow c2)
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 ball_norm_equivalence)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 toAffine_a2_eq_phi_a2)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 toAffine_a3_eq_phi_a3)
    have card_le_two_pow_threshold := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 toAffine_a4_eq_phi_a4)
    have complex_expression_le_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 h_6)
    have bound_le_two_pow_threshold := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 toAffine_a6_eq_phi_a6)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible exact card_le_two_pow_threshold _
      | with_reducible exact complex_expression_le_bound _
      | with_reducible exact bound_le_two_pow_threshold _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_104) ^ four_element_fin_vector := h2.trans (by gcongr)
  have h4 : (X + l) ^ matrix_divisibility_implies_subspace_preservation ≤ (X + threshold_bound_height_bound_thue_siegel n c2 X ^ main_result_104) ^ matrix_divisibility_implies_subspace_preservation := by gcongr
  generalize (X + l) ^ matrix_divisibility_implies_subspace_preservation = W at h4
  unfold main_upper_bound_expression lift_to_zmod_p_pow
  beta_reduce
  gcongr
theorem main_height_bound_height_bound_thue_siegel (h_mul_le_10 : linear_recurrence_and_polynomial_bounds.valuation_subring_bound_transcendence_valuation_bounds) (hST : linear_recurrence_and_polynomial_bounds.independent_elements_vanishing_transcendence_valuation_bounds) (h_lv_zero : bounded_height_statement) (hH : main_statement_field_generation) (hD : main_statement_finite_dimensional) (h_jet_ext_local : valuation_transfer_algebraically_closed) (h_val_galois_bound : valuation_bound_under_galois) (w_reduction_descent : reduction_valuation_descent)
    (h_height_valuation : height_inequality_with_valuation_constraints) (hP : bounded_prime_gap_conjecture) (g M m n : ℕ) (lv : growth_parameters g M) (R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀) (l_nonneg : approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (t : adic_completion_fundamentals g M) (τ τ' : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integral_closure_with_rationals T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : indexed_function g ℤ)
    (v' : ℕ → indexed_function g ℤ) (𝒬 : Finset ℕ), enriched_data I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → universal_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') O t) →
    choice_admissibility τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, h_lv_zero⟩ := h_lv_zero g M m n lv R₀ hR l_nonneg hm₀ hn₀
  obtain ⟨matrix_divisibility_implies_subspace_preservation, b₃, hH⟩ := hH g M m n lv.1 (good_parameters_imply_positive_M lv) R₀ hR l_nonneg.1.g_le_b l_nonneg.1.le.1 hm₀ hn₀
  obtain ⟨four_element_fin_vector, b₄, hD⟩ := hD g M m n lv R₀ hR l_nonneg hm₀ hn₀
  obtain ⟨shifted_cl_index, h_b3_prop, h_mul_le_10⟩ := h_mul_le_10 n R₀ hR hn₀
  obtain ⟨main_result_104, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, h_b6, hc⟩ := auxiliary_bound_existence n c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector shifted_cl_index main_result_104 _ (hR.E 20) (approximation_growth_bounds.T_lower_bound_via_x 20 hn₀) b₂ (approximation_growth_bounds.up b₃) (approximation_growth_bounds.up b₄) (approximation_growth_bounds.up h_b3_prop) (approximation_growth_bounds.up b₆)
  rw [approximation_growth_bounds.E_add_cancel] at h_b6
  refine ⟨c, h_b6, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd morphism_evaluation_at_points hz matrix_det_norm_lower_bound hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ h_b3_prop b₆ h_b6
  have valuation_shifted_count := hd.two
  have norm_inv_two_complex_le_one : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X valuation_shifted_count 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_lv_zero L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (exponential_growth_bound_height_bound_thue_siegel n c2 X) hd (norm_inv_two_complex_le_one.trans morphism_evaluation_at_points) matrix_det_norm_lower_bound hpr hN₀ with
    h | ⟨J, sc_reaches_class, left_kernel_of_one_minus_eps, matrix_j_def, h_class_reach, h_sc_reaches, hl⟩
  · exact .inl (monotone_in_Y_bound h (by exact_mod_cast norm_inv_two_complex_le_one))
  right
  obtain ⟨l, lp, x0_2, box_nat, s_eq_lam⟩ := hP (threshold_bound_height_bound_thue_siegel n c2 X) sc_reaches_class (valuation_shifted_count.trans (Nat.le_add_left _ _)) h_class_reach
    (h_sc_reaches.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have doubly_stoch_matrix_field : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) x0_2
  obtain ⟨G, eval2_vanishing_specialized, O, hd', ok, hto, sep, fiber_over_set, hex, hB⟩ := hl l lp s_eq_lam
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) x0_2)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ eval2_vanishing_specialized N l G hd'.mod valuation_shifted_count odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ eval2_vanishing_specialized N l G hd'.mod valuation_shifted_count lp.pos ok
  have hF := hc X valuation_shifted_count l _ box_nat hN
  have theta_nonvanishing_bound : 0 < Module.finrank (kernel_sub T) (G.K T ξ) := Module.finrank_pos
  have trivial_type_class : 0 < (X + l) ^ matrix_divisibility_implies_subspace_preservation := pow_pos (by omega) _
  have exists_bounded_array : X ^ matrix_divisibility_implies_subspace_preservation ≤ (X + l) ^ matrix_divisibility_implies_subspace_preservation := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, combined_map_first_component, hψ, h_combined_map⟩ := h_mul_le_10 L T hd'.mod.basis κ x ((X + l) ^ matrix_divisibility_implies_subspace_preservation) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono exists_bounded_array (pow_le_pow_right₀ one_le_two exists_bounded_array)) left_kernel_of_one_minus_eps matrix_j_def sep fiber_over_set sat
    (product_power_inequality_height_bound_thue_siegel theta_nonvanishing_bound trivial_type_class hBc)
  have total_coeff_degree : linear_recurrence_and_polynomial_bounds.degree_2 T (ψ : L) ≤ Module.finrank (kernel_sub T) (G.K T ξ) := defect_le_self_pairing _ ψ
  generalize Module.finrank (kernel_sub T) (G.K T ξ) = N₁ at hF theta_nonvanishing_bound hψ h_combined_map total_coeff_degree
  generalize (X + l) ^ matrix_divisibility_implies_subspace_preservation = W at hF trivial_type_class hψ h_combined_map
  have scaled_product_param : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : N₁ * W * rel_n_e_definable n X = X * ((n + 3) * (N₁ * W)) * X := by unfold rel_n_e_definable; ring
  rw [scaled_product_param] at hψ
  change lattice_reindexing_linear_maps T (ψ : L) _ (2 ^ lift_to_zmod_p_pow n shifted_cl_index X W N₁) at hψ
  rw [derivation_mul_valuation_bound_valuation_quadratic_form_bounds] at h_combined_map
  unfold main_upper_bound_expression at hF
  have norm_quotient_bound : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_combined_map norm_quotient_bound
  generalize lift_to_zmod_p_pow n shifted_cl_index X W N₁ = E at hF hψ
  have x0 : val eval2_vanishing_specialized (ψ : L) ≠ 0 := fun e => combined_map_first_component (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval2_vanishing_specialized ψ D E N₁ Z hd'.mod.indep hψ total_coeff_degree (by omega) (by omega) e))
  have symmetry_condition : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w_reduction_descent m _ L _ X Z T ξ eval2_vanishing_specialized N ψ D _ hd'.mod symmetry_condition hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_height_valuation k (Fin m) y (y I.z) (val eval2_vanishing_specialized ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le symmetry_condition (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, transform_neg_I_smul_composition⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, weight_value_nonzero_at, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (valuation_lt_one_comap_iff _ O' _).1 wp
      have h_not_dvd_2 : ¬ p ∣ N := fun h => transform_neg_I_smul_composition (h.mul_right _)
      have infinite_place_nat_eq_id := valuation_nat_eq_one_when_coprime O' vp pp h_not_dvd_2
      have valuation_two_n : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuation_nat_eq_one_when_coprime O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_not_dvd_2
        simpa using this
      have hM' := hM O' rfl l lp doubly_stoch_matrix_field (by rintro rfl; exact transform_neg_I_smul_composition (Dvd.intro_left _ rfl))
      refine h_val_galois_bound m n L _ X Z T ξ eval2_vanishing_specialized N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 fiber_over_set infinite_place_nat_eq_id weight_value_nonzero_at fun σ h1 h2 => ?_
      exact h_combined_map _ (hB σ h1 (h_jet_ext_local g M m n lv L I c₀ t τ τ' _ X Z T ξ eval2_vanishing_specialized N l G v (v' l) O' (prime_subgroup O σ) hd' lp odd ok hto
        hz' valuation_two_n weight_value_nonzero_at hM' (over_invariant_under_field_equiv fiber_over_set σ) ((valuation_lt_one_comap_iff _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have sum_type_cardinality_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have nonvanishing_log_representation : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) sum_type_cardinality_bound
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := real_linear_bound (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) norm_quotient_bound)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_weighted_monotone (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have main_theorem_chain_2_main_implication_chains := log_le_pow_bound (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have main_theorem_chain_3_main_implication_chains : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem main_theorem_13_hypotheses : linear_recurrence_and_polynomial_bounds.nonvanishing_or_extension_property_transcendence_valuation_bounds → linear_recurrence_and_polynomial_bounds.valuation_subring_bound_transcendence_valuation_bounds → linear_recurrence_and_polynomial_bounds.independent_elements_vanishing_transcendence_valuation_bounds → is_relation_transfer_bounded → bounded_height_statement → main_statement_field_generation → main_statement_finite_dimensional → valuation_transfer_algebraically_closed → valuation_bound_under_galois → reduction_valuation_descent → height_inequality_with_valuation_constraints → bounded_prime_gap_conjecture → height_bound_over_number_field_number_theoretic_transfer := by
  intro h2 h_mul_le_10 hST h_filter_cond_2 h_lv_zero hH hD h_jet_ext_local h_val_galois_bound w_reduction_descent h_height_valuation hP g M m lv R₀ hR₀ l_nonneg hm₀
  choose cn ball_norm_equivalence derivation_valuation_transfer_from_hypotheses using fun n => main_height_bound_height_bound_thue_siegel h_mul_le_10 hST h_lv_zero hH hD h_jet_ext_local h_val_galois_bound w_reduction_descent h_height_valuation hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (l_nonneg.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := h_filter_cond_2 g M m R₀ hR₀ l_nonneg.1.g_le_b l_nonneg.1.le.2 hm₀
  obtain ⟨C, b₂, spectrum_map_comp_4, hC⟩ : ∃ C, C ≤ approximation_growth_bounds.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, approximation_growth_bounds.up b₁,
    fun n hn => by have := ball_norm_equivalence n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (approximation_growth_bounds.T_lower_bound_via_x 21 hm₀) b₂
  rw [approximation_growth_bounds.E_add_cancel] at b₃
  refine ⟨C' * (C + 1), (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 29) b₂)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 29) b₃)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz matrix_det_norm_lower_bound hpr lie_adjoint_and_bilinear_forms hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ ball_norm_equivalence
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) lie_adjoint_and_bilinear_forms with ⟨G, Q, germ_at_zero, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, compose_polynomial_with_arg, adjoint_kernel_and_exponential_coordinate_bounds, mod, log_height_division_bound⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have ideal_dimension_formula : 0 < G.natAbs := Int.natAbs_pos.2 germ_at_zero
    have s1 := sum_log_weighted_monotone 𝒬 ideal_dimension_formula fun p hp => by
      obtain ⟨pp, -, w, wp, weight_value_nonzero_at, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_nat_eq_one_when_coprime w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (linear_recurrence_and_polynomial_bounds.aeval_in_over_ring w weight_value_nonzero_at Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_pow_bound (a := P ^ C') ideal_dimension_formula (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have main_theorem_chain_2_main_implication_chains : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have valuation_shifted_count : 2 ≤ X := lie_adjoint_and_bilinear_forms.trans compose_polynomial_with_arg
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left adjoint_kernel_and_exponential_coordinate_bounds _)
    exact_mod_cast this
  rcases derivation_valuation_transfer_from_hypotheses n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨valuation_shifted_count, mod, log_height_division_bound, hat, hR _ L _ X _ T ξ ev N' I t mod valuation_shifted_count (up _ spectrum_map_comp_4) (is_predicate_monotone_in_X (algebraMap k ℂ) his compose_polynomial_with_arg)⟩
    (up _ (hC n nm)) hz matrix_det_norm_lower_bound hpr (hk.trans compose_polynomial_with_arg) (hN.trans (Nat.pow_le_pow_right two_pos compose_polynomial_with_arg)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, weight_value_nonzero_at, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, weight_value_nonzero_at, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt compose_polynomial_with_arg hl)⟩) with h | h
  · exact .inl (monotone_in_Y_bound h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 compose_polynomial_with_arg)) top))
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex NumberField IsDedekindDomain
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem interpolation_vector_existence (g M : ℕ) : ∃ (m : ℕ) (I : index_data_structure g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : extended_index_type_sieve_bilinear_intersection_axioms g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (extended_index_type_sieve_bilinear_intersection_axioms g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem height_bound_with_height_parameter (hC : height_bound_over_number_field_number_theoretic_transfer) (hH : height_ratio_and_field_map_bounds) (g M m : ℕ) (lv : growth_parameters g M) (R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀)
    (l_nonneg : approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 31 R₀ ∧ ∀ (I : index_data_structure g M m) (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (t : adic_completion_fundamentals g M)
    (τ τ' : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (v' : ℕ → indexed_function g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → tale_point_data I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → universal_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (unit_is_type_fn l c₀ τ) (unit_is_type_fn l c₀ τ') O t) →
    choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR l_nonneg hm₀
  obtain ⟨c', e₁, hc⟩ := approximation_growth_bounds.polynomial_growth.ex <| ((((((approximation_growth_bounds.polynomial_growth.const (m * (4 ^ g + 4))).mul ((approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow 2).mul approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth)).add (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow 2)).add approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth).add
    (approximation_growth_bounds.polynomial_growth.const (M + 2 * g))).pow c).add ((approximation_growth_bounds.polynomial_growth.const (m * 2)).mul (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.pow 2))
  refine ⟨c', (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 30) b₁)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 30 hm₀)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 30 l_nonneg.1.g_le_b)
    have card_le_two_pow_threshold := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 30 l_nonneg.1.le.1)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible exact card_le_two_pow_threshold _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz matrix_det_norm_lower_bound hpr lie_adjoint_and_bilinear_forms hk hN hy hQ => ?_⟩
  have hc := hc P lie_adjoint_and_bilinear_forms
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (is_predicate_monotone_in_X (RingHom.id k) his PQ) hz matrix_det_norm_lower_bound hpr (lie_adjoint_and_bilinear_forms.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, weight_value_nonzero_at, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, weight_value_nonzero_at, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (monotone_in_Y_bound h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have product_manifold_block_decomposition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left product_manifold_block_decomposition n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex NumberField
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
variable {g M : ℕ}
theorem height_bound_linear_form (hC : height_bound_over_number_field_number_theoretic_transfer) (hH : height_ratio_and_field_map_bounds) (h1 : algebraic_independence_valuation_existence) (left_kernel_of_one_minus_eps : existence_of_theta_decomposition) (valuation_subring_integral : spec_condition_a) (lv : growth_parameters g M) (R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀)
    (l_nonneg : approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 32 R₀ ∧ ∀ (τ : valuation_ring_structure g) (k : field_structure_def)
    [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (u : extended_index_type_sieve_bilinear_intersection_axioms g M → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (T : Finset (extended_index_type_sieve_bilinear_intersection_axioms g M))
    (φ : k →+* ℂ) (c₁ : extended_index_type_sieve_bilinear_intersection_axioms g M) (𝒬 : Finset ℕ) (H : ℝ), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = boltzmann_factor M c₀ τ c) → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, good_pair_condition_algebraic_independence_heights_3 k u T φ c₁ p) →
    choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := interpolation_vector_existence g M
  obtain ⟨c, b₁, hw⟩ := height_bound_with_height_parameter hC hH g M m lv _ (hR.E 1) (l_nonneg.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R₀)) (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 l_nonneg.1.le.2)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done))
  rw [approximation_growth_bounds.E_add_cancel] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H opaque_X_property_from_group_data n0 hu matrix_det_norm_lower_bound hpr lie_adjoint_and_bilinear_forms hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := good_parameters_imply_positive_M lv
  obtain ⟨term_one_x, four_vector_interleave⟩ := exp_one_over_8M2_pow_identity M0
  have h_cubic_analytic_bound : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, kernel_nonzero, h_weight_cond, h_kernel_2, O₁, σ₁, term_jrmvjm, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_automorphism_fix := automorphism_fixes_root_of_unity_height_bound_thue_siegel in₁ (valuation_nat_eq_one_when_coprime O₁ term_jrmvjm h_weight_cond fun h => ((Nat.Prime.dvd_mul h_weight_cond).1 h).elim
    (fun h => h_kernel_2 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_kernel_2 (h_weight_cond.dvd_of_dvd_pow h)) term_one_x
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (valuation_subring_integral g M M0 lv.2.2.1).1 σ₁ (by rw [← four_vector_interleave, map_pow, h_automorphism_fix]) τ opaque_X_property_from_group_data.1
  have hs' : ∀ c, rational_theta_series M τ' c = s * σ₁ (rational_theta_series M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = boltzmann_factor M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, boltzmann_factor, boltzmann_factor, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := number_field_embedding_pair_extension k φ
  obtain ⟨y, yz, h_cubic_result, diophantine_soln, h_cubic_bound_5, h_eventual_log_bound, h_obtained_4, diophantine_bound, -, cubic_diophantine_bound_for_helper_fn⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, opaque_X_property_from_group_data.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => kernel_nonzero (by rw [← hι, ← hι', e])
  have hat : tale_point_data I c₀ τ τ' fun i => y i :=
    ⟨opaque_X_property_from_group_data.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_cubic_result, hι],
      fun c => ⟨by simp only [h_eventual_log_bound, hι, hu], by simp only [h_obtained_4, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [diophantine_soln, h_eventual_log_bound]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_cubic_bound_5, h_obtained_4]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, h_eventual_log_bound, h_obtained_4]
    · rw [yz, h_eventual_log_bound, h_obtained_4, diophantine_bound, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (is_predicate_monotone_in_X (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) matrix_det_norm_lower_bound hpr
  have vec_val_pair : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul vec_val_pair (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have sum_type_cardinality_bound : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) sum_type_cardinality_bound
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have field_extension_valuation_closure : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have existence_of_t_and_pi : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have ev_negation_identity : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_periodic_root : ι ⟨_, opaque_X_property_from_group_data.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext term_one_x
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) matrix_det_norm_lower_bound hpr lie_adjoint_and_bilinear_forms
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (cubic_diophantine_bound_for_helper_fn (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [root_of_unity_log_height_zero h_cubic_analytic_bound h_periodic_root]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, log_height_quotient_subadditivity (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, main_result_assembly_transcendence_basis_assembly, hφ, un, mem, max_valuation⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact main_result_assembly_transcendence_basis_assembly _ (hι _ ▸ alg (ι (u c))) (mem c)
  have half_rank : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have representation_data_extension : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have weight_value_nonzero_at : ∀ i, (y i : ℂ) ∈ O := by
    refine cubic_diophantine_bound_for_helper_fn (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using half_rank c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (root_of_unity_valuation_one_height_bound_thue_siegel O h_cubic_analytic_bound term_one_x).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one representation_data_extension]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (half_rank c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (max_valuation c) zero_le
  refine ⟨pp, prime_not_dividing_M_implies_odd lv pM, O.comap (algebraMap k' ℂ), (valuation_lt_one_comap_iff _ O _).2 (by simpa using vp), weight_value_nonzero_at,
    (valuation_lt_one_comap_iff _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_sigma_mem, hσ'⟩ := left_kernel_of_one_minus_eps k' O O' σ e.symm main_result_assembly_transcendence_basis_assembly
  have h_valuation_lt_one_2 : O'.valuation (p : ℂ) < 1 := by
    have := (valuation_lt_one_comap_iff (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, valuation_lt_one_comap_iff] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_of_M_times_prime pp lp pM hl h_valuation_lt_one_2) (fun i => ?_) h_sigma_mem fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := weight_value_nonzero_at i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [h_eventual_log_bound, h_obtained_4, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem height_bound_with_exponents (hC : height_bound_over_number_field_number_theoretic_transfer) (hH : height_ratio_and_field_map_bounds) (h2 : minimal_valuation_divisibility) (lv : growth_parameters g M) (R₀ : ℕ) (hR : approximation_growth_bounds.growth_param_conditions R₀)
    (l_nonneg : approximation_growth_bounds.full_hypothesis_bundle_approximation_growth_bounds g M R₀) : ∃ c : ℕ, c ≤ approximation_growth_bounds.E 32 R₀ ∧ ∀ (τ : valuation_ring_structure g) (k : field_structure_def)
    [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M) (u : extended_index_type_sieve_bilinear_intersection_axioms g M → k) (𝔥 : Lie g) (N P : ℕ) (v : indexed_function g ℤ) (a : extended_index_type_sieve_bilinear_intersection_axioms g M → ℕ)
    (c₁ : extended_index_type_sieve_bilinear_intersection_axioms g M) (𝒬 : Finset ℕ) (H : ℝ), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = boltzmann_factor M c₀ τ c) → lie_ideal_commutator_condition 𝔥 τ → projection_structure_step_filtration_projection 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, covering_set_property T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, galois_root_adjoin k u a c₁ p) → choice_admissibility τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := interpolation_vector_existence g M
  obtain ⟨c, b₁, hw⟩ := height_bound_with_height_parameter hC hH g M m lv _ (hR.E 1) (l_nonneg.mono (approximation_growth_bounds.E_geq_R_monotone_lower_bound 1 R₀)) (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 0 l_nonneg.1.le.2)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done))
  rw [approximation_growth_bounds.E_add_cancel] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H opaque_X_property_from_group_data n0 hu matrix_det_norm_lower_bound hpr lie_adjoint_and_bilinear_forms hk hN H0 hh ⟨T, hT, spec_condition_a⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := good_parameters_imply_positive_M lv
  obtain ⟨term_one_x, -⟩ := exp_one_over_8M2_pow_identity M0
  have h_cubic_analytic_bound : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_cubic_result, -, -, h_eventual_log_bound, h_obtained_4, diophantine_bound, h_cubic_bound, cubic_diophantine_bound_for_helper_fn⟩ := hI k (u c₁) ⟨_, opaque_X_property_from_group_data.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : tale_point_data I c₀ τ τ fun i => y i :=
    ⟨opaque_X_property_from_group_data.1, opaque_X_property_from_group_data.1, n0, n0, by simp only [h_cubic_result], fun c => ⟨by simp only [h_eventual_log_bound, hu], by simp only [h_obtained_4, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, h_eventual_log_bound], fun c => by rw [h_eventual_log_bound, h_obtained_4], fun c hc => by simpa [h_eventual_log_bound] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using spec_condition_a c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [h_eventual_log_bound, yz, diophantine_bound, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [diophantine_bound, h_cubic_bound]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have poly_q : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have field_extension_valuation_closure : H ≤ P * H := le_mul_of_one_le_left H0 poly_q
  have existence_of_t_and_pi : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have ev_negation_identity : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_periodic_root : (⟨_, opaque_X_property_from_group_data.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext term_one_x
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) matrix_det_norm_lower_bound hpr lie_adjoint_and_bilinear_forms
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (cubic_diophantine_bound_for_helper_fn (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [root_of_unity_log_height_zero h_cubic_analytic_bound h_periodic_root]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, log_height_quotient_subadditivity (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, log_height_quotient_subadditivity (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, pi_ne_zero_3, h_valuation_lt_one, max_valuation, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_valuation_lt_one.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 pi_ne_zero_3))
  refine ⟨pp, prime_not_dividing_M_implies_odd lv pM, w, vp, cubic_diophantine_bound_for_helper_fn (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (root_of_unity_valuation_one_height_bound_thue_siegel w h_cubic_analytic_bound h_periodic_root).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_valuation_lt_one a0.ne', fun O e l lp Pl main_construction_height_bound_dynamical_systems hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π opaque_X_property_from_group_data n0 matrix_det_norm_lower_bound hpr lp main_construction_height_bound_dynamical_systems
    (valuation_of_M_times_prime pp lp pM hl (by simpa using (valuation_lt_one_comap_iff _ O _).1 vp)) π.2 (fun e => pi_ne_zero_3 (Subtype.ext e))
    ((valuation_lt_one_comap_iff _ O _).1 h_valuation_lt_one) (fun x hx h => (valuation_le_comap_iff _ O ⟨x, hx⟩ π).1 (max_valuation _ ((valuation_lt_one_comap_iff _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((valuation_le_comap_iff _ O _ _).1 e1.le) ((valuation_le_comap_iff _ O _ _).1 e1.ge)
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
open Matrix Complex NumberField
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
variable {g M : ℕ}
theorem main_theorem_10_hypotheses : height_bound_over_number_field_number_theoretic_transfer → algebraic_independence_valuation_existence → minimal_valuation_divisibility → existence_of_theta_decomposition → omitted_set_continuity → height_ratio_and_field_map_bounds → spec_condition_a → gram_matrix_determinant → transcendence_basis_derivation_transfer → main_bessel_function_bound := by
  intro hC h1 h2 left_kernel_of_one_minus_eps hB hH hT h5 _ g M lv R₀ hR l_nonneg
  classical
  obtain ⟨c1, b₁, thue_siegel_alternative_with_bad_reduction⟩ := height_bound_linear_form hC hH h1 left_kernel_of_one_minus_eps hT lv R₀ hR l_nonneg
  obtain ⟨c2, b₂, thue_siegel_alternative_with_valuation_exponents⟩ := height_bound_with_exponents hC hH h2 lv R₀ hR l_nonneg
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using l_nonneg.1.le.2
  have analytic_apply_shift : approximation_growth_bounds.polynomial_growth _ (bound_q_P q) := (((approximation_growth_bounds.polynomial_growth.const 3).mul approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth).mul (approximation_growth_bounds.polynomial_growth.const _)).add (approximation_growth_bounds.polynomial_growth.const 1)
  have transform_neg_I_smul_composition : approximation_growth_bounds.polynomial_growth _ (exponent_q_P q) := ((approximation_growth_bounds.polynomial_growth.const q).mul ((approximation_growth_bounds.polynomial_growth.const _).mul (approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth.mul (approximation_growth_bounds.polynomial_growth.const q)))).add
    ((approximation_growth_bounds.polynomial_growth.const q).mul ((analytic_apply_shift.pow q).mul (approximation_growth_bounds.polynomial_growth.const q)))
  have analytic_shift : approximation_growth_bounds.polynomial_growth _ (seq_E2_toM q) := ((((approximation_growth_bounds.polynomial_growth.const 3).mul approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth).mul transform_neg_I_smul_composition).add analytic_apply_shift).add approximation_growth_bounds.polynomial_growth.identity_is_polynomial_growth
  obtain ⟨c, e₁, hc⟩ := approximation_growth_bounds.polynomial_growth.ex <| (transform_neg_I_smul_composition.add (approximation_growth_bounds.polynomial_growth.const 1)).mul (analytic_shift.pow (c1 + c2))
  refine ⟨c, (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 32) b₁)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 32) b₂)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 32 b₃)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 opaque_X_property_from_group_data n0 hy matrix_det_norm_lower_bound hden lie_adjoint_and_bilinear_forms e_two_arg_function AP hk hN hQ => or_iff_not_imp_left.2 fun compact_support_fderiv_norm => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (strong_implies_weak_condition matrix_det_norm_lower_bound.1)).2.2.2.1 N).1 hden
  have hc' : ((exponent_q_P q P : ℝ) + 1) * (seq_E2_toM q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P lie_adjoint_and_bilinear_forms
  have PQ : P ≤ seq_E2_toM q P := Nat.le_add_left _ _
  have integral_closure_with_rationals : bound_q_P q P ≤ seq_E2_toM q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have product_manifold_block_decomposition : (1 : ℝ) ≤ seq_E2_toM q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < bound_q_P q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have trivial_type_class : (0 : ℝ) ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (seq_E2_toM q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ exponent_q_P q P * (seq_E2_toM q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (seq_E2_toM q P : ℝ) ^ c1 ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ product_manifold_block_decomposition (Nat.le_add_right _ _)
  have t2 : (seq_E2_toM q P : ℝ) ^ c2 ≤ (seq_E2_toM q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ product_manifold_block_decomposition (Nat.le_add_left _ _)
  have implies_real_condition : ∀ c, y c ≠ 0 ↔ rational_theta_series M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, boltzmann_factor, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = boltzmann_factor M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, boltzmann_factor, boltzmann_factor, boltzmann_factor, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, spec_condition_a⟩ : ∃ T₀, covering_set_property T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_tower_exists⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.chi_extended τ opaque_X_property_from_group_data.1
    exact ⟨T, (h_tower_exists T).1 hT, fun c hc => (implies_real_condition c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := exp_linear_map (ι := (extended_index_type_sieve_bilinear_intersection_axioms g M × Finset (extended_index_type_sieve_bilinear_intersection_axioms g M) × (k →+* ℂ) × extended_index_type_sieve_bilinear_intersection_axioms g M) ⊕
      (extended_index_type_sieve_bilinear_intersection_axioms g M × (extended_index_type_sieve_bilinear_intersection_axioms g M → Fin (bound_q_P q P)) × extended_index_type_sieve_bilinear_intersection_axioms g M) ⊕ extended_index_type_sieve_bilinear_intersection_axioms g M × extended_index_type_sieve_bilinear_intersection_axioms g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ good_pair_condition_algebraic_independence_heights_3 k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ galois_root_adjoin k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => hilbert_irreducibility_degree3 k (y i.2 / y i.1) (bound_q_P q P) p))
    (Sum.elim (fun _ => Height.logHeight y / seq_E2_toM q P + (seq_E2_toM q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / seq_E2_toM q P + (seq_E2_toM q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / bound_q_P q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, main_result_assembly_transcendence_basis_assembly, c₂, mv⟩ := hQ p hp
      obtain ⟨c', residual_vector, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := main_dichotomy_height_bound_thue_siegel (good_parameters_imply_positive_M lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ spec_condition_a _ p A1 pp pM O σ vp main_result_assembly_transcendence_basis_assembly c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), residual_vector, h⟩, ⟨.inr (.inl (c', a, c₁)), residual_vector, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((thue_siegel_alternative_with_bad_reduction τ k c' _ 𝔥 N (seq_E2_toM q P) v T φ c₁ s _ opaque_X_property_from_group_data ((implies_real_condition c').1 (hs p hp).1) (yr c') matrix_det_norm_lower_bound hpr (lie_adjoint_and_bilinear_forms.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => compact_support_fderiv_norm (monotone_in_Y_bound h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((thue_siegel_alternative_with_valuation_exponents τ k c' _ 𝔥 N (seq_E2_toM q P) v (fun c => a c) c₁ s _ opaque_X_property_from_group_data ((implies_real_condition c').1 (hs p hp).1) (yr c') matrix_det_norm_lower_bound hpr
          (lie_adjoint_and_bilinear_forms.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (spec_condition_a c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans integral_closure_with_rationals) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => compact_support_fderiv_norm (monotone_in_Y_bound h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (bound_q_P q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have box_power : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (bound_q_P q P ^ q * q) : ℕ) : ℝ) ≤ exponent_q_P q P :=
    Nat.cast_le.2 (by unfold exponent_q_P; gcongr)
  have box_scalar_multiple := mul_le_mul_of_nonneg_right box_power (add_nonneg (div_nonneg h0 (zero_le_one.trans product_manifold_block_decomposition)) trivial_type_class)
  have card_le_two_pow_threshold := inequality_n_times_h_over_Q (n := exponent_q_P q P) h0 P0 (zero_lt_one.trans_le product_manifold_block_decomposition)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have complex_expression_le_bound := inequality_n_times_h_over_Q (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have bound_le_two_pow_threshold : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 e_two_arg_function) (Nat.cast_le.2 AP)
  have poly_struct_invariance := div_nonneg h0 P0.le
  linarith
end matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel
end

section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def closure_under_ops_analytic_closure_operations bounded_growth_embeddings)
theorem final_conclusion_6_hypotheses : discriminant_log_bound_conjecture → ramified_prime_nontrivial_automorphism → main_bessel_function_bound → bilinear_form_shift_operator.uniform_scaling_bound → field_descent_valuation → approximation_growth_bounds.alternative_bound_from_bundle := by
  intro hD h_extra_48 h_bound_69 hF hL g M R₀ lv l_nonneg
  have hR := l_nonneg.1.sigma_tendsto_at_top
  have M0 := l_nonneg.1.to_nat_primrec
  have div_sixteen := lv.1
  have hQ := lv.2.1
  obtain ⟨e_two_arg_function, B, A_j_is_valid_bound, le_power_sum_bound, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : valuation_ring_structure g) (k : field_structure_def) [NumberField k] (c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M)
      (y : extended_index_type_sieve_bilinear_intersection_axioms g M → k), closure_under_ops_analytic_closure_operations M k τ → rational_theta_series M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = boltzmann_factor M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, l_nonneg.1.sz⟩
  obtain ⟨continuous_sum_fderiv_complex_part_sq, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, h_bound_69⟩ := h_bound_69 g M lv R₀ hR l_nonneg
  obtain ⟨C, e₁, hC⟩ := approximation_growth_bounds.sum_log_rational_integer_places M
  refine approximation_growth_bounds.alternative_bound_or_subalgebra.mono (c := 2 * ((e_two_arg_function + 2 + (B + continuous_sum_fderiv_complex_part_sq)) * (c + C + 2))) (fun τ k N opaque_X_property_from_group_data ⟨𝔥, matrix_det_norm_lower_bound, hden⟩ => ?_) (by
    have index_three := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 34 A_j_is_valid_bound)
    have box_power := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 34 le_power_sum_bound)
    have box_scalar_multiple := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 34) b₁)
    have card_le_two_pow_threshold := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.up (k := 34) b₂)
    have complex_expression_le_bound := fun j => approximation_growth_bounds.Le.le_of_le_R (j := j) (approximation_growth_bounds.T_lower_bound_via_x 34 l_nonneg.1.le.1)
    refine approximation_growth_bounds.up (approximation_growth_bounds.hensel_derivative_val_one_factorization (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact index_three _
      | with_reducible exact box_power _
      | with_reducible exact box_scalar_multiple _
      | with_reducible exact card_le_two_pow_threshold _
      | with_reducible exact complex_expression_le_bound _
      | with_reducible apply approximation_growth_bounds.Le.add
      | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.pow
      | with_reducible apply approximation_growth_bounds.Le.le_factorial
      | with_reducible apply approximation_growth_bounds.Le.max
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.ceil_2
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.bounded_of_le
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.add
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.mul
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.pow
      | with_reducible apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.max
      | with_reducible apply approximation_growth_bounds.Le.le_step_two_product_cardinality
      | with_reducible apply approximation_growth_bounds.Le.le_step_three_product_cardinality
      | (apply approximation_growth_bounds.Le.le_of_le_x; decide)
      | (apply approximation_growth_bounds.bounded_by_approximation_growth_bounds.le_of_le_x; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.chi_extended τ opaque_X_property_from_group_data.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : rational_theta_series M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : field_structure_def := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (boltzmann_factor M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [opaque_X_property_from_group_data.2.2.1, opaque_X_property_from_group_data.2.2.2 _ _])
  haveI := opaque_X_property_from_group_data.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have det_bound_complex : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have monomial_product_foundations : ∀ i, boltzmann_factor M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have h_analytic_closure : closure_under_ops_analytic_closure_operations M k₀ τ := ⟨opaque_X_property_from_group_data.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : boltzmann_factor M c' τ i = boltzmann_factor M c₀ τ i / boltzmann_factor M c₀ τ c' := by
      simp only [boltzmann_factor]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (monomial_product_foundations _) (monomial_product_foundations _)⟩
  set y : extended_index_type_sieve_bilinear_intersection_axioms g M → k₀ := fun i => ⟨_, monomial_product_foundations i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have height_bound_implications : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have prod_map_scalar_id : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans det_bound_complex
  have tau_le_W : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have matrix_determinant_diophantine_approximation : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have h_w_le_n : W ≤ n := Nat.le_ceil W
  have n_le_w_sq : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have real_combined_power_bound : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have eval_composed_with_w_nonzero : d ≤ n := det_bound_complex.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (e_two_arg_function + 2 + (B + continuous_sum_fderiv_complex_part_sq)) with hP
  have prime_count_in_interval : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have lie_adjoint_and_bilinear_forms : 2 * n ≤ P := by nlinarith
  have AP : 2 * (e_two_arg_function + 1) * (d ^ B * d ^ continuous_sum_fderiv_complex_part_sq) ≤ P := by
    rw [hP, pow_add n (e_two_arg_function + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left eval_composed_with_w_nonzero _)
    have := Nat.lt_two_pow_self (n := e_two_arg_function + 1)
    calc 2 * (e_two_arg_function + 1) ≤ 2 ^ (e_two_arg_function + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left real_combined_power_bound _
  have integral_valuation_subring_2 : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) lie_adjoint_and_bilinear_forms)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have gamma_matrix_symplectic_identities : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((e_two_arg_function + 2 + (B + continuous_sum_fderiv_complex_part_sq)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) n_le_w_sq _
  classical
  rcases h_bound_69 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) h_analytic_closure n0
    (fun _ => rfl) matrix_det_norm_lower_bound hden (by omega) (by positivity) AP (by omega) integral_valuation_subring_2 (fun p hp => by
      obtain ⟨hp, h_mem_filter_snd⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, kernel_nonzero⟩ := h_extra_48 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, h_mem_filter_snd, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have integer_matrix_to_complex : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 h_mem_filter_snd
      have secondary_classification_result : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (integer_matrix_to_complex.coprime_dvd_right (Dvd.dvd.trans (by norm_num) div_sixteen)) (integer_matrix_to_complex.pow_right 2)
      have hz := hI.holds_operator_norm_indicator_properties (valuation_of_coprime_is_unit O hO secondary_classification_result) (exp_inv_pow_is_one (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine kernel_nonzero (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, kernel_nonzero, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, kernel_nonzero, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have section_inr_sum_embedding : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y h_analytic_closure n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := height_bound_via_parameters_number_theoretic_transfer (Height.logHeight_nonneg y) (Nat.cast_nonneg e_two_arg_function) (one_le_pow₀ section_inr_sum_embedding) (one_le_pow₀ section_inr_sum_embedding)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (e_two_arg_function + 1) * (d ^ B * d ^ continuous_sum_fderiv_complex_part_sq) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have box_power : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have box_scalar_multiple : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have index_three : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have residual_vector : y ≠ 0 := fun e => by
      have := congrArg (fun f : extended_index_type_sieve_bilinear_intersection_axioms g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, boltzmann_factor, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y residual_vector
    refine ⟨by positivity, s / rational_theta_series M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / rational_theta_series M τ c₀ * rational_theta_series M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, boltzmann_factor, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end matrix_quadratic_form_bounds.number_theoretic_transfer
end
