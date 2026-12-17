import Proofs.field_adjoin_transfer
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym product_formula_admissible approximation_structure_probabilistic_independence_bounds good_set_conditions upper_half_plane_abc_analytic_foundation fiber_action_on_point extend_action)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 cone_data_transcendence_cone_existence separates_points_by_algebra_maps truncation_cone_approximation lattice_reindexing_linear_maps T_structure)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : field_data g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def place_type_measure_minkowski_constructions (O : ValuationSubring L) (ι : G.K T ξ →ₐ[kernel_sub T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem comap_valuation_transfer (hP : not_implies_x) (I : index_data_structure g M m) (O : ValuationSubring L) (σ : L ≃ₐ[kernel_sub T] L) (l : ℕ) (v v' : indexed_function g ℤ)
    (t : adic_completion_fundamentals g M) : ((place_type_measure_minkowski_constructions G T ξ O (project_x _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (combined_approximation_property_number_theoretic_transfer (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (place_type_measure_minkowski_constructions G T ξ O (project_x _ σ)) ↔ combined_approximation_property_number_theoretic_transfer (ξ I.ζ) G.U G.U' (prime_subgroup O σ)) ∧
    (matroid_structure_entropy_decomposition_determinant_2 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (place_type_measure_minkowski_constructions G T ξ O (project_x _ σ)) t ↔
      matroid_structure_entropy_decomposition_determinant_2 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (prime_subgroup O σ) t) :=
  ⟨(hP g M _ _ (project_x (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (prime_subgroup O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem comap_valuation_transfer_with_j (hP : not_implies_x) (I : index_data_structure g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[kernel_sub T] L} {l : ℕ} {c₀ : extended_index_type_sieve_bilinear_intersection_axioms g M}
    {p : spectral_decomposition_core g n m} (h : compatible_embedding_predicate G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : indexed_function g ℤ) (t : adic_completion_fundamentals g M) :
    ((place_type_measure_minkowski_constructions G T ξ (O.comap G.j) (project_x _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (combined_approximation_property_number_theoretic_transfer (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (place_type_measure_minkowski_constructions G T ξ (O.comap G.j) (project_x _ σ)) ↔
      combined_approximation_property_number_theoretic_transfer (p.2.2 I.ζ) (unit_is_type_fn l c₀ (analytic_one p.2)) (unit_is_type_fn l c₀ (two_nat_definable p.2)) O) ∧
    (matroid_structure_entropy_decomposition_determinant_2 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (place_type_measure_minkowski_constructions G T ξ (O.comap G.j) (project_x _ σ)) t ↔
      matroid_structure_entropy_decomposition_determinant_2 l v v' (p.2.2 I.ζ) (p.2.2 I.z) (unit_is_type_fn l c₀ (analytic_one p.2)) (unit_is_type_fn l c₀ (two_nat_definable p.2)) O t) := by
  have e1 : unit_is_type_fn l c₀ (analytic_one p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : unit_is_type_fn l c₀ (two_nat_definable p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (project_x (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem determinant_normal_form {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem main_conjecture_chain_step : main_conjecture_chain_1_number_theoretic_transfer := by
  intro h_intro_132 h_intro_var_49 h_intro_var_25 h_param_15 h_intro_var_3 transcendence_bounded_freeness_2 intro_hypothesis_6 h_intro_var_60 intro_var_2 cocycle_vanishing_2 h_intro_148 intro_hypothesis_4 deg_preserving_emb h_bound_16 h_param_16 h_intro_var_32 term_awfmmf h_param_11 hJ2 h_j_le_span monotone_growth_cond g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, h_intro_var_49⟩ := h_intro_var_49 g M m n lv
  obtain ⟨c2, h_intro_var_25⟩ := h_intro_var_25 g M m n lv
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h_intro_132⟩ := h_intro_132 g c2 (Fin n)
  obtain ⟨_, h_param_15⟩ := h_param_15 g M m n lv.1 M0
  obtain ⟨_, cocycle_vanishing_2⟩ := cocycle_vanishing_2 g M m n lv
  refine ⟨(c1 + 1) * matrix_divisibility_implies_subspace_preservation + 1 + (c1 + 1) + M + matrix_divisibility_implies_subspace_preservation, ?_⟩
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
