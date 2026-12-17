import Proofs.q_submodule_formal_series_approximation
import Proofs.bounded_field_degree_2
import Proofs.iterative_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.K Filter Topology
open frobenius_lift_framework (complex_structure_matrix trace_JAJA OpSubgroupStructure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {p : ℕ}
variable [Fact p.Prime] {e : p_adic_data_structure D C p}
theorem automorphic_hypothesis_implies_opaque_conclusion (ho : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_function_algebra) : main_theorem_level_3 := fun red ln fiber_norm_scaling analytic_eval_hom pos final_property li nb D C g ite_choice => by
  obtain ⟨c₁, h, red⟩ := red D C g ite_choice
  obtain ⟨c₂, -, pos⟩ := pos D C g ite_choice
  obtain ⟨c₃, -, final_property⟩ := final_property D C g ite_choice
  obtain ⟨c₄, -, li⟩ := li D C g ite_choice
  obtain ⟨h_witness_32, -, nb⟩ := nb D C g ite_choice
  refine ⟨c₁ + c₂ + c₃ + c₄ + h_witness_32, by omega, fun p _ e o c M k Λ P Δ ρ U ev g y E U' eval2_vanishing_specialized g' y' E' m r u a u' a' => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M k
  replace nb := (nb p e o (by omega) Λ P Δ).2 ρ
  obtain ⟨-, P₀, n0, a0⟩ := Δ.inverse_transition_map
  obtain ⟨i, f₀, cd, -⟩ := e.full_system_cond.fn 3 Δ.c a0.1
  replace final_property := final_property p e o (by omega) M k P₀ Δ.c _ _ ((MvPowerSeries.map e.ι).comp Δ.F) m a0 i f₀ cd
  obtain ⟨-, e2, g_inverse_lipschitz⟩ := analytic_eval_hom p e.toLoc Δ.m
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hasDerivAt_product_scaled.pos
  have height_zero_real := (inv_pos.2 p0).trans_le r
  have extended_sum_with_sigma : ∀ (v : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) i,
      v.toRingHom.comp (MvPowerSeries.map e.ι) (.X i) = v (.X i) := fun v i => congrArg v (MvPowerSeries.map_X _ _)
  have sum_bounded_by_next_growth : ∀ κ f, complex_structure_matrix C e.v M κ f → ∀ (A : ℝ) (B : ℕ), 0 < B → (∀ Z Q x F, main_arithmetic_geometry_results e.H e.μ Λ Z → theta_function_properties_trace_identities_and_valuation_bounds e B Z → transcendence_setup_transcendence_approximation_main U g Z Q →
      lie_algebra_data M k Q x F → weight_function_sieve_bilinear_intersection_axioms C e.v κ f x ≤ p ^ (-A)) → ∀ U' eval2_vanishing_specialized g' y' E', Δ.is_pull_family ρ U' eval2_vanishing_specialized g' → lie_algebra_data M k U' y' E' →
        weight_function_sieve_bilinear_intersection_axioms C e.v κ f y' ≤ ρ ^ (A / B) := fun κ f b A B e_base_sequence h U' eval2_vanishing_specialized g' y' E' u' a' => by
    obtain ⟨G, hG⟩ := final_property κ f b
    have v : ∀ (w : MvPowerSeries (Fin Δ.m) e.w.V →ₐ[e.w.V] e.w.V) Q g x F, Δ.is_pull_family ρ Q (w.toRingHom.comp
        (MvPowerSeries.map e.ι)) g → lie_algebra_data M k Q x F → weight_function_sieve_bilinear_intersection_axioms C e.v κ f x = e.v.ν (w G).1 := fun w Q g x F u a => by
      have := hG w Q _ x F (((red _ _).2 ((red _ _).2 n0.1).1).2.1 Q (.inl u.1)) u.2.2.2.2.2 a
      rw [valuation_formula_q_submodule_and_formal_series this.1, this.2]
    obtain ⟨w, rfl⟩ := e2 ev u.2.1
    obtain ⟨w', rfl⟩ := e2 eval2_vanishing_specialized u'.2.1
    refine (v w' _ _ _ _ u' a').trans_le (g_inverse_lipschitz G w w' A ρ B e_base_sequence ((pow_le_of_le_one (inv_pos.2 p0).le (r.trans u.2.2.2.1.le)
      e_base_sequence.ne').trans r) u.2.2.2.1 (fun i => ((congrArg e.v.ν (sub_eq_add_neg _ _)).trans_le (e.v.le_add_dup _ _)).trans (max_le
        (extended_sum_with_sigma w' i ▸ u'.2.2.1 i) ((e.v.ν.map_neg _).trans_le (extended_sum_with_sigma w i ▸ u.2.2.1 i)))) fun w'' d => ?_)
    obtain ⟨Z, Q, g'', l, s, q, n⟩ := ((nb U _ g u).2 r).2 B (w''.toRingHom.comp (MvPowerSeries.map e.ι)) e_base_sequence
      (fun x => (congrArg w'' (MvPowerSeries.map_C _ _)).trans (w''.commutes _)) fun i => by rw [extended_sum_with_sigma, extended_sum_with_sigma]; exact d i
    obtain ⟨x, F, b⟩ := (p1 M k U y E m a).2.1 Q q.1.1 n.2.2.2.2.2.2.1
    exact (v w'' _ _ _ _ n b).symm.trans_le (h Z Q x F l s q b)
  have embed_to_r_vector := (p2 U g (nb U ev g u).1).1 M k y E a
  have coefficient_true_branch := fun i => ((ho D).2.1 _ ((C.base 3 three_pos dvd_rfl).1.jet_implies i).1).1
  have t1 : ∀ κ f, complex_structure_matrix C e.v M κ f → ∀ n : ℕ, (∀ Z w, main_arithmetic_geometry_results e.H e.μ Λ Z → structure_factorization_bound e.toapprox_condition_A (g⁻¹ * E) Z w →
      (fun z => f (w z)) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ n) → ∀ U' eval2_vanishing_specialized g' y' E', Δ.is_pull_family ρ U' eval2_vanishing_specialized g' → lie_algebra_data M k U' y' E' →
        weight_function_sieve_bilinear_intersection_axioms C e.v κ f y' ≤ ρ ^ n := fun κ f b n h U' eval2_vanishing_specialized g' y' E' u' a' => by
    have l := (Real.continuousAt_const_rpow height_zero_real.ne').tendsto.comp
      (((tendsto_natCast_div_add_atTop (1 : ℝ)).mul_const (n : ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [one_mul, Real.rpow_natCast] at l
    refine ge_of_tendsto' l fun B => (sum_bounded_by_next_growth κ f b ((B + 1) * n : ℕ) (1 + (B + 1)) (by positivity) (fun Z Q x F l s q d => ?_)
      U' eval2_vanishing_specialized g' y' E' u' a').trans_eq (congrArg (ρ ^ ·) (by simp only [Function.comp]; push_cast; ring))
    obtain ⟨Z, s₀, rfl⟩ := factor_out_power s
    obtain ⟨w, t⟩ := nilpotent_implies_relation ln embed_to_r_vector s₀.1
    obtain ⟨i, ch, hS⟩ := li U g y E Z w m (nb U ev g u).1 a s₀ t
    obtain ⟨S, s1, s2⟩ := hS κ f b
    obtain ⟨v, boolean_component_weight⟩ := exists_eval_power_of_p analytic_eval_hom e.toLoc B
    obtain ⟨S, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 fun j (q : j < n) => Subtype.ext (big_o_coefficients_vanish s1 (by
      simpa only [div_eq_mul_inv, mul_one, Function.comp_apply] using (h Z w (fun i z => l i (mul_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)) z)) t).mul (((((coefficient_true_branch i y ch.1).tendsto.comp (approximation_tendsto_to_y ln embed_to_r_vector t)).pow κ).inv₀
          (pow_ne_zero κ ch.2.1)).isBigO_one ℝ)) j q)
    have := s2 v Q x F (boolean_component_weight ▸ q) d
    rw [valuation_formula_q_submodule_and_formal_series this.1, this.2, map_mul, map_pow, Real.rpow_neg p0.le, Real.rpow_natCast, ← inv_pow, ← e.v.hp.2, pow_mul,
      ← map_pow e.v.ν, ← boolean_component_weight, ← map_pow e.v.ν]
    exact (map_mul _ _ _).trans_le (mul_le_of_le_one_right (e.v.ν.nonneg _) (norm_le_l1_bound (v S)))
  refine ⟨fun S cl h Z w l t => ?_, fun κ f b => ⟨fun n o => t1 κ f b n (fun Z w _ t => (o.comp_tendsto
    (approximation_tendsto_to_y ln embed_to_r_vector t)).trans ((approximation_is_big_o ln embed_to_r_vector t).norm_norm.pow n)) U' eval2_vanishing_specialized g' y' E' u' a',
      fun A B e_base_sequence h => sum_bounded_by_next_growth κ f b A B e_base_sequence h U' eval2_vanishing_specialized g' y' E' u' a'⟩⟩
  have p_lifts_to_ring := (nb U' eval2_vanishing_specialized g' u').1
  have general_approximation_existence := (p2 U' g' p_lifts_to_ring).1 M k y' E' a'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  refine (approximation_stays_in_domain_and_vanishes ln ho general_approximation_existence t).mono fun z q => by_contra fun n => ?_
  obtain ⟨κ, f, b, f_i_nonzero, f1⟩ := (fiber_norm_scaling D C p e.v k₀ M wt m.1 m.2.1).2.2.1 S cl _ q.1 n
  obtain ⟨j, hj⟩ := valuation_uniform_bound_exists e.toLoc Z (pow_pos (inv_pos.2 p0) 1)
  have s : theta_function_properties_trace_identities_and_valuation_bounds e 1 ((p : ℂ) ^ j • Z) := ⟨double_iterate_property t.1 _, hj⟩
  obtain ⟨i, ch, hS⟩ := li U' g' y' E' _ _ m p_lifts_to_ring a' s (scaling_preserves_relation_q_submodule_and_formal_series t _)
  obtain ⟨T, s1, s2⟩ := hS κ f b
  obtain rfl : T = 0 := cong_app_zero analytic_eval_hom fun v _ => by
    obtain ⟨Q, q⟩ := ((p2 U' g' p_lifts_to_ring).2 _ (scalar_multiple_preserves_condition_q_submodule_and_formal_series s (v .X))).1
    obtain ⟨_, _, n⟩ := ((nb U' eval2_vanishing_specialized g' u').2 r).1 _ Q (scalar_multiple_preserves_condition_q_submodule_and_formal_series s (v .X)) q fun i z => (scalar_multiple_q_submodule_and_formal_series (scalar_multiple_q_submodule_and_formal_series l _) _ i z).2
    obtain ⟨x, F, d⟩ := (p1 M k U' y' E' m a').2.1 Q q.1.1 n.2.2.2.2.2.2.1
    have := s2 v Q x F q d
    exact Subtype.ext (e.v.ν.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one height_zero_real.le u.2.2.2.1) fun j =>
      ((valuation_formula_q_submodule_and_formal_series this.1).trans (congrArg _ this.2)).symm.trans_le (t1 κ f b j (fun Z w l t => (Asymptotics.isBigO_zero _ _).congr'
        ((h Z w l t).mono fun z m => (f1 _ m).symm) .rfl) Q _ _ x F n d)).antisymm (e.v.ν.nonneg _)))
  have ring_int_embedding : (p : ℂ) ^ j ≠ 0 := pow_ne_zero j (Nat.cast_ne_zero.2 hasDerivAt_product_scaled.ne_zero)
  exact f_i_nonzero (q.2 f b.1.1 (((((continuous_id.div_const ((p : ℂ) ^ j)).tendsto' 0 0 (zero_div _)).eventually
    ((formal_series_vanishing_iff_zero s1).2 (map_zero _))).and (((coefficient_true_branch i y' ch.1).tendsto.comp (approximation_tendsto_to_y ln general_approximation_existence t)).eventually_ne ch.2.1)).mono
      fun z d => (div_eq_zero_iff.1 (by simpa only [id, div_mul_cancel₀ z ring_int_embedding, Function.comp_apply] using d.1)).resolve_right (pow_ne_zero κ d.2)))
theorem unconditional_opaque_conclusion_level_5 : main_theorem_level_5 := fun red _ pr pos nb col_defect_vanishes hk D C g ite_choice => by
  obtain ⟨c₁, h, red⟩ := red D C g ite_choice
  obtain ⟨c₂, -, pos⟩ := pos D C g ite_choice
  obtain ⟨c₃, -, nb⟩ := nb D C g ite_choice
  obtain ⟨c₄, -, col_defect_vanishes⟩ := col_defect_vanishes D C g ite_choice
  obtain ⟨h_witness_32, -, hk⟩ := hk D C g ite_choice
  refine ⟨2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_witness_32), by omega, fun p _ e o c M k k' Λ P P' Δ Δ' r j a A U U' A' v₁ v₂ v₃ h_v1_v2_v3
    g₁ g₂ g₃ g₄ y E y' E' m height_zero_real hb u₁ sum_problem_instance_parameters u₃ u₄ mv b a₁ a₄ κ f n F or => ?_⟩
  obtain ⟨-, red, -⟩ := red p e o (by omega)
  obtain ⟨-, p1, p2⟩ := pos p e o (by omega)
  replace nb := nb p e o (by omega) Λ
  replace col_defect_vanishes := col_defect_vanishes p e o (by omega) M
  have p1' : (1 : ℝ) < p := Nat.one_lt_cast.2 hasDerivAt_product_scaled.one_lt
  have p0 := one_pos.trans p1'
  have r1 : (1 : ℝ) ≤ r := Nat.one_le_cast.2 height_zero_real
  have ρ : (p : ℝ)⁻¹ ≤ p ^ (-1 / r : ℝ) := (Real.rpow_neg_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le p1'.le (by
    rw [neg_div, neg_le_neg_iff]; exact div_le_self zero_le_one r1))
  have rr : ∀ {P A U : triplet_structure e}, approximable_by_witness P A → approximable_by_witness P U → approximable_by_witness A U := fun a b => ((red _ _).2 ((red _ _).2 a).1).2.1 _ (.inl b)
  obtain ⟨x, G, a₂⟩ := (p1 M k A y E m a₁).2.1 U (rr u₁.1 sum_problem_instance_parameters.1) sum_problem_instance_parameters.2.2.2.2.2.2.1
  obtain ⟨x', G', a₃⟩ := (p1 M k' A' y' E' m a₄).2.1 U' (rr u₄.1 u₃.1) u₃.2.2.2.2.2.2.1
  obtain ⟨α, h_alpha_le_one, h_max_image, mapping_property⟩ := (p1 M k' U' x' G' m a₃).2.2 j U k x G mv a₂
  obtain ⟨N, Ψ, triangular_action_conditions, height_bound_implications, combined_map_normalized_theta_component, psi_natAdd_succ_eq⟩ := pr D C p e.v j a M κ f _ m hb F ⟨α, h_alpha_le_one⟩
  have l₂ := ((nb P Δ).2 _ U v₂ g₂ sum_problem_instance_parameters).1
  have l₃ := ((nb P' Δ').2 _ U' v₃ g₃ u₃).1
  have q := filtration_structure_filtration_weight_decomposition.bounded_mul_F (filtration_structure_filtration_weight_decomposition.action_inverse_id (q_in_of_G_membership sum_problem_instance_parameters.2.2.2.2.1)) (q_in_of_G_membership u₃.2.2.2.2.1)
  have max_bound_bounded_arithmetic_instances_3_2 : ∀ {k Q h x G}, morphism_data_spectral_diophantine_framework Q h → lie_algebra_data M k Q x G → x ∈ D.X := fun l a => ((p2 _ _ l).1 M _ _ _ a).1
  have s := ((col_defect_vanishes k' Λ P' Δ' _ U' v₃ g₃ x' G' A' h_v1_v2_v3 g₄ y' E' m ρ u₃ a₃ u₄ a₄).2 _ Ψ combined_map_normalized_theta_component).2 (n / r) (2 + j) (by omega)
    fun Z Q' z' F' l s t' d' => by
      have s' := mul_vec_preserves_relation s q.1 b
      obtain ⟨Q, t⟩ := ((p2 U g₂ l₂).2 _ (relation_weakening (j := 1) s')).1
      obtain ⟨_, _, w⟩ := (((nb P Δ).2 _ U v₂ g₂ sum_problem_instance_parameters).2 ρ).1 _ Q (relation_weakening (j := 1) s') t (q_mul_vec_stays_in_set q.2 fun i z => (l i z).2)
      obtain ⟨z, F₀, d⟩ := (p1 M k U x G m a₂).2.1 Q t.1.1 w.2.2.2.2.2.2.1
      obtain ⟨γ, h_gamma_lt, δ, intermediate_field_witness, rfl⟩ := hk p e o (by omega) M k' k U' U Q' Q g₃ g₂ x' G' x G _ α Z z' F' z F₀ m l₃ l₂ a₃ a₂ h_alpha_le_one.1
        h_max_image mapping_property (relation_weakening s) s' t' t d' d
      have := ((col_defect_vanishes k Λ P Δ _ A v₁ g₁ y E Q _ _ _ F₀ m ρ u₁ a₁ w d).2 κ f F).1 n or
      rw [← hom_group_action_equiv, ← hom_group_action_equiv, ← hom_composition_action, ← hom_composition_action, ← Real.rpow_mul_natCast p0.le] at this
      exact (((psi_natAdd_succ_eq z' (max_bound_bounded_arithmetic_instances_3_2 (((p2 U' g₃ l₃).2 Z (relation_weakening (j := 1 + j) (add_assoc 1 1 j ▸ s))).2 Q' t').1 d')).1 _
        (has_sum_mul_pair hasDerivAt_product_scaled h_alpha_le_one intermediate_field_witness h_gamma_lt)).1.trans this).trans_eq (congrArg _ (by ring))
  obtain ⟨β, h_beta_le_iterate, beta_plus_one_le_iter⟩ := (psi_natAdd_succ_eq y' (max_bound_bounded_arithmetic_instances_3_2 ((nb P' Δ').2 _ A' h_v1_v2_v3 g₄ u₄).1 a₄)).2
  refine ⟨β, h_beta_le_iterate, le_of_pow_le_pow_left₀ triangular_action_conditions.ne' (by positivity) ((beta_plus_one_le_iter.trans (mul_le_mul_of_nonneg_left s
    (by positivity))).trans ?_)⟩
  rw [← Real.rpow_mul p0.le, ← Real.rpow_natCast, ← Real.rpow_add p0, ← Real.rpow_mul_natCast p0.le]
  refine Real.rpow_le_rpow_of_exponent_le p1'.le ?_
  have w : (N * (2 + j : ℕ) : ℝ) ≤ p ^ ((2 * D.n ^ 2 + (c₁ + c₂ + c₃ + c₄ + h_witness_32)) * (j + 1)) := by
    exact_mod_cast (Nat.mul_le_mul height_bound_implications ((add_comm 2 j).trans_le (Nat.lt_pow_self (n := j + 1) hasDerivAt_product_scaled.one_lt))).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right hasDerivAt_product_scaled.pos (by
        nlinarith [Nat.mul_le_mul_right (j + 1) (show 1 ≤ c₁ + c₂ + c₃ + c₄ + h_witness_32 by omega)])))
  have N2 : (0 : ℝ) < N := Nat.cast_pos.2 triangular_action_conditions
  have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left n.cast_nonneg (by positivity)
    (mul_le_mul_of_nonneg_left w (by positivity : (0 : ℝ) ≤ r ^ 2))) N2.le
  rw [show (n : ℝ) / (r ^ 2 * (N * (2 + j : ℕ))) * N = -(-1 / r * (n / r / (2 + j : ℕ))) by field_simp] at this
  push_cast at this ⊢
  linarith
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.Q
