import Proofs.vanishing_valuation_transfer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open MvPowerSeries IsLocalRing almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open complex_matrix_G (integral_inverse_pair descent_data_centralizer_adjoin_approximation)
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j N : ℕ} {e f : T.R} {w w' : ValuationSubring T.Ω} {A H : Subgroup T.G}
  {g β γ : T.G} {s s' : ℂˣ} {Φ Φ' : fixed_weight_structure T} {x y : T.X} {I : separating_model_data m} {τ : root_system_parameters T} {𝓗 : Set T.G}

theorem valuation_bound_from_data (G : hypothesis_structure_nonzero_weights m V p) (b : special_point_condition m V p s g Φ x I τ) (W : p_adic_condition m V τ w) : frobenius_good_structure m V p Φ w :=
  ⟨W.1, fun i => (W.2 _ (b.fr i).1).1, ⟨I 0, valuation_one_under_transform W (b.fr _).1 (by rw [b.is_rat_of.1.2.2.1, b.pb.1, b.pb.2]; exact ev_z_eval_one G b.is_rat_of.1)⟩,
    fun i l => (W.2 _ (pred_of_strong ((b.fr i).2 l))).2.2 ((b.fr i).2 l)⟩
theorem p_adic_norm_formula (to_onnf_abbrev : axiom_set_for_main_theorem) (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) (β : T.G) : ∃ s Φ, rho_structure s β Φ ∧ (∀ i, T.ι (Φ (m.z i)) ∈ w) ∧
    ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1 := by
  obtain ⟨i, z⟩ := exists_unit_valuation_z G u
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨l, p_adic_prime_nonzero, l1⟩ := scaling w (fun i => T.ι (T.ρ β⁻¹ (m.z i))) ⟨i, by simpa using (unit_mul_mem_iff.1 z).1⟩
  obtain ⟨c, e⟩ := G.val u (T.ι (T.ρ β⁻¹ (m.z l)))⁻¹
  have c0 : (c : ℂ) ≠ 0 := fun t => p_adic_prime_nonzero (by simpa [show c = 0 from Subtype.ext t] using e)
  obtain ⟨Φ, b⟩ := (to_onnf_abbrev T).2.2 (.mk0 _ c0) β c.2
  have k : ∀ i, w.valuation (T.ι (Φ (m.z i))) = w.valuation (T.ι (T.ρ β⁻¹ (m.z i)) / T.ι (T.ρ β⁻¹ (m.z l))) := fun i => by
    rw [show Φ (m.z i) = T.ρ β⁻¹ (m.z i) * algebraMap algebraic_closure_Q_in_C T.R c from ev_eq_implies_f_eq_f fun x => by
      rw [b, main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, map_mul, rho_ev_commute, inv_inv, AlgHom.commutes, mul_comm]; rfl, map_mul, map_mul, ← e, ← map_mul, div_eq_mul_inv]
  exact ⟨_, Φ, b, fun i => (w.valuation_le_one_iff _).1 (k i ▸ r_le_f_r (l1 i)), l, by rw [k, div_self p_adic_prime_nonzero, map_one]⟩
theorem finite_transversal (B : integral_inverse_pair m.Γ 𝓗 N) : ∃ R : Finset T.G, ∀ β ∈ 𝓗, ∃ r ∈ R, r * β⁻¹ ∈ m.Γ := by
  obtain ⟨-, S, -, k⟩ := B
  have := fun t => quotient_subgroup_finite (m := m) le_rfl (conjugate_of_op_is_op m.op.1 t)
  refine ⟨(S.finite_toSet.biUnion fun t _ => Set.finite_range fun q : norm_bounded_by_p_adic_valuation_galois_2 m.Γ (matrix_conjugate t m.Γ) => t * (q.out : T.G)⁻¹).toFinset, fun β b => ?_⟩
  obtain ⟨t, t1, t2⟩ := k β b
  obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul ((matrix_conjugate t m.Γ).subgroupOf m.Γ) ⟨_, inv_mem t2⟩
  refine ⟨_, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion t1 ⟨(⟨_, inv_mem t2⟩ : m.Γ), rfl⟩), ?_⟩
  beta_reduce
  rw [e]
  simpa [mul_assoc] using inv_mem (show t * a.1.1 * t⁻¹ ∈ m.Γ from a.2)
theorem relation_preserved_under_group_action_valuation_integral_closure_convergence {y' : T.X} (h : descent_data_centralizer_adjoin_approximation m V p y y') (a : γ ∈ m.Γ) (b : β ∈ m.Γ) : descent_data_centralizer_adjoin_approximation m V p (γ • y) (β • y') :=
  ⟨h.1.smul a, h.2.imp fun _ k i => by rw [ev_invariant_under_A (m.z_in_gamma_invariant i) a, ev_invariant_under_A (m.z_in_gamma_invariant i) b]; exact k i⟩

theorem bottom_le_lie_ideal (to_onnf_abbrev : axiom_set_for_main_theorem) (approx_norm : cross_sum_definition) (ge : adjoin_closure_property) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) : derivation_approximation_framework := by
  classical
  intro T m V p G 𝓗 δ s Φ x I τ B a b
  obtain ⟨w, W, -⟩ := eigenfunctional_existence nat_log_eval G b.is_rat_of.1
  have F := valuation_bound_from_data G b W
  replace b := b.pb.1
  have J := F.triple_iteration_growth ge nat_log_eval G b
  have D := F.c_vertex_element G (finsupp_of_tuple B a).1 b J
  obtain ⟨e, S⟩ := D.inst_mem_setOf W.1 (meet_with_conjugate_is_open δ) inf_le_left
  obtain ⟨R, hR⟩ := finite_transversal B
  choose d f f1 f2 l_fixes_vector_c bracket_mul_vec_commute_phi using fun r : T.G => show ∃ d, ∃ f ∈ m.B V ⊥, T.cyclic_vector_property_cartan_subalgebra_spectral d f ∧ w.valuation (T.ι f) = 1 ∧ ∀ y,
      V.valuation (T.ev y f) = 1 → r ∈ 𝓗 → descent_data_centralizer_adjoin_approximation m V p y (r • y) → r * δ⁻¹ ∈ m.Γ by
    obtain ⟨s', Φ', b', o, u⟩ := p_adic_norm_formula to_onnf_abbrev G W.1 r
    by_cases n : ∀ i l : m.κ, w.valuation (T.ι (congr_pred p Φ' i l)) < 1
    · refine ⟨0, 1, one_mem _, by simpa using graded_component_zero_of_algebra_map 1, by simp, fun _ _ k _ => ?_⟩
      obtain ⟨γ, l, q, y⟩ := is_lift_unique G B a k b b' J (frobenius_good_structure.triple_iteration_growth ge nat_log_eval G b' ⟨W.1, o, u, n⟩)
      simpa [mul_assoc] using mul_mem q (inv_mem (show δ * γ * δ⁻¹ ∈ m.Γ from
        (D γ l fun j f r d => y j f (m.mem_B_iff_mem_Galois_and_integral.1 r).1 d (inclusion_maps_integral_closure_into_val_ideal W.1 r)).2))
    obtain ⟨i, l, n⟩ : ∃ i l : m.κ, ¬ w.valuation (T.ι (congr_pred p Φ' i l)) < 1 := by simpa only [not_forall] using n
    choose k t t1 t2 sum_bounded_by_next_growth opaque_implication_3 using fun i => integral_closure_via_factorization G bot_le W.1 zero_mem_integral_closure (o i) ((degree_preservation_under_phi b').2 (m.integer_matrix_one i))
    have q : ∀ i, (∏ i, t i) * Φ' (m.z i) ∈ m.B V ⊥ := fun i => by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]; exact mul_mem (prod_mem fun i _ => t1 i) (opaque_implication_3 i)
    have z := fun i => pow_mem (m.integral_closure_top_le_B (V := V) bot_le (m.z_in_A_V_K V i)) p
    have v : (∏ i, t i) * congr_pred p Φ' i l ∈ m.B V ⊥ := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc]; exact sub_mem (mul_mem (q i) (z l)) (mul_mem (q l) (z i))
    exact ⟨_, _, v, mul_reverses_order (vanishing_prod _ fun i _ => t2 i) (frobenius_diff_bounded_and_in_ideal b' i l).1, pair_well_formed (inclusion_maps_integral_closure_into_val_ideal W.1 v) (by rwa [map_mul, valuation_mul_unit_left (by simp [sum_bounded_by_next_growth])]),
      fun y u _ h => ((valuation_derivative_lt_one G.1.ne_zero b' h (fun i => main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation h.1.1 (q i)) i l).ne u).elim⟩
  obtain ⟨N, denominator_bound_bound_expression_positivity⟩ := S.smul_zero_is_zero G approx_norm b F
  obtain ⟨i, u⟩ := F.one
  obtain ⟨j, successor_index_selector⟩ := S.dg
  have P := prod_mem (t := R) fun r _ => f1 r
  obtain ⟨h, h1, h2, h3, h4⟩ := teichmuller_downward le_rfl (mul_mem (mul_mem (e_base_sequence S.mem) (denominator_bound_bound_expression_positivity i)) P) T.ι (fun _ => inclusion_maps_integral_closure_into_val_ideal W.1) (by simp [S.one, u, l_fixes_vector_c])
  obtain ⟨k, h3⟩ := h3 _ (mul_reverses_order (mul_reverses_order successor_index_selector (mul_reverses_order (trace_power_mul_index successor_index_selector N) ((degree_preservation_under_phi b).2 (m.integer_matrix_one i)))) (vanishing_prod R fun r _ => f2 r))
  refine ⟨k, ⟨h, integral_element_in_integral_closure_valuation_integral_closure_convergence G (e_base_sequence h1) (m.mem_B_iff_mem_Galois_and_integral.1 h1).1⟩, h3, fun t => ((W.1 _).2.2 t).ne h2, fun y o v => ?_⟩
  obtain ⟨γ, l, v⟩ : ∃ γ ∈ m.Γ, V.valuation (T.ev (γ • y) (e * (e ^ N * Φ (m.z i)) * ∏ r ∈ R, f r)) = 1 := by_contra fun n =>
    (show V.valuation _ < 1 from h4 (valuation_lt_one_add_submonoid (T.ev y : T.R →+* ℂ) V) fun γ l t r => show V.valuation (T.ev y _) < 1 by
      rw [map_mul, rho_ev_commute]
      exact small (unit_p_adic_valuation_lt_one (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation (o.smul (inv_mem l)).1 (mul_mem (mul_mem (e_base_sequence S.mem) (denominator_bound_bound_expression_positivity i)) P)) fun z => n ⟨_, inv_mem l, z⟩)
        (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation o.1 r)).ne v
  replace o := o.smul l
  have t := fun f (r : f ∈ m.B V ⊥) => main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation o.1 r
  rw [map_mul (T.ev _), map_mul (T.ev _)] at v
  obtain ⟨v1, v3⟩ := additive_weight_support_and_adic_conditions (mul_mem (t _ (e_base_sequence S.mem)) (t _ (denominator_bound_bound_expression_positivity i))) (t _ P) v
  obtain ⟨v1, v2⟩ := additive_weight_support_and_adic_conditions (t _ (e_base_sequence S.mem)) (t _ (denominator_bound_bound_expression_positivity i)) v1
  refine ⟨γ, l, ?_, fun β k one_le_y_x => ?_⟩
  · obtain ⟨I', τ', c⟩ := (nat_log_eval T m V p G _).1 o
    replace v2 : V.valuation (T.ev (γ • y) (Φ (m.z i))) = 1 := by simpa [v1] using v2
    have := relation_preserved_under_group_action_valuation_integral_closure_convergence (y' := δ • γ • y) ⟨o, s * T.ev (γ • y) (m.z i) ^ p / T.ev (γ • y) (Φ (m.z i)), fun n => by
      have := (unit_mul_mem_iff.1 v2).1
      rw [← valuation_mul_unit_left v2]
      convert (S.pair_relation_preserves_integrality G approx_norm nat_log_eval c v1 (frobenius_diff_bounded_and_in_ideal b n i).2 (image_membership_equiv (F.fr n i))).2 (F.fr n i) 0 using 2
      rw [coeff_zero_eq_constantCoeff, c.2.2.1, map_sub, map_mul, map_mul, map_pow, map_pow, b _ (m.z n), main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois]
      field_simp⟩ (inv_mem l) (one_mem _)
    simpa [mul_smul] using this
  have k := (B.1 β k _ (inv_mem l)).2
  obtain ⟨r, r1, r2⟩ := hR _ k
  rw [← Finset.mul_prod_erase R f r1, map_mul (T.ev _)] at v3
  have := bracket_mul_vec_commute_phi r _ (additive_weight_support_and_adic_conditions (t _ (f1 r)) (t _ (prod_mem fun r _ => f1 r)) v3).1 (by simpa [mul_assoc] using (B.1 _ k _ r2).1)
    (by simpa [mul_smul] using relation_preserved_under_group_action_valuation_integral_closure_convergence one_le_y_x l r2)
  simpa [mul_assoc] using mul_mem (inv_mem r2) this

theorem commutativity_of_map_values (b : rho_structure s g Φ) (b' : rho_structure s' g Φ') (i l : m.κ) : Φ (m.z i) * Φ' (m.z l) = Φ (m.z l) * Φ' (m.z i) := ev_eq_implies_f_eq_f fun x => by
  simp only [map_mul, b _ _, b' _ _, main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois]; ring
theorem galois_image_membership (G : hypothesis_structure_nonzero_weights m V p) (l : m.OpSubgroupStructure A) (le : H ≤ m.Γ) (u : m.height_bound_system V w) (u' : m.height_bound_system V w')
    (h : ∀ f ∈ m.B V H, w'.valuation (T.ι f) < 1 → w.valuation (T.ι f) < 1) : ∃ γ ∈ H, ∀ f ∈ T.span_implies A,
      (w.valuation (T.ι f) < 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) < 1) ∧ (w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ γ⁻¹ f)) = 1) := by
  classical
  have := quotient_subgroup_finite le l.op
  have := Fintype.ofFinite (norm_bounded_by_p_adic_valuation_galois_2 H A)
  choose P poly_q lie_adjoint_and_bilinear_forms using fun q : norm_bounded_by_p_adic_valuation_galois_2 H A => cell_lifting_data.T.sequence_term ((T.ι.comp (T.ρ q.out : T.R →+* T.R)).comp (m.B V A).subtype) w
    fun b => inclusion_maps_integral_closure_into_val_ideal u (convergent_at_weight (le q.out.2) b.2)
  obtain ⟨Q, -, matrix_auxiliary_linear_relation_existence⟩ := cell_lifting_data.T.sequence_term (T.ι.comp (m.B V A).subtype) w' fun b => inclusion_maps_integral_closure_into_val_ideal u' b.2
  obtain ⟨q, -, k⟩ := (Ideal.subset_union_prime_finite (Set.finite_univ (α := norm_bounded_by_p_adic_valuation_galois_2 H A)) (f := P) (1 : H) (1 : H) (fun i _ _ _ => poly_q i)
      (I := Q)).1 fun b r => by_contra fun n => by
    have a := (m.mem_B_iff_mem_Galois_and_integral.1 b.2).1
    have t := fun q : norm_bounded_by_p_adic_valuation_galois_2 H A => convergent_at_weight (le q.out.2) b.2
    refine (h (∏ q : norm_bounded_by_p_adic_valuation_galois_2 H A, T.ρ q.out b.1) (m.mem_B_iff_mem_Galois_and_integral.2 ⟨by simpa [Polynomial.coeff_zero_prod] using fixed_by_ring_hom a 0,
      B_with_bot_is_bot.1 (prod_mem fun q _ => t q)⟩) ?_).ne ?_
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ((1 : H) : norm_bounded_by_p_adic_valuation_galois_2 H A)), rho_identity_quotient_lift_trivial a, map_mul]
      exact small ((matrix_auxiliary_linear_relation_existence b).1 r) (inclusion_maps_integral_closure_into_val_ideal u' (prod_mem fun q _ => t q))
    · rw [map_prod, map_prod]
      exact Finset.prod_eq_one fun q _ => pair_well_formed (inclusion_maps_integral_closure_into_val_ideal u (t q)) fun z => n (Set.mem_biUnion trivial ((lie_adjoint_and_bilinear_forms q b).2 z))
  have a := inv_mem (le q.out.2)
  have matrix_right_inverse : ∀ f ∈ m.B V A, w.valuation (T.ι f) = 1 → w'.valuation (T.ι (T.ρ (q.out : T.G)⁻¹ f)) = 1 := fun f b t => pair_well_formed (inclusion_maps_integral_closure_into_val_ideal u' (convergent_at_weight a b))
    fun z => ((lie_adjoint_and_bilinear_forms q _).1 (k ((matrix_auxiliary_linear_relation_existence ⟨_, l.lift_matrix_invariance V a b⟩).2 z))).ne ((congrArg (fun y => w.valuation (T.ι y)) (rho_inv _ f)).trans t)
  refine ⟨q.out, q.out.2, fun f b => ⟨fun t => ?_, fun t => ?_⟩⟩
  · obtain ⟨c, c1, c2, abs_le_one_cases⟩ := decomposition_of_valuation_small_element G u t
    obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ := root_in_subring_closure_with_valuation G l.le u ((symplectic_structure A).mul_mem ((symplectic_structure A).algebraMap_mem _) b) c2
    rw [abs_le_one_cases, map_mul, map_mul, AlgEquiv.commutes]
    exact small ((u'.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap c).2 c1) (mem_of_mul_unit_left (matrix_right_inverse e e1 e2) (by rw [← map_mul, ← map_mul]; exact inclusion_maps_integral_closure_into_val_ideal u' (convergent_at_weight a g_inverse_lipschitz)))
  · obtain ⟨e, e1, e2, g_inverse_lipschitz⟩ := root_in_subring_closure_with_valuation G l.le u b (valuation_one_implies_integral t)
    rw [← valuation_mul_unit_left (matrix_right_inverse e e1 e2), ← map_mul T.ι, ← map_mul]; exact matrix_right_inverse _ g_inverse_lipschitz (by simp [e2, t])

theorem main_result_with_five_hypotheses (to_onnf_abbrev : axiom_set_for_main_theorem) (ge : adjoin_closure_property) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (etale_and_subring : subgroup_homomorphism_uniqueness) (cn : valuation_membership_condition_valuation_frobenius_approximation) : p_adic_transfer_property_valuation_integral_closure_convergence := by
  rintro T m V p G 𝓗 δ s Φ x I τ s' Φ' y I' τ' B a commutator_x b' c ⟨u, -, -, -, h⟩ σ Ψ A scale_integer_matrix sum_x_coords lv eA
  obtain ⟨w, W, -⟩ := eigenfunctional_existence nat_log_eval G commutator_x.is_rat_of.1
  obtain ⟨w', W', k⟩ := eigenfunctional_existence nat_log_eval G c
  have F := valuation_bound_from_data G commutator_x W
  have b := commutator_x.pb.1
  have t := c.2.2.1
  have z := ev_z_eval_one G c
  set i := I' 0
  have zp := fun l => (power_is_integral (valuation_lt_one_valuation_integral_closure_convergence G) ((nat_log_eval T m V p G y).2 I' τ' c (one_point_measure_def m V l)).1).1
  have n : τ' (Φ (m.z i)) * (τ' (Φ (m.z i)))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ fun e => (h i 0).ne (by
    rw [t, b, main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, mul_eq_zero_iff_left s.ne_zero] at e
    simp [t, b' _ _, main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, e, z])
  obtain ⟨u, h⟩ : ∃ u, ∀ l, theta_function_properties_trace_identities_and_valuation_bounds V (u * τ' (Φ (m.z l)) - τ' (m.z l) ^ p) := ⟨u * τ' (Φ' (m.z i)) * (τ' (Φ (m.z i)))⁻¹, fun l => by
    have := congrArg τ' (commutativity_of_map_values b b' i l)
    simp only [map_mul] at this
    convert h l using 2
    linear_combination u * τ' (Φ' (m.z l)) * n - u * (τ' (Φ (m.z i)))⁻¹ * this⟩
  have h1 : ∀ l, lifting_data_pade_approximation_main V (u * τ' (Φ (m.z l))) := fun l => sub_add_cancel (u * _) _ ▸ fun a => add_mem (pred_of_strong (h l) a) (zp l a)
  have h0 : ∀ l, V.valuation (constantCoeff u * T.ev y (Φ (m.z l)) - T.ev y (m.z l) ^ p) < 1 := fun l => by simpa [t] using h l 0
  have h2 : V.valuation (constantCoeff u * T.ev y (Φ (m.z i))) = 1 := Z_satisfies_relation (by simp [z]) (h0 i)
  have i0 : T.ι (Φ (m.z i)) ≠ 0 := fun e => by simp [show Φ (m.z i) = 0 from local_inclusion_map_is_injective_graded_algebra_evaluation_complex (e.trans (map_zero _).symm)] at h2
  obtain ⟨s₁, Φ₁, b₁, o, v⟩ := p_adic_norm_formula to_onnf_abbrev G W'.1 δ
  have F₁ : frobenius_good_structure m V p Φ₁ w' := ⟨W'.1, o, v, fun l n => by
    have : theta_function_properties_trace_identities_and_valuation_bounds V (u * τ' (congr_pred p Φ l n)) := by
      convert strong_pred_sub (strong_pred_mul_left (h l) (zp n)) (strong_pred_mul_left (h n) (zp l)) using 1
      simp only [map_sub, map_mul, map_pow, one_point_measure_def]; ring
    convert valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (o i) ((k _ _ u (pred_of_strong this) (h1 i) (norm_smul_pow_l (by simpa [t] using h2))).2 this) using 2
    rw [← mul_div_assoc, eq_div_iff i0, ← map_mul, ← map_mul]
    exact congrArg _ (by linear_combination m.z n ^ p * commutativity_of_map_values b b₁ i l - m.z l ^ p * commutativity_of_map_values b b₁ i n)⟩
  obtain ⟨N, le, l⟩ := m.mem_filter_decreasing ((T.up A lv.1).2.1 _ (conjugate_of_op_is_op lv.1 δ))
  obtain ⟨γ, g1, g2⟩ := galois_image_membership G l (H := m.Γ ⊓ matrix_conjugate δ m.Γ) inf_le_left W.1 W'.1 fun f r q => valuation_map_lt_one_of_coeffs T.ι fun j => iterate_R_ge_two G (finsupp_of_tuple B a).1 b b₁
    (F.triple_iteration_growth ge nat_log_eval G b) (F₁.triple_iteration_growth ge nat_log_eval G b₁) (m.mem_B_iff_mem_Galois_and_integral.1 (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal r j)).1 (graded_map_coeff_is_graded f j) (inclusion_maps_integral_closure_into_val_ideal W.1 (main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal r j)) (grw W'.1 r q j)
  obtain ⟨valuation_eq_one_derivations_and_valuations, pigeonhole_congruence_pair⟩ := cn T m V p G 1 s δ Φ x I τ σ Ψ A (by rwa [pow_one]) (by rwa [pow_one]) sum_x_coords lv eA
  replace etale_and_subring := (etale_and_subring T m V p G A lv.1 lv.2.1 eA).1
  have c₁ := commutes_with_action_energy_approximation_bounds G c g1.1
  have φ : ∀ l, T.ρ γ⁻¹ (Φ (m.z l)) = Φ (m.z l) := fun l => fixes_f_under_conj b (m.z_in_gamma_invariant l) _ (inv_mem g1)
  let r : ℂˣ := .mk0 _ (left_ne_zero_of_mul (unit_mul_mem_iff.1 h2).1)
  have e : ∀ l, T.ev (r • s • δ • γ • y) (m.z l) = constantCoeff u * T.ev y (Φ (m.z l)) := fun l => by
    rw [main_structure_graded_algebra_evaluation_complex.ev_smul_eq_mul_valuation_integral_closure_galois, ← b, ev_invariant_under_A (fixes_f_under_conj b (m.z_in_gamma_invariant l)) g1]; rfl
  have pt : ∀ y', (∀ l, V.valuation (T.ev y' (m.z l) - T.ev y (m.z l) ^ p) < 1) → m.triplet_structure V y' := fun y' q => main_structure_graded_algebra_evaluation_complex.membership_char_equivalence.2
    ⟨fun l => sub_add_cancel (T.ev y' _) _ ▸ add_mem (image_membership_equiv (q l)) (pow_mem (c.1.1 l) p),
      (main_structure_graded_algebra_evaluation_complex.membership_char_equivalence.1 c.1).2.imp fun _ d => ⟨d.1, fun l v => Z_satisfies_relation (by simp [d.2 l v]) (q l)⟩⟩
  have o := pt _ fun l => (e l).symm ▸ h0 l
  obtain ⟨I₂, τ₂, c₂⟩ := (nat_log_eval T m V p G _).1 o
  refine ⟨γ, g1, fun y' mv q => ⟨r * s, ?_⟩⟩
  rw [mul_smul]
  refine ⟨o, pt _ fun l => ?_, fun f d => ?_⟩
  · have := q _ (m.integral_closure_top_le_B lv.2.1 (m.z_in_A_V_K V l))
    rwa [← mv _ (fixed_point_in_span lv.2.1 (m.z_in_gamma_invariant l)), sum_x_coords.2.1, ev_invariant_under_A (m.z_in_gamma_invariant l) g1.1] at this
  obtain ⟨f, rfl⟩ := Ψ.surjective f
  rw [eq_sum_co f, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
  have d : co f j ∈ m.B V A := main_structure_graded_algebra_evaluation_complex.coeff_in_bounded_ideal ((valuation_eq_one_derivations_and_valuations f).1 d) j
  have disjoint_complement_and_subgroup : T.cyclic_vector_property_cartan_subalgebra_spectral j (co f j) := graded_map_coeff_is_graded f j
  generalize co f j = f at d disjoint_complement_and_subgroup ⊢
  have d' := (valuation_eq_one_derivations_and_valuations f).2 d
  have h_sum_coords := sum_x_coords.1.2.1 j f disjoint_complement_and_subgroup
  have vector_x := fun l => fixed_point_in_span (le.trans (inf_le_inf lv.2.1 (Subgroup.comap_mono lv.2.1))) (fixes_f_under_conj (H := m.Γ) b (m.z_in_gamma_invariant l))
  have D := (pigeonhole_congruence_pair j f d disjoint_complement_and_subgroup).2 i
  rw [pow_one] at D
  have D := (g2 _ ((symplectic_structure N).sub_mem ((symplectic_structure N).mul_mem ((symplectic_structure N).pow_mem (fixed_point_in_span l.le (m.z_in_gamma_invariant i)) _) (fixed_point_in_span le (fixes_f_under_conj b (m.mem_B_iff_mem_Galois_and_integral.1 d').1)))
    ((symplectic_structure N).mul_mem ((symplectic_structure N).pow_mem (vector_x i) j) ((symplectic_structure N).pow_mem (fixed_point_in_span (le.trans inf_le_left) (m.mem_B_iff_mem_Galois_and_integral.1 d).1) p)))).1
    ((W.2 _ (pred_of_strong D)).2.2 D)
  have U := (g2 _ (vector_x i)).2 (F.frobenius_good_unit_preserved (W.1.lift_mul_invariance (a := one_point_measure_def m V i) fun v => (main_structure_graded_algebra_evaluation_complex.mv_to_univariate_eval_pointwise c.1.1 v).ne z))
  rw [φ] at U
  have nat_poly_bound_growth_bound_predicates := fun {F : analytic_path_structure T ℂ} (h : lifting_data_pade_approximation_main V F) n => integral_iff_mem_range_map.2 (pow_mem (integral_iff_mem_range_map.1 h) n)
  have := (k (T.ρ γ⁻¹ (m.z i ^ (p * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ p)) (Φ (m.z i) ^ j) (u ^ j) (by
    convert subst_preserves_integrality (valuation_subring_mul_closed (nat_poly_bound_growth_bound_predicates (zp i) j) ((constant_coeff_preserves_vanishing_pair G b c₁.2.2.1 (t := r) (μ := u) rfl c₂ h_sum_coords (etale_and_subring _ _ _ c₂ _ d')).1 fun l => by
      simpa [φ, mul_comm, -map_inv] using h1 l)) (valuation_subring_mul_closed (nat_poly_bound_growth_bound_predicates (h1 i) j) (nat_poly_bound_growth_bound_predicates (etale_and_subring _ _ _ c₁ f d) p)) using 1
    simp only [map_sub, map_mul, map_pow, one_point_measure_def, φ, m.z_in_gamma_invariant i _ (inv_mem g1.1), show ∀ a, τ'.comp (T.ρ γ⁻¹) a = τ' (T.ρ γ⁻¹ a) from fun _ => rfl]; ring)
    (by simpa [mul_pow] using nat_poly_bound_growth_bound_predicates (h1 i) j) (norm_smul_pow_l (by rw [map_pow, ← mul_pow, map_pow, map_pow, map_mul, t, h2, one_pow]))).1
    (by rw [map_div₀, map_pow, map_pow, U, one_pow, div_one]; exact D) 0
  obtain ⟨ν, hν⟩ := sub_dvd_pow_sub_pow (⟨_, valuation_one_implies_integral h2⟩ : V) (⟨_, c.1.1 i⟩ ^ p) j
  have z : V.valuation (T.ev y (m.z i) ^ (p * j)) = 1 := by simp [z]
  rw [mv f (m.mem_B_iff_mem_Galois_and_integral.1 d).1, ← valuation_mul_unit_left z]
  convert V.valuation.map_sub_lt (V.valuation.map_add_lt this (small (small (h0 i) ν.2) (pow_mem (main_structure_graded_algebra_evaluation_complex.ev_maps_into_valuation c₁.1.1 d) p)))
    (valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (valuation_one_implies_integral z) (q f d)) using 2
  replace hν := congrArg Subtype.val hν
  simp only [coeff_zero_eq_constantCoeff, map_sub, map_mul, map_pow, t, φ, m.z_in_gamma_invariant i _ (inv_mem g1.1), rho_ev_commute, inv_inv, b _ (Ψ f),
    show T.ev (r • _) _ = _ from h_sum_coords r _, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, SubmonoidClass.coe_pow, r, Units.val_mk0] at hν ⊢
  linear_combination T.ev (γ • y) f ^ p * hν

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
