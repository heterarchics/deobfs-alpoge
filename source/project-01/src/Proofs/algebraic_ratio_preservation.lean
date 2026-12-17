import Proofs.isogeny_data_correspondence
import Proofs.alg_independence_base
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.finite_orbit_finiteness
open MvPolynomial IntermediateField E291425 Matrix height_chain_conjectures.approximation_germ_main height_chain_conjectures.W
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system Lift torus_embedding_data derivative_integral_vanishing iterate_property_transfer)
noncomputable section

theorem boltzmann_factor {κ W : Type} [Field κ] [Field W] [Algebra κ W] {Ψ : W →ₐ[κ] W} {w y : Fin 2 → W} {c : W} (c0 : c ≠ 0)
    (h : Ψ ∘ w = c • y) : Ψ (w 0 / w 1) = y 0 / y 1 :=
  (map_div₀ Ψ _ _).trans ((congrArg₂ (· / ·) (congrFun h 0) (congrFun h 1)).trans (mul_div_mul_left _ _ c0))

theorem six_hypotheses_imply_subfield_composite_condition : six_hypotheses_implies_subfield_composite_condition := by
  intro _ rational_point_extension alg_ind_power_lift base jet_galois_equivariance_local root κ Ω _ _ _ _ _ _ f d2 kt subfield_omega b m ι q φ n orbit_set_is_closed g ⟨M₀, h0, h3⟩
  haveI := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  haveI := implies_alg_closed g.orbit_set_is_closed
  choose φ' hφ using fun j => quadratic_integral_bound (φ j) (g.valuation_uniform_small_multiple j)
  obtain rfl := _root_.funext hφ
  obtain ⟨W, _, _, _, w, hw⟩ := reduction_valuation_roth.D.evaluation_2 (k := Ω) (ι := Fin 2) Ideal.isPrime_bot
  replace hw : AlgebraicIndependent Ω w := (RingHom.injective_iff_ker_eq_bot _).2 hw
  letI : Algebra κ W := ((algebraMap Ω W).comp (algebraMap κ Ω)).toAlgebra
  haveI : IsScalarTower κ Ω W := .of_algebraMap_eq' rfl
  haveI := charZero_of_injective_algebraMap (algebraMap Ω W).injective
  obtain ⟨t, ht⟩ : ∃ t : Fin 2 → W, t = (linear_map_preserves_reduction M₀ h0).primrec_fst_of_tuple w := ⟨_, rfl⟩
  have it : AlgebraicIndependent Ω t := ht ▸ alg_indep_map _ hw
  have K := F_b_relation rational_point_extension subfield_omega.subtype g.subgroup_closure_from_finite_rank h0 h3 hw ht
  have p0 := (g.subgroup_closure_from_finite_rank.pr 0).2
  have mem : divisibility_condition_construction_data f b (map (algebraMap Ω W) (q 0)) := algebraically_closed_isogeny_condition (preserves_predicate_under_alg_equiv rational_point_extension (IsScalarTower.toAlgHom κ Ω W) g.subgroup_closure_from_finite_rank)
  have ev : eval (scaled_y0 (ι 0) t) (map (algebraMap Ω W) (q 0)) = 0 :=
    (eval_map _ _ _).trans ((eval_substitution_bind t _).symm.trans (by rw [p0.on, map_zero]))
  have index_reindexing_map : AlgebraicIndependent κ (scaled_y0 (ι 0) t) := algebraicIndependent_iff.2 fun G e => g.gen G (prime_pull_divisibility p0
    (it.eq_zero_of_aeval_eq_zero _ ((eval_substitution_bind t _).trans ((aeval_map_algebraMap Ω _ G).trans e))))
  have one_point_to_k : ∀ (L : Type) [Field L] [Algebra Ω L] (s : Fin 2 → L), scaled_y0 (fun i => (linear_map_preserves_reduction M₀ h0).pull (ι 0 i)) s =
    scaled_y0 (ι 0) ((linear_map_preserves_reduction M₀ h0).primrec_fst_of_tuple s) := fun L _ _ s => _root_.funext fun i => (linear_map_preserves_reduction M₀ h0).pull_aeval_commute s _
  have co := fun l Ψ a ψ c => algebraic_independence_base_existence (f := f) (l := l) (Ψ := Ψ) (ψ := ψ) (c := c)
    (fun i => (linear_map_preserves_reduction M₀ h0).pull_preserves_homogeneity (p0.hom.1 i)) (Nat.mul_pos one_pos p0.to_nat_primrec) hw a
  rw [one_point_to_k, ← ht] at co
  generalize scaled_y0 (ι 0) t = x at K ev index_reindexing_map co
  generalize map (algebraMap Ω W) (q 0) = Q at K mem ev
  obtain ⟨Φ, hΦ⟩ := reduction_valuation_roth.D.equiv_of_same_kernel (k := κ) (y := x) (y' := f.primrec_fst_of_tuple x) (((RingHom.injective_iff_ker_eq_bot _).1 index_reindexing_map).trans
    ((RingHom.injective_iff_ker_eq_bot _).1 (alg_indep_map f index_reindexing_map)).symm)
  have am : ∀ (σ : W →ₐ[κ] W) (G : homogeneous_injective_system κ 2), σ ∘ G.primrec_fst_of_tuple x = G.primrec_fst_of_tuple (σ ∘ x) := fun σ G =>
    _root_.funext fun _ => comp_aeval_apply _ _ _
  have power_sum_product_bound : ∀ l, ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) ∘ x = (f.pow l).primrec_fst_of_tuple x := fun l => by
    induction l with
    | zero => exact (f.pow_eval_iterate 0 x).symm
    | succ l ih => rw [homogeneous_injective_system.pow_succ_2, homogeneous_injective_system.compose_eval_morphism_pullback_composition, ← ih, ← am, ← hΦ, pow_succ]; rfl
  obtain ⟨period_matrix_col0, period_matrix_col1⟩ := alg_ind_power_lift κ W f d2 b x index_reindexing_map
  obtain ⟨l, integral_operator_analytic, hl⟩ := period_matrix_col1 Φ (congrFun hΦ) Φ.bijective
  have hx := power_sum_product_bound l
  have hq : Q ∣ up W (f.pow l) (map_subst_x _ Q) := (hl Q mem ev).1
  generalize ((Φ : W →ₐ[κ] W) ^ l : W →ₐ[κ] W) = Ψ at hx hq
  have x0 := index_reindexing_map.ne_zero 0
  obtain ⟨U, fin, K0⟩ := K 0
  replace K0 := fun (σ : W →ₐ[κ] W) (h : ∀ a ∈ ratio_in_field x ∪ eval_tuple Q, σ a = a) => K0 σ (σ (x 0) / x 0)
    (div_ne_zero ((_root_.map_ne_zero σ).2 x0) x0) (_root_.funext fun i => by
      rw [f.pow_eval_iterate, Function.iterate_zero_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_div_assoc,
        ← h _ (.inl ⟨i, 0, rfl⟩), ← map_mul, mul_div_cancel₀ _ x0]; rfl)
    ((fixed_coefficients_implies_scalar_multiple σ mem.1.ne_zero fun c e => h c (.inr e)).elim fun c e => by rw [scale_zero_id, e.2]; exact dvd_mul_left _ _)
  have property_N : w 0 / w 1 ∈ epsilon_closure κ (ratio_in_field x) := limit_height_le_a (Set.union_subset (subset_alg_indep_closure _) fun c e => mem_closure_iff_algebraic.2 ((period_matrix_col0 Q mem ev).1 c e))
    (mem_closure_iff_algebraic.2 (finite_orbit_implies_algebraic_algebraic_independence_closure (fin.subset (by
      rintro _ ⟨σ, rfl⟩
      exact (K0 (σ.restrictScalars κ).toAlgHom fun c e => σ.commutes ⟨c, subset_adjoin _ _ e⟩).1))))
  obtain ⟨-, witt_vector_root_data, -, c₀, z₀, k₀⟩ := K0 (.id κ W) fun _ _ => rfl
  obtain ⟨_, -, K1⟩ := K l
  obtain ⟨-, hp_decomp, d₁, c₁, z₁, k₁⟩ := K1 Ψ 1 one_ne_zero (hx.trans (one_smul _ _).symm) hq
  obtain ⟨_, -, K2⟩ := K (l + l)
  obtain ⟨-, h_witness_123, -, c₂, z₂, k₂⟩ := K2 (Ψ.comp Ψ) 1 one_ne_zero (by
    rw [one_smul, homogeneous_injective_system.pow_add_morphism_pullback_composition, homogeneous_injective_system.compose_eval_morphism_pullback_composition, ← hx, ← am, ← hx]; rfl) (by
    have := map_dvd (map_subst_x Ψ) hq
    rw [mv_map_commutes_with_up, MvPolynomial.map_map] at this
    rw [homogeneous_injective_system.pow_add_morphism_pullback_composition, up_mul_composition]
    exact hq.trans (map_dvd _ this))
  have dl : 2 ≤ (f.pow l).d := f.pow_degree l ▸ d2.trans (Nat.le_self_pow integral_operator_analytic.ne' _)
  have unit_type_decidable : Transcendental κ (w 0 / w 1) := (commutator_set hw).of_tower_top κ
  obtain ⟨L, _, _, _, j, x, ψ, rfl, li, hj, sj⟩ := flatness_restrict (f.pow l) index_reindexing_map hx
  obtain ⟨u, hu⟩ := sj (limit_height_le_a (span_subset_algebraic_closure_range _) property_N)
  have epsilon_closure_mem : u ∈ epsilon_closure κ (ratio_in_field x) := (transition_invariant_iff j).1 (by rwa [span_commutes_alg_hom, hu])
  have h_transcendence_basis_4 : Transcendental κ u := fun h => unit_type_decidable (hu ▸ h.algHom j)
  by_cases h : ψ u ∈ epsilon_closure κ {u}
  · obtain ⟨θ, c, e1, e2⟩ := field_extension_height_bound_main (κ := κ) hw ((linear_map_preserves_reduction M₀ h0).compose_morphism_pullback_composition (mul_mem_pow_subgroup subfield_omega.subtype hp_decomp)) (by
      have := (transition_invariant_iff j).2 h
      rwa [Set.image_singleton, hj, hu, boltzmann_factor z₁ k₁, ht, ← homogeneous_injective_system.compose_eval_morphism_pullback_composition] at this)
    obtain ⟨R, r1, r2, real_inequality_convexity⟩ := co l Ψ hx θ (c / c₁) (by
      rw [e2, k₁, homogeneous_injective_system.compose_eval_morphism_pullback_composition, ← ht, smul_smul, div_mul_cancel₀ _ z₁]) integral_operator_analytic (dl.trans_eq (e1.trans ((one_mul _).trans d₁)).symm)
      fun y => by
        rw [← hu, base_iff_eval_eq_zero, base_iff_eval_eq_zero]
        exact base κ L (f.pow l) dl x ψ u ⟨li, mem_closure_iff_algebraic.1 epsilon_closure_mem, h_transcendence_basis_4, mem_closure_iff_algebraic.1 h⟩ y
    have z := g.fx l θ R M₀⁻¹ r1 (isUnit_nonsing_inv_det _ h0.isUnit).ne_zero fun s => by
      have := r2 (M₀⁻¹ *ᵥ s)
      rwa [one_point_to_k, linear_form_map_eval_omega, mulVec_mulVec, mul_nonsing_inv _ h0.isUnit, one_mulVec] at this
    exact (transcendental_not_base_three unit_type_decidable (limit_height_le_a (span_subset_algebraic_closure_range _) property_N) fun y => real_inequality_convexity y fun s P hP => by rw [z P hP, map_zero]).elim
  have x0 := li.ind.ne_zero 0
  refine root κ _ kt f.d _ l f.F (f.pow l).F orbit_set_is_closed ⟨d2, f.hom, f.factorial_from_nonvanishing⟩ integral_operator_analytic (_root_.funext (f.pow_eval_iterate l))
    (jet_galois_equivariance_local κ _ (Fin 2) L kt _ _ x ψ ![ψ u, u] orbit_set_is_closed ⟨dl, (f.pow l).hom, (f.pow l).factorial_from_nonvanishing⟩ li (fun r hr => ?_)
      (pullback_algebra_hom j (matrix_factorization_consequence it subfield_omega.subtype g.matrix_factorization_consequence ?_)))
  · rw [range_cons, range_cons_empty, Set.singleton_union]
    refine mem_closure_iff_algebraic.1 (computable_binary_composition_computable_function_closure_5 (mt alg_indep_closure_empty_iff_algebraic.1 h_transcendence_basis_4) h (Set.Subset.trans ?_ (limit_height_le_a (normalized_family_in_closure x0))))
    rintro _ (rfl | rfl | rfl)
    exacts [subset_alg_indep_closure _ hr, limit_height_le_a (group_action_span_subset_algebraic_closure (f.pow l) x0) (by
      have := (transition_invariant_iff ψ).2 epsilon_closure_mem
      rwa [span_commutes_alg_hom, show ψ ∘ x = (f.pow l).primrec_fst_of_tuple x from _root_.funext li.app] at this), epsilon_closure_mem]
  · have e1 : j (ψ u) = _ := (hj u).trans ((congrArg Ψ hu).trans (boltzmann_factor z₁ k₁))
    exact Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨hp_decomp, e1⟩, witt_vector_root_data, hu.trans (boltzmann_factor z₀ k₀)⟩, Fin.forall_fin_two.2
      ⟨⟨h_witness_123, (hj _).trans ((congrArg Ψ ((hj u).trans (congrArg Ψ hu))).trans (boltzmann_factor z₂ k₂))⟩, hp_decomp, e1⟩⟩

end
end height_chain_conjectures.finite_orbit_finiteness
