import Proofs.k_data_frame_bundle
import Proofs.valuation_height_comap

set_option autoImplicit false
noncomputable section
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set derivation_approximation_framework derivation_approximation_framework.valuation_membership_derivation_extension
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

namespace ideal_saturation_main_theorems.K.valuation_invariance_weighted_bounds

theorem step_indicator_diff_orthogonal_pair_lattice_steps {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (kronecker_delta_index : 0 < w) (period_matrix_col0 : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos kronecker_delta_index m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' period_matrix_col0 l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem monoid_inequality_bound (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (rel : derivation_approximation_framework.poly_property_implication) (pow : derivation_approximation_framework.steinberg_definition) (diag : valuation_subring_compatibility_derivation_valuation_framework) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (tangent_struct : tangent_space_structure t D₀) (rel_n_e_definable : tangent_space_structure y D) (holds_commutation_under_algebra_map : algebraic_elements_in_bottom Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : transcendence_basis_special_element k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (unit_type_decidable : IsTranscendenceBasis k u) (iterated_power_tower_bounded_height_finiteness : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : good_reduction_existence ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : valuation_function_type Ω R} (good : derivation_compatibility_condition_derivation_approximation_framework k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (wronskian_2x2 D₀ u) * wronskian_2x2 D w ^ (n + 1)) ^ m) ∈ O := by
  have := mv_poly_zero_coeff k Ω
  obtain ⟨integrality_condition_galois_lattice_torsion, cross_product_pair_polynomial_degree_height_tower⟩ := adjugate_matrix_from_b main_result_6_2 tangent_struct.fg unit_type_decidable
  obtain ⟨arithmetic_expression_p_a_N, mono_product_construction⟩ := adjugate_matrix_from_b main_result_6_2 rel_n_e_definable.fg iterated_power_tower_bounded_height_finiteness
  have ring_int_embedding := (valuation_ratio_of_bases main_result_6_2 tangent_struct cross_product_pair_polynomial_degree_height_tower).1
  have aeval_ring_hom_transcendence_composite_result := (valuation_ratio_of_bases main_result_6_2 rel_n_e_definable mono_product_construction).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R rel_n_e_definable.fg holds_commutation_under_algebra_map L _ ι P
  have monotone_in_g_independence_valuation := field_extension_finitely_generated.trans tangent_struct.fg fL
  obtain ⟨E, lift_to_zmod_p_pow⟩ := adjugate_matrix_from_b main_result_6_2 fL (tb κ y rel_n_e_definable.tb)
  obtain ⟨def_weighted_class, weighted_derivative_combination⟩ := adjugate_matrix_from_b main_result_6_2 monotone_in_g_independence_valuation (transcendence_basis_glue tangent_struct.tb lift_to_zmod_p_pow.tb)
  obtain ⟨D₁, f₁⟩ := adjugate_matrix_from_b main_result_6_2 monotone_in_g_independence_valuation (transcendence_basis_glue unit_type_decidable (tb κ w iterated_power_tower_bounded_height_finiteness))
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w arithmetic_expression_p_a_N tangent_struct.fg unit_type_decidable mono_product_construction holds_commutation_under_algebra_map O i₀ hd n L ι P
  have e := sum_product_algebra_identity (fun _ => AlgHom.id Ω R) a φ p β (wronskian_2x2 D₀ u) (wronskian_2x2 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' h_comap_bound => ?_
  obtain ⟨height_data_distance, -, ⟨ϖ, un⟩, -, le, -⟩ := valuation_extension_property_instance k L monotone_in_g_independence_valuation _ O' _ _ h_comap_bound.1
  obtain ⟨x, hx, q⟩ := good def_weighted_class weighted_derivative_combination O' height_data_distance ϖ un
  have hb := height_bound_preserved_under_comap (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← h_comap_bound.2 0]
    simp) hβ
  have index_three : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((height_pos_derivation_approximation_framework _ _).trans_le hb)
  have hx1 : O'.valuation (wronskian_2x2 D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(valuation_ratio_of_bases main_result_6_2 weighted_derivative_combination f₁).2 x, main_existence_theorem_homogeneous_approximation_4 rel tangent_struct lift_to_zmod_p_pow weighted_derivative_combination, power_sum_product_bound rel_n_e_definable ι lift_to_zmod_p_pow, map_mul, map_pow, map_mul] at q
  rw [sum_product_algebra_identity, divisibility_iff_dvd _ (mul_ne_zero (pow_ne_zero _ index_three) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 ring_int_embedding)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 aeval_ring_hom_transcendence_composite_result)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact step_indicator_diff_orthogonal_pair_lattice_steps (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem box_eqv {O : ValuationSubring R} {u : κ → R} {i : κ} (h : transcendence_basis_special_element k O u i) (e : τ ≃ κ) : transcendence_basis_special_element k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end ideal_saturation_main_theorems.K.valuation_invariance_weighted_bounds

namespace ideal_saturation_main_theorems.K
open valuation_invariance_weighted_bounds

theorem main_implication_chain_derivation_valuation_framework_4 : k_data_bundle_structure → valuation_extension_with_triviality → polynomial_membership_under_valuation → valuation_subring_compatibility_derivation_valuation_framework → decomposition_data_ball_containment_transcendence := by
  intro o group_span_via_action dg fourier_transform_sum_a_identity Ω R _ _ _ _ _ _ d r q t z D y μ fg tb G_composition ge open_ball sc_iterate_predicate
  classical
  have := mv_poly_zero_coeff dual_algebraic_closure_Q Ω
  obtain ⟨ν, cross_term_matrix, n1, real_combined_power_bound⟩ := group_span_via_action Ω R d r q t z D y μ fg tb G_composition ge open_ball sc_iterate_predicate
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.main_result_from_power_and_bound Ω R _ _ t z D ν fg tb G_composition ge cross_term_matrix
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb G_composition ge open_ball sc_iterate_predicate l r' b ψ
  obtain ⟨D₀, f₀⟩ := adjugate_matrix_from_b o.main_result_6_2 fg tb
  have monotone_in_g_independence_valuation := field_extension_finitely_generated.trans fg G_composition.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, transcendence_basis_special_element dual_algebraic_closure_Q O u i → ¬ Over Ω O →
      ∀ s, universal_embedding_property dual_algebraic_closure_Q Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        derivation_compatibility_condition_derivation_approximation_framework dual_algebraic_closure_Q ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          tale_point_data D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), transcendence_basis_special_element dual_algebraic_closure_Q O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, ratio_le_sum_cross⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((transcendence_basis_glue tb G_composition.tb).cardinalMk_eq ratio_le_sum_cross.1)
    obtain ⟨u, w, i₀, hd, hd₀, valuation_bound_7, iterated_power_tower_bounded_height_finiteness⟩ := (o.implies_valuation_bound_transcendence_basis_replacement dual_algebraic_closure_Q Ω R monotone_in_g_independence_valuation _ _ t _ O _ tb (box_eqv ratio_le_sum_cross e)).resolve_left no
    obtain ⟨β, -, index_three, eβ⟩ := height_attained b (O.comap (algebraMap Ω R))
    obtain ⟨integrality_condition_galois_lattice_torsion, cross_product_pair_polynomial_degree_height_tower⟩ := adjugate_matrix_from_b o.main_result_6_2 fg hd₀.1
    obtain ⟨arithmetic_expression_p_a_N, mono_product_construction⟩ := adjugate_matrix_from_b o.main_result_6_2 G_composition.fg iterated_power_tower_bounded_height_finiteness
    have ring_int_embedding := (map_ne_zero (algebraMap Ω R)).2 (valuation_ratio_of_bases o.main_result_6_2 f₀ cross_product_pair_polynomial_degree_height_tower).1
    have aeval_ring_hom_transcendence_composite_result := (valuation_ratio_of_bases o.main_result_6_2 G_composition mono_product_construction).1
    have box_power := (map_ne_zero (algebraMap Ω R)).2 index_three
    have p0 := (map_ne_zero (algebraMap Ω R)).2 valuation_bound_7.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (wronskian_2x2 D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.valuation_extension_property_instance dual_algebraic_closure_Q R monotone_in_g_independence_valuation _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := monoid_inequality_bound o.main_result_6_2 o.valuation_extension_property_instance o.rel o.pow fourier_transform_sum_a_identity f₀ G_composition ge hd hd₀.1 iterated_power_tower_bounded_height_finiteness P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← divisibility_iff_dvd _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ g_at_base hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, g_at_base O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R G_composition.fg (Fin (s + 1))
  let _ : Algebra dual_algebraic_closure_Q L := ((algebraMap Ω L).comp (algebraMap dual_algebraic_closure_Q Ω)).toAlgebra
  have : IsScalarTower dual_algebraic_closure_Q Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have epsilon_choice_satisfies_compatible := o.differential_ideal_condition_holds_algebraic_independence_transfer_4 Ω R G_composition.fg _ z D G_composition μ
    obtain ⟨U, hU⟩ := (epsilon_choice_satisfies_compatible (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), type_g D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, type_g D μ m (fun _ => 1) (ψ j) := fun j O height_data_distance => n1 O height_data_distance ▸ hψ j O height_data_distance
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((epsilon_choice_satisfies_compatible _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, h_teichmuller_rep, -⟩ := o.pow.2 Ω R G_composition.fg ge L _ ι P
  obtain ⟨def_weighted_class, weighted_derivative_combination⟩ := adjugate_matrix_from_b o.main_result_6_2 (field_extension_finitely_generated.trans fg fL) (transcendence_basis_glue tb (h_teichmuller_rep _ z G_composition.tb))
  have mem := hb' m s L ι P a def_weighted_class weighted_derivative_combination (fun O' height_data_distance h1 h2 => by
    have := height_data_distance.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : proper_analytic_action_data O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good def_weighted_class weighted_derivative_combination O' height_data_distance ϖ un
    rw [real_combined_power_bound _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (ht_monotone_in_diameter le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.valuation_extension_property_instance dual_algebraic_closure_Q R monotone_in_g_independence_valuation _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have aeval_ring_hom_transcendence_composite_result : wronskian_2x2 D z = 1 := by
    rw [wronskian_2x2, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (G_composition.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [aeval_ring_hom_transcendence_composite_result] using mem⟩

end ideal_saturation_main_theorems.K
