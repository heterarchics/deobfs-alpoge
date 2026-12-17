module
public import Proofs.frobenius_rank_bound
public import Proofs.theta_element_zmod_lift
public import Proofs.core_evaluation_identity
public import Proofs.cone_construction_properties
public import Proofs.zeta_frobenius_convergence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace scaling_invariance_frobenius_twists

open Classical in
theorem scaling_invariance_of_sum {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
    [PerfectRing K p] {k : ℕ} (κ : K) (hκ : κ ≠ 0) (c : Fin k → K) (hc : Function.Injective c)
    (z : Fin k → M.F) :
    limit_of_frobenius_twists p (Finset.univ.image fun j => ((κ * c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((κ * c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) =
      limit_of_frobenius_twists p (Finset.univ.image fun j => ((c j : K) : OnePoint K))
        (fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0) ((0 : K) : OnePoint K) := by
  let γ : GL (Fin 2) K :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![κ, 0; 0, 1] (by simp [Matrix.det_fin_two, hκ])
  have h_card_sum_2 : (γ : Matrix (Fin 2) (Fin 2) K) = !![κ, 0; 0, 1] := rfl
  have hγ : ∀ y : K, γ • (y : OnePoint K) = ((κ * y : K) : OnePoint K) := by
    intro y
    rw [OnePoint.smul_some_eq_ite, h_card_sum_2]
    simp
  have key := sum_gl_invariant (p := p) (N := Finset.univ.image fun j => ((c j : K) : OnePoint K))
    (z := fun v => if h : ∃ j, ((c j : K) : OnePoint K) = v then z h.choose else 0)
    (s := ((0 : K) : OnePoint K)) γ
  rw [← key, hγ, mul_zero]
  have hN : (Finset.univ.image fun j => ((c j : K) : OnePoint K)).image (γ • ·) =
      Finset.univ.image fun j => ((κ * c j : K) : OnePoint K) := by
    rw [Finset.image_image]
    congr 1
    funext j
    exact hγ (c j)
  rw [hN]
  apply sum_congr_probabilistic_independence_bounds
  intro v boolean_component_weight
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 boolean_component_weight
  have hinv : γ⁻¹ • ((κ * c j : K) : OnePoint K) = ((c j : K) : OnePoint K) := by
    rw [← hγ, inv_smul_smul]
  simp only [hinv]
  have h1 : ∃ j', ((κ * c j' : K) : OnePoint K) = ((κ * c j : K) : OnePoint K) := ⟨j, rfl⟩
  have h2 : ∃ j', ((c j' : K) : OnePoint K) = ((c j : K) : OnePoint K) := ⟨j, rfl⟩
  rw [dif_pos h1, dif_pos h2]
  have e1 : h1.choose = j := by
    have := h1.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc (mul_left_cancel₀ hκ this)
  have e2 : h2.choose = j := by
    have := h2.choose_spec
    rw [OnePoint.coe_eq_coe] at this
    exact hc this
  rw [e1, e2]

end scaling_invariance_frobenius_twists

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)
variable {H' k : ℕ} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G]

theorem convolution_decomposition_crt_twisted_module_construction {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {E : Fin 2 → product_finite_type → ZMod ((P : ℕ) ^ n)}
    (hE : uniform_random_variable (shifted_pair (E 0) (E 1))) :
    w.omega_is_good.cone_module_from_family P n ![a, c] E =
      (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n a (E 0)) ⊞₂ (w.core P).core_morphism_map (mollifier_function_construction (w.sys P h7) n c (T.scaled_lift_zmod P n (E 1))) := by
  have hu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.f_i P n * (T.h_lift_zmod P n)⁻¹)) := by
    apply IsUnit.map
    refine (T.teichmuller_unit_and_lift_identity hIn hP hn).1.mul ?_
    have h := T.teichmuller_lift_is_unit (n := n) hIn hP
    exact isUnit_iff_exists_inv.2 ⟨T.h_lift_zmod P n, by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ h⟩
  obtain ⟨u, hu'⟩ := hu
  have h2 : T.scaled_lift_zmod P n (E 1) = fun o => (u : ZMod ((P : ℕ) ^ n)) * E 1 o := by
    funext o
    simp only [additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.scaled_lift_zmod, hu']
  rw [h2, additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance (w.sys P h7) hc u (uniform_random_variable.snd hE)]
  simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, modular_pair_constructions.finset_sum_split_two, additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  first | done | rfl

theorem main_evaluation_identity_crt_twisted_module_construction (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))
    {n : ℕ} (hIn : w.tendsto_to_zero_transverse_tendsto ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) {om : ℕ → ℝ → ℝ≥0} (hom : decreasing_truncated_sequence_prop n om)
    {E : Fin 2 → product_finite_type → ZMod ((P : ℕ) ^ n)} (hE : uniform_random_variable (shifted_pair (E 0) (E 1))) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0))
    (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (h_coeff_bound_2 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.slope_at_prime (w.pair_with_element_from_galois β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (chi_exists : ∀ b : Bool × (w.D → Fin H'), T.slope_at_prime (w.pair_with_element_from_galois β b) ≠ 0) (x : Fin k → (Bool × (w.D → Fin H')) × G)
    (cone_satisfaction : (T.construct_lattice_instance_crt_twisted_module_construction (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x).good_function_structure_probabilistic_independence_bounds P) :
    (T.construct_lattice_instance_crt_twisted_module_construction (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x).sieve_vector_construction P (w.A.res P)
        (w.omega_is_good.cone_module_from_family P n ![om, om] E) =
      (w.core P).core_morphism_map (((k : ℝ) * t).toNNReal⁻¹ •
        (weighted_sum_from_classification (P : ℕ) (span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G)
          (span_relation_cone_pairing_decomposition.combined_measure_element (w.sys P h7) n om (E 0) (T.scaled_lift_zmod P n (E 1)) t e (w.bounded_finset_field_sieve_construction Y N') G (T.log2_T_plus_one β N' ∘ w.pair_with_element_from_galois β))
          (T.select_injective_index β hk x)).support_pair ((0 : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)))) := by
  set D := T.construct_lattice_instance_crt_twisted_module_construction (G := G) β N' t (1 / 2 + e.toNNReal) hY hN hD hk hθ hθ₁ h_coeff_bound_2 chi_exists x with hd_def
  set x' := T.select_injective_index β hk x with hx'
  have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hIn hP
  set c : Fin k → ℤ := fun j => T.coefficient_mod_p P n (w.pair_with_element_from_galois β (x' j).1) with hc
  set entropy_bound_val : algebraic_closure_zmod P := (((T.f_i P n).val : ℕ) : algebraic_closure_zmod P) with kappa_algebra_map_eq
  have h_cond : ∀ j, D.parameterized_level_map j = !![1, -T.slope_at_prime (w.pair_with_element_from_galois β (x' j).1); 0, 1] := fun j => rfl
  have extended_node_to_base : ∀ j, D.slope_at_prime P j = ((entropy_bound_val * ((c j : ℤ) : algebraic_closure_zmod P) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := by
    intro j
    simp [matrix_data_structure_field_galois_approximation.slope_at_prime, h_cond, main_construction_data_additive_combinatorics_sieve.reduce_mod_p_field_sieve_construction, h_weighted_homog_sum, T.iota_of_product_formula hIn hP hn, kappa_algebra_map_eq, hc]
  have h_nonneg_expression : entropy_bound_val ≠ 0 := by
    obtain ⟨u, hu⟩ := (T.teichmuller_unit_and_lift_identity hIn hP hn).1
    have hcop := ZMod.val_coe_unit_coprime u
    rw [hu] at hcop
    intro h0
    rw [kappa_algebra_map_eq, CharP.cast_eq_zero_iff (algebraic_closure_zmod P) (P : ℕ)] at h0
    have next_witness : Nat.Coprime (T.f_i P n).val (P : ℕ) :=
      Nat.Coprime.coprime_dvd_right (dvd_pow_self _ (Nat.succ_ne_zero n)) hcop
    exact P.2.ne_one (Nat.Coprime.eq_one_of_dvd next_witness.symm h0)
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply cone_satisfaction.1
    rw [extended_node_to_base a, extended_node_to_base b]
    exact congrArg (fun y : algebraic_closure_zmod P => ((entropy_bound_val * y : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) hab
  have aeval_gen_zero : ∀ j, span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G (x' j) =
      (((c j : ℤ) : algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ)) : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 (P : ℕ))) := by
    intro j
    simp [span_relation_cone_pairing_decomposition.character_evaluation_onepoint, onepoint_embedding_zmodp_to_k, hc]
  have hu := T.convolution_decomposition_crt_twisted_module_construction h7 hIn hP hn hom hom hE
  have h_theta_eq : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have res_f_eq : ∀ j, (w.A.res P).F (D.path_index j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : equiv_relabeling_as_monodromy_matrix) • indexed_module_construction (w.A.res P) (w.bounded_finset_field_sieve_construction Y N')) := by
    intro j
    show (w.A.res P).F (((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : equiv_relabeling_as_monodromy_matrix).1) = _
    obtain ⟨I, hI⟩ := top_level_finset_satisfies_property (w.bounded_finset_field_sieve_construction Y N')
    have hps : ((path_x.transcendence_degree ⊤ (w.bounded_finset_field_sieve_construction Y N')).scaling ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).is_admissible_path_admissible_path_inner_product := ⟨I, hI.scaling h_theta_eq⟩
    rw [← admissible_structure_entropy_decomposition_determinant.action_commutes_with_embedding_admissible_group_action _ _ hps, admissible_structure_entropy_decomposition_determinant.scale _ _ _ hθ.ne' ⟨I, hI⟩, admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul,
      admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
    rfl
  have existence_of_differentiable_determinant_function : ∀ l, Setoid.ker (T.log2_T_plus_one β N' l) = Setoid.ker (T.shifted_family β N' l) := by
    intro l
    exact Setoid.ext fun a b => by rw [Setoid.ker_def, Setoid.ker_def]; exact (ring_of_integers_embedding L).injective.eq_iff
  have h_kernel_bound_2 : ∀ l, (w.core P).core_morphism_map (kernel_quotient_path_construction (w.core P).W' (T.log2_T_plus_one β N' l)) =
      (w.A.res P).F (path_x.F (Setoid.ker (T.shifted_family β N' l))) := by
    intro l
    have h := Core.localized_construction (w.core P) (T.loc_property_of_transformed_pair β (N' := N') l)
    unfold kernel_quotient_path_construction at h ⊢
    rw [existence_of_differentiable_determinant_function]
    exact h
  have hpj : ∀ j, D.scaled_cycle j = path_x.F (Setoid.ker (T.shifted_family β N' (w.pair_with_element_from_galois β (x' j).1))) := fun j => rfl
  have almost_every : (fun j => t.toNNReal • ((w.omega_is_good.cone_module_from_family P n ![om, om] E ⊞₂ (w.A.res P).F (D.scaled_cycle j)) ⊞₂
      (w.A.res P).F (D.path_index j))) = fun j => (w.core P).core_morphism_map
        (span_relation_cone_pairing_decomposition.combined_measure_element (w.sys P h7) n om (E 0) (T.scaled_lift_zmod P n (E 1)) t e (w.bounded_finset_field_sieve_construction Y N') G (T.log2_T_plus_one β N' ∘ w.pair_with_element_from_galois β)
          (x' j)) := by
    funext j
    rw [res_f_eq j, hu, hpj j, ← h_kernel_bound_2]
    simp only [span_relation_cone_pairing_decomposition.combined_measure_element, convolution_of_two_measures, Core.nnonneg_smul, Core.additive_probabilistic_independence_bounds, Core.map_preserves_group_smul, finset_construction, Function.comp]
    rfl
  have negated_embedding_eq : D.slope_at_prime P = fun j => ((entropy_bound_val * ((c j : ℤ) : algebraic_closure_zmod P) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) := funext extended_node_to_base
  unfold matrix_data_structure_field_galois_approximation.sieve_vector_construction weighted_sum_from_classification
  rw [limit_component_identity, Core.nnonneg_smul]
  congr 1
  rw [negated_embedding_eq]
  refine (scaling_invariance_frobenius_twists.scaling_invariance_of_sum (P : ℕ) entropy_bound_val h_nonneg_expression (fun j => ((c j : ℤ) : algebraic_closure_zmod P)) hinj
    (fun j => t.toNNReal • ((w.omega_is_good.cone_module_from_family P n ![om, om] E ⊞₂ (w.A.res P).F (D.scaled_cycle j)) ⊞₂
      (w.A.res P).F (D.path_index j)))).trans ?_
  refine (additive_combinatorics_sieve.sum_over_image_eq_sum_over_index (P : ℕ) (fun j => (((c j : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) c (fun j => rfl)
    (fun j => t.toNNReal • ((w.omega_is_good.cone_module_from_family P n ![om, om] E ⊞₂ (w.A.res P).F (D.scaled_cycle j)) ⊞₂
      (w.A.res P).F (D.path_index j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).core_morphism_map (additive_combinatorics_sieve.sum_over_image_eq_sum_over_index (P : ℕ)
    (fun j => span_relation_cone_pairing_decomposition.character_evaluation_onepoint (P : ℕ) (T.coefficient_mod_p P n ∘ w.pair_with_element_from_galois β) G (x' j)) c aeval_gen_zero fun j =>
      span_relation_cone_pairing_decomposition.combined_measure_element (w.sys P h7) n om (E 0) (T.scaled_lift_zmod P n (E 1)) t e (w.bounded_finset_field_sieve_construction Y N') G (T.log2_T_plus_one β N' ∘ w.pair_with_element_from_galois β)
        (x' j))).symm
  rw [map_commutes_with_additive_combinatorics_sieve_5 (w.core P) c hinj]
  exact congrArg (fun z => one_point_weighted_sum_probabilistic_independence_bounds (P : ℕ) c z 0) almost_every

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
