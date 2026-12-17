module
public import Proofs.commuting_derivations_height
public import Proofs.fast_growing_iterate_bounds
public import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval curried_module independent_under_derivations)
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) (hg : g ≤ g') :
    main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem approximation_monotone_in_degree_approximation_ring_operations {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb hg, he⟩

private theorem structure_degree_bound_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} (h : X.size_bound_class g) (hg : g ≤ g') : X.size_bound_class g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => approximation_monotone_in_degree_approximation_ring_operations (h.size.1 j) hg,
    fun l => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.1 l) hg, fun i => approximation_monotone_in_degree_approximation_ring_operations (h.size.2.2 i) hg⟩

private theorem height_nonneg_height_reduction_main_theorem (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem mono_exponent_x {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' e e' : ℕ} {J : ℝ} (h : X.valuation_compatibility_state_machine_expansion g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.valuation_compatibility_state_machine_expansion g' e' J := by
  obtain ⟨hs, ht, group_action_jet_smoothness, hgen⟩ := h
  have left_kernel_of_one_minus_eps : 0 ≤ J := (Nat.cast_nonneg e).trans group_action_jet_smoothness.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have coroot_commutes_with_other_e : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨structure_degree_bound_monotone hs hg, ⟨fun l => (ht.1 l).trans (mul_le_mul_of_nonneg_right hg' left_kernel_of_one_minus_eps),
    fun i => (ht.2 i).trans (mul_le_mul_of_nonneg_right hg' left_kernel_of_one_minus_eps)⟩,
    ⟨coroot_commutes_with_other_e.trans group_action_jet_smoothness.1, fun k => (mul_le_mul_of_nonneg_right coroot_commutes_with_other_e (height_nonneg_height_reduction_main_theorem _)).trans (group_action_jet_smoothness.2 k)⟩,
    fun f hf => hgen f (approximation_monotone_in_degree_approximation_ring_operations hf he)⟩

private theorem finset_property_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {Φ : Finset X.K} (h : X.fiber_data_structure g Φ) (hg : g ≤ g') :
    X.fiber_data_structure g' Φ :=
  ⟨⟨h.1.1.trans hg, fun x hx => approximation_monotone_in_degree_approximation_ring_operations (h.1.2 x hx) hg⟩, h.2.1, h.2.2⟩

private theorem has_derivatives_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K}
    (h : X.vertical_independent g v) (hg : g ≤ g') : X.vertical_independent g' v :=
  ⟨h.1, h.2.1, fun a i => approximation_monotone_in_degree_approximation_ring_operations (h.2.2 a i) hg⟩

private theorem span_derivations_vanish {K : Type} [Field K] [CharZero K] {s : Set (Derivation ℚ K K)} {x : K}
    (hs : ∀ d ∈ s, d x = 0) {d : Derivation ℚ K K} (hd : d ∈ Submodule.span K s) : d x = 0 := by
  induction hd using Submodule.span_induction with
  | mem d h => exact hs d h
  | zero => simp
  | add d e _ _ hd he => simp [hd, he]
  | smul c d _ hd => simp [hd]

private theorem span_invariant_monotone {X : filtration_data_structure_submodule_filtration_floor_decomposition} {r g g' : ℕ} {v v' : Fin r → Derivation ℚ X.K X.K}
    (h_deformation : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v)) (h : X.completable_to_basis g v')
    (hg : g ≤ g') : X.completable_to_basis g' v := by
  obtain ⟨b, t, hb, ht, log_height_upper_bound_height_bounds_and_monotonicity, h_forall_b_y⟩ := h
  refine ⟨b, t, hb, ht, fun k => approximation_monotone_in_degree_approximation_ring_operations (log_height_upper_bound_height_bounds_and_monotonicity k) hg, fun a k => ?_⟩
  refine span_derivations_vanish (s := Set.range v') ?_ ?_
  · rintro d ⟨c, rfl⟩
    exact h_forall_b_y c k
  · rw [h_deformation]
    exact Submodule.subset_span ⟨a, rfl⟩

private theorem derivation_count_bound_derivation_lift_properties {G : ℕ → ℕ} (hvol : valuation_optimality_and_invariance G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {E : Finset Nat.Primes}
    {Φ : Finset X.K} {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {J : ℝ} (hr : X.valuation_compatibility_state_machine_expansion g (G g) J)
    (hΦ : X.fiber_data_structure g Φ) (boolean_component_weight : X.vertical_independent g v) : r ≤ g := by
  classical
  obtain ⟨f, hf, det_bound_divisibility, -⟩ := ((hvol X E Φ g (Fin r) v J hr hΦ boolean_component_weight).1 none).2.1
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra kernel_nonzero
    apply det_bound_divisibility
    unfold wronskian_determinant_diophantine_approximation_framework_2_2
    exact Matrix.det_zero_of_column_eq kernel_nonzero (fun i => by simp [hab])
  calc r = (Finset.univ : Finset (Fin r)).card := by simp
    _ ≤ Φ.card := Finset.card_le_card_of_injOn f (fun a _ => (hf a).1) hinj.injOn
    _ ≤ g := hΦ.1.1

private theorem from_composition {G : ℕ → ℕ} (f_is_additive : size_bound_class.entropy_admissibility G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {r k p : ℕ} (hX : X.size_bound_class p)
    (i : Fin (r + 1) → Fin X.s) (total_coeff_degree : (r + 1) * k ≤ p) (b : Fin (r + 1) → Fin k) :
    bounded_dependence_with_constant (G p) X.y (curried_module (X.T ∘ i) b) := by
  classical
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  let f : Fin (r + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j : ℕ)
  have hT : ∀ l, bounded_dependence_with_constant p E.y ((X.T ∘ i) l) := fun l => hX.size.2.2 (i l)
  refine (f_is_additive.2.1 E p (Fin (r + 1))).1 (X.T ∘ i) _ hT ⟨MvPolynomial.monomial f 1, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ j, f j ≤ ∑ _j : Fin (r + 1), k := Finset.sum_le_sum fun j _ => by simp [f, (b j).isLt.le]
      _ = (r + 1) * k := by simp
      _ ≤ p := total_coeff_degree
  · rw [MvPolynomial.support_monomial]
    simp [Nat.one_le_two_pow]
  · simp
  · simp [Nat.one_le_two_pow]
  · simp
  · simp only [map_one, one_mul, MvPolynomial.aeval_monomial, map_one]
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, curried_module]

private theorem nonvanishing_combination {G : ℕ → ℕ} (h_combined_condition : nonvanishing_minor_existence) (f_is_additive : size_bound_class.entropy_admissibility G) (complex_sign_to_zmod2 : ultrafilter_limit_field_axioms G)
    (h_derivation_lift_bound : derivation_valuation_bound_derivation_lift_properties G) {X : filtration_data_structure_submodule_filtration_floor_decomposition} {r k p q : ℕ} {v : Fin r → Derivation ℚ X.K X.K} {i : Fin (r + 1) → Fin X.s}
    {J : ℝ} (point_map_eval : p ≤ G p) (h_g_iterate_bound : G p ≤ G (G p)) (hX : X.size_bound_class p) (boolean_component_weight : X.vertical_independent p v) (total_coeff_degree : (r + 1) * k ≤ p)
    (hcard : k ^ (r + 1) ≤ G p) (hq : G (G (G p)) ≤ q) (h_ggp_le_q : G (G p) ≤ q) (group_decomp_witness : q ≤ G q) (h_val_compat_2 : X.valuation_compatibility_state_machine_expansion q (G q) J)
    (hind : independent_under_derivations v (curried_module (k := k) (X.T ∘ i))) (y : (Fin (r + 1) → Fin k) → ℚ) (hy : y ≠ 0) :
    ∃ (m : ℕ) (a : Fin m → Fin r), m < k ^ (r + 1) ∧
      ∑ b, y b * X.z.val (product_eval (v ∘ a) (curried_module (X.T ∘ i) b)) ≠ 0 := by
  classical
  obtain ⟨mm, a, hmm, det_bound_divisibility⟩ := h_combined_condition X.K r (Fin (r + 1) → Fin k) v (curried_module (X.T ∘ i)) hind
  have witness_3 : card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  set M : Matrix (Fin (r + 1) → Fin k) (Fin (r + 1) → Fin k) X.K :=
    Matrix.of fun b l => product_eval (v ∘ a b) (curried_module (X.T ∘ i) l) with matrix_def_proof
  let E : alg_indep_data_algebraic_independence_bounding := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  have hentry : ∀ b l, bounded_dependence_with_constant (G (G p)) X.y (M b l) := by
    intro b l
    refine h_derivation_lift_bound X (G p) (mm b) (v ∘ a b) _ (structure_degree_bound_monotone hX point_map_eval) ((hmm b).le.trans (witness_3 ▸ hcard)) ?_
      (from_composition f_is_additive hX i total_coeff_degree l)
    intro c
    exact ⟨boolean_component_weight.1 (a b c), fun j => approximation_monotone_in_degree_approximation_ring_operations (boolean_component_weight.2.2 _ _) point_map_eval⟩
  have bounded_dep_2 : bounded_dependence_with_constant (G (G (G p))) X.y M.det :=
    (f_is_additive.2.1 E (G (G p)) (Fin (r + 1) → Fin k)).2 M (by rw [witness_3]; exact hcard.trans h_g_iterate_bound) hentry
  have h_z_nonzero : X.z.val M.det ≠ 0 :=
    (((complex_sign_to_zmod2 X q J).2 h_val_compat_2 M.det (approximation_monotone_in_degree_approximation_ring_operations bounded_dep_2 hq)).1) det_bound_divisibility
  have hmem : ∀ b l, M b l ∈ X.z.A := fun b l =>
    h_val_compat_2.2.2.2 _ (approximation_monotone_in_degree_approximation_ring_operations (hentry b l) (h_ggp_le_q.trans group_decomp_witness))
  rw [bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity.val_map_det X.z M hmem] at h_z_nonzero
  have kernel_nonzero : (M.map X.z.val).mulVec y ≠ 0 := by
    intro h
    apply hy
    apply Matrix.mulVec_injective_of_det_ne_zero h_z_nonzero
    rw [h, Matrix.mulVec_zero]
  obtain ⟨b, hb⟩ := Function.ne_iff.mp kernel_nonzero
  refine ⟨mm b, a b, by rw [← witness_3]; exact hmm b, fun h => hb ?_⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrix_def_proof, Matrix.of_apply, Pi.zero_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem iterate_seven_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    G g + (g + 1) * (3 + (g + 1) * g) ≤ G^[7] g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_double_iterate g)) hi
  have h0 : g ≤ G^[2] g := hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g
  have h1 : g + 1 ≤ G^[3] g := hG.c_plus_8_le_C h0 (hc 1 (by norm_num) 2 le_rfl)
  have h2 : (g + 1) * g ≤ G^[4] g := hG.entropy_subadditive h1 (hG.up h0 (by norm_num))
  have h3 : 3 + (g + 1) * g ≤ G^[5] g := hG.c_plus_8_le_C (hc 3 (by norm_num) 4 (by norm_num)) h2
  have h4 : (g + 1) * (3 + (g + 1) * g) ≤ G^[6] g := hG.entropy_subadditive (hG.up h1 (by norm_num)) h3
  have h5 : G g ≤ G^[6] g := hG.up (i := 1) le_rfl (by norm_num)
  exact hG.c_plus_8_le_C h5 h4

private theorem iterate_bound_via_N {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g g₂ h_prime N : ℕ} (hg₂ : g₂ ≤ G^[7] g) (ell_i0_ne_zero : h_prime = G^[6] g₂)
    (hN : N = 2 ^ G^[2] g₂ * (G h_prime + 1) + 1) : G^[N + 1] h_prime ≤ iterated_99_composition G g := by
  have hc : ∀ c ≤ 1000, ∀ i, 2 ≤ i → c ≤ G^[i] g := fun c hc i hi => hG.up (hc.trans (hG.thousand_le_double_iterate g)) hi
  have a1 : G^[2] g₂ ≤ G^[9] g := hG.up (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 2 hg₂) (by norm_num)
  have a2 : 2 ^ G^[2] g₂ ≤ G^[10] g := hG.two_pow_le_next_iterate a1
  have a3 : h_prime ≤ G^[13] g := ell_i0_ne_zero ▸ hG.up (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 6 hg₂) (by norm_num)
  have a_le_t_minus_invR_times_J_with_Q : G h_prime ≤ G^[14] g := hG.iterate_bound_apply_g a3
  have ackermann_bound_by_A : G h_prime + 1 ≤ G^[15] g := hG.c_plus_8_le_C a_le_t_minus_invR_times_J_with_Q (hc 1 (by norm_num) 14 (by norm_num))
  have iterate_ack_four_le_ack_six : 2 ^ G^[2] g₂ * (G h_prime + 1) ≤ G^[16] g := hG.entropy_subadditive (hG.up a2 (by norm_num)) ackermann_bound_by_A
  have a7 : 2 ^ G^[2] g₂ * (G h_prime + 1) + 15 ≤ G^[17] g := hG.c_plus_8_le_C iterate_ack_four_le_ack_six (hc 15 (by norm_num) 16 (by norm_num))
  have h_n_plus_14 : N + 1 + 13 = 2 ^ G^[2] g₂ * (G h_prime + 1) + 15 := by rw [hN]
  have iterated_ackermann_bound_galois_descent_iterated_bounds : N + 1 + 13 ≤ G^[99] g := hG.up (i := 17) (h_n_plus_14.le.trans a7) (by norm_num)
  exact (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 (N + 1) a3).trans (hG.iterate_le_bounded_iterate iterated_ackermann_bound_galois_descent_iterated_bounds)

theorem wronskian_dependence_condition_main : wronskian_dependence_condition_proposition := by
  intro h_combined_condition G G' hGG' f_is_additive complex_sign_to_zmod2 h_complex_sign_2 h_derivation_lift_bound comm indep small h_order order X E Φ r g v J h_val_compat_2 hΦ boolean_component_weight h_rho_short
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  have h_level_relation_3 : ∀ b, iterated_99_composition G b ≤ G' b := fun b => by simpa using hGG'.2 b
  have hlift : Lift G G' := level_relation.lift (i := 0) hGG'
  have hJ' : (G' g : ℝ) ≤ J := h_val_compat_2.2.2.1.1
  have h_g_le_g_prime_2 : G g ≤ G' g := hlift.le (x := G g) (i := 1) le_rfl (by norm_num)
  have h_g_dominates : g + 2 ≤ G g := hG.frame_growth_lower_bound g
  have h_pos_2 : 0 < J := lt_of_lt_of_le (by exact_mod_cast (show 0 < G' g by omega)) hJ'
  obtain ⟨g₂, hg₂⟩ : ∃ g₂, g₂ = G g + (g + 1) * (3 + (g + 1) * g) := ⟨_, rfl⟩
  have h_iterate_bound_6 : g₂ ≤ G^[7] g := hg₂ ▸ iterate_seven_lower_bound hG g
  have h_mono_bound_2 : G g ≤ g₂ := by rw [hg₂]; omega
  have h_pos_zero_two : ∀ i ≤ 92, G^[i] g₂ ≤ G' g := fun i hi =>
    hlift.le (hG.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 i h_iterate_bound_6) (by omega)
  obtain ⟨k, hkle, transition_matrix_existence, h_j_bound_2⟩ := small g₂
  obtain ⟨h_prime, ell_i0_ne_zero⟩ : ∃ h_prime, h_prime = G^[6] g₂ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ G^[2] g₂ * (G h_prime + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = G^[N] h_prime := ⟨_, rfl⟩
  have const_fn_bound : G e ≤ G' g := by
    rw [he, ← Function.iterate_succ_apply' G N h_prime]
    exact (iterate_bound_via_N hG h_iterate_bound_6 ell_i0_ne_zero hN).trans (h_level_relation_3 g)
  have iterate_bound_5 : ∀ j ≤ N, G^[j] h_prime ≤ e := fun j hj => he ▸ hG.iterate_monotone_in_exponent_height_bounds_transfer hj le_rfl
  have heG : e ≤ G e := (hG.lower_tail_sup e).le
  have h_iterate_lower_bound : ∀ j, g₂ ≤ G^[j] h_prime := fun j =>
    (ell_i0_ne_zero ▸ hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 6 g₂ : g₂ ≤ h_prime).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg j h_prime)
  have h_iterate_bound_16 : ∀ j, G g ≤ G^[j] h_prime := fun j => h_mono_bound_2.trans (h_iterate_lower_bound j)
  have h_g_mul_l_mem : ∀ j, g ≤ G^[j] h_prime := fun j => (by omega : g ≤ G g).trans (h_iterate_bound_16 j)
  have independent_on_Z : g ≤ e := he ▸ h_g_mul_l_mem N
  have h_valuation_bound_15 : G g ≤ e := he ▸ h_iterate_bound_16 N
  have place_log_norm_eq : r ≤ g := derivation_count_bound_derivation_lift_properties h_complex_sign_2 (E := E) (mono_exponent_x h_val_compat_2 le_rfl h_g_le_g_prime_2) hΦ boolean_component_weight.1
  obtain ⟨v', h_indep_pair_8, h_deformation, hcomm, h_valuation_filtration⟩ := comm X r g e v J independent_on_Z (mono_exponent_x h_val_compat_2 le_rfl const_fn_bound) boolean_component_weight
  have invertible_bounded_for_all_fibers : ∀ Φ', X.fiber_data_structure e Φ' → Φ ⊆ Φ' → X.invertible_bounded E Φ' v' (-(J / (g + 1))) :=
    fun Φ' h₁ h₂ => h_valuation_filtration E Φ' _ h₁ (h_rho_short Φ' (finset_property_monotone h₁ (heG.trans const_fn_bound)) h₂)
  have g2_exceeds_bound : g₂ ≤ G g₂ := (hG.lower_tail_sup g₂).le
  rcases indep X r (G g₂) k v' (structure_degree_bound_monotone h_val_compat_2.1 ((by omega : g ≤ g₂).trans g2_exceeds_bound))
      (has_derivatives_monotone h_indep_pair_8 (h_mono_bound_2.trans g2_exceeds_bound)) hkle with hint | ⟨i, hind⟩
  · exact span_invariant_monotone h_deformation hint (h_pos_zero_two 2 (by norm_num))
  exfalso
  obtain ⟨y, hy0, h_y, h_homogeneous_in_set⟩ := h_j_bound_2 X r v' i J
    (mono_exponent_x h_val_compat_2 (by omega) (h_pos_zero_two 1 (by norm_num))) (has_derivatives_monotone h_indep_pair_8 h_mono_bound_2) hcomm
  have from_membership : k ≤ G^[1] g₂ := hkle
  have hr1 : r + 1 ≤ G^[1] g₂ := (by omega : r + 1 ≤ g₂).trans g2_exceeds_bound
  have total_coeff_degree : (r + 1) * k ≤ G^[2] g₂ := hG.entropy_subadditive hr1 from_membership
  have house_pow_le_pow_house : k ^ (r + 1) ≤ G^[2] g₂ := hG.two_pow_q_le_C from_membership hr1
  have h2g : g ≤ G^[2] g₂ := (by omega : g ≤ g₂).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g₂)
  have five_g_le_iterate : g ≤ G^[5] g₂ := (by omega : g ≤ g₂).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g₂)
  obtain ⟨m₀, a₀, hm₀, kernel_nonzero⟩ := nonvanishing_combination h_combined_condition f_is_additive complex_sign_to_zmod2 h_derivation_lift_bound (p := G^[2] g₂) (q := G^[5] g₂)
    (hG.lower_tail_sup _).le (hG.1 (hG.lower_tail_sup _).le) (structure_degree_bound_monotone h_val_compat_2.1 h2g)
    (has_derivatives_monotone h_indep_pair_8 (h_mono_bound_2.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g₂))) total_coeff_degree (house_pow_le_pow_house.trans (hG.lower_tail_sup _).le) le_rfl
    (hG.iterate_monotone_in_exponent_height_bounds_transfer (i := 4) (j := 5) (by norm_num) le_rfl) (hG.lower_tail_sup _).le
    (mono_exponent_x h_val_compat_2 five_g_le_iterate (h_pos_zero_two 6 (by norm_num))) hind y hy0
  have hex : ∃ m, ∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (product_eval (v' ∘ a) (curried_module (X.T ∘ i) b)) ≠ 0 :=
    ⟨m₀, a₀, kernel_nonzero⟩
  have find_min_le : Nat.find hex ≤ m₀ := Nat.find_min' hex ⟨a₀, kernel_nonzero⟩
  have g2k_le_find : g₂ * k ≤ Nat.find hex := by
    by_contra h
    obtain ⟨a, ha⟩ := Nat.find_spec hex
    exact ha (h_homogeneous_in_set _ (not_le.mp h) a)
  have h_find_le : Nat.find hex ≤ G^[2] g₂ := by omega
  have h_sum_bound_8 : r + 1 + k + Nat.find hex ≤ h_prime := by
    have h₁ : r + 1 + k ≤ G^[2] g₂ := hG.c_plus_8_le_C hr1 from_membership
    have h₂ : r + 1 + k + Nat.find hex ≤ G^[3] g₂ := hG.c_plus_8_le_C h₁ h_find_le
    exact h₂.trans (ell_i0_ne_zero ▸ hG.iterate_monotone_in_exponent_height_bounds_transfer (by norm_num) le_rfl)
  have reduce_polynomial_identity_to_S : ∀ j ≤ N, ∃ Ψ : Finset X.K, X.fiber_data_structure (G^[j] h_prime) Ψ ∧ Φ ⊆ Ψ ∧
      X.atom_2 E Φ v' + j * (J / 2 ^ Nat.find hex) ≤ X.atom_2 E Ψ v' := by
    intro j
    induction j with
    | zero => intro _; exact ⟨Φ, finset_property_monotone hΦ (h_g_mul_l_mem 0), subset_rfl, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨Ψ, hΨ, hsub, h_remainder⟩ := ih (by omega)
      have h_iterate_bound_24 : G (G^[j] h_prime) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G j h_prime]
        exact (iterate_bound_5 (j + 1) hj).trans (heG.trans const_fn_bound)
      obtain ⟨ker_cod_restrict, injectivity_proof, h_support_subset, cl_plus_aj_bound⟩ := order X E Ψ r (r + 1) k (Nat.find hex) (G^[j] h_prime) v' i y
        (J / (g + 1)) g J (mono_exponent_x h_val_compat_2 (h_g_mul_l_mem j) h_iterate_bound_24) hΨ (has_derivatives_monotone h_indep_pair_8 (h_iterate_bound_16 j))
        (h_sum_bound_8.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg j h_prime)) (fun l => h_val_compat_2.2.1.2 l)
        (invertible_bounded_for_all_fibers Ψ (finset_property_monotone hΨ (iterate_bound_5 j (by omega))) hsub) h_y
        (fun l hl a => by
          by_contra h
          exact Nat.find_min hex hl ⟨a, h⟩) (Nat.find_spec hex)
      refine ⟨ker_cod_restrict, by rw [Function.iterate_succ_apply']; exact injectivity_proof, hsub.trans h_support_subset, ?_⟩
      set m := Nat.find hex
      have weighted_summable_submodule : (g₂ : ℝ) * k ≤ m := by exact_mod_cast g2k_le_find
      have zmod_two : ((g : ℝ) + 1) * (3 + (g + 1) * g) ≤ g₂ := by rw [hg₂]; push_cast; linarith
      have parameter_bundle_sections : (r : ℝ) ≤ g := by exact_mod_cast place_log_norm_eq
      have coordinate_projection_convergence : (1 : ℝ) ≤ k := by exact_mod_cast transition_matrix_existence
      have compactness_and_coefficient_bounds : (G (G^[j] h_prime) : ℝ) ≤ J := (by exact_mod_cast h_iterate_bound_24 : (G (G^[j] h_prime) : ℝ) ≤ G' g).trans hJ'
      have hg1 : (0 : ℝ) < g + 1 := by positivity
      have hA : (3 + (g + 1) * g) * k * J ≤ m * (J / (g + 1)) := by
        rw [← mul_div_assoc, le_div_iff₀ hg1]
        have h₁ := mul_le_mul_of_nonneg_right zmod_two (by positivity : (0 : ℝ) ≤ k * J)
        have h₂ := mul_le_mul_of_nonneg_right weighted_summable_submodule h_pos_2.le
        linarith
      have hB : (k : ℝ) * (1 + ((r + 1 : ℕ) : ℝ) * g) * J ≤ k * (1 + (g + 1) * g) * J := by
        push_cast
        have : ((r : ℝ) + 1) * g ≤ (g + 1) * g := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h_inv_k_le_h_j : (0 : ℝ) ≤ k * J := by positivity
        have h₃ := mul_le_mul_of_nonneg_left this h_inv_k_le_h_j
        linarith
      have h_inv_k_le_h_j : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_pos_2.le coordinate_projection_convergence
      have hΔ : J ≤ 2 ^ m * (X.atom_2 E ker_cod_restrict v' - X.atom_2 E Ψ v') := by linarith
      have delta_ne_zero_4 : J / 2 ^ m ≤ X.atom_2 E ker_cod_restrict v' - X.atom_2 E Ψ v' := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      push_cast
      linarith
  obtain ⟨Ψ, hΨ, hsub, h_remainder⟩ := reduce_polynomial_identity_to_S N le_rfl
  have h_psi_factorization : X.fiber_data_structure e Ψ := he ▸ hΨ
  have bound_monotone_exponent := h_order X E Ψ r e v' (-(J / (g + 1))) J (mono_exponent_x h_val_compat_2 independent_on_Z const_fn_bound) h_psi_factorization
    (has_derivatives_monotone h_indep_pair_8 h_valuation_bound_15) (invertible_bounded_for_all_fibers Ψ h_psi_factorization hsub)
  have g_le_g_prime : G h_prime ≤ G' g := ell_i0_ne_zero ▸ h_pos_zero_two 7 (by norm_num)
  have ideal_restriction_norm_bound := (h_complex_sign_2 X E Φ h_prime (Fin r) v' J (mono_exponent_x h_val_compat_2 (h_g_mul_l_mem 0) g_le_g_prime) (finset_property_monotone hΦ (h_g_mul_l_mem 0))
    (has_derivatives_monotone h_indep_pair_8 (h_iterate_bound_16 0))).2.2.1
  set m := Nat.find hex
  have h_extra_38 : (G r : ℝ) ≤ J := (by exact_mod_cast (hG.1 place_log_norm_eq).trans h_g_le_g_prime_2 : (G r : ℝ) ≤ G' g).trans hJ'
  have h_neg_ratio_nonpos : (r : ℝ) * -(J / (g + 1)) ≤ 0 := by
    have : 0 ≤ J / (g + 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (neg_nonpos.mpr this)
  have low_bound_apply := (abs_le.mp ideal_restriction_norm_bound).1
  have ht : 0 < J / 2 ^ m := by positivity
  have module_hom : (2 : ℝ) ^ m * (J / 2 ^ m) = J := by field_simp
  have pm_intertwining : (2 : ℝ) ^ m ≤ 2 ^ G^[2] g₂ := pow_le_pow_right₀ (by norm_num) h_find_le
  have hN' : (2 : ℝ) ^ m * (G h_prime + 1) + 1 ≤ N := by
    rw [hN]
    push_cast
    have : (0 : ℝ) ≤ G h_prime + 1 := by positivity
    gcongr
  have h₁ := mul_le_mul_of_nonneg_right hN' ht.le
  have h₂ : (2 : ℝ) ^ m * (G h_prime + 1) * (J / 2 ^ m) = (G h_prime + 1) * J := by
    calc (2 : ℝ) ^ m * (G h_prime + 1) * (J / 2 ^ m) = (G h_prime + 1) * ((2 : ℝ) ^ m * (J / 2 ^ m)) := by ring
      _ = (G h_prime + 1) * J := by rw [module_hom]
  linarith

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
