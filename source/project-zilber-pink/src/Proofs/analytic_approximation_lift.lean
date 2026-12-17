import Proofs.uniform_exponent_bound

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open almost_complex_lattice_automorphic automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F Matrix Metric MvPolynomial
open almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure (sumElimReindex_inl_recovers_x sumElimReindex_inr_recovers_xprime product_domain_iff product_map_co_with_basepoint sum_elim_inl_inr)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds smooth_decay_condition is_algebraically_dependent)
open theta_series_lie_algebra (combine_integrals pair_well_formed fixes_low_vectors box_add_rearrangement chain_threshold_structure.mono chain_threshold_structure.tower_le_prod hom_preserves_smul)
open theta_series_lie_algebra.N (subset_X F_equivalence_transfer frac_ring_poly_relation_is_symmetric)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {κ S : Type}

theorem analytic_function_degree_monotone {f : ℂ → κ → ℂ} {m n : ℕ} (h : is_algebraically_dependent m f) (u : m ≤ n) : is_algebraically_dependent n f := fun j =>
  let ⟨P, a, b⟩ := h (j ∘ Fin.castLE (Nat.succ_le_succ u))
  ⟨rename (Fin.castLE (Nat.succ_le_succ u)) P, fun e => a (rename_injective _ (Fin.castLE_injective _) (e.trans (map_zero _).symm)),
    fun t m => (eval_rename _ _ _).trans (b t m)⟩
theorem product_type_countable : Countable (matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n) :=
  have : Countable (matrix_quadratic_form_bounds.matrix_over (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (sq_matrix B.D.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  have : Countable (gl_int B.D.n) := Units.val_injective.countable
  inferInstance
def norm_bounded_by_p_adic_valuation_galois_2 (Θ : B.P r → κ → ℂ) (𝔲 : theta_series_lie_algebra.Sub r) (PP : Finset (gl_int B.D.n)) (c : ℝ) (Q : S → ℕ → B.P r → Prop) : Prop :=
  ∀ (f : Finset (MvPolynomial κ ℂ)) (ε : ℝ), (∀ P ∈ f, ∃ e, P.IsHomogeneous e) → 0 < ε → ∃ C : ℝ, ∀ s (k N : ℕ) (F : Finset (B.P r)),
    1 ≤ N → (∀ p ∈ F, divisibility_structure PP c p ∧ (∀ P ∈ f, eval (Θ p) P = 0) ∧ product_height (combined_lie_algebra 𝔲 p) p = k ∧ Q s N p) → C * (N : ℝ) ^ ε < F.card →
    ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧ x 0 ∈ F ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ P ∈ f, eval (Θ (x t)) P = 0) ∧
      ∀ l, compatible_tau_lie l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set l (x 0)) → is_algebraically_dependent (1 + product_height (l ⊓ combined_lie_algebra 𝔲 (x 0)) (x 0)) fun t => to_lex_ordering (x t)
theorem divisibility_structure.lift_zero_mem {PP c} {p : B.P r} (h : divisibility_structure PP c p) : p ∈ B.X r := ⟨h.1.1, h.2.elim fun _ u => u.2.1⟩
variable (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (witt_trunc_lift : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {PP : Finset (gl_int B.D.n)} {c : ℝ}
include a l1 witt_trunc_lift
theorem approximation_property_from_uniform_estimate {Θ : B.P r → κ → ℂ} (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε → partition_data Θ β δ ε {p | divisibility_structure PP c p}) :
    norm_bounded_by_p_adic_valuation_galois_2 Θ 𝔲 PP c fun (_ : Unit) N p => ∃ l, good_sequence_properties l p ∧ spectral_gap_data l N ∧ shifted_set l p ⊆ shifted_set (combined_lie_algebra 𝔲 p) p := fun f ε hf hε => by
  choose e he using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le e
  refine (h f δ ε hε).imp fun C h _ k N F n1 hF hc => ?_
  choose! l bound_iterated k_leq_R_bound card_le_two_pow_T using fun p m => (hF p m).2.2.2
  obtain ⟨_, m, p', m', u, x, u1, rfl, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := h N F l (↑) n1 (fun P => ⟨_, hδ P, he P⟩)
    (fun p m => ⟨(hF p m).1, bound_iterated p m, k_leq_R_bound p m, fun P => (hF p m).2.1 P P.2⟩) hc
  have L := (l1 g r B).2
  obtain ⟨shift_two, degree_triple, -⟩ := ((L _ _).2 ((L _ _).1 (bound_iterated p' m')).1).2.2.1 _ u
  refine ⟨x, u1, m, fun t w P v => double_submodule_via_product t w ⟨P, v⟩, fun k v w => analytic_function_degree_monotone (triple_product_of_t_minus_one_is_zero k v w) (Nat.add_le_add_left ?_ 1)⟩
  obtain ⟨⟨v1, v2⟩, v3, bound_g_by_beta_J⟩ := And.intro (inf_fiber_intersection a v shift_two) (inf_fiber_intersection a v ((L _ _).1 ((l1 g r B).1 𝔲 witt_trunc_lift _ (hF _ m).1.lift_zero_mem).1).1)
  refine subset_implies_order_leq l1 v1 v3 ?_
  rw [v2, bound_g_by_beta_J, degree_triple, ← joint_condition_transfer a l1 witt_trunc_lift (hF _ m').1.lift_zero_mem (card_le_two_pow_T p' m' u) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  exact Set.inter_subset_inter_right _ (card_le_two_pow_T p' m')
omit l1 witt_trunc_lift
variable {B₂ : augmented_filter_structure (g + g)} {e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n} (q : transfer_structure_congruence.is_product_embedding e) [Fintype κ] {θ : vec_2 B.D.n ℝ → κ → ℂ} {𝒯 hl_bound}
omit a in
theorem pair_injective_integrality_and_diophantine_approximation {s p s' p' : B.P r} (h : pair_element e s p = pair_element e s' p') : s = s' ∧ p = p' :=
  let ⟨u, v⟩ := block_diag_injective_block_matrix_bilinear (congrArg Prod.fst h)
  let ⟨u', v'⟩ := (transfer_structure_congruence.subspace_data_structure.sum_embedding_injective _ _ _ _).1 (congrArg Prod.snd h)
  ⟨Prod.ext u u', Prod.ext v v'⟩
include q
theorem lt_def_2 {α : Type} [Fintype α] {η : matrix_quadratic_form_bounds.triplet_structure (g + r) → α → ℂ} (n1 : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r, η T ≠ 0) (s1 : ∀ T ∈ theta_series_lie_algebra.extended_siegel_domain g r,
    ∀ T' ∈ theta_series_lie_algebra.extended_siegel_domain g r, valid_params_probabilistic_independence_bounds (η T) (η T') → ∃ γ ∈ theta_series_lie_algebra.star_preserves_lie_bracket g r M, T' = matrix_quadratic_form_bounds.multiplicative_action_instance γ.1 T) (hb : B.D.Base M θ hl_bound) {f : Finset (MvPolynomial (α × κ) ℂ)} (hf : ∀ P ∈ f, ∃ e, P.IsHomogeneous e) :
    ∃ (β : Type) (_ : Fintype β) (δ : ℕ), ∀ s ∈ B.X r, ∃ f₂ : β → MvPolynomial _ ℂ, (∀ k, ∃ e ≤ δ, (f₂ k).IsHomogeneous e) ∧
      (∀ p, (∀ P ∈ f, eval (slice_by_index η θ p) P = 0) → ∀ k, eval (slice_by_index (block_matrix_function_evaluation η) (transfer_structure_congruence.slice_by_index e θ θ) (pair_element e s p)) (f₂ k) = 0) ∧
      ∀ z ∈ B₂.X (r + r), (∀ k, eval (slice_by_index (block_matrix_function_evaluation η) (transfer_structure_congruence.slice_by_index e θ θ) z) (f₂ k) = 0) → ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z = pair_element e s' p ∧
        (∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n, map_submodule_by_linear γ.1 γ.2 s = s') ∧ ∀ P ∈ f, eval (slice_by_index η θ p) P = 0 := by
  choose d hd using fun P : f => hf P P.2
  obtain ⟨δ, hδ⟩ := Finite.exists_le d
  obtain ⟨ι, e1⟩ : ∃ ι : α × κ → α × κ → _, ∀ (s p : B.P r) i j, slice_by_index (block_matrix_function_evaluation η) (transfer_structure_congruence.slice_by_index e θ θ) (pair_element e s p) (ι i j) =
      slice_by_index η θ s i * slice_by_index η θ p j := ⟨fun i j => (some (i.1, j.1), i.2, j.2), fun s p i j => by
    simp only [slice_by_index, pair_element, block_matrix_function_evaluation, block_extract_top_left_is_left_inverse, block_extract_bottom_right_is_left_inverse, transfer_structure_congruence.slice_by_index, coprod_map_apply_inl, coprod_map_apply_inr, Option.elim]
    ring⟩
  have e2 : ∀ (s p : B.P r) i (P : f), eval (slice_by_index (block_matrix_function_evaluation η) (transfer_structure_congruence.slice_by_index e θ θ) (pair_element e s p)) (rename (ι i) P.1) =
      slice_by_index η θ s i ^ d P * eval (slice_by_index η θ p) P.1 := fun s p i P => by
    rw [eval_rename, show slice_by_index (block_matrix_function_evaluation η) (transfer_structure_congruence.slice_by_index e θ θ) (pair_element e s p) ∘ ι i = slice_by_index η θ s i • slice_by_index η θ p from funext (e1 s p i), hom_preserves_smul (hd P)]
  have n0 : ∀ p ∈ B.X r, ∃ i, slice_by_index η θ p i ≠ 0 := fun p h =>
    let ⟨i, u⟩ := Function.ne_iff.1 (n1 _ h.1); let ⟨j, v⟩ := Function.ne_iff.1 (hb.model.ne _ h.2); ⟨(i, j), mul_ne_zero u v⟩
  refine ⟨(κ × κ) ⊕ ((α × κ) × f) ⊕ (α × κ) × (α × κ) × α × κ, inferInstance, δ + 1, fun s hs => ⟨Sum.elim (fun j => X (none, j)) (Sum.elim
      (fun i => rename (ι i.1) i.2.1) fun i => C (slice_by_index η θ s i.1) * X (ι i.2.1 i.2.2) - C (slice_by_index η θ s i.2.1) * X (ι i.1 i.2.2)),
    ?_, fun p m => ?_, ?_⟩⟩
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr]
    exacts [⟨1, le_add_self, isHomogeneous_X _ _⟩, ⟨_, (hδ i.2).trans le_self_add, (hd i.2).rename_isHomogeneous⟩,
      ⟨1, le_add_self, (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩]
  · rintro (j | i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1]
    · simp only [slice_by_index, block_matrix_function_evaluation, pair_element, block_extract_top_left_is_left_inverse, block_extract_bottom_right_is_left_inverse, Option.elim, if_true, zero_mul]
    · rw [e2, m _ i.2.2, mul_zero]
    · ring
  rintro ⟨T, y⟩ w u
  obtain ⟨y, y', rfl⟩ := coprod_map_surjective e y
  obtain ⟨v2, v3⟩ := (q.2.1 _ _).1 w.2
  obtain ⟨T, T', rfl⟩ : ∃ s p, T = combine_integrals s p := ⟨_, _, by_contra fun v => by
    obtain ⟨⟨i, bound_g_by_beta_J⟩, j, height_one_spectrum_at_five⟩ := And.intro (Function.ne_iff.1 (hb.model.ne _ v2)) (Function.ne_iff.1 (hb.model.ne _ v3))
    have := u (.inl (i, j))
    rw [Sum.elim_inl, eval_X, slice_by_index, block_matrix_function_evaluation, Option.elim, if_neg v, one_mul] at this
    simp only [transfer_structure_congruence.slice_by_index, coprod_map_apply_inl, coprod_map_apply_inr] at this
    exact mul_ne_zero bound_g_by_beta_J height_one_spectrum_at_five this⟩
  obtain ⟨colon_bound_2, colon_bound⟩ := ((a.l.pair_product_compat g r g r).1 _ _).1.1 w.1
  change ∀ k, eval (slice_by_index _ _ (pair_element e (T, y) (T', y'))) _ = 0 at u
  obtain ⟨⟨i, v1⟩, ⟨i', v6⟩, j, h_triple_bound⟩ := And.intro (n0 s hs) (And.intro (n0 (T, y) ⟨colon_bound_2, v2⟩) (n0 (T', y') ⟨colon_bound, v3⟩))
  refine ⟨(T, y), ⟨colon_bound_2, v2⟩, (T', y'), ⟨colon_bound, v3⟩, rfl, ?_, fun P m => ?_⟩
  · have bound_g_by_beta_J : slice_by_index η θ (T, y) = (slice_by_index η θ (T, y) i / slice_by_index η θ s i) • slice_by_index η θ s := funext fun k => by
      have := u (.inr (.inr (i, k, j)))
      simp only [Sum.elim_inr, map_sub, map_mul, eval_C, eval_X, e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v1]
      exact mul_right_cancel₀ h_triple_bound (by linear_combination this)
    obtain ⟨v6, height_one_spectrum_at_five⟩ := matrix_kronecker_sigma (u := η s.1) (v := θ s.2) ⟨_, fun v => v6 (by rw [bound_g_by_beta_J, v, zero_smul]; rfl), bound_g_by_beta_J⟩ (n1 _ colon_bound_2)
      (hb.model.ne _ v2)
    obtain ⟨⟨γ, -, colon_bound⟩, γ', -, h_triple_bound⟩ := And.intro (s1 _ hs.1 _ colon_bound_2 v6) ((hb.sep _ hs.2 _ v2).1 height_one_spectrum_at_five)
    exact ⟨(γ, γ'), Prod.ext colon_bound.symm h_triple_bound.symm⟩
  · have := u (.inr (.inl (i', ⟨P, m⟩)))
    rw [Sum.elim_inr, Sum.elim_inl, e2] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ v6)
include x₀
omit a in
theorem analytic_lift_with_order_preservation {z : ℂ → B₂.P (r + r)} (u : is_good_embedding_p_adic_galois_framework z) {s p : B.P r} (u0 : z 0 = pair_element e s p) {Q : B.P r → Prop} (h : ∀ t ∈ ball (0 : ℂ) 1,
    ∃ s' ∈ B.X r, ∃ p ∈ B.X r, z t = pair_element e s' p ∧ (∃ γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n, map_submodule_by_linear γ.1 γ.2 s = s') ∧ Q p) : ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧
      p = x 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, z t = pair_element e s (x t) ∧ Q (x t)) ∧ ∀ n, is_algebraically_dependent n (fun t => to_lex_ordering (z t)) → is_algebraically_dependent n fun t => to_lex_ordering (x t) := by
  obtain ⟨φ, φ', k⟩ : ∃ φ φ' : _ → _, ∀ s ∈ B.X r, ∀ p ∈ B.X r, ∀ i, to_lex_ordering s i = to_lex_ordering (pair_element e s p) (φ i) ∧ to_lex_ordering p i = to_lex_ordering (pair_element e s p) (φ' i) :=
    ⟨Sum.map (Prod.map (box_add_rearrangement g r g r ∘ .inl) (box_add_rearrangement g r g r ∘ .inl)) (e ∘ .inl),
      Sum.map (Prod.map (box_add_rearrangement g r g r ∘ .inr) (box_add_rearrangement g r g r ∘ .inr)) (e ∘ .inr), fun s u p v => Sum.rec
        (fun i => ⟨congrFun₂ (block_extract_top_left_is_left_inverse s.1 p.1).symm i.1 i.2, congrFun₂ (block_extract_bottom_right_is_left_inverse s.1 p.1).symm i.1 i.2⟩) fun i =>
          ⟨((congrFun (product_map_co_with_basepoint q x₀.ch u.2 v.2) _).trans (sum_elim_inl_inr _ _ (.inl i))).symm,
            ((congrFun (product_map_co_with_basepoint q x₀.ch u.2 v.2) _).trans (sum_elim_inl_inr _ _ (.inr i))).symm⟩⟩
  choose! w w_of_EE_identity x x1 d1 d2 d3 using h
  replace k : ∀ t ∈ ball (0 : ℂ) 1, ∀ i, to_lex_ordering (w t) i = to_lex_ordering (z t) (φ i) ∧ to_lex_ordering (x t) i = to_lex_ordering (z t) (φ' i) := fun t m => by
    rw [d1 t m]; exact k _ (w_of_EE_identity t m) _ (x1 t m)
  have D4_vec_mul_injective : smooth_decay_condition fun t => to_lex_ordering (w t) := fun i => (composition_preserves_integrality_and_diophantine_approximation u _).congr fun t m => (k t m i).1
  have complex_sum_bounded_by : smooth_decay_condition fun t => to_lex_ordering (x t) := fun i => (composition_preserves_integrality_and_diophantine_approximation u _).congr fun t m => (k t m i).2
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨derivation_six_is_zero, h_d8⟩ := pair_injective_integrality_and_diophantine_approximation (u0.symm.trans (d1 0 z0))
  have := product_type_countable (B := B) (r := r)
  have h_derivation_bound_2 : ∀ t ∈ ball (0 : ℂ) 1, z t = pair_element e s (x t) := fun t m => by
    rw [d1 t m, injectivity_of_on_ball x₀ (w_of_EE_identity t m) (w_of_EE_identity 0 z0) (funext fun i =>
      (Set.countable_range fun γ : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r) × gl_int B.D.n => to_lex_ordering (map_submodule_by_linear γ.1 γ.2 s) i).isTotallyDisconnected _
        (Set.image_subset_iff.2 fun t w => (d2 t w).imp fun _ e => congrArg (to_lex_ordering · i) e)
        ((convex_ball _ _).isPreconnected.image _ (D4_vec_mul_injective i).continuousOn) ⟨t, m, rfl⟩ ⟨0, z0, rfl⟩), ← derivation_six_is_zero]
  exact ⟨x, ⟨⟨fun i => complex_sum_bounded_by (.inl i), fun t m => (x1 t m).1⟩, fun i => complex_sum_bounded_by (.inr i), fun t m => (x1 t m).2,
    u.2.2.2.imp fun t m => ⟨m.1, fun v => m.2 (by rw [h_derivation_bound_2 t m.1, v, h_derivation_bound_2 0 z0])⟩⟩, h_d8, fun t m => ⟨h_derivation_bound_2 t m, d3 t m⟩,
    fun n v j => (v (φ' ∘ j)).imp fun P o => ⟨o.1, fun t m => (congrArg (eval · P) (funext fun i => (k t m (j i)).2)).trans (o.2 t m)⟩⟩
include l1 witt_trunc_lift
theorem main_approximation_theorem_integrality_and_diophantine_approximation (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (two : polynomial_step_bound) (graded_alg_hom_iterated : theta_series_lie_algebra.main_structural_conditions_theta_series_lie_algebra g r M 𝒯) (hb : B.D.Base M θ hl_bound) (h : ∀ (β : Type) [Fintype β] δ ε, 0 < ε →
      partition_data (slice_by_index (block_matrix_function_evaluation (theta_series_lie_algebra.co M)) (transfer_structure_congruence.slice_by_index e θ θ)) β δ ε {z | ∃ s p : B.P r, divisibility_structure PP c s ∧ divisibility_structure PP c p ∧ z = pair_element e s p}) :
    norm_bounded_by_p_adic_valuation_galois_2 (slice_by_index (theta_series_lie_algebra.co M) θ) 𝔲 PP c fun (s : {s : B.P r // divisibility_structure PP c s}) => exists_label_with_membership_condition e 𝔲 s.1 := fun f ε hf hε => by
  classical
  obtain ⟨E₂, e₂, q₂⟩ := y₀.pd B.E B.E
  obtain ⟨iterated_power_tower_bounded_height_finiteness, -⟩ := two g r B B B₂ e E₂ e₂ q q₂
  obtain ⟨β, _, δ, k⟩ := lt_def_2 a q (fun T h => let ⟨i, u⟩ := (graded_alg_hom_iterated.off T h).2 none; Function.ne_iff.2 ⟨_, u⟩) graded_alg_hom_iterated.sep hb hf
  refine (h β δ ε hε).imp fun C h ⟨s, hs⟩ _ N F height_bound_implications hF hc => ?_
  obtain ⟨f₂, f1, f2, l_fixes_vector_c⟩ := k s hs.lift_zero_mem
  choose! l bound_iterated k_leq_R_bound card_le_two_pow_T using fun p m => (hF p m).2.2.2
  have nat_log_eval : Function.Injective (pair_element e s) := fun _ _ v => (pair_injective_integrality_and_diophantine_approximation v).2
  obtain ⟨π, e2⟩ := nat_log_eval.hasLeftInverse
  obtain ⟨_, m₁, _, m₂, u, z, u1, u0, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := h N (F.image (pair_element e s)) (l ∘ π) f₂ height_bound_implications f1 (Finset.forall_mem_image.2 fun p m => by
      rw [Function.comp_apply, e2]
      exact ⟨⟨s, p, hs, (hF p m).1, rfl⟩, bound_iterated p m, k_leq_R_bound p m, f2 p (hF p m).2.1⟩) (by rwa [Finset.card_image_of_injective _ nat_log_eval])
  obtain ⟨⟨p, m, rfl⟩, p', m', rfl⟩ := And.intro (Finset.mem_image.1 m₁) (Finset.mem_image.1 m₂)
  rw [Function.comp_apply, e2] at u triple_product_of_t_minus_one_is_zero
  obtain ⟨x, x1, rfl, c0_prime_bound, n0_times_c0_cubed_bound⟩ := analytic_lift_with_order_preservation x₀ q u1 u0 fun t w => l_fixes_vector_c _ (implies_range_in_ball u1 t w) (double_submodule_via_product t w)
  refine ⟨x, x1, m, fun t w => (c0_prime_bound t w).2, fun k v w => ?_⟩
  have L := (l1 _ (r + r) B₂).2
  have ad := (((L _ _).1 (bound_iterated p' m')).2 _).1 u
  obtain ⟨shift_two, degree_triple⟩ := (L _ _).1 ad
  obtain ⟨v3, bound_g_by_beta_J⟩ := inf_fiber_intersection a v (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 witt_trunc_lift _ (hF _ m).1.lift_zero_mem).1).1
  obtain ⟨⟨k₂, matrix_right_inverse, matrix_left_inverse, -⟩, k₃, unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := And.intro (iterated_power_tower_bounded_height_finiteness s hs.lift_zero_mem k _ v) (iterated_power_tower_bounded_height_finiteness s hs.lift_zero_mem _ _ v3)
  obtain ⟨v1, v2⟩ := inf_fiber_intersection a matrix_right_inverse shift_two
  refine analytic_function_degree_monotone (n0_times_c0_cubed_bound _ (triple_product_of_t_minus_one_is_zero k₂ matrix_right_inverse fun t o => matrix_left_inverse.ge ⟨_, w t o, (c0_prime_bound t o).1.symm⟩)) (Nat.add_le_add_left ((subset_implies_order_leq l1 v1 unit_shift_lemma ?_).trans K_difference_in_span.le) 1)
  rw [v2, matrix_left_inverse, pair_four_eq_neg_2, bound_g_by_beta_J, ← joint_condition_transfer a l1 witt_trunc_lift (hF _ m').1.lift_zero_mem (card_le_two_pow_T p' m' _ (hF _ m).1.lift_zero_mem ad) ((hF _ m').2.2.1.trans (hF _ m).2.2.1.symm).le]
  rintro _ ⟨⟨o, one_le_I_one, rfl⟩, one_le_two_pow_nat⟩
  exact ⟨o, ⟨one_le_I_one, card_le_two_pow_T p' m' o ((((l1 g r B).2 _ _).2 v).2.1 one_le_I_one) ((degree_triple _).1 one_le_two_pow_nat)⟩, rfl⟩
end automorphic_transfer_framework.J
