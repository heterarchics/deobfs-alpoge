import Proofs.scaled_factorization_equivariance
import Proofs.ackermann_valuation_transfer
import Proofs.approximation_data_algebra
import Proofs.ackermann_function_growth
import Proofs.bordered_det_interpolation

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.iterate_growth_properties
open almost_complex_lattice_automorphic fast_growing_bounds_algebraic.K MvPolynomial almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.smoothness_elimination_density.K Function
open analytic_homogeneous_polynomial_framework (differential_matrix_data)
open group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
section
variable {κ μ : Type} [Fintype μ] {N j d : ℕ} {Φ : MvPolynomial (κ ⊕ Option μ) ℂ} {x : κ → ℂ} {u : Fin N → μ → ℂ}
theorem homogeneous_scaling_solution_triple_and_analytic_bounds (h : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ j x u) {s : ℂ} (s0 : s ≠ 0) : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ j (s • x) (s ^ j • u) := fun t t0 => by
  rw [smul_smul, smul_smul, ← mul_pow]; exact h _ (mul_ne_zero t0 s0)
theorem forget_index (h : approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ j x u) : e7_structure Φ x u := by simpa using h 1 one_ne_zero
theorem scalar_mul_preserves_injective (h : Injective u) {s : ℂ} (s0 : s ≠ 0) : Injective (s • u) := (smul_right_injective _ s0).comp h
variable [Fintype κ] [DecidableEq κ] [DecidableEq μ]
def domain_conditions (p : (monic_weighted_homogeneous_structure (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ)) : Prop := e7_structure (perm_cond_apply p.1) p.2.1 p.2.2
def scaled_evaluation_set (Y : (κ → ℂ) → Prop) (j N : ℕ) (c : monic_weighted_homogeneous_structure (κ ⊕ Option μ) d → ℂ) : Prop :=
  ∀ x, Y x → ∃ u : Fin N → μ → ℂ, (∀ q q', u q = u q' → q = q') ∧ ∀ s : ℂ, s ≠ 0 → domain_conditions (c, s • x, s ^ j • u)
def mu_transform (Y : (κ → ℂ) → Prop) (j N : ℕ) (p : (monic_weighted_homogeneous_structure (κ ⊕ Option μ) d → ℂ) × (monic_weighted_homogeneous_structure (κ ⊕ Option μ) d → ℂ)) : Prop :=
  ∃ c : monic_weighted_homogeneous_structure (κ ⊕ Option (μ ⊕ μ)) d → ℂ, scaled_evaluation_set Y j N c ∧ ∀ x, Y x → ∀ w : Fin N → μ ⊕ μ → ℂ, domain_conditions (c, x, w) →
    domain_conditions (p.1, x, fun q a => w q (.inl a)) ∧ domain_conditions (p.2, x, fun q a => w q (.inr a))
variable (s : Sc) [class_preserves_equivalence base_scale_factor s] [sc_reaches_class s (Fintype.card κ) 2] [sc_reaches_class s d 2] [sc_reaches_class s N 2]
theorem solution_triple_bound [sc_reaches_class s (Fintype.card μ) 3] : complex_invariance (s.tower_10_pow_100 40) (domain_conditions (κ := κ) (μ := μ) (N := N) (d := d)) := by
  have k : complex_invariance (s.tower_10_pow_100 40) fun p : (monic_weighted_homogeneous_structure (κ ⊕ Option μ) d → ℂ) × (κ → ℂ) × (Fin N → μ → ℂ) => ∀ T : Option μ → ℂ,
      eval (Sum.elim p.2.1 T) (perm_cond_apply p.1) = ∏ q, (T none - ∑ a, T (some a) * p.2.2 q a) := bounded_equivalence_monotone s 40
  intro _ p _ p' e h t₀ t
  exact k () p () p' e (fun T => (congrArg (fun z => eval (Sum.elim p.2.1 z) (perm_cond_apply p.1)) (funext fun o => by cases o <;> rfl)).trans
    (h (T none) fun a => T (some a))) fun o => o.elim t₀ t
variable {Y : (κ → ℂ) → Prop} (h : complex_invariance (s.tower_10_pow_100 0) Y) [sc_reaches_class s j 2]
include h
theorem distinct_solutions_bound [sc_reaches_class s (Fintype.card μ) 3] : complex_invariance (s.tower_10_pow_100 50) (scaled_evaluation_set (μ := μ) (d := d) Y j N) := by
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) h).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) (solution_triple_bound (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold scaled_evaluation_set
  exact bounded_equivalence_monotone s 50
theorem pair_decomposable_bound [n : sc_reaches_class s (Fintype.card μ) 2] : complex_invariance (s.tower_10_pow_100 60) (mu_transform (μ := μ) (d := d) Y j N) := by
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) h).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) (distinct_solutions_bound (μ := μ ⊕ μ) (N := N) (j := j) (d := d) s h)).comp
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) (solution_triple_bound (κ := κ) (μ := μ ⊕ μ) (N := N) (d := d) s)).comp
  have : sc_reaches_class s (Fintype.card μ) 3 := ⟨n.le.trans s.up⟩
  have := (class_bounded_equivalence.of_exists_and_bound (s := s) (solution_triple_bound (κ := κ) (μ := μ) (N := N) (d := d) s)).comp
  unfold mu_transform
  exact bounded_equivalence_monotone s 60
end
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k N b : ℕ} {μ : Type} {u : vec_2 D.n ℝ → Fin N → μ → ℂ} {γ : gl_int D.n} (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property)
include cn
theorem unique_index_characterization (g : γ ∈ D.tag_of M) (i : Injective (u D.y₀)) {q a : Fin N} (h : projector_pair_structure D k u γ q a) (q' : Fin N) : projector_pair_structure D k u γ q q' ↔ a = q' :=
  ⟨fun e => i (smul_right_injective _ (pow_ne_zero k (vector_x cn (membership_implies_condition g) zero_mem_V).1) ((h _ zero_mem_V).symm.trans (e _ zero_mem_V))), fun e => e ▸ h⟩
theorem permutation_existence (ge : bounded_group_generation D M b) (h : ∀ γ ∈ D.tag_of M, pure_shimura_bounds_composite_structure b γ → ∃ e : Equiv.Perm (Fin N), ∀ q, projector_pair_structure D k u γ q (e q)) (g : γ ∈ D.tag_of M) :
    ∃ e : Equiv.Perm (Fin N), ∀ q, projector_pair_structure D k u γ q (e q) :=
  (Subgroup.closure_induction'' (p := fun γ _ => γ ∈ D.tag_of M ∧ ∃ e : Equiv.Perm (Fin N), ∀ q, projector_pair_structure D k u γ q (e q))
    (fun x m => ⟨m.1, h x m.1 m.2⟩) (fun x m => ⟨inv_mem m.1, h _ (inv_mem m.1) fun i j => (m.2 i j).symm⟩)
    ⟨one_mem _, .refl _, fun q y m => by rw [gl_rep_one, show matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D 1 = 1 from L.gl_int_to_matrix_R_one, unit_element_one cn m, one_pow, one_smul]; rfl⟩
    (fun x z _ _ ⟨a, e, p⟩ ⟨a', e', p'⟩ => ⟨mul_mem a a', e.trans e', fun q y m => by
      rw [action_composition_group_action_height_bounds_2, p q _ (group_action_preserves_subset (membership_implies_condition a') m), p' _ y m, smul_smul, ← mul_pow, int_matrix_mul_compat_complex, (vector_x cn (membership_implies_condition a') m).2.1]; rfl⟩) (ge.1 g)).2

omit cn
theorem property_R_monotone (schwarz_lemma_for_polynomials : ramsey_type_neighbor_existence) {r m j n c : ℕ} {Y : (Fin r → ℂ) → Prop} (f_preserves_bound : growth_param_conditions b) (l : n + r + j + N + m ≤ b) (t1 : c ≤ (2 * b + 1) ^ (n * n))
    (col_dot_symm : complex_invariance b Y) (h : ∀ a : Fin (N.factorial ^ c + 1) → monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ, (∀ i, scaled_evaluation_set Y j N (a i)) →
      ∃ i l, i ≠ l ∧ mu_transform Y j N (a i, a l)) {a : monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ} (g : scaled_evaluation_set Y j N a) :
    ∃ a', scaled_evaluation_set Y j N a' ∧ analytic_path_structure (A 20 b) (perm_cond_apply a') ∧ (mu_transform Y j N (a, a') ∨ mu_transform Y j N (a', a)) := by
  have e0 : (iterated_ack_right_bound f_preserves_bound).tower_10_pow_100 0 = b := rfl
  have nn : ∀ a i, a ≤ b → sc_reaches_class (iterated_ack_right_bound f_preserves_bound) a i := fun a i h => ⟨(h.trans e0.ge).trans (iterated_ack_right_bound f_preserves_bound).up⟩
  have := nn n 0 (by omega)
  have := nn r 2 (by omega)
  have := nn m 2 (by omega)
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) (N * (j + 1)) 2 := have := nn j 0 (by omega); have := nn N 0 (by omega); ⟨count_in_set _ _ _⟩
  have := nn j 2 (by omega)
  have := nn N 2 (by omega)
  have : sc_reaches_class (iterated_ack_right_bound f_preserves_bound) c 9 := ⟨t1.trans (count_in_set _ _ _)⟩
  have l1 : Fintype.card (monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) (N * (j + 1))) ≤ A 1 b := ackermann_bound_index_leq_A1 f_preserves_bound _
  have choice_q_H_pi_bound : N.factorial ^ c ≤ A 1 b := ackermann_bound_index_leq_A1 f_preserves_bound _
  have m_divisible_by_three : Fintype.card (Fin r ⊕ Option (Fin m)) * (N * (j + 1)) ≤ A 1 b := ackermann_bound_index_leq_A1 f_preserves_bound _
  have d0 : complex_invariance ((iterated_ack_right_bound f_preserves_bound).tower_10_pow_100 0) Y := P.approx_relation_monotone_approximation_and_algebraic_transfer col_dot_symm e0.ge
  have d2 := P.approx_relation_monotone_approximation_and_algebraic_transfer (pair_decomposable_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (iterated_ack_right_bound f_preserves_bound) d0) (iterated_ack_right_bound_bounded_by_A1 f_preserves_bound 60)
  have := nn (Fintype.card (Fin m)) 3 ((Fintype.card_fin m).trans_le (by omega))
  have d1 := P.approx_relation_monotone_approximation_and_algebraic_transfer (distinct_solutions_bound (μ := Fin m) (j := j) (N := N) (d := N * (j + 1)) (iterated_ack_right_bound f_preserves_bound) d0) (iterated_ack_right_bound_bounded_by_A1 f_preserves_bound 50)
  obtain ⟨a', p, q, e⟩ := schwarz_lemma_for_polynomials _ (A 1 b) _ (scaled_evaluation_set Y j N) (mu_transform Y j N) (f_preserves_bound.trans (P.bound_A_monotone 1 b)) l1 choice_q_H_pi_bound d1 d2 h a g
  exact ⟨a', p, coefficients_bounded_implies_height_bound (fun i => tower_exp_and_integral_bounds.denominator_monotone (q (i, ())) ((irreducible_triple_structure.tower_additivity 9 1 b).trans_le (irreducible_triple_structure.ackermann_level_ordering (by omega) b))) (m_divisible_by_three.trans (irreducible_triple_structure.ackermann_level_ordering (by omega) b)), e⟩
variable {r j d m : ℕ} {θ : vec_2 D.n ℝ → Fin r → ℂ} {ν : Type} [Fintype ν] [DecidableEq ν] (W : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k)
theorem one_le_y_x {y} (hy : y ∈ D.X) : θ y ∈ differential_matrix_data D.X θ := ⟨y, hy, 1, one_ne_zero, (one_smul _ _).symm⟩
include W
theorem coefficient_zero_on_inr (sym : monic_polynomial_separation) {v : _ → Fin N → ν → ℂ} (s : approx_condition_A D M (k * j) v) (i : ∀ y ∈ D.X, Injective (v y)) :
    ∃ c : monic_weighted_homogeneous_structure (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ, scaled_evaluation_set (· ∈ differential_matrix_data D.X θ) j N c ∧ ∀ y ∈ D.X, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (perm_cond_apply c) j (θ y) (v y) := by
  obtain ⟨Φ, d, h⟩ := sym D M k _ _ θ j N v W s
  obtain ⟨c, rfl⟩ : ∃ c : monic_weighted_homogeneous_structure _ (N * (j + 1)) → ℂ, perm_cond_apply c = Φ := ⟨_, truncation_inverse_of_bounded_degree d⟩
  refine ⟨c, ?_, h⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩
  exact ⟨_, fun _ _ e => scalar_mul_preserves_injective (i y hy) (pow_ne_zero j t0) e, fun s s0 => homogeneous_scaling_solution_triple_and_analytic_bounds (h y hy) t0 s s0⟩
variable (global_root_family_existence_instance : orbit_covered_by_translates) (n0 : ∀ y ∈ D.X, θ y ≠ 0)
include global_root_family_existence_instance n0
theorem index_three {c : monic_weighted_homogeneous_structure (Fin r ⊕ Option ν) d → ℂ} (h : scaled_evaluation_set (· ∈ differential_matrix_data D.X θ) j N c) :
    ∃ v : _ → Fin N → ν → ℂ, approx_condition_A D M (k * j) v ∧ (∀ y ∈ D.X, Injective (v y)) ∧ morphism_compatibility_structure (perm_cond_apply c) D v θ j :=
  global_root_family_existence_instance D M k _ _ θ j N (perm_cond_apply c) (fun i => mul_one k ▸ (W.2 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩) fun y hy =>
    ⟨n0 y hy, (h _ (one_le_y_x hy)).imp fun _ a => ⟨fun _ _ => a.1 _ _, a.2⟩⟩
variable (pm : ∀ {ν : Type} [Fintype ν] {Φ : MvPolynomial (Fin r ⊕ Option ν) ℂ} {x} {u : Fin N → ν → ℂ}, e7_structure Φ x u → Injective u →
  ∀ u', e7_structure Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e)
include cn pm
theorem adic_cover_finite_subcover (sym : monic_polynomial_separation) (ge : bounded_group_generation D M b) {T : Finset (gl_int D.n)} (t2 : ∀ g, g ∈ T ↔ pure_shimura_bounds_composite_structure b g)
    (a : Fin (N.factorial ^ T.card + 1) → monic_weighted_homogeneous_structure (Fin r ⊕ Option ν) (N * (j + 1)) → ℂ) (ha : ∀ i, scaled_evaluation_set (· ∈ differential_matrix_data D.X θ) j N (a i)) :
    ∃ i l, i ≠ l ∧ mu_transform (· ∈ differential_matrix_data D.X θ) j N (a i, a l) := by
  choose v v1 v2 v3 using fun i => index_three W global_root_family_existence_instance n0 (ha i)
  choose! e he using fun i => (v1 i).2
  obtain ⟨i, i', ne, q⟩ : ∃ i i', i ≠ i' ∧ (fun γ : T => e i γ) = fun γ : T => e i' γ := by
    classical exact Fintype.exists_ne_map_eq_of_card_lt _ (by simp [Fintype.card_perm])
  have gl_inverse_right_action : ∀ y ∈ D.X, Injective fun q => Sum.elim (v i y q) (v i' y q) := fun y hy _ _ h => v2 i y hy (funext fun a => congrFun h (.inl a))
  obtain ⟨c, g, p⟩ := coefficient_zero_on_inr W sym (v := fun y q => Sum.elim (v i y q) (v i' y q)) ⟨fun q => Sum.rec ((v1 i).1 q) ((v1 i').1 q), fun γ =>
    permutation_existence cn ge fun γ g s => ⟨e i γ, fun t y hy => by
      have := he i' γ g t y hy
      rw [← show e i γ = e i' γ from congrFun q ⟨γ, (t2 γ).2 s⟩] at this
      exact funext (Sum.rec (congrFun (he i γ g t y hy)) (congrFun this))⟩⟩ gl_inverse_right_action
  refine ⟨i, i', ne, c, g, ?_⟩
  rintro _ ⟨y, hy, t, t0, rfl⟩ w h
  have z := pow_ne_zero j t0
  obtain ⟨f, rfl⟩ := (pm (p y hy t t0) (scalar_mul_preserves_injective (gl_inverse_right_action y hy) z) w).1 h
  exact ⟨(pm ((v3 i).1 y hy t t0) (scalar_mul_preserves_injective (v2 i y hy) z) _).2 ⟨f, rfl⟩, (pm ((v3 i').1 y hy t t0) (scalar_mul_preserves_injective (v2 i' y hy) z) _).2 ⟨f, rfl⟩⟩
theorem fin (commutator_x : smoothness_elimination_density.m_def_5) {u : _ → Fin N → Fin m → ℂ} {Γ o} (matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o) {Φ₀ Φ} (p₀ : ∀ y ∈ D.X, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition Φ₀ j (θ y) (u y))
    (gc : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ e7_structure Φ (θ y) v) (g g' : Fin m → ν) {c : monic_weighted_homogeneous_structure (Fin r ⊕ Option ν) d → ℂ}
    (gc' : scaled_evaluation_set (· ∈ differential_matrix_data D.X θ) j N c) (h : ∀ x ∈ differential_matrix_data D.X θ, ∀ w : Fin N → ν → ℂ, e7_structure (perm_cond_apply c) x w →
      e7_structure Φ₀ x (fun q => w q ∘ g) ∧ e7_structure Φ x fun q => w q ∘ g') : ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', transfer_structure_embedding_tower_proportionality D M (k * j) u' Γ o' ∧ morphism_compatibility_structure Φ D u' θ j := by
  obtain ⟨sh, inj, le, st, tr⟩ := matrix_map_subtype
  obtain ⟨β, hβ⟩ := (commutator_x D).1
  obtain ⟨cd, ch⟩ := smoothness_elimination_density.K.ex commutator_x hβ
  obtain ⟨w, ⟨w_of_EE_identity, w_of_WEx_identity⟩, -, W_cubed_zero, C, W_Ex_zero_if_EE_eigen⟩ := index_three W global_root_family_existence_instance n0 gc'
  obtain ⟨y₀, m₀, common_zero_exists_for_analytic_family⟩ := ch.common_zero_exists_for_analytic_family (fun (p : Fin N × Fin N × Fin m) y => w y p.1 (g p.2.2) - u y p.2.1 p.2.2) fun p =>
    (theta_submodule D).sub_mem (w_of_EE_identity _ _).1 (sh.1 _ _).1
  obtain ⟨f, hf⟩ := (pm (forget_index (p₀ y₀ m₀)) (inj y₀ m₀) _).1 (h _ (one_le_y_x m₀) _ (forget_index (W_cubed_zero y₀ m₀))).1
  replace hf : ∀ y ∈ D.X, ∀ q, u y (f q) = w y q ∘ g := fun y hy q => funext fun a =>
    (sub_eq_zero.1 (common_zero_exists_for_analytic_family (q, f q, a) (sub_eq_zero.2 (congrFun (congrFun hf q) a)) y hy)).symm
  have i' : ∀ y ∈ D.X, Injective fun q => w y q ∘ g' := fun y hy => by
    obtain ⟨v, a1, a2⟩ := gc y hy
    obtain ⟨f', a3⟩ := (pm a2 a1 _).1 (h _ (one_le_y_x hy) _ (forget_index (W_cubed_zero y hy))).2
    rw [a3]
    exact a1.comp f'.injective
  have mv : ∀ {γ q q'}, projector_pair_structure D (k * j) w γ q q' → projector_pair_structure D (k * j) (fun y q => w y q ∘ g') γ q q' := fun p y hy => congrArg (· ∘ g') (p y hy)
  have key : ∀ γ ∈ D.tag_of M, ∀ q q', projector_pair_structure D (k * j) u γ (f q) (f q') ↔ projector_pair_structure D (k * j) (fun y q => w y q ∘ g') γ q q' := fun γ a q q' => by
    obtain ⟨e, p⟩ := w_of_WEx_identity γ a
    have t : projector_pair_structure D (k * j) u γ (f q) (f (e q)) := fun y hy => by rw [hf y hy, hf _ (group_action_preserves_subset (membership_implies_condition a) hy), p q y hy]; rfl
    exact (unique_index_characterization cn a (inj _ zero_mem_V) t _).trans (f.injective.eq_iff.trans (unique_index_characterization cn a (i' _ zero_mem_V) (mv (p q)) _).symm)
  obtain ⟨o, rfl⟩ := f.surjective o
  refine ⟨fun y q => w y q ∘ g', o, ⟨⟨fun q a => w_of_EE_identity q _, fun γ a => (w_of_WEx_identity γ a).imp fun _ p q => mv (p q)⟩, i', le,
    fun γ a => (st γ a).trans (key γ a _ _), fun q => (tr (f q)).imp fun γ p => ⟨p.1, (key γ p.1 _ _).1 p.2⟩⟩,
    fun y hy t t0 => (h _ ⟨y, hy, t, t0, rfl⟩ _ (W_cubed_zero y hy t t0)).2, C, fun y hy => le_trans ?_ (W_Ex_zero_if_EE_eigen y hy)⟩
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun q => (pi_norm_comp_le _ _).trans (norm_le_pi_norm _ q)
attribute [local irreducible] perm_cond_apply A
theorem extract_solution_from_related_config (commutator_x : smoothness_elimination_density.m_def_5) {u : _ → Fin N → Fin m → ℂ} {Γ o} (matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o) {c₀ c : monic_weighted_homogeneous_structure (Fin r ⊕ Option (Fin m)) d → ℂ}
    (p₀ : ∀ y ∈ D.X, approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (perm_cond_apply c₀) j (θ y) (u y)) (gc : scaled_evaluation_set (· ∈ differential_matrix_data D.X θ) j N c)
    (e : mu_transform (· ∈ differential_matrix_data D.X θ) j N (c₀, c) ∨ mu_transform (· ∈ differential_matrix_data D.X θ) j N (c, c₀)) :
    ∃ u' : _ → Fin N → Fin m → ℂ, ∃ o', transfer_structure_embedding_tower_proportionality D M (k * j) u' Γ o' ∧ morphism_compatibility_structure (perm_cond_apply c) D u' θ j := by
  have g : ∀ y ∈ D.X, ∃ v : Fin N → Fin m → ℂ, Injective v ∧ e7_structure (perm_cond_apply c) (θ y) v := fun y hy => by
    obtain ⟨v, a, a'⟩ := gc _ (one_le_y_x hy)
    exact ⟨v, fun _ _ => a _ _, forget_index (j := j) fun s s0 => a' s s0⟩
  obtain ⟨c', a, h⟩ | ⟨c', a, h⟩ := e
  · exact fin cn W global_root_family_existence_instance n0 @pm commutator_x matrix_map_subtype p₀ g Sum.inl Sum.inr (c := c') a fun x i w p => ⟨(h x i w p).1, (h x i w p).2⟩
  · exact fin cn W global_root_family_existence_instance n0 @pm commutator_x matrix_map_subtype p₀ g Sum.inr Sum.inl (c := c') a fun x i w p => ⟨(h x i w p).2, (h x i w p).1⟩
theorem existence_bounded_degree_polynomial_solution (commutator_x : smoothness_elimination_density.m_def_5) (sym : monic_polynomial_separation) (schwarz_lemma_for_polynomials : ramsey_type_neighbor_existence) {u : _ → Fin N → Fin m → ℂ} {Γ o} (f_preserves_bound : growth_param_conditions b) (l : D.n + r + j + N + m ≤ b)
    (ge : bounded_group_generation D M b) (col_dot_symm : complex_invariance b (· ∈ differential_matrix_data D.X θ)) (matrix_map_subtype : transfer_structure_embedding_tower_proportionality D M (k * j) u Γ o) : ∃ (Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ)
      (u' : _ → Fin N → Fin m → ℂ), ∃ o', analytic_path_structure (A 20 b) Φ ∧ transfer_structure_embedding_tower_proportionality D M (k * j) u' Γ o' ∧ morphism_compatibility_structure Φ D u' θ j := by
  obtain ⟨c₀, g₀, p₀⟩ := coefficient_zero_on_inr W sym matrix_map_subtype.1 matrix_map_subtype.2.1
  obtain ⟨T, t1, t2⟩ := approximation_data_main.exists_finite_set_bounded_card_compatibility D.n b
  have growth_subalgebra := adic_cover_finite_subcover (j := j) (ν := Fin m) cn W global_root_family_existence_instance n0 @pm sym ge t2
  obtain ⟨c, gc, al, e⟩ := property_R_monotone (Y := (· ∈ differential_matrix_data D.X θ)) schwarz_lemma_for_polynomials f_preserves_bound l t1 col_dot_symm growth_subalgebra g₀
  obtain ⟨u', o', h⟩ := extract_solution_from_related_config cn W global_root_family_existence_instance n0 @pm commutator_x matrix_map_subtype p₀ gc e
  exact ⟨perm_cond_apply c, u', o', al, h⟩
omit W n0 pm
theorem D_L_c_i_maps_to (commutator_x : smoothness_elimination_density.m_def_5) (sym : monic_polynomial_separation) (shift_deriv : ring_homomorphism_transfer) (schwarz_lemma_for_polynomials : ramsey_type_neighbor_existence) : polynomial_root_factorization_step_pair_factorization_definitions := by
  intro D M k r θ _ _ _ B W j N m u Γ o b
  exact existence_bounded_degree_polynomial_solution cn W global_root_family_existence_instance B.model.ne (fun h i => ((shift_deriv _ _ _ _ _ _ h).2.1 i).2) commutator_x sym schwarz_lemma_for_polynomials

end fast_growing_bounds_algebraic.pair_factorization_definitions.iterate_growth_properties
