import Proofs.poly_lie_span_rank
import Proofs.pigeonhole_stabilized_subgroup
import Proofs.valuation_preservation_lie
import Proofs.analytic_polynomial_approximation
import Proofs.transversal_cover_existence

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_polynomial_separation
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric MvPolynomial theta_series_lie_algebra.N
open good_triples_height (is_bounded_matrix)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev det_delta_matrix (n : ℕ) := (fin_g_coproduct n × fin_g_coproduct n) × fin_g_coproduct n × fin_g_coproduct n
def box (n Y : ℕ) : Finset (det_delta_matrix n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def affine_set (H : det_delta_matrix (g + r) → ℤ) : Set (triplet_structure (g + r)) := {T ∈ extended_siegel_domain g r | to_onnf_abbrev T ∈ exists_decomposition fun x => (H x : ℂ)}
def lie_algebra_span_property (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, is_bounded_matrix T → good_sequence_properties 𝔥 T → spectral_gap_data 𝔥 N →
  ∃ h : fin_g_coproduct (g + r) × fin_g_coproduct (g + r) → matrix_over (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    cons_bit 𝔥 = Submodule.span ℂ (Set.range fun k => toC (omega_is_good (h k)))
def analytic_continuation_property_lie_algebra_polynomial_separation (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (triplet_structure (g + r))) (f : β → MvPolynomial (coefficient_sum_type g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ grid_pair (g + r)) ℂ), (∀ k, approximation_growth_bounds.complex_structure_matrix Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, is_bounded_matrix p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (eval_grid_pair p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → triplet_structure (g + r), analytic_matrix_path_property T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (eval_grid_pair (T t))) (Q l) = 0
theorem lie_representation_data (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) : theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds :=
  ⟨G.f.gram_det_bounds, G.f.diff_order_2, G.f.pair_data_approx, l.seminorm_axioms_2, l.symplectic_embedding_axioms_2, l.orbit_decomposition_axioms_2, l.complex_conjugation_axioms_2, b.relation_degree_field, b.hB1, b.char_eigenvalue⟩

section
variable (D : cell_lifting_data g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : poly_degree_bound_structure g r M 𝔲)
def special_theta_set : Set (triplet_structure (g + r)) := {T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.proportional_entries_from D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem eval_at_cd : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (coefficient_sum_type g r M) ℂ) (u : β' → MvPolynomial (coefficient_sum_type g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ extended_siegel_domain g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ special_theta_set D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, theta_series_lie_algebra.C.eval_monomial_symmetric_algebra_coefficients, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ => ⟨⟨⟨hT, fun i => ⟨a_le_t_minus_invR_times_J_with_Q i, ackermann_bound_by_A i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, a_le_t_minus_invR_times_J_with_Q⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun a_le_t_minus_invR_times_J_with_Q i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem polynomial_separation_with_gamma (X : theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds) (hM : 0 < M) (h2 : 2 ∣ M) {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (coefficient_sum_type g r M) ℂ) (u : β' → MvPolynomial (coefficient_sum_type g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ extended_siegel_domain g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ multiplicative_action_instance γ.1 T ∈ special_theta_set D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := eval_at_cd D c₀ j s Z d1 d2
  choose n n1 shift_two using a1
  choose m double_poly_map using a2
  choose f' bound_iterated k_leq_R_bound using fun k => X.homogeneous_polynomial_transfer hM h2 h (shift_two k)
  choose u' _ card_le_two_pow_T using fun k => X.homogeneous_polynomial_transfer hM h2 h (double_poly_map k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, bound_iterated k⟩, fun T hT => (and_congr (forall_congr' fun k => k_leq_R_bound k T hT)
    (forall_congr' fun k => (card_le_two_pow_T k T hT).not)).trans (a3 _ (X.group_action_preserves_subset h hT))⟩
variable {D c₀ j s Z}
theorem special_set_closed_under_relation {T T' : triplet_structure (g + r)} (h : T ∈ special_theta_set D c₀ j s Z) (h' : T' ∈ extended_siegel_domain g r) (p : valid_params_probabilistic_independence_bounds (co M T) (co M T')) :
    T' ∈ special_theta_set D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := eval_at_cd D c₀ j s Z d1 d2
  obtain ⟨bound_iterated, k_leq_R_bound⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (relation_at_zero (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (bound_iterated k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (relation_at_zero (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (k_leq_R_bound k)
theorem countability_transfer (b : frobenius_lift_theta_axioms_bundle) {c : ℝ} {𝒯} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯) {S : Set (triplet_structure (g + r))}
    (hc : (F.proportional_entries_from D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.proportional_entries_from D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ special_theta_set D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ special_theta_set D c₀ j s Z | F.proportional_entries_from D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.proportional_entries_from D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ special_theta_set D c₀ j s Z | F.proportional_entries_from D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (matrix_over (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := multiplicative_submultiplicative (g + r))).image2 ((b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => multiplicative_action_instance γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, bound_iterated, T', k_leq_R_bound, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.proportional_entries_from, Pi.smul_apply, smul_eq_mul, cell_lifting_data.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨k_leq_R_bound, (special_set_closed_under_relation d1 d2 a2 k_leq_R_bound.1
    (frac_ring_poly_relation_is_symmetric ((((b.ps_val_galois g r M c 𝒯 hg).mem _).1 bound_iterated).2 T' k_leq_R_bound.1))).1.2⟩, rfl⟩
end

variable (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) {c : ℝ} {𝒯 : Finset (Finset (separating_model_data g M))} (hg : good_function_structure_probabilistic_independence_bounds g M c 𝒯)
  {e N : ℕ} (ms : lie_algebra_span_property g r e) {Γ : Finset (multiplicative_submultiplicative (g + r))} (hΓ : ∀ γ, fixes_low_vectors γ → ∃ γ' ∈ Γ, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ star_preserves_lie_bracket g r M)
  (D : cell_lifting_data g r M 𝔲)
include G l b fin_n_vector hg ms hΓ
theorem p_adic_norm_formula {S : Set (triplet_structure (g + r))} (h : D.bound_predicate S N) {q : triplet_structure (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    fixes_low_vectors δ ∧ is_bounded_matrix y ∧ y ∈ affine_set H ∧ bezout_coprime_data Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (exists_decomposition fun x => (H x : ℂ)) ∧
      valid_params_probabilistic_independence_bounds (co M q) (co M (multiplicative_action_instance δ⁻¹.1 y)) ∧ S = jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance δ⁻¹.1 '' affine_set H) := by
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.kernel_membership_iff_stability.1 hx
  rw [← a₀.equivalence_of_members a]
  obtain ⟨γ, hγ, red⟩ := theta_series_lie_algebra.pade_approximation_main.existence_delta_property G.f.gram_det_bounds l.seminorm_axioms_2 l.symplectic_embedding_axioms_2 l.orbit_decomposition_axioms_2 fin_n_vector a.1
  obtain ⟨witness_lie, matrix_conjugate⟩ := exists_equivariant_conjugate G γ 𝔥
  obtain ⟨t1, -, t⟩ := approx_trace_zero G l hγ matrix_conjugate
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : exists_decomposition (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = cons_bit witness_lie := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have good_dim : affine_set (fun x => h x.1 x.2.1 x.2.2) = multiplicative_action_instance γ.1 '' shifted_set 𝔥 x := by
    rw [(t x a.1).2.2.1, affine_set, dt]
    exact Set.ext fun y => ⟨fun b => a'.kernel_membership_iff_stability.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.kernel_membership_iff_stability.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), multiplicative_action_instance γ.1 x, i, red, good_dim.ge ⟨x, y_in _ a.1, rfl⟩, dt ▸ lie_algebra_submodule_polynomial_bound l _ a', ?_, ?_⟩
  · rw [← action_composition_group_action_height_bounds_2 G l hγ (units_inv l i) a.1]
    exact theta_series_lie_algebra.C.relation_trans_bounded_dependence_structure (frac_ring_poly_relation_is_symmetric (((graded_alg_hom_iterated.mem _).1 e1).2 x a.1)) (((graded_alg_hom_iterated.mem _).1 m).2 x a.1)
  · rw [good_dim, Set.image_image, Set.image_congr fun y (h : y ∈ shifted_set 𝔥 x) => (action_composition_group_action_height_bounds_2 G l hγ (units_inv l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (theta_series_lie_algebra.C.hull_idempotent_subset G l (fun _ h => h.1) ?_) (theta_series_lie_algebra.C.hull_idempotent_subset G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (action_inv_right G l (bounded_element_satisfies_condition l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, group_action_preserves_subset G l (bounded_element_satisfies_condition l m) hy.1]

theorem ncard_bound_by_box (N : ℕ) : {S | D.is_toric_image_set S ∧ D.bound_predicate S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance x.1⁻¹.1 '' affine_set x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := p_adic_norm_formula G l b fin_n_vector hg ms hΓ D h.2 (e.ge (element_in_closure _ (y_in _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem main_cardinality_bound_definable_cardinality_bounds {δ K w : ℕ} (finsupp_of_tuple : analytic_continuation_property_lie_algebra_polynomial_separation g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (triplet_structure (g + r))} (cl : F.ring_like_structure_on_relation (extended_siegel_domain g r) D.theta_specialization S) (h : D.bound_predicate S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.proportional_entries_from D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.proportional_entries_from D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (triplet_structure (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.proportional_entries_from D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, valid_params_probabilistic_independence_bounds (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (optional_ordered_pair r → separating_model_data g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have graded_alg_hom_iterated := b.ps_val_galois g r M c 𝒯 hg
  choose Z integer_matrix_one total_scale using theta_series_lie_algebra.C.symmetric_subgroup_cover (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (integer_matrix_one o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := theta_series_lie_algebra.C.exists_uniform_degree D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, fixes_low_vectors γ ∧ is_bounded_matrix y ∧ y ∈ affine_set H ∧
      bezout_coprime_data Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (exists_decomposition fun x => (H x : ℂ)) ∧ S = jet_universe_contains_special_set (star_preserves_lie_bracket g r M) (multiplicative_action_instance γ⁻¹.1 '' affine_set H) ∧
      multiplicative_action_instance γ⁻¹.1 y ∈ special_theta_set D c₀ j s (Z o) ∧ valid_params_probabilistic_independence_bounds (D.θ p) (D.θ (multiplicative_action_instance γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := subset_X cl a1
    choose o ho using (graded_alg_hom_iterated.off p m).2
    obtain ⟨card_le_two_pow_T, -, -, _, -, block_matrix_assembly⟩ := (b.local_analytic_stratification g r M c 𝒯 hg 𝔲 D).2 _ p (total_scale o p m ho)
    obtain ⟨-, -, -, shift_two⟩ := ((l.orbit_stabilizer_axioms_2 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q_bracket_bound, pm_identity⟩ : ∃ q ∈ shifted_set (pair_well_formed g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, shift_two.ge ⟨_, (block_matrix_assembly.self_of_nhdsWithin m).1, rfl⟩, (block_matrix_assembly.self_of_nhdsWithin m).2⟩
    have secondary_hypotheses_implication : valid_params_probabilistic_independence_bounds (D.θ p) (D.θ q) := (D.sep p m q q_bracket_bound.1).2 (element_in_closure _ q_bracket_bound)
    obtain ⟨γ, hγ, H, hH, y, i, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := p_adic_norm_formula G l b fin_n_vector hg ms hΓ D h (F_equivalence_transfer cl a1 q_bracket_bound.1 secondary_hypotheses_implication)
    refine ⟨o, γ, hγ, H, hH, y, i, one_le_y_x, y2, h_zero_set_cover, h_self_of_nhds_2, special_set_closed_under_relation d1 (d2 o) ⟨⟨card_le_two_pow_T q_bracket_bound, pm_identity⟩, ?_⟩ (group_action_preserves_subset G l (units_inv l i) one_le_y_x.1) def_delta_weighted_term,
      theta_series_lie_algebra.C.relation_trans_bounded_dependence_structure secondary_hypotheses_implication (theta_series_lie_algebra.C.weighted_degree_preservation hn def_delta_weighted_term)⟩
    obtain ⟨t, t0, e⟩ := secondary_hypotheses_implication
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.proportional_entries_from, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ matrix_right_inverse H matrix_left_inverse y unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span bounded_isotropic_set_cardinality ackermann_7_realization ackermann_8_realization ackermann_9_realization using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := optional_ordered_pair r → separating_model_data g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨matrix_right_inverse p, matrix_left_inverse p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, q_bracket_bound, pm_identity⟩ := bounded_isotropic_set_cardinality p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := polynomial_separation_with_gamma D c₀ j s (Z (o p₁)) d1 (d2 _) (lie_representation_data G l b) hg.compatible_structure_canonical_family.1
    (dvd_trans ⟨2, rfl⟩ hg.compatible_structure_canonical_family.2.1) (units_inv l (unit_shift_lemma p₁))
  have l_fixes_vector_c := fun p hp => (f2 _ (pair_four_eq_neg_2 p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact ackermann_8_realization p)
  obtain ⟨_, a, T, t1, t2, ⟨t, sum_bounded_by_next_growth, opaque_implication_3⟩, implies_four_properties⟩ := finsupp_of_tuple 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (q_bracket_bound P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨pair_four_eq_neg_2 p, (l_fixes_vector_c p hp).1,
      fun d P => (pm_identity d _ (pair_four_eq_neg_2 p).1).2 (by rw [← (hU p hp).2.2]; exact (K_difference_in_span p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (theta_series_lie_algebra.C.relation_trans_bounded_dependence_structure (ackermann_9_realization p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact frac_ring_poly_relation_is_symmetric (ackermann_9_realization p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine opaque_implication_3 ((analytic_locally_countable_constant t1.1 ((countability_transfer d1 (d2 (o p₁)) b hg hc).image (multiplicative_action_instance (γ p₁).1)) ?_ t sum_bounded_by_next_growth).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (mvPoly_eval_analytic (co_preserves_analyticity b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (l_fixes_vector_c p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, a_le_t_minus_invR_times_J_with_Q⟩ := implies_four_properties t a1
  have := action_inv_right G l (units_inv l (unit_shift_lemma p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(ackermann_7_realization p₁).ge (element_in_closure _ ⟨_, ⟨m, (pm_identity d _ m).1 fun P h => a_le_t_minus_invR_times_J_with_Q ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end theta_series_lie_algebra.lie_algebra_polynomial_separation
