import Proofs.automorphic_transfer_hypotheses_3
import Proofs.admissible_matrix_decomposition
import Proofs.diophantine_zero_sets_2
import Proofs.block_diagonal_reindex

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.N
open Matrix Complex Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds symm_implies)
open matrix_quadratic_form_bounds.noetherian_fiberwise_analysis (root_of_unity_map)
open almost_complex_lattice_automorphic.N.analytic_path_existence (polynomial_function_subalgebra scaled_y0)

section
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : transfer_structure_congruence.is_product_embedding e) {a : sq_matrix D.n ℂ} {b : sq_matrix D'.n ℂ}
theorem pair_preserves_subalgebra_membership {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → sq_matrix D.n ℂ} {b : X → sq_matrix D'.n ℂ} (u : matrix_entrywise_polynomial_growth_bound 𝓡 a) (v : matrix_entrywise_polynomial_growth_bound 𝓡 b) :
    matrix_entrywise_polynomial_growth_bound 𝓡 fun x => make_tuple ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [blockDiagAlgHom_entry]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem pred_sum_equiv_iff {α : Type} {x : vec_2 D.n α} {x' : vec_2 D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (vec_concat e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [sum_elim_inl_inr]
  exacts [u i, v i]
include h
theorem pair_preserves_subalgebra_preservation_and_linear_maps_2 (u : is_good_transform D a) (v : is_good_transform D' b) : is_good_transform E (make_tuple ℂ e (a, b)) := ⟨by rw [block_diag_det_block_matrix_decomposition_4]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := sumElimReindex_surjective e z
  rw [block_diag_mul_vec, ad_blockDiag_decomp h, ad_blockDiag_decomp h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem pair_preserves_subalgebra_preservation_and_linear_maps_3 {x y x' y'} (u : is_fixed_point_condition D a x y) (v : is_fixed_point_condition D' b x' y') : is_fixed_point_condition E (make_tuple ℂ e (a, b)) (vec_concat e x x') (vec_concat e y y') :=
  ⟨(product_domain_iff h _ _).2 ⟨u.1, v.1⟩, by rw [real_valuation_commutes_with_pair_map h, block_diag_conj, block_diag_conj, block_diag_mul_vec, sum_embedding_sub, block_diag_mul_vec, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : augmented_filter_structure g} {α α' κ κ' : Type}
def linear_projection_from_sum : triplet_structure (g + r) →ₗ[ℂ] triplet_structure g := ⟨⟨theta_series_lie_algebra.delta_i, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def option_bool_swap {G : ℕ} : triplet_structure G →ₗ[ℂ] theta_series_lie_algebra.grid_pair G → ℂ := ⟨⟨theta_series_lie_algebra.eval_grid_pair, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sum_elim_linear_map_subalgebra_preservation_and_linear_maps {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem maps_into_E_X {x : B.P r} (h : x ∈ B.X r) : B.shifted_value x ∈ B.E.X := (B.prod_card_bound.2.1 _ _).2 ⟨B.pi_single_one_degree_bound.2.2.2.2.1.1 h.1.2, h.2⟩

structure structure_main_data_bundle (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] triplet_structure (g + r)) (z₀ : vec_2 B.E.n ℝ)
    (G : (Fin K → ℂ) → sq_matrix B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] vec_2 B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (differential_matrix_data : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, all_entries_in_trivial_subring ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ preserves_trivial_subring Z ∧ preserves_trivial_subring A
  pm : ∀ (σ : Type) ζ, is_polynomial_function_analytic_geometry_and_lie_algebra (polynomial_function_subalgebra σ) ζ → matrix_entrywise_polynomial_growth_bound (polynomial_function_subalgebra σ) (fun x => G (ζ x)) ∧ matrix_entries_are_polynomials_of_degree_le (polynomial_function_subalgebra σ) fun x => differential_matrix_data (ζ x)
  aut : ∀ ζ, is_good_transform B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (differential_matrix_data ζ → differential_matrix_data (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • unit_conjugate (B.shifted_value (X ζ))‖ ≤ c ∧ differential_matrix_data ζ
  perturbed_matrix : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => to_lex_ordering (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ is_fixed_point_condition B.E (G (ζ s)) z₀ (B.shifted_value (X (ζ s))) ∧ valid_params_probabilistic_independence_bounds (F (root_of_unity_map (ζ s))) (Θ (X (ζ s))) ∧
      (differential_matrix_data (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  analytic : ∀ q ∈ closure (root_of_unity_map '' 𝔉), is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) F
def is_special_element_def (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A differential_matrix_data 𝔉 c F,
  structure_main_data_bundle (K := K) (κ := κ) Θ X Λ z₀ G Z A differential_matrix_data 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem closure_preserved_under_composition {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {h_set_3 : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (root_of_unity_map '' h_set_3), is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ h_set_3) : ∀ q ∈ closure (root_of_unity_map '' 𝔉),
      is_polynomial_function_analytic_geometry_and_lie_algebra (analytic_at_subalgebra_matrix_regularity_and_sqrt q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => analytic_at_iff_subalgebra_membership.1 fun j => analytic_at_iff_subalgebra_membership.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem min_add_x (property_N : N.structural_axioms) (jet_universe_contains_special_set : N.spectral_data_statement) {θ : triplet_structure (g + r) → α → ℂ} {θ' : vec_2 B.D.n ℝ → α' → ℂ} {𝔊 h_matrix_set} (h : bounded_by_rho θ 𝔊) (h' : direct_sum_decomposition θ' h_matrix_set)
    {c₁ : ℝ} (hc : 0 < c₁) : is_special_element_def (slice_by_index θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ h_matrix_set ∧ theta_series_lie_algebra.bounded_element_condition c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', h_set_3, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := nonunit_iff_valuation_lt_one B.pi_single_one_degree_bound
  obtain ⟨C, hC⟩ := ν.extract_witness_from_existential_bounded_field_degree_framework c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.pi_single_one_degree_bound.2.2.2.2.1.2.2 (analytic_path_existence.y0_in_domain_X (D := B.transfer_structure_transfer_structure_and_integral_closure))
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), scaled_y0 (G (f' ζ)) x₀), Λ ∘ₗ f, vec_concat B.e (B.π τ₀) x₀,
    fun ζ => make_tuple ℂ B.e (B.transfer_structure_transfer_structure_and_integral_closure.e2 (n (linear_projection_from_sum (Λ (f ζ)) - τ₀)), G (f' ζ)), matrix_sum_linear_map ℂ B.e ∘ₗ (n ∘ₗ linear_projection_from_sum ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    sum_elim_linear_map_subalgebra_preservation_and_linear_maps (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_set_3 ∧ theta_series_lie_algebra.bounded_element_condition c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(product_domain_iff B.prod_card_bound _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => pred_sum_equiv_iff (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.witt_trunc_lift _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨pair_preserves_subalgebra_membership (is_polynomial_function_analytic_geometry_and_lie_algebra.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (linear_map_preserves_ring p (A ∘ₗ f) k) (is_polynomial_function_analytic_geometry_and_lie_algebra.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => pair_preserves_subalgebra_preservation_and_linear_maps_2 B.prod_card_bound ((property_N _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (closure_preserved_under_composition _ h.analytic (fun _ m => m.1) q m i.1)
        (closure_preserved_under_composition _ h'.analytic (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (linear_map_preserves_ring p (n ∘ₗ linear_projection_from_sum ∘ₗ Λ ∘ₗ f) k) (is_polynomial_function_analytic_geometry_and_lie_algebra.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (vec_concat B.e (n (linear_projection_from_sum (Λ (f t)))) (Z (f' t))) * _
    rw [product_map_commutes_with_e2 B.prod_card_bound, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (linear_projection_from_sum _), add_sub_assoc]
  · obtain ⟨u1, double_submodule_via_product⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(double_submodule_via_product j).1, (double_submodule_via_product j).2.trans bound_iterated⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans k_leq_R_bound⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans block_matrix_assembly) fun k => (v2 k).trans k_leq_R_bound, ?_, u1⟩
    change ‖vec_concat B.e (n (linear_projection_from_sum (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • unit_conjugate (vec_concat B.e _ _)‖ ≤ b
    rw [block_diag_conj, pairing_commutes_with_scalar_mul, block_diag_add_function_class_preservation_and_block_diagonal_maps]
    exact (pi_norm_le_iff_of_nonneg index_three).2 (pred_sum_equiv_iff (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans card_le_two_pow_T))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans k_leq_R_bound))
  · have p := analytic_at_iff_subalgebra_membership.2 a
    have p1 := linear_map_preserves_ring p (option_bool_swap ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := analytic_path_existence.perturbed_matrix property_N h'.mem jet_universe_contains_special_set (h'.pm _ _ _ (linear_map_preserves_ring p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨analytic_at_iff_subalgebra_membership.1 (Sum.rec p1 (analytic_at_iff_subalgebra_membership.2 d1)), ?_⟩
    filter_upwards [d2, (analytic_at_iff_subalgebra_membership.1 (linear_map_preserves_ring p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 D4_vec_mul_injective complex_sum_bounded_by
    have derivation_six_is_zero : theta_series_lie_algebra.delta_i (Λ (f (ζ t))) ∈ symm_implies g := ⟨(h.witt_trunc_lift _).submatrix _, matrix_quadratic_form_bounds.noetherian_fiberwise_analysis.perturbation_preserves_positive_definiteness (mul_pos hc hc) (squared_preservation hc m.2.2.2.1)
      ((h.witt_trunc_lift _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (complex_sum_bounded_by (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := D4_vec_mul_injective.2 _ d3
    refine ⟨⟨⟨h.witt_trunc_lift _, derivation_six_is_zero⟩, d3.1⟩, pair_preserves_subalgebra_preservation_and_linear_maps_3 B.prod_card_bound (ν.tr _ t₀ _ derivation_six_is_zero) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (D4_vec_mul_injective.1 ?_)))⟩
    · rw [slice_by_index, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show scaled_y0 _ _ = scaled_y0 _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end automorphic_transfer_framework.N
