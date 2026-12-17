import Proofs.transcendence_conditions
import Proofs.transcendence_degree_bounds_10
import Proofs.derivation_retraction_properties
import Proofs.factorial_primrec_bounds
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.computable_transcendence_bounds
open IntermediateField GT transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Set Module derivation_approximation_framework derivation_approximation_framework.transcendence_degree_bounds
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n l : ℕ}
theorem exists_derivations_wronskian_nonzero (h : growth_parameters k K l) (e : Algebra.trdeg k K = n) : ∃ (z : Fin n → K) (D : Fin n → Derivation k K K), tangent_space_structure z D ∧ ∃ u ≠ 0, full_data_transcendence_bounded_freeness D l (fun O => (ht z O)⁻¹) u := by
  obtain ⟨σ, _, _, z, D, f, u, u0, hu⟩ := h
  have hc : card σ = n := by
    have := f.tb.cardinalMk_eq_trdeg
    rw [e, Cardinal.mk_fintype] at this
    exact_mod_cast this
  obtain ⟨ε⟩ : Nonempty (Fin n ≃ σ) := ⟨(Fintype.equivFinOfCardEq hc).symm⟩
  refine ⟨z ∘ ε, D ∘ ε, valuation_subring_algebra_extension_invariance.property_preserved_under_equiv_valuation_subring_algebra_extension_invariance f ε, u, u0, fun O o => ?_⟩
  obtain ⟨w, period_matrix_col0, period_matrix_col1⟩ := (hu O o).mono (inv_anti₀ (height_pos_derivation_approximation_framework (z ∘ ε) O) (log_height_monomial_bound (range_comp_subset_range ε z)))
  exact ⟨w ∘ ε, fun i => period_matrix_col0 _, by rwa [valuation_subring_algebra_extension_invariance.derivation_composition_invariance]⟩
theorem wronskian_criterion {ι : Type} [Fintype ι] {D : Fin n → Derivation k K K} {x : ι → K} {c : K} (a : c ∈ quadratic_fourier_condition D l) (b : ∀ i, c * x i ∈ quadratic_fourier_condition D l) : full_data_transcendence_bounded_freeness D l (fun O => (ht x O)⁻¹) c := fun O o => by
  obtain ⟨β, m, h_beta_4, e⟩ := height_attained x O
  have h : c * β ∈ quadratic_fourier_condition D l := by
    rcases m with rfl | ⟨i, rfl⟩
    · rwa [mul_one]
    · exact b i
  have := (pred_intersection_iff.1 h O o).smul (g' := β⁻¹) (γ' := (ht x O)⁻¹) (by rw [mul_one, map_inv₀, e])
  rwa [mul_comm c, inv_mul_cancel_left₀ h_beta_4] at this
theorem base_iteration_existence_corollary (rational_point_extension : derivation_approximation_framework.good_triple_properties) [CharZero k] [Algebra dual_algebraic_closure_Q k] (q : field_extension_finitely_generated dual_algebraic_closure_Q k) (integral_operator_analytic : 0 < l) (h : growth_parameters k K l) (e : Algebra.trdeg k K = n) : ∃ (x : Fin (n + 1) → K) (D : Fin n → Derivation k K K) (c : K) (L : ℕ),
    tangent_space_structure (x ∘ Fin.succ) D ∧ adjoin k (range x) = ⊤ ∧ c ≠ 0 ∧ c ∈ quadratic_fourier_condition D L ∧ (∀ i, c * x i ∈ quadratic_fourier_condition D L) ∧ l ≤ L ∧ L ≤ (n + 3) * l := by
  obtain ⟨z, D, f, u, u0, hu⟩ := exists_derivations_wronskian_nonzero h e
  have := f.fin
  obtain ⟨r, hr, s, hs, s0, top⟩ := exists_factor_nonzero_map _ (rational_point_extension k K f.fg _ z D f q l u u0 hu)
  rw [Fintype.card_fin] at hr hs
  have a : u ∈ quadratic_fourier_condition D l := pred_intersection_iff.2 fun O o => (hu O o).mono (inv_le_one_of_one_le₀ (height_one_le_derivation_approximation_framework _ _))
  have b : ∀ i, z i * u ∈ quadratic_fourier_condition D l := fun i => pred_intersection_iff.2 fun O o => (hu O o).smul (mul_inv_le_one_of_le₀ (valuation_le_height _ _ i) (height_pos_derivation_approximation_framework _ _).le)
  refine ⟨Fin.cons (r / s) z, D, u * s, _, f, ?_, mul_ne_zero u0 s0, product_in_filtered_set_transcendence_degree_bounds_6 a hs, fun i => ?_, Nat.le_add_right _ _, by nlinarith⟩
  · rw [Fin.range_cons, ← union_singleton, ← adjoin_adjoin_left, top]
    rfl
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.cons_zero, mul_assoc u, mul_div_cancel₀ _ s0]
      exact product_in_filtered_set_transcendence_degree_bounds_6 a hr
    · rw [Fin.cons_succ, mul_comm (u * s), ← mul_assoc]
      exact product_in_filtered_set_transcendence_degree_bounds_6 (b _) hs
theorem computable_bound_implies_degree_function_computable_transcendence_bounds_2 (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (rational_point_extension : derivation_approximation_framework.good_triple_properties) : transcendence_main_conjectures.computable_bound_implies_degree_function_transcendence_main_conjectures := by
  rintro ⟨C, constant_map_preserves_degree_bound, hC⟩ ⟨B, tower_height_base, hB⟩
  obtain ⟨F, cF, hF⟩ := const_nat_is_pred constant_map_preserves_degree_bound tower_height_base
  refine ⟨F, cF, fun n m m0 ih => ⟨(hF n m).1, fun k K _ _ _ _ _ q g e gt => ?_⟩⟩
  obtain ⟨pos, s, compact_support_fderiv_norm, s_component_2, snd_equivariant_maps_and_constructible_functions_2, adjugate_times_eval⟩ := hF n m
  have ex : ∃ l, 0 < l ∧ growth_parameters k K l := by
    obtain ⟨fg, n, z, -, -, -, tb, -⟩ := id gt
    obtain ⟨D, f, -⟩ := (main_result_6_2 k K fg _ z tb).1
    obtain ⟨i, i0, ne, ge⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg _ z D f 0).2.2.2.2.2 gt
    exact ⟨i, i0, (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg _ z D f i).2.2.2.1.2 ⟨ne, ⟨fun x => isAlgebraic_algebraMap (⟨x, Eq.ge ge IntermediateField.mem_top⟩ : adjoin k _)⟩⟩⟩
  obtain ⟨l, ⟨integral_operator_analytic, lv⟩, extended_model⟩ : ∃ l, (0 < l ∧ growth_parameters k K l) ∧ ∀ l', 0 < l' ∧ growth_parameters k K l' → l ≤ l' := by
    classical exact ⟨_, Nat.find_spec ex, fun _ => Nat.find_min' ex⟩
  rcases n.eq_zero_or_pos with rfl | n0
  · obtain ⟨z, D, f, u, u0, hu⟩ := exists_derivations_wronskian_nonzero lv e
    refine ⟨_, inferInstance, inferInstance, z, D, f, u, u0, fun O o => (hu O o).imp fun w h => ⟨h.1, ?_⟩⟩
    have j : wronskian_2x2 D w = 1 := Matrix.det_isEmpty
    have := h.2
    rwa [j, map_one, one_pow] at this ⊢
  refine divisibility_preserves_property main_result_assembly_valuation_subring_algebra_extension_invariance lv (adjugate_times_eval l integral_operator_analytic ?_) pos
  obtain ⟨x, D, c, L, f, top, c0, hc, hx, lL, Ll⟩ := base_iteration_existence_corollary rational_point_extension q integral_operator_analytic lv e
  obtain ⟨μ, mu_is_nonzero, m1, rho_inv_mul_eq_one⟩ := low (C := C n m) Ll
  have t0 : 0 < 2 * (C n m + 1) * (n + 3) := by positivity
  generalize 2 * (C n m + 1) * (n + 3) = t at s_component_2 snd_equivariant_maps_and_constructible_functions_2 m1 t0
  by_cases v : ∀ b > 0, finrank k (quadratic_fourier_condition D (L * b)) ≤ (t * b) ^ n
  · refine .inr (lL.trans (hB s k q K g n compact_support_fderiv_norm x D L c n0 f top ?_ ⟨integral_operator_analytic.trans_le lL, c0, wronskian_criterion hc hx, fun b index_three => ?_⟩ False.elim))
    · rcases homogeneous_independent_count_bound x _ _ (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg _ _ D f _).1 ((t * (n + 1)) ^ n) c c0 hc hx (filtered_set_power_bound _ _) with p | ⟨P, P0, d, p⟩
      · rw [Fintype.card_fin, mul_comm _ L] at p
        exact absurd (p.trans (v _ (by positivity))) (sigma_tendsto_at_top t n).not_ge
      · rw [Fintype.card_fin] at d
        exact ⟨P, P0, d.trans snd_equivariant_maps_and_constructible_functions_2, p⟩
    · rw [Fintype.card_fin]
      exact (v b index_three).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b s_component_2) n)
  · push Not at v
    obtain ⟨b, index_three, v⟩ := v
    obtain ⟨l', p0, p1, p2⟩ := hC n m m0 ih k K f.fg _ _ D f q g gt (Fintype.card_fin n) μ mu_is_nonzero _ _ (Nat.mul_pos t0 index_three) (m1 b) v
    exact .inl (rho_inv_mul_eq_one ((extended_model l' ⟨p0, p2⟩).trans p1))
end transcendence_main_conjectures.computable_transcendence_bounds
