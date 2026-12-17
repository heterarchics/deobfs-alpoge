import Proofs.gauge_data_framework
import Proofs.derivative_linear_independence

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.C
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer ideal_saturation_main_theorems.E
attribute [local irreducible] det_update_col_def valuation_ring_structure transcendence_period_bounds bounded_degree_condition_witness_weighted_valuation formula_in_context flatness_data adic_completion_fundamentals homogeneous_injective_system

theorem opaque_implication_galois_descent : structure_extended_data → prop_galois_descent := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : full_closure_structure := o.toanalytic_data.tofull_closure_structure
  have y := filtered_measure K hN
  obtain ⟨s, sg⟩ := o.h_equiv_ring_ops_closed.2 Γ J t N G hN hG
  constructor
  · have a1 := a2_2 K y (Φ := fun a x => x ∈ {x | valuation_ring_structure (G a) x}) fun Δ σ c x hx => mem_2 K (indexed_family_pullback_along_sigma K c y) (S := fun b => {x | valuation_ring_structure (G (σ b)) x}) (pS K c s) hx
    have a2 := o.equiv_main_axioms_2.2.2 Γ (fun _ => Fin 2) (fin_two_is_type_valued K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | valuation_ring_structure (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | valuation_ring_structure (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | valuation_ring_structure (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := compactness_and_coefficient_bounds.section_map_base K (G := q) hq (commutator_N_d Δ (0 : Fin 2))
        have field_extension_valuation_closure := compactness_and_coefficient_bounds.section_map_base K (G := q) hq (commutator_N_d Δ (1 : Fin 2))
        have v := fun f hf => compactness_and_coefficient_bounds.vanishing_lifting K (indexed_family_pullback_along_sigma K c y) (S := fun b => {x | valuation_ring_structure (G (σ b)) x}) (pS K c s) (f := f) hf
        exact analytic_not K (implies_of_pred K (v _ (mat_mul K q0 field_extension_valuation_closure)) (analytic_or K (v _ q0) (v _ field_extension_valuation_closure)))
    exact pred_iff_subst (and_of_pred K a1 (analytic_not K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : prime_ideal_with_homogeneous_conditions Γ fun a => n a + 1 := nat_val_add K hn (const_nat_is_pred 1)
  have hc : prime_ideal_with_homogeneous_conditions Γ fun a => N a - (n a + 1) := nat_val_sub K hN n1
  have hb : prime_ideal_with_homogeneous_conditions Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := nat_val_add K he (nat_val_mul K hm (nat_val_mul K hc (nat_val_sub K hd (const_nat_is_pred 1))))
  have hE : prime_ideal_with_homogeneous_conditions Γ fun a => e a + m a * (n a + 1) := nat_val_add K he (nat_val_mul K hm n1)
  have action_e_n_k_definable := morphism_to_option_family K t hc
  have auxiliary_expr_a23 := morphism_to_option_family K y hc
  have trans_basis_subset := fin_suffix K y action_e_n_k_definable
  have binary_op_e_definable := filtered_measure K n1
  have hM := clifford_algebra_representations.conditional_select K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => det_update_col_def (G a) u.1 u.2)
    fun _ σ c _ hu => (compactness_and_coefficient_bounds.project_to_tail K c (G := fun a => extended_generator_family (N a - (n a + 1)) (G a)) (sg _ hc) (compactness_and_coefficient_bounds.section_inr_sum_embedding K (J := fun b => J (σ b)) hu :) :)
  have a := o.equiv_main_axioms_2.2.2 Γ _ (fin_suffix K binary_op_e_definable trans_basis_subset) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | valuation_ring_structure (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (det_update_col_def (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (det_update_col_def (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | valuation_ring_structure (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine and_of_pred K (forall_measurable K (indexed_family_pullback_along_sigma K c (fin_suffix K binary_op_e_definable trans_basis_subset)) fun Θ τ c' r hr => ?_) (weighted_summable_submodule.ex K (indexed_family_pullback_along_sigma K c y) (indexed_family_pullback_along_sigma K c binary_op_e_definable) (indexed_family_pullback_along_sigma K c (filtered_measure K hn)) (indexed_family_pullback_along_sigma K c t)
        (g := fun b => G (σ b)) (compactness_and_coefficient_bounds.section_map_morphism_pullback K c (G := G) hG) (S := fun b => {x | valuation_ring_structure (G (σ b)) x}) (pS K c s) (indexed_family_pullback_along_sigma K c trans_basis_subset) (h := q) hq)
      have k := morphism_composition_predicate_morphism_family_closure K c c'
      have p := clifford_algebra_representations.conditional_select K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (compactness_and_coefficient_bounds.project_to_tail K (morphism_composition_predicate_morphism_family_closure K c' l) (G := q) hq (vec_val_pair K (value_function_pullback_along_sigma K l (measurable_pair_projections K hr).1 :) hu :) :)
      exact and_of_pred K ((o.equiv_main_axioms_2.1 Θ _ (indexed_family_pullback_along_sigma K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (compactness_and_coefficient_bounds.unit_family_is_valid K Θ) (compactness_and_coefficient_bounds.project_to_tail K c' (G := q) hq hr :) (natural_transform_pullback_morphism K k hb :)).2.2.1
        (weighted_summable_submodule.gl_integral_lift K (indexed_family_pullback_along_sigma K k y) (indexed_family_pullback_along_sigma K k action_e_n_k_definable) (indexed_family_pullback_along_sigma K k auxiliary_expr_a23) (S := fun b => {x | valuation_ring_structure (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => det_update_col_def (G (σ (τ z))) u.1 u.2) p (compactness_and_coefficient_bounds.section_map_morphism_pullback K k (G := fun a u => det_update_col_def (G a) (Prod.fst u) (Prod.snd u)) hM :) (natural_transform_pullback_morphism K k hE :) (natural_transform_pullback_morphism K k hm :)
          (measurable_pair_projections K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → exponential_map_posdef (N a) ℂ) u u' κ x, eval x (lift_concat (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (det_update_col_def (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (det_update_col_def (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [lift_concat, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine pred_iff_subst a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end ideal_saturation_main_theorems.C
