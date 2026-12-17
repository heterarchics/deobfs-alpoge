import Proofs.derivation_transcendence_basis
import Proofs.irreducible_annihilator_schmidt
import Proofs.transcendence_basis_transfer_8

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.transcendence_basis_assembly
open MvPolynomial Set IntermediateField GT derivation_approximation_framework.irreducible_annihilator_schmidt
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

theorem fin_prod_embedding (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : derivation_approximation_framework.algebraic_elements_in_bottom K R) (fr : derivation_approximation_framework.independent_pair_structure F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : analytic_extension_into_cone D m s) (hw : ∀ i, analytic_extension_into_cone D m (s * w i)) (top : adjoin K (range w) = ⊤) : bounded_by_iterate_transcendence_lift_instances δ F L := by
  have prod_type_decidable := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := prod_type_decidable ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', G_composition, -⟩ := (main_result_6_2 F L f _ (j ∘ z) (transcendence_basis_from_generic j b fr.2)).1
  have e := valuation_ring_derivation_main_theorem K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ G_composition
  have mem : ∀ g, analytic_extension_into_cone D m g → j g ∈ derivation_approximation_framework.quadratic_fourier_condition D' m := fun g h => e.ge (Submodule.subset_span ⟨g, span_power_intermediate_field.derivation_element_in_span h, rfl⟩)
  have ring_int_embedding : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five⟩ := span_power_intermediate_field.tag_of m0 ((main_result_assembly_valuation_subring_algebra_extension_invariance F L f _ _ D' G_composition m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, ring_int_embedding⟩,
    top_is_algebraic_irreducible_annihilator_schmidt (top_le_iff.1 (prod_type_decidable.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ ring_int_embedding, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q.trans le, iterated_double_bound_ackermann_five⟩

theorem main_result_assembly_transcendence_basis_assembly (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (to_function : derivation_approximation_framework.main_height_theorem_statement) (valuation_ring_derivation_main_theorem : derivation_approximation_framework.span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.bound_implication_prop := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, h_card_bound_26, hδ⟩ := size
  refine ⟨_, one_2 cG h_card_bound_26, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du ratio_le_sum_cross hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have h_neg_ones_matrix : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ analytic_extension_into_cone D m g := Set.ext_iff.1 hψ
  obtain ⟨pair_zero_eq_eq, f1⟩ := FG_preserved_under_equiv ht
  obtain ⟨s, hs, s0, w, hw, forall_measurable, top⟩ := gen hn.1 b pair_zero_eq_eq (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, E_in_algebra⟩ := pair_shift K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', tower_hom_eval2_substitution, mE'⟩ := derivation_extension_transcendence_basis_wronskian_resultant_transcendence_invariance (k := dual_algebraic_closure_Q) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 K R pair_zero_eq_eq dual_algebraic_closure_Q
  have prod_type_decidable := up j fr.1 top
  have f : (⊤ : IntermediateField dual_algebraic_closure_Q L).FG := prod_type_decidable ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : bounded_by_iterate_transcendence_lift_instances (δ σ) dual_algebraic_closure_Q (⊤ : IntermediateField dual_algebraic_closure_Q L) := fin_prod_embedding main_result_6_2 valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance
    ((((topEquiv (F := dual_algebraic_closure_Q) (E := L)).symm : L →ₐ[dual_algebraic_closure_Q] (⊤ : IntermediateField dual_algebraic_closure_Q L)).restrictScalars K).comp j) ge
    ⟨up _ (top_intermediate_field_fg_and_adjoin f).2 fr.1, (topEquiv (F := dual_algebraic_closure_Q) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have alg_indep_hyp := alg_indep_preserved_under_alg_closed (F := dual_algebraic_closure_Q) j forall_measurable
  obtain ⟨a, c, fourier_transform_sum_a_identity, fourier_transform_sum_b_identity, a_prime_decomposition, nb⟩ := affine_set hn.1 h_neg_ones_matrix (j ∘ w) prod_type_decidable alg_indep_hyp
  refine index_type_constructor j (to_function.1 K dual_algebraic_closure_Q L R j pair_zero_eq_eq ge fr).2.1 (fun j => {g | analytic_extension_into_cone D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => product_in_larger_degree O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw alg_indep_hyp ratio_le_sum_cross
    fun P₀ vec_val_pair g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un dual_algebraic_closure_Q (δ σ) (n + 1) h_neg_ones_matrix ∅ algebraicIndependent_empty E' (tower_hom_eval2_substitution.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact vec_val_pair.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, fourier_transform_sum_a_identity, fourier_transform_sum_b_identity, a_prime_decomposition, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (E_in_algebra (y i))⟩⟩
end transcendence_main_conjectures.transcendence_basis_assembly
