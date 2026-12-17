import Proofs.bounded_complex_properties
import Proofs.bounded_predicate_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open MvPolynomial

theorem bound_A_monotone (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) k R
theorem tower_index_monotone {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R :=
  Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem A_composition_law_bounded_growth_height_transcendence (k l R : ℕ) : A k (A l R) = A (k + l) R := (Function.iterate_add_apply _ k l R).symm
theorem rank_preserved_under_injective_rename {K σ τ : Type} [CommRing K] {R : ℕ} {P : MvPolynomial σ K} {f : σ → τ} (i : Function.Injective f) (h : analytic_path_structure R P) :
    analytic_path_structure R (rename f P) := ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
  by_cases c : ∃ u : σ →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := c
    rw [coeff_rename_mapDomain f i]; exact h.2 u
  · rw [coeff_rename_eq_zero f P m fun u e => (c ⟨u, e⟩).elim]; exact zero_bounded_tower_exp_and_integral_bounds (predicate_implies_R_at_least_one (h.2 0))⟩
theorem equiv_preserves_second_component {K α β : Type} [Field K] [derivation_basis_structure K α] [derivation_basis_structure K β] {T : section_retraction_structure K} {R : ℕ} {w w' : T.W} {a a' : α × β}
    (h : Eqv T R w a w' a') : Eqv T R w a.2 w' a'.2 := fun P Q p q => by
  have e : ∀ (a : α × β) (P : MvPolynomial (derivation_basis_structure.ι K β) K), ev a.2 P = ev (K := K) a (rename Sum.inr P) := fun a P =>
    (eval_rename (Sum.inr : derivation_basis_structure.ι K β → derivation_basis_structure.ι K α ⊕ derivation_basis_structure.ι K β) (derivation_basis_structure.e (K := K) a) P).symm
  rw [e, e, e a', e a']
  exact h _ _ (rank_preserved_under_injective_rename Sum.inr_injective p) (rank_preserved_under_injective_rename Sum.inr_injective q)
theorem equiv_preserves_constant_value {σ : Type} [Fintype σ] {R : ℕ} {w w' : base_scale_factor.W} {a a' : σ → ℂ} (h : Eqv base_scale_factor R w a w' a') {c : ℂ} (k : vanishing_ideal_cone_geometry R c) {i : σ}
    (e : a i = c) : a' i = c :=
  ((eval_X (f := derivation_basis_structure.e (K := ℂ) a') (i, ())).symm.trans ((h (X (i, ())) (C c) (variable_satisfies (predicate_implies_R_at_least_one k) _) (constant_polynomial_valuation k)).1
    (((eval_X (f := derivation_basis_structure.e (K := ℂ) a) (i, ())).trans e).trans (eval_C c).symm))).trans (eval_C c)

theorem submodule_coordinate_projection (omega_matrix_def : K.tensor_ranking_instance_1) (scaling_factor_existence : K.bounded_field_operations) : K.submodule_span_by_small_degree := fun σ _ R U b n d => by
  classical
  have r1 : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have n0 : ∀ R, to_lex_ordering ℂ Unit ≤ R := fun R => (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  have n1 : to_lex_ordering ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n
  refine le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => m.1)
  generalize e : (Finset.univ.filter fun j => x j ≠ 0) = s
  induction s using Finset.strongInduction generalizing x with | _ s ih
  by_cases z : x = 0
  · exact z ▸ zero_mem _
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z
  obtain ⟨y, ⟨one_le_y_x, y2, h_zero_set_cover⟩, def_delta_weighted_term⟩ := (omega_matrix_def Unit (σ → ℂ) R b (n0 R) n1 (fun _ p => p.2 ∈ U ∧ p.2 i = 1 ∧ ∀ j, x j = 0 → p.2 j = 0)
    (fun w a w' a' q h => ⟨d w _ w' _ (equiv_preserves_second_component q) h.1,
      equiv_preserves_constant_value (equiv_preserves_second_component q) (by simpa using alpha_k_is_integer (K := ℂ) (c := 1) (by simpa using r1) r1) h.2.1,
      fun j k => equiv_preserves_constant_value (equiv_preserves_second_component q) (zero_bounded_tower_exp_and_integral_bounds r1) (h.2.2 j k)⟩) () () ((x i)⁻¹ • x)
    ⟨U.smul_mem _ m, inv_mul_cancel₀ hi, fun j k => mul_eq_zero_of_right _ k⟩).1
  have y2 : y i = 1 := y2
  have h_zero_set_cover : ∀ j, x j = 0 → y j = 0 := h_zero_set_cover
  have h_self_of_nhds_2 : coordinate_integrality ℂ (A 5 R) y := fun j => denominator_monotone (scaling_factor_existence.1 Unit (σ → ℂ) (A 2 R) (le_trans b (bound_A_monotone 2 R)) (n0 _) (n1.trans (bound_A_monotone 2 R)) () y
    (fun j => Empty.elim j) def_delta_weighted_term j) ((A_composition_law_bounded_growth_height_transcendence 1 2 R).trans_le (tower_index_monotone (by omega) R))
  rw [← sub_add_cancel x (x i • y)]
  refine add_mem (ih _ ?_ _ (sub_mem m (U.smul_mem _ one_le_y_x)) rfl) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨one_le_y_x, h_self_of_nhds_2⟩))
  subst e
  refine (Finset.ssubset_iff_of_subset fun j k => ?_).2 ⟨i, by simpa using hi, by simp [y2]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k ⊢
  exact fun c => k (by simp [c, h_zero_set_cover j c])

end fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
