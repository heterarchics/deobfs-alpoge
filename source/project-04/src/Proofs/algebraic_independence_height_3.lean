import Proofs.bounded_degree_family_2
import Proofs.iterated_bound_growth
import Proofs.derivation_along_embedding

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.iterated_bound_algebraicity.V
open IntermediateField GT reduction_valuation_roth Set derivation_approximation_framework derivation_approximation_framework.injective_reindex_bounded_degree
open Fintype (card)
theorem equiv_of_same_kernel (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (pow : derivation_approximation_framework.steinberg_definition) (vec : derivation_approximation_framework.derivation_matrix_scalar) (implies_valuation_derivation_transfer_3 : derivation_approximation_framework.matrix_rank_condition) : derivation_approximation_framework.inductive_step_on_derivations fun k Ω R _ _ _ _ _ r ψ => transcendence_basis_derivation_property Ω R → ∀ s ≥ r + 4, universal_embedding_property k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ spanning_set_from_cardinality_bound_main gt s hs L _ _ _ _ ι power_2
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨poly_f, li, top⟩ := spanning_set_from_cardinality_bound_main
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι power_2
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (implies_valuation_derivation_transfer_3 k Ω R fg ge r ψ ⟨poly_f, li, top⟩ (Fin s) L ι power_2).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, main_composite_result_from_isomorphism, tb⟩ := transcendence_basis_extraction _ top
  have amf_construction : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := main_composite_result_from_isomorphism h; ⟨(i, j), q.symm⟩
  have := amf_construction.fintype
  choose u u' hu using fun a : t => main_composite_result_from_isomorphism a.2
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval Ω R fg t _ tb).1
  have exists_derivative_operator : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := combined_construction ψ ⟨0, poly_f⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (exists_derivative_operator ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => linear_map_preserves_reduction δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, poly_f⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (derivation_compose_embedding (AlgHom.id Ω L) δ).add_params := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (power_2.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, bound_n_H⟩ := transcendence_basis_extraction _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (lifted_char_poly_eval E L ⟨S, hS'⟩ w _ bound_n_H).1
  refine bound_n_H.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
theorem gamma_mul_le (main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : transcendence_main_conjectures.V.cardinality_bounded_dependence_with_constant k s z) (l : s ≤ s') : transcendence_main_conjectures.V.cardinality_bounded_dependence_with_constant k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((main_result_instance_height_and_bounded_denominators k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem height_property_via_embedding_chain (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (rel : derivation_approximation_framework.multivariate_polynomial_vanishing_condition) (pow : derivation_approximation_framework.steinberg_definition) (field_extension_bound_from_seven_hypotheses : derivation_approximation_framework.height_property_from_product_bound) (height_property_from_independent_set : derivation_approximation_framework.height_property_from_algebraically_independent_set) (implies_valuation_derivation_transfer_3 : derivation_approximation_framework.matrix_rank_condition) (vec : derivation_approximation_framework.derivation_matrix_scalar) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (main_result_instance_height_and_bounded_denominators : transcendence_main_conjectures.W.complexity_bound_axioms_ackermann_growth_bounds_2) (polynomial_eval_difference_bound : transcendence_main_conjectures.V.bounded_rank_division_property) (rev : transcendence_main_conjectures.V.polynomial_relation_property_bounded_degree_family_properties)
    (V_property_from_power_condition : transcendence_main_conjectures.V.good_basis_decomposition) : transcendence_main_conjectures.V.emptiness_of_extension := by
  obtain ⟨derivation_action_property, d1, d2⟩ := polynomial_eval_difference_bound
  obtain ⟨height_bound_and_fiber_analysis, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := V_property_from_power_condition
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb teichmuller_rep_eval ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D tangent_struct tb teichmuller_rep_eval ge gt
  have := derivation_approximation_framework.char_zero_extension k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ derivation_action_property (s + m) := (rank_in_subset (main_result_assembly_valuation_subring_algebra_extension_invariance Ω R teichmuller_rep_eval.fg κ y D teichmuller_rep_eval m).1 bi.2.1 hψ).trans
    (d2 _ Ω R teichmuller_rep_eval.fg κ y D teichmuller_rep_eval (gamma_mul_le main_result_instance_height_and_bounded_denominators (p2 s k Ω R τ κ t y D tangent_struct tb teichmuller_rep_eval ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin lifted_char_poly_eval rel pow field_extension_bound_from_seven_hypotheses height_property_from_independent_set implies_valuation_derivation_transfer_3 tangent_struct tb teichmuller_rep_eval.fg teichmuller_rep_eval.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => height_bound_and_fiber_analysis (CP (N * N) + CP (N * N) * derivation_action_property (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := derivation_approximation_framework.char_zero_extension k F
      refine ⟨equiv_of_same_kernel lifted_char_poly_eval pow vec implies_valuation_derivation_transfer_3 F Ω R teichmuller_rep_eval.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u tower_bounded_by_base_polynomial_evaluation_and_height hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D tangent_struct tb teichmuller_rep_eval ge gt (gamma_mul_le main_result_instance_height_and_bounded_denominators sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : transcendence_main_conjectures.V.cardinality_bounded_dependence_with_constant F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, transcendence_main_conjectures.W.hensel_lift_main F z (derivation_action_property (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (height_one_le_derivation_approximation_framework _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (gamma_mul_le main_result_instance_height_and_bounded_denominators s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩, iterate_ack_four_le_ack_six⟩ := v2 (P + P * derivation_action_property (P + N)) F B _ z u (gamma_mul_le main_result_instance_height_and_bounded_denominators s1 (Nat.le_add_right _ _)) tower_bounded_by_base_polynomial_evaluation_and_height
        (((main_result_instance_height_and_bounded_denominators F B _ _ z u _ _).2.1 ((main_result_instance_height_and_bounded_denominators F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (tower_bounded_by_base_polynomial_evaluation_and_height.1 (q.trans (map_zero _).symm)), a2, a3, a_le_t_minus_invR_times_J_with_Q, fun O o => ⟨ackermann_bound_by_A O o, iterate_ack_four_le_ack_six O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (A_iterate_increasing _ hm _ _ _)) bi.1, word_map_in_power p1 d1 v1 cd hm m1 hr hi, h⟩
end transcendence_main_conjectures.iterated_bound_algebraicity.V
