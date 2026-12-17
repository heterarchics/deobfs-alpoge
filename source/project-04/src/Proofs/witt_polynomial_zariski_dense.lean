import Proofs.bounded_degree_implications
import Proofs.interpolation_degree_bounds
import Proofs.adjoin_transfer_zariski_dense
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.zariski_dense_adjoin.Y
open MvPolynomial Set transcendence_main_conjectures.W transcendence_main_conjectures.Y transcendence_main_conjectures.valuation_approximation_interpolation.W
open effective_complexity_bounds (monomial_product_eval_multilinear_expansion_and_weighted_bounds U)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem scaled_witt_polynomial_bounded_by_power (s : ℕ) : bounded_by_m 20 6 s (S_bound s) :=
  have m : bounded_by_m 20 2 s ((s + 1) ^ s) := .pow (.step_succ .le_of_le_R) .le_of_le_R
  show bounded_by_m 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .step_succ (.add (.add (.mul m m) (.mul .le_of_le_R .le_of_le_R)) .le_of_le_R)
theorem multidegree_induction (z x : ℕ) : (U 30 ∘ fun n => U 9 (iterated_ack 19 (100 ^ 4) (n + z))) x ≤ iterated_ack 19 (101 ^ 4) (x + z) := by
  have a : bounded_by_m 19 (100 ^ 4) (x + z) (iterated_ack 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (bounded_by_m.ack_le_add_iter (U_bound_by 30 _) (bounded_by_m.ack_le_add_iter (U_bound_by 9 _) a)).mono
theorem Zariski_dense_covering_assembly (implies_Y : transcendence_main_conjectures.Y.approximation_by_bounded_points) (final_assembly_of_transcendence_height_properties : transcendence_main_conjectures.Y.prop_transfer_solution_existence) (span_power_is_aeval_image : transcendence_main_conjectures.Y.prop_rational_vanishing_polynomial) (sigma_tendsto_at_top : effective_complexity_bounds.height_reduction_statement) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) : transcendence_main_conjectures.Y.prop_zariski_dense_covering := by
  intro monomial_weight wp
  obtain ⟨C₁, b₁, final_assembly_of_transcendence_height_properties⟩ := final_assembly_of_transcendence_height_properties monomial_weight
  obtain ⟨C₂, b₂, span_power_is_aeval_image⟩ := span_power_is_aeval_image monomial_weight wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, seq_q_param_toM, hg⟩ := transcendence_main_conjectures.degree_bound_algebraic_dependence.adjoin_trdeg_dependence T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (seq_q_param_toM i)⟩
  choose a am ha using fun i => multivariate_poly_coefficient_decomposition (d _ (seq_q_param_toM i)).1
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra dual_algebraic_closure_Q k := (IsAlgClosed.lift (R := ℚ) (S := dual_algebraic_closure_Q) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := sigma_tendsto_at_top dual_algebraic_closure_Q k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have two_pow_le_ack_three := Nat.le_mul_self ((s + 1) ^ s)
  have pow_four_le_two_pow := Nat.mul_le_mul_right s l
  have substitution_hom (i : Fin n) : monomial_product_eval_multilinear_expansion_and_weighted_bounds (S_bound s) (map (Int.castRingHom dual_algebraic_closure_Q) (teichm_ller_lift N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((interpolation_polynomial_degree_bound_valuation_approximation_and_interpolation i).trans (by unfold S_bound; omega)), fun m => by
      rw [coeff_map]
      exact effective_complexity_bounds.int_natAbs_lt_implies_valuation ((interpolation_polynomial_coeff_bound i m).trans_lt (by unfold S_bound; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ S_bound s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold S_bound
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra dual_algebraic_closure_Q E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom dual_algebraic_closure_Q) (teichm_ller_lift N s i)) = aeval x (g i) := by
    rw [ha i, phi_eq_card_pow_g]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (seq_q_param_toM _)).2 α
  have algebraic_extension_formally_etale (E : Type) [Field E] [Algebra k E] [Algebra dual_algebraic_closure_Q E] : zero_set_of_polynomials (range fun i : Fin n => map (Int.castRingHom dual_algebraic_closure_Q) (teichm_ller_lift N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, joint_filter, gp⟩ := implies_Y K _ (fun n => U 9 (iterated_ack 19 (100 ^ 4) (n + S_bound s))) (fun _ _ h => effective_complexity_bounds.U_monotone le_rfl (iterated_ack_monotone le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans iterated_ack_ge_self).trans (effective_complexity_bounds.U_lower_bound _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have prime_ideal : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom dual_algebraic_closure_Q) (teichm_ller_lift N s i), monomial_product_eval_multilinear_expansion_and_weighted_bounds (m + S_bound s) A := forall_mem_range.2 fun i => (substitution_hom i).mono (Nat.le_add_left _ _)
  replace joint_filter := joint_filter.mono (Nat.le_add_right m (S_bound s))
  obtain ⟨r, hr, P, analytic_shift, ⟨x, witt_index_inl, xz⟩, existence_nonzero_denominator⟩ := span_power_is_aeval_image (m + S_bound s) K _ N _ η (by omega) prime_ideal joint_filter (final_assembly_of_transcendence_height_properties (m + S_bound s) K _ N _ _ (by omega) prime_ideal η joint_filter
    (gp.prop_antitone_in_c (((b₁ _).trans (iterated_ack_monotone (by omega) (by norm_num) le_rfl)).trans (effective_complexity_bounds.U_lower_bound _ _)))
    ⟨e, (congrArg (derivation_approximation_framework.span_relation_weighted_sum_generators.valuation_dominance_condition_main_multivariable_approximation e) (algebraic_extension_formally_etale K)).mpr (span_2 sub to_function dom)⟩)
  have c₂ : bounded_by_m 19 (100 ^ 3) (m + S_bound s) (C₂ (m + S_bound s)) := b₂ _
  have c₁ : bounded_by_m 19 (100 ^ 3) (m + S_bound s) N := .le_of_le_R
  have c₀ : bounded_by_m 19 (100 ^ 3 + 1) (m + S_bound s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .le_of_le_R
  have c₃ : bounded_by_m 19 (100 ^ 4) (m + S_bound s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (bounded_by_m.step_succ (b := 1) (c₀.add (bounded_by_m.mul (hr.trans c₂) c₁))).mono
  have c₄ : bounded_by_m 19 (100 ^ 4) (m + S_bound s) (C₂ (m + S_bound s)) := c₂.mono
  have h_witness_29 : bounded_by_m 20 6 s (101 ^ 4) := .pow .le_of_le_default .le_of_le_default
  have c₆ : bounded_by_m 20 10 s (100 ^ 3) := .pow .le_of_le_default .le_of_le_default
  have c7_nonneg : bounded_by_m 20 (100 ^ 1) s (iterated_ack 19 (100 ^ 3) (m + S_bound s)) := (bound (scaled_witt_polynomial_bounded_by_power s) h_witness_29 c₆ (multidegree_induction _) (by omega) hm).mono
  exact (congrArg (prime_ideal_approximation _ _) (algebraic_extension_formally_etale k)).mp (combined_construction arbitrary_element_extension ht mem (fun A v => (prime_ideal A v).mono iterated_ack_ge_self) gp c₃ (analytic_shift.mono c₄) (analytic_shift.1.trans (c₂.trans c7_nonneg)) witt_index_inl xz existence_nonzero_denominator)
end transcendence_main_conjectures.zariski_dense_adjoin.Y
