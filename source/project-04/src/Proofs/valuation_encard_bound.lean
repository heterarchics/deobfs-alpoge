import Proofs.valuation_covering_conditions
import Proofs.valuation_span_transcendence
import Proofs.derivation_valuation_est
set_option autoImplicit false

namespace transcendence_main_conjectures.inductive_bound_existence.W
open IntermediateField Set derivation_approximation_framework valuation_span_transcendence
open transcendence_main_conjectures.W (ratio_shift_condition bounded_by_m)
open reduction_valuation_roth (Over value_group_of_family)
open Fintype (card)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)

theorem bounded_degree_main_bound (iterate_eval : transcendence_main_conjectures.W.valuation_encard_bound) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (fix : transcendence_main_conjectures.W.algebraicity_criterion) (s e B C : ℕ)
    (tb : (fun s B : ℕ => for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → root_coefficient_relations k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ derivation_approximation_framework.span_of_images k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, pivot_condition k x σ O b → O.valuation φ * value_group_of_family O (U j) ^ J ≤ value_group_of_family O (U i) ^ J * ht x O ^ g) (B + s) C)
    (norm_tuple : (fun s e : ℕ => transcendence_main_conjectures.W.universal_property_predicate s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, ratio_shift_condition k x O b J → uniform_random_variable O π → atom_collection D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, full_diophantine_data D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * wronskian_det_derivation_valuation_bounds_6 D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => transcendence_main_conjectures.W.universal_property_predicate s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, derivation_approximation_framework.span_of_images k U = pred_intersection D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ derivation_approximation_framework.span_of_images k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : transcendence_main_conjectures.W.universal_property_predicate s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval cl filtered_submodule_divisor_conditions_and_filtered_submodules ne M hM x l u x1 top joint_filter rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics
  have gl_int_to_matrix_R := norm_tuple k K fg σ z D teichmuller_rep_eval cl filtered_submodule_divisor_conditions_and_filtered_submodules ne M hM x l u x1 top joint_filter rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics
  have fx := fix s k K fg σ z D teichmuller_rep_eval cl filtered_submodule_divisor_conditions_and_filtered_submodules ne M hM x l u x1 top joint_filter rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics
  beta_reduce at gl_int_to_matrix_R fx ⊢
  have poincare_series_poincare_series_automorphic_2 := (transcendence_basis_card_le_generating_set teichmuller_rep_eval.tb top).trans hM
  have r' : ∀ t, s ≤ t → root_coefficient_relations k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → nontrivial_span D t x := fun t h m a => (fin_function_fin_equiv_combinatorics m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (height_one_le_derivation_approximation_framework x O) h)⟩
  have em := emb k K fg σ z D teichmuller_rep_eval cl filtered_submodule_divisor_conditions_and_filtered_submodules ne M (hM.trans le_self_add) x l u x1 top joint_filter (r' _ le_self_add)
    ⟨algebraic_dependence_scaling_algebraic_dependence_bounds.1, algebraic_dependence_scaling_algebraic_dependence_bounds.2.1, algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1, fun b h => (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl filtered_submodule_divisor_conditions_and_filtered_submodules M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ combined_map_first_component U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => derivation_as_linear_end (iterate_eval k K fg σ z D teichmuller_rep_eval _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := pigeonhole_indistinguishable_embedding (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) poincare_series_poincare_series_automorphic_2)) (Nat.mul_le_mul_right _ poincare_series_poincare_series_automorphic_2))
    fun i q => ge_pow_two D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ derivation_approximation_framework.span_of_images k x ^ (B + s) := fun i => ⟨fun q => by
    obtain ⟨g, degree_bound_s, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine degree_bound_s ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (pred_intersection_iff.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (combined_map_first_component i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact power_2 x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨i, j, nat_log_eval, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace nat_log_eval := f.strictMono nat_log_eval
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf nat_log_eval hg
  obtain ⟨φ, phi_is_nonzero, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (gl_int_to_matrix_R (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, poly_f, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨index_three, monomial_X_mul_ball_containment, t, o, d, -⟩ := pd
    obtain ⟨height_data_distance, -, -, up, -⟩ := valuation_extension_property_instance k K fg σ O t o d
    have a' := fun m g γ => (height_function_diameter_properties_from_analyticity k K fg σ z D teichmuller_rep_eval O height_data_distance).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have subtype_base_element := (valuation_extension_property_instance k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' subtype_base_element
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, monomial_X_mul_ball_containment a⟩, div_mul_cancel₀ _ index_three⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (ht_monotone_in_diameter (by simpa only [e1, map_one] using hx a₀) hx) (valuation_le_height x O b)
    have hu := (a' _ _ _).1 (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 O height_data_distance)
    beta_reduce at hu
    have kronecker_delta_index : wronskian_det_derivation_valuation_bounds_6 D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow algebraic_dependence_scaling_algebraic_dependence_bounds.1.ne', mul_zero] at hu
      exact algebraic_dependence_scaling_algebraic_dependence_bounds.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := pair_satisfies (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un subtype_base_element
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (wronskian_det_derivation_valuation_bounds_6 D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (pred_intersection_iff.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O height_data_distance)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (bound_span (p := ψ j) (U := U j) height_data_distance.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuation_le_sup_weight O _ _)) ((hU j).ge (pred_intersection_iff.2 g1)))⟩ fun ρ p => by
      rcases go with eval_shifted | ⟨sub, o', generator_difference⟩
      · exact absurd (p.trans_eq (poly_f eval_shifted)) ρ.not_lt_zero
      · choose J' left_kernel_of_one_minus_eps using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show transcendence_basis_special_element k O (x ∘ J') o' from (funext left_kernel_of_one_minus_eps : x ∘ J' = _) ▸ generator_difference)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact nested_eliminate index_three kronecker_delta_index (mul_ne_zero (combined_map_first_component i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact monomial_X_mul_ball_containment a₀) (monomial_X_mul_ball_containment a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero phi_is_nonzero (pow_ne_zero (l * (g + 1)) (div_ne_zero (combined_map_first_component j) (combined_map_first_component i)))) (pow_ne_zero ((δ + 1) * (g + 1)) algebraic_dependence_scaling_algebraic_dependence_bounds.2.1)
  exact teichmuller_rep_eval.tb.1.transcendental ne.some (algebraic_identity_TEPQ top x1 h0 al _)

theorem combined_construction (tb : transcendence_main_conjectures.W.vector_dominance_inequality) (norm_tuple : transcendence_main_conjectures.W.valuation_ideal_bound) (emb : transcendence_main_conjectures.W.module_generation_property_ackermann_growth_bounds_2) (fix : transcendence_main_conjectures.W.algebraicity_criterion) (iterate_eval : transcendence_main_conjectures.W.valuation_encard_bound) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.W.parametric_bounded_length := by
  obtain ⟨c_k_in_T, prime_ideal, tb⟩ := tb
  obtain ⟨cG, section_map_morphism_pullback, norm_tuple⟩ := norm_tuple
  obtain ⟨pi_form_sum, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => bounded_degree_main_bound iterate_eval height_function_diameter_properties_from_analyticity valuation_extension_property_instance fix s _ _ _ (tb _) (norm_tuple s) (emb _) rfl⟩
  have e : bounded_by_m 7 10000 s (cG s) := bounded_by_m.mono (section_map_morphism_pullback s)
  have a : bounded_by_m 7 10010 s (s + 4 * s * cG s) := .add .le_of_le_R (.mul (.mul .le_of_le_default .le_of_le_R) e.mono)
  have b : bounded_by_m 7 20020 s (pi_form_sum (s + 4 * s * cG s) + s) := .add (bounded_by_m.ack_le_add_iter (pE _) a).mono .le_of_le_R
  have c : bounded_by_m 7 100020020 s (c_k_in_T (pi_form_sum (s + 4 * s * cG s) + s)) := (bounded_by_m.ack_le_add_iter (prime_ideal _) b).mono
  have n : bounded_by_m 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .le_of_le_default (.mul (.pow .le_of_le_R .le_of_le_R) (.mul .le_of_le_R (.mul .le_of_le_R (.mul e.mono (.step_succ (.mul .le_of_le_default .le_of_le_R))))))
  exact bounded_by_m.mono (j := 100020030) (.add (.step_succ (.mul n.mono c.mono)) (.mul .le_of_le_default e.mono))

end transcendence_main_conjectures.inductive_bound_existence.W
