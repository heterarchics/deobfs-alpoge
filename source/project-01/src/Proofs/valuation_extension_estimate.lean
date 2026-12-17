import Proofs.transcendence_conditions
import Proofs.valuation_span_transcendence
set_option autoImplicit false

namespace transcendence_main_conjectures.valuation_span_transcendence
open IntermediateField Set derivation_approximation_framework
open reduction_valuation_roth (Over value_group_of_family)
open Fintype (card)
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J (wronskian_2x2)

theorem valuation_bound_estimation (sum_measurable : transcendence_main_conjectures.automorphism_preserves_coefficients) (main_result_29 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (fix : transcendence_main_conjectures.unique_fixed_point_nearby) (s e B C : ℕ)
    (tb : (fun s B : ℕ => induction_scheme_height_bound_dynamical_systems fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → root_coefficient_relations k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ derivation_approximation_framework.card_product_bound_T k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, bounded_degree_representability k x σ O b → O.valuation φ * value_group_of_family O (U j) ^ J ≤ value_group_of_family O (U i) ^ J * ht x O ^ g) (B + s) C)
    (norm_tuple : (fun s e : ℕ => induction_on_setup s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, bounded_degree_representability k x σ O b → (valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → proper_analytic_action_data O π → atom_collection D (l * (2 * s + 1)) O π ∨
  ∃ g, full_data_transcendence_bounded_freeness D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (wronskian_2x2 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => induction_on_setup s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, derivation_approximation_framework.card_product_bound_T k U = pred_intersection D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ derivation_approximation_framework.card_product_bound_T k x ^ B) (s + 4 * s * e) B) :
    induction_on_setup s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D G_composition cl ne M hM x l u x1 top sum_is_type_fn rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics
  have block_map := norm_tuple k K fg σ z D G_composition cl ne M hM x l u x1 top sum_is_type_fn rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics
  have fx := fix s k K fg σ z D G_composition cl ne M hM x l u x1 top sum_is_type_fn rel algebraic_dependence_scaling_algebraic_dependence_bounds fin_function_fin_equiv_combinatorics
  beta_reduce at block_map fx ⊢
  have compact_support_fderiv_norm := (transcendence_basis_card_le_generating_set G_composition.tb top).trans hM
  have r' : ∀ t, s ≤ t → root_coefficient_relations k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → denominator_clearing_condition_def D t x := fun t h m a => (fin_function_fin_equiv_combinatorics m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (height_one_le_derivation_approximation_framework x O) h)⟩
  have em := emb k K fg σ z D G_composition cl ne M (hM.trans le_self_add) x l u x1 top sum_is_type_fn (r' _ le_self_add)
    ⟨algebraic_dependence_scaling_algebraic_dependence_bounds.1, algebraic_dependence_scaling_algebraic_dependence_bounds.2.1, algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1, fun b h => (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ combined_map_first_component U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, nat_log_eval, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
    obtain ⟨g, g_at_base, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine g_at_base ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (pred_intersection_iff.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (combined_map_first_component i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact power_sum_product_bound x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨φ, phi_is_nonzero, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, integer_valued_index_function⟩ := (sum_measurable k K fg σ z D G_composition _ x top cl x1 sum_is_type_fn).1 O b pd
    refine (block_map (j + 1) j.1.succ_pos (by omega) O b J π pd integer_valued_index_function un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨index_three, monotone_in_exponent_height_place_bounds_3, t, o, d, -⟩ := pd
    have height_data_distance := (valuation_extension_property_instance k K fg σ O t o d).1
    obtain ⟨kronecker_delta_index, a', -⟩ := main_result_29 k K fg σ z D G_composition O _ height_data_distance.2 integer_valued_index_function
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, monotone_in_exponent_height_place_bounds_3 a⟩, div_mul_cancel₀ _ index_three⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (ht_monotone_in_diameter (by simpa only [e1, map_one] using hx a₀) hx) (valuation_le_height x O b)
    have hu := (a' _ _ _).1 (algebraic_dependence_scaling_algebraic_dependence_bounds.2.2.1 O height_data_distance)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine arr_2 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) index_three kronecker_delta_index (combined_map_first_component i) (by rw [← e1]; exact monotone_in_exponent_height_place_bounds_3 a₀) (monotone_in_exponent_height_place_bounds_3 a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (bound_span (p := ψ j) (U := U j) height_data_distance.2 (fun a => ?_) ((hU j).ge (pred_intersection_iff.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (valuation_le_sup_weight O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (pred_intersection_iff.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O height_data_distance)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero phi_is_nonzero (pow_ne_zero (l * (g + 1)) (div_ne_zero (combined_map_first_component j) (combined_map_first_component i)))) (pow_ne_zero ((δ + 1) * (g + 1)) algebraic_dependence_scaling_algebraic_dependence_bounds.2.1)
  exact G_composition.tb.1.transcendental ne.some (adjoin_algebraic_of_algebraically_independent top x1 h0 al _)

theorem index_type_constructor (sum_measurable : transcendence_main_conjectures.automorphism_preserves_coefficients) (main_result_29 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (pair_eliminate : derivation_frame_existence.primcodable_structure.closure_under_arithmetic) : transcendence_main_conjectures.main_implication_chain_two_group_action_analytic_solution := by
  rintro ⟨c_k_in_T, prime_ideal, tb⟩ ⟨cG, section_map_morphism_pullback, norm_tuple⟩ ⟨pi_form_sum, pE, emb⟩ fix
  have ad := fun f g a b => ((pair_eliminate f g).2 a b).1
  have mu := fun f g a b => ((pair_eliminate f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (prime_ideal.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) section_map_morphism_pullback))) i0)) (.const 1)) (mu _ _ (.const 2) section_map_morphism_pullback), 
    fun s => valuation_bound_estimation sum_measurable main_result_29 valuation_extension_property_instance fix s _ _ _ (tb _) (norm_tuple s) (emb _)⟩

end transcendence_main_conjectures.valuation_span_transcendence
