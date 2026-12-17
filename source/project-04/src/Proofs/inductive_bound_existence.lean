import Proofs.transcendence_conditions
import Proofs.transcendence_basis_module_bounds
import Proofs.transcendence_degree_bound
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.inductive_bound_existence
open derivation_approximation_framework
section
open IntermediateField Submodule Set Filter Module MvPowerSeries derivation_approximation_framework.transcendence_basis_module_bounds
def inductive_hypothesis_statement_inductive_bound_existence (n₀ c : ℕ) : Prop := uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → ∀ n ≤ n₀, Algebra.trdeg k K = (n : ℕ) → ∀ (U B : Submodule k K) b i, U.FG → B.FG → B ≠ ⊥ → quotients_generate_top k (B : Set K) →
  0 < b → 0 < i → b ^ n < finrank k U → ∃ F : IntermediateField k K, F ≠ ⊥ ∧ algebraic_elements_in_bottom F K ∧ ∃ j > 0, ∃ N, Box k F (((U ^ i * B) ^ j :) : Set K) N ∧ b * i * j ≤ c * N
theorem bounded_function_finset (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) (main_result_instance_submodule_growth_bound : derivation_approximation_framework.submodule_growth_bound_derivation_approximation_framework) (instance_filtered_submodule_leading_term_transcendence : derivation_approximation_framework.spectral_character_approximation) (ord : derivation_approximation_framework.order_growth_and_power_condition) (distance_p1X_2L : derivation_approximation_framework.order_to_intermediate_field) (power_series_ideal_generation_graded_ideal_power_series_valuation_closure : derivation_approximation_framework.power_series_ideal_generation_derivation_approximation_framework) (cn : derivation_approximation_framework.cardinality_inequality_powers) (n₀ : ℕ) : inductive_hypothesis_statement_inductive_bound_existence n₀ (2 ^ n₀ * (3 * n₀ * (2 * bounding_sequence n₀))) := by
  intro k K _ _ _ _ f property_transfer_to_module n hn specialized_dimension U B b i fU spec_inclusion_to_invertible_subalgebra exponential_growth_bounds_4 block_count_with_ceil index_three i0 hb
  obtain ⟨n', t, ht, e⟩ := transcendence_basis_exists_transcendence_basis_module_bounds f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans specialized_dimension)
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k K f _ t D hD).1
  obtain ⟨s, ms, s0, valuation_scalar_bound⟩ := (ord k K property_transfer_to_module _ t D τ U ty fU).1 b hb
  obtain ⟨β, atom_beta_pair, h_beta_3⟩ := B.exists_mem_ne_zero_of_ne_bot exponential_growth_bounds_4
  have base_u_squared : U ^ i ≠ ⊥ := pow_ne_zero i fun z : U = ⊥ => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  have h_product_ne_bot : U ^ i * B ≠ ⊥ := mul_ne_zero base_u_squared exponential_growth_bounds_4
  have perm_invariant_family_pointwise := (fU.pow i).mul spec_inclusion_to_invertible_subalgebra
  obtain ⟨j, ring_int_embedding, a, ha, cp, hs⟩ := (ord k K property_transfer_to_module _ t D τ _ ty perm_invariant_family_pointwise).2.2 (b * i) (Nat.mul_pos index_three i0) (2 ^ n') (by positivity) ⟨s ^ i * C β, power_series_product_module (power_series_power_module ms i) (single_element_in_module atom_beta_pair),
    mul_ne_zero (pow_ne_zero i s0) fun z => h_beta_3 (by simpa using congrArg constantCoeff z), by
      refine le_trans ?_ (((le_order_pow i).trans le_self_add).trans le_order_mul)
      rw [Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
      exact nsmul_le_nsmul_right valuation_scalar_bound i⟩
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.mul_pos index_three i0) ring_int_embedding).trans_le ha)
  obtain ⟨F, h_finite_place_log, monomial_basis_function, hF⟩ := distance_p1X_2L k K property_transfer_to_module _ t D τ _ ty (perm_invariant_family_pointwise.pow j) a a0 hs
  have main_upper_bound_expression : field_extension_finitely_generated k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.algebraic_independence_finite_generation.fg_subfield_inheritance le_top f))
  obtain ⟨q, t', ht', e'⟩ := transcendence_basis_exists_transcendence_basis_module_bounds main_upper_bound_expression
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_finite_place_log (bot_unique fun x m => property_transfer_to_module x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (lifted_char_poly_eval k F main_upper_bound_expression _ t' ht').1
  obtain ⟨τ', ty'⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k F main_upper_bound_expression _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n₀ := ((trdeg_add_eq k F).trans specialized_dimension).le.trans (Nat.cast_le.2 hn)
  obtain ⟨j', p', N, bounded_function_finset, l⟩ := low main_result_instance_submodule_growth_bound instance_filtered_submodule_leading_term_transcendence power_series_ideal_generation_graded_ideal_power_series_valuation_closure cn f property_transfer_to_module ty' hn (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (perm_invariant_family_pointwise.pow j) (pow_ne_zero j h_product_ne_bot)
    (valuation_power_mul_transcendence_basis_module_bounds h_product_ne_bot (valuation_product_mul base_u_squared block_count_with_ceil) ring_int_embedding) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_finite_place_log, monomial_basis_function, j * j', Nat.mul_pos ring_int_embedding p', N, by rwa [pow_mul], ?_⟩
  calc b * i * (j * j') = b * i * j * j' := by ring
    _ ≤ 2 ^ n' * a * j' := Nat.mul_le_mul_right _ ha
    _ = 2 ^ n' * (a * j') := by ring
    _ ≤ 2 ^ n₀ * (3 * n₀ * (2 * bounding_sequence n₀) * N) := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hn) l
    _ = _ := by ring
end
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set Filter Module derivation_approximation_framework.transcendence_degree_bounds
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem intermediate_field_existence_inductive_bound_existence (valuation_membership_combination : derivation_approximation_framework.box_closure_properties) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) {n c : ℕ} (hc : inductive_hypothesis_statement_inductive_bound_existence n c) : ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), tangent_space_structure z D → transcendence_basis_derivation_property k K → algebraic_elements_in_bottom F K → ∀ d μ : ℕ, d ≤ n →
    Algebra.trdeg F K = d → box_existence_condition F D μ → growth_condition_transcendence_degree_bounds_6 F D d μ →
      ∃ E : IntermediateField F K, algebraic_elements_in_bottom E K ∧ (∃ d' < d, Algebra.trdeg E K = (d' : ℕ)) ∧ box_existence_condition E D (μ + (μ + 1) * c) := by
  rintro k F K σ _ _ _ _ _ _ _ _ _ _ z D f gt g d μ descend_2 e ⟨w, kronecker_delta_index, N, valuation_bound_submodule, h_integrability, B⟩ ⟨m, b, index_three, reduction_maps_element_into_image, L⟩
  have := char_zero_extension k F
  have R := main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg σ z D f
  obtain ⟨i, i0, ne, ge⟩ := (R 0).2.2.2.2.2 gt
  have fg : ∀ m, (span F (cubic_rational_function_identity D m : Set K)).FG := fun m => by
    obtain ⟨S, h⟩ := (R m).1
    exact ⟨S, by rw [← h, span_span_of_tower]⟩
  obtain ⟨E, schwarz_lemma_monotonicity, eval_permuted_u_factorization, j, ring_int_embedding, M, B', l⟩ := hc F K (field_extension_finitely_generated.top F f.fg) g d descend_2 e _ _ b i (fg m) (fg i)
    (fun h => ne (eq_bot_iff.2 fun x hx => (span_eq_bot.1 h x hx :))) (property_preserved_under_enlargement ge subset_span) index_three i0 L
  have M0 : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.mul_pos (Nat.mul_pos index_three i0) ring_int_embedding
    omega)
  refine ⟨E, eval_permuted_u_factorization, drop g E schwarz_lemma_monotonicity e, M * w + N * (j * (i * m + i)), by positivity, M * N, by positivity, ?_, ?_⟩
  · have a : m + 1 ≤ (μ + 1) * b := by nlinarith
    calc _ = M * w + N * (i * j * (m + 1)) := by ring
      _ ≤ M * (μ * N) + N * (i * j * ((μ + 1) * b)) := by gcongr
      _ = M * (μ * N) + N * ((μ + 1) * (b * i * j)) := by ring
      _ ≤ M * (μ * N) + N * ((μ + 1) * (c * M)) := by gcongr
      _ = _ := by ring
  · have p := ((valuation_membership_combination k F K (cubic_rational_function_identity D w) N).2 B).1 M (M * N) le_rfl
    have q := ((valuation_membership_combination F E K _ M).2 B').1 N (M * N) (mul_comm _ _).le
    have r := ((valuation_membership_combination k F K (cubic_rational_function_identity D (M * w)) (M * N)).2 (box_superset p (filtered_set_power_bound _ _))).2.2 E (cubic_rational_function_identity D (N * (j * (i * m + i))))
      (box_superset q (submodule_power_span_bound (submodule_power_span_bound ((mul_le_mul' (submodule_power_span_bound le_rfl i) le_rfl).trans (span_product_submodule_bound _ _)) j) N))
    exact box_superset r ((R _).2.1 _)
theorem iterated_bound_existence_inductive_bound_existence (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (valuation_membership_combination : derivation_approximation_framework.box_closure_properties) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) (tow : derivation_approximation_framework.degree_growth_bound_property) {n m c a : ℕ} (hc : inductive_hypothesis_statement_inductive_bound_existence n c) (ha : a = 1 + 2 * c) (m0 : 0 < m) (h : ∀ d < n, H d m) (s : ℕ) :
    ∀ (k F K σ : Type) [Field k] [CharZero k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k F K] [Algebra dual_algebraic_closure_Q k] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K), field_extension_finitely_generated dual_algebraic_closure_Q k → tangent_space_structure z D → algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K →
    algebraic_elements_in_bottom F K → ∀ d < s, d ≤ n → Algebra.trdeg F K = (d : ℕ) → ∀ μ > 0, box_existence_condition F D μ → growth_condition_transcendence_degree_bounds_6 F D d μ →
      ∃ l > 0, l ≤ (2 * a + 2 + ((2 * a + 2) * m * n + 1 + a)) ^ s * μ ∧ growth_parameters k K l := by
  induction s with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d p => absurd p d.not_lt_zero
  | succ s hC =>
    intro k F K σ _ _ _ _ _ _ _ _ _ _ _ z D q f epsilon_choice_satisfies_compatible gt g d combine_tori descend_2 e μ mu_is_nonzero B L
    obtain ⟨E, eval_permuted_u_factorization, ⟨d', generator_difference, e'⟩, B'⟩ := intermediate_field_existence_inductive_bound_existence valuation_membership_combination main_result_assembly_valuation_subring_algebra_extension_invariance hc k F K σ z D f gt g d μ descend_2 e B L
    haveI : IsScalarTower k E K := .of_algebraMap_eq fun _ => rfl
    replace B' : box_existence_condition E D (a * μ) := B'.mono (by subst ha; nlinarith)
    have p : 2 * (a * μ) + 2 ≤ (2 * a + 2) * μ := by nlinarith
    rcases transcendence_degree_bound_disjunction sub valuation_membership_combination tow q f epsilon_choice_satisfies_compatible gt eval_permuted_u_factorization m0 (h d' (by omega)) e' B' with r | r
    · exact ⟨_, by positivity, p.trans (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_self_pow s.succ_ne_zero _))), r⟩
    · obtain ⟨l, le_E_j, t, r⟩ := hC k E K σ z D q f epsilon_choice_satisfies_compatible gt eval_permuted_u_factorization d' (by omega) (by omega) e' (((2 * a + 2) * m * n + 1 + a) * μ) (by positivity)
        (B'.mono (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) (r.mono (by
          have : d' ≤ n := by omega
          have y : 1 ≤ μ + a * μ := lt_of_lt_of_le mu_is_nonzero (Nat.le_add_right _ _)
          exact (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right m p) this) y).trans_eq (by ring)))
      exact ⟨l, le_E_j, t.trans (by rw [← mul_assoc, Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))), r⟩
theorem card_le_pow_self (cp : derivation_frame_existence.algebraic_independence_bounding.closure_under_arithmetic) : ∃ a : ℕ → ℕ, Primrec a ∧ ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * transcendence_basis_module_bounds.bounding_sequence n))) := by
  have ad := fun f g a b => ((cp f g).1 a b).1
  have mu := fun f g a b => ((cp f g).1 a b).2.1
  have power_2 := fun f g a b => ((cp f g).1 a b).2.2.1
  have k : Primrec transcendence_basis_module_bounds.bounding_sequence := mu _ _ (mu _ _ ((cp id id).1 .id .id).2.2.2 (mu _ _ (.const 2) (power_2 _ _ (.const 3) .id)))
    (power_2 _ _ (ad _ _ (mu _ _ (mu _ _ (.const 2) (power_2 _ _ (.const 2) .id)) (.const 3)) (.const 1)) .id)
  exact ⟨_, ad _ _ (.const 1) (mu _ _ (.const 2) (mu _ _ (power_2 _ _ (.const 2) .id) (mu _ _ (mu _ _ (.const 3) .id) (mu _ _ (.const 2) k)))), fun _ => rfl⟩
theorem main_result_inductive_bound_existence (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) (main_result_instance_submodule_growth_bound : derivation_approximation_framework.submodule_growth_bound_derivation_approximation_framework) (instance_filtered_submodule_leading_term_transcendence : derivation_approximation_framework.spectral_character_approximation) (ord : derivation_approximation_framework.order_growth_and_power_condition) (distance_p1X_2L : derivation_approximation_framework.order_to_intermediate_field) (power_series_ideal_generation_graded_ideal_power_series_valuation_closure : derivation_approximation_framework.power_series_ideal_generation_derivation_approximation_framework) (cn : derivation_approximation_framework.cardinality_inequality_powers) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (valuation_membership_combination : derivation_approximation_framework.box_closure_properties) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def)
    (tow : derivation_approximation_framework.degree_growth_bound_property) (cp : derivation_frame_existence.algebraic_independence_bounding.closure_under_arithmetic) : transcendence_main_conjectures.computable_bound_property_derivation_kernel_properties := by
  obtain ⟨a, pa, ha⟩ := card_le_pow_self cp
  have q : Primrec fun p : ℕ × ℕ => a p.1 := pa.comp .fst
  have x : Primrec fun p : ℕ × ℕ => 2 * a p.1 + 2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) q) (.const 2)
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.nat_add.comp x (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp x .snd) .fst)) q)) (Primrec.succ.comp .fst)).to_comp, ?_⟩
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ mod_p_ring_hom g gt cd μ mu_is_nonzero w b index_three l r
  obtain ⟨i, i0, ne, -⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D f 0).2.2.2.2.2 gt
  exact iterated_bound_existence_inductive_bound_existence sub valuation_membership_combination main_result_assembly_valuation_subring_algebra_extension_invariance tow (bounded_function_finset lifted_char_poly_eval binomial_matrix_filtration_bounds_and_binomial_weights main_result_instance_submodule_growth_bound instance_filtered_submodule_leading_term_transcendence ord distance_p1X_2L power_series_ideal_generation_graded_ideal_power_series_valuation_closure cn n) (ha n) m0 h (n + 1) k k K σ z D mod_p_ring_hom f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ mu_is_nonzero ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ mu_is_nonzero, (valuation_membership_combination k k K _ i).1 ne⟩
    ⟨w, b, index_three, l, by rwa [rank_in_subset, span_eq]⟩
end transcendence_main_conjectures.inductive_bound_existence
