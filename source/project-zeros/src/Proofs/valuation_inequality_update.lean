module

public import Proofs.diophantine_approximation_stability
public import Proofs.empty_module_18
public import Proofs.sieve_transcendence_existence
public import Proofs.frobenius_embedding_identities
public import Proofs.bounded_shift_congruence
public import Proofs.diophantine_approximation_data
public import Proofs.galois_field_decomposition
public import Proofs.power_decay_existence
public import Proofs.indexed_set_disjointness
public import Proofs.spectral_approximation_bounds_2
public import Proofs.frobenius_approximation_bound
public import Proofs.index_cast_independence
public import Proofs.equidistribution_estimate_2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_inequality_with_update (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → quotient_valid_sections L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, product_finite_type → vec_mod_q E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r₁ F → E.bounded_increment_path m r₂ F' → E.distinct_indexed_pairs (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.good_norm_condition m (r₁ + r₂) Q →
      E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 2) → E.good_norm_condition m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, is_admissible_packing E.w E.sc m (q z)) → E.family_independence X → j₁ < E.alg_closure_zmod_p_unitary_approximation_setup → j₂ < E.alg_closure_zmod_p_unitary_approximation_setup →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    inner_product_form (E.S.residual_map (E.product_construction_diophantine_approximation_main_10 (fun z => E.mk_word (F' (t z).2)) q (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => (1 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o)))) (E.S.field_access (X x)) ≤ automorphism_family_weight m (E.mk_word (F' j)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, hC⟩ := index_cast_equidistribution.main_equidistribution_estimate_index_cast_equidistribution (L := L) κ k
  obtain ⟨c₂, main_result_ref⟩ := power_decay_existence (L := L) hH k'
  obtain ⟨c₃, hN⟩ := main_estimate_2 (L := L) hH κ 0
  obtain ⟨c₄, hA⟩ := approximation_extension_fiber_decomposition.good_norm_gives_coverage (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hι hm1 witt_map_eq hmn hr hch h_second_component_11 hypotheses_imply_all_satisfying hxy htx h_bound_104 hle hQ
    hS hS2 alg_dep_matroid_closure q_pair hqz hadm left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono ((le_max_left _ _).trans (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono ((le_max_right _ _).trans (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_e4_ne_zero : E.valid_encoding_structure_conditional_midpoint_protocol c₄ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have h_descent_approx := (hN E w_unipotent m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hι hm1 witt_map_eq hmn hr hch h_second_component_11 hypotheses_imply_all_satisfying hxy htx h_bound_104 hle hQ
    hS hS2 alg_dep_matroid_closure q_pair hqz hadm left_kernel_of_one_minus_eps hj₁ hj₂ hFi h_scaled_product_cont existence_of_differentiable_determinant_function).2.2.2.2.1
  obtain ⟨e, rfl⟩ := hQ
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hyx : y ≠ x := hxy.symm
  have hP : 1 < E.P := by
    have := E.lower_bound_on_M
    show 1 < (E.p.1.P : ℕ)
    omega
  have hasFDeriv_re_of_hasDerivAt : r₁ + r₂ ≤ e := by
    by_contra hc
    push_neg at hc
    have h1 : E.P ^ e < E.P ^ (r₁ + r₂) := Nat.pow_lt_pow_right hP hc
    have h2 : E.P ^ (r₁ + r₂) ≤ E.P ^ (r₁ + r₂) * E.Υ ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)
    exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans hS.2.1))
  have hchain : ∀ l, l ≤ r₂ → E.filtration_data_field_galois_approximation m l (F' l) := fun l hl =>
    ⟨F', ⟨h_second_component_11.1, fun i' hi' => h_second_component_11.2.1 i' (by omega), fun i' hi' => h_second_component_11.2.2 i' (by omega)⟩, rfl⟩
  have chi_exists : ∀ l, l ≤ r₂ → E.closeness_condition m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.mk_word (F' l)) := fun l hl =>
    closeness_condition.mono le_rfl (by omega) le_rfl (main_result_ref E h_prob_indep_bound_5 m l (F' l) hm1 witt_map_eq hmn
      ((Nat.cast_le.2 (by omega : l ≤ r₁ + r₂)).trans hr) (hchain l hl))
  have h_good_regime : ∀ l, l ≤ r₂ → ∀ n, is_admissible_packing E.w E.sc m n → E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' l)) n := fun l hl n hn =>
    ⟨hm1, hmn, witt_map_eq, indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E (hchain l hl), hn⟩
  have hj1 : j + 1 ≤ r₂ := by
    have := (hle x).2
    rw [htx] at this
    exact this
  have hAx : is_admissible_packing E.w E.sc m (E.P ^ e * E.Υ ^ 2) := by
    rw [← q_pair]
    exact hadm x
  have is_integral_y : is_admissible_packing E.w E.sc m (E.P ^ e) := by
    rw [← hqz y hyx]
    exact hadm y
  have homogeneous_ideal_mem : is_admissible_packing E.w E.sc m (E.P ^ e * E.Υ ^ 4) := hA E h_e4_ne_zero m (r₁ + r₂) _ hm1 witt_map_eq hmn hr alg_dep_matroid_closure
  have h_main_hypothesis_2 : ∀ z, E.parameter_size_constraints_complexity_degree_bounds m (E.mk_word (F' (t z).2)) (q z) := fun z => h_good_regime _ (hle z).2 _ (hadm z)
  have key := index_cast_equidistribution.height_decomposition_two_indices E hxy (fun z => E.mk_word (F' (t z).2)) m q X
    (Function.update X x (E.w.elementary_row_map 1 (X x) fun o => (1 : 𝓞 L) * E.w.twisted_module_map 1 (X y) o)) q_pair hqz left_kernel_of_one_minus_eps h_main_hypothesis_2
    (by
      rw [Function.update_self]
      exact index_cast_equidistribution.bilinear_via_tensor_identity E (X x) (X y))
    (fun z hz => Function.update_of_ne hz _ _)
  rw [key, index_cast_equidistribution.section_respects_index_cast E q_pair (X x)]
  rw [index_cast_equidistribution.section_respects_index_cast E q_pair (X x)] at h_descent_approx
  have hax : (t x).2 = j + 1 := by rw [htx]
  have hay : (t y).2 = j := by rw [h_bound_104]
  simp only [hax, hay]
  have hs : ∀ τ₀ k₀ μ, E.mk_word (F' j) τ₀ k₀ μ ≤ E.mk_word (F' (j + 1)) τ₀ k₀ μ := fun τ₀ k₀ μ =>
    index_cast_equidistribution.ultraproduct_monotone E (fun τ₁ j₃ => by
      rw [h_scaled_product_cont]
      by_cases h1 : τ₁ = τ'
      · subst h1
        simp only [Function.update_self, Function.update_apply]
        split_ifs with h2 <;> (try subst h2) <;> omega
      · rw [Function.update_of_ne h1]) τ₀ k₀ μ
  have hfin := hC E h_approx_condition m (r₁ + r₂) e (E.mk_word (F' j)) (E.mk_word (F' (j + 1))) (fun z => E.mk_word (F' (t z.1).2))
    (index_cast_equidistribution.cast_family_by_index_equality q_pair (X x)) (index_cast_equidistribution.cast_family_by_index_equality (hqz y hxy.symm) (X y))
    (fun z => index_cast_equidistribution.cast_family_by_index_equality (hqz z.1 z.2.1) (X z.1))
    (le_trans (Nat.cast_le.2 (Fintype.card_le_of_injective _ Subtype.val_injective)) hι) hr hasFDeriv_re_of_hasDerivAt hs
    (h_good_regime j (by omega) _ is_integral_y) (h_good_regime j (by omega) _ hAx) (h_good_regime (j + 1) hj1 _ hAx) (h_good_regime (j + 1) hj1 _ homogeneous_ideal_mem)
    (fun z => h_good_regime _ (hle z.1).2 _ (by
      rw [← hqz z.1 z.2.1]
      exact hadm z.1))
    (chi_exists j (by omega)) (chi_exists (j + 1) hj1) (fun z => chi_exists _ (hle z.1).2) hS alg_dep_matroid_closure
    (index_cast_equidistribution.split_preserves_property E hxy q X q_pair hqz left_kernel_of_one_minus_eps) h_descent_approx
  convert hfin using 5

end spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds

end
