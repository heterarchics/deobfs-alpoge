module
public import Proofs.valuation_approximation_basics
public import Proofs.fast_growing_iterate_bounds
public import Proofs.derivation_independence_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.main_implication_framework bounded_height_framework.V.main_implication_framework.aeval_ring_hom_localization bounded_height_framework.V.adelic_transcendence_setup derivation_logarithmic_matrix valuation_approximation.pair_nonvanishing_indexed_family
open bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.modular_action_structure (abs_or_padic_absolute_value abs_or_padic_apply valuation_nonneg_derivation_lift_properties)
open bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain.derivation_restrict_and_independence (sum_smul_deriv_apply algebraic_independence_from_derivations)

theorem lift_preserves_property_instance_approximation_derivation_extension : lift_preserves_property_i_approximation_derivation_extension := by
  intro dual ext lift uniform_valuation_bound_valuation_bound_construction G G' hL hS hC hE hV X g b J ξ D t hR h_in_support h_generic hξ ht ht' w
  classical
  obtain ⟨hAdd, h_intro_var_28, -, -, -, -, -, h_theta_transform, -⟩ := hS
  have hG : good_function_structure_probabilistic_independence_bounds G := hL.1
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, -, -, hgen⟩ := hR
  let E₀ : alg_indep_data_algebraic_independence_bounding := { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := log_height_upper_bound_height_bounds_and_monotonicity.indep }
  have hcard := log_height_upper_bound_height_bounds_and_monotonicity.card_le
  have hyg : Fintype.card (Fin X.m ⊕ Fin X.s) ≤ g := by omega
  have hsg : X.s ≤ g := by omega
  have tail_in_ball : IsTranscendenceBasis X.κ ξ :=
    (algebraic_independence_from_derivations X.κ h_in_support).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← X.basis.cardinalMk_eq_trdeg])
  have hbs : b ≤ X.s := by
    have h := ht.cardinalMk_le_trdeg
    rw [← X.basis.cardinalMk_eq_trdeg] at h
    simpa using h
  have is_match_at : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have h_pos_zero_two : ∀ {k k' : ℕ}, k ≤ k' → G^[k] g ≤ G^[k'] g := fun h => hG.iterate_monotone_in_exponent_height_bounds_transfer h le_rfl
  have hmono : ∀ {k k' : ℕ} {x : X.K}, k ≤ k' → bounded_dependence_with_constant (G^[k] g) X.y x → bounded_dependence_with_constant (G^[k'] g) X.y x :=
    fun h hx => approximation_monotone_in_degree_approximation_ring_operations (h_pos_zero_two h) hx
  have h_det_eq : ∀ {k : ℕ} {x : X.K}, k ≤ 99 → bounded_dependence_with_constant (G^[k] g) X.y x → x ∈ X.z.A :=
    fun hk hx => hgen _ (approximation_monotone_in_degree_approximation_ring_operations (hL.le le_rfl hk) hx)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ {k : ℕ}, 1 ≤ k → bounded_dependence_with_constant (G^[k] g) X.y 0 := fun hk =>
    succ_at_zero ((show 1 ≤ G^[1] g from (hG.frame_growth_lower_bound g).trans' (by omega)).trans (h_pos_zero_two hk))
  have hinv : ∀ {k : ℕ} {x : X.K}, bounded_dependence_with_constant (G^[k] g) X.y x → bounded_dependence_with_constant (G^[k + 1] g) X.y x⁻¹ := by
    intro k x hx
    have h := (hAdd E₀ _ x x hx hx).2.2.2.1
    rwa [is_match_at] at h
  have hmul : ∀ {k : ℕ} {x x' : X.K}, bounded_dependence_with_constant (G^[k] g) X.y x → bounded_dependence_with_constant (G^[k] g) X.y x' →
      bounded_dependence_with_constant (G^[k + 1] g) X.y (x * x') := by
    intro k x x' hx hx'
    have h := (hAdd E₀ _ x x' hx hx').2.1
    rwa [is_match_at] at h
  have log_height_division_bound : ∀ {k : ℕ} {x x' : X.K}, bounded_dependence_with_constant (G^[k] g) X.y x → bounded_dependence_with_constant (G^[k] g) X.y x' →
      bounded_dependence_with_constant (G^[k + 2] g) X.y (x / x') := by
    intro k x x' hx hx'
    rw [div_eq_mul_inv]
    exact hmul (hmono (Nat.le_succ k) hx) (hinv hx')
  have h_d_eq_eval : ∀ j i, bounded_dependence_with_constant (G^[1] g) X.y (D j (X.y i)) := by
    intro j i
    cases i with
    | inl k =>
      have hc : X.c (X.j k) ∈ X.κ := by
        rw [log_height_upper_bound_height_bounds_and_monotonicity.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      change bounded_dependence_with_constant _ _ (D j (X.c (X.j k)))
      rw [h_in_support.1 j _ hc]
      exact house_zero_eq_zero_house_function_and_theta_polynomials le_rfl
    | inr i => exact hmono (Nat.zero_le 1) (h_generic.2.2 j i)
  have rep_zero_witness : ∀ {k : ℕ} {x : X.K} (j : Fin X.s), 1 ≤ k → bounded_dependence_with_constant (G^[k] g) X.y x →
      bounded_dependence_with_constant (G^[k + 1] g) X.y (D j x) := by
    intro k x j hk hx
    have h := h_theta_transform E₀ (G^[k] g) (D j) x ⟨hyg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g), hyg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g),
      fun i => hmono hk (h_d_eq_eval j i)⟩ hx
    rwa [is_match_at] at h
  have det_ratio_eq : ∀ (u : Fin b → X.K) (B : Fin b → Fin X.s), (∀ k, bounded_dependence_with_constant (G^[1] g) X.y (u k)) →
      bounded_dependence_with_constant (G^[5] g) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) u) := by
    intro u B hu
    have h_p_divides : ∀ a i, bounded_dependence_with_constant (G^[4] g) X.y ((D ∘ B) a (u i) / u i) := fun a i =>
      log_height_division_bound (rep_zero_witness (B a) le_rfl (hu i)) (hmono (by norm_num) (hu i))
    have h := (h_intro_var_28 E₀ (G^[4] g) (Fin b)).2 (Matrix.of fun a i => (D ∘ B) a (u i) / u i)
      (by rw [Fintype.card_fin]; exact hbs.trans (hsg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 4 g))) fun a i => h_p_divides a i
    rwa [is_match_at] at h
  obtain ⟨h_level_bound, h_forall_q_2⟩ := hC E₀ (G^[1] g) (hyg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 1 g))
  have h_finite_2 : {f : X.K | f ∈ adjoin_with_base X.κ t ∧ f ≠ 0 ∧ bounded_dependence_with_constant (G^[1] g) X.y f}.Finite :=
    h_level_bound.subset fun f hf => hf.2.2
  let finite_place_set : Finset X.K := h_finite_2.toFinset
  have h_mem_iff : ∀ f, f ∈ finite_place_set ↔ f ∈ adjoin_with_base X.κ t ∧ f ≠ 0 ∧ bounded_dependence_with_constant (G^[1] g) X.y f := fun f =>
    h_finite_2.mem_toFinset
  have h_card_bound_26 : Fintype.card finite_place_set ≤ G^[2] g := by
    rw [Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ h_finite_2, ← is_match_at]
    exact (Set.ncard_le_ncard (fun f hf => hf.2.2) h_level_bound).trans h_forall_q_2
  have height_of_finite_family_nonneg : ∀ k, t k ≠ 0 := ht.ne_zero
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Fin b → Fin X.s, wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) t ≠ 0 := by
    obtain ⟨term_index_type, h_ball_subset, hBs⟩ :=
      exists_isTranscendenceBasis_superset (R := X.κ) (s := Set.range t) ht.to_subtype_range
    obtain ⟨h_dual_result, h_singleton_seq⟩ := dual X.K X.κ term_index_type Subtype.val hBs
    have h_diff_det_2 : ∀ k l, h_dual_result ⟨t k, h_ball_subset ⟨k, rfl⟩⟩ (t l) = if k = l then 1 else 0 := by
      intro k l
      have h := h_singleton_seq.2 ⟨t k, h_ball_subset ⟨k, rfl⟩⟩ ⟨t l, h_ball_subset ⟨l, rfl⟩⟩
      by_cases exists_compatible_beta : k = l
      · subst exists_compatible_beta
        simpa using h
      · have kernel_nonzero : (⟨t k, h_ball_subset ⟨k, rfl⟩⟩ : term_index_type) ≠ ⟨t l, h_ball_subset ⟨l, rfl⟩⟩ :=
          fun e => exists_compatible_beta (ht.injective (congrArg Subtype.val e))
        simpa [exists_compatible_beta, kernel_nonzero] using h
    have h := wronskian_determinant_expansion X.κ ext tail_in_ball h_in_support (L := X.K) (fun k => h_dual_result ⟨t k, h_ball_subset ⟨k, rfl⟩⟩)
      (fun k => h_singleton_seq.1 _) t
    have hdiag : (Matrix.of fun a i => h_dual_result ⟨t a, h_ball_subset ⟨a, rfl⟩⟩ (t i) / algebraMap X.K X.K (t i)) =
        Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      rw [Matrix.of_apply, h_diff_det_2, Matrix.diagonal_apply, Algebra.algebraMap_self, RingHom.id_apply]
      split_ifs with hai <;> simp [hai]
    rw [hdiag, Matrix.det_diagonal] at h
    obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (h ▸ Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (height_of_finite_family_nonneg i))
    exact ⟨B, fun h0 => hB (by rw [h0, map_zero, mul_zero])⟩
  have h_mem_adjoin : ∀ k, t k ∈ finite_place_set := fun k => (h_mem_iff _).2 ⟨(le_sup_right : _ ≤ adjoin_with_base X.κ t)
    (IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩), height_of_finite_family_nonneg k, hmono (Nat.zero_le 1) (ht' k)⟩
  have h_wronskian_mem : ∀ u : Fin b → X.K, (∀ k, u k ∈ finite_place_set) →
      wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) u ∈ X.z.A ∧ (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) u)⁻¹ ∈ X.z.A := fun u hu =>
    have h := det_ratio_eq u B₀ fun k => ((h_mem_iff _).1 (hu k)).2.2
    ⟨h_det_eq (by norm_num) h, h_det_eq (by norm_num) (hinv h)⟩
  let alg_hom_rename : (Fin b → finite_place_set) → ℚ := fun σ => X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) fun k => (σ k : X.K))
  have hj : alg_hom_rename ≠ 0 := by
    intro h
    exact val_ne_zero_2 X.z (h_wronskian_mem t h_mem_adjoin).1 (h_wronskian_mem t h_mem_adjoin).2 hB₀ (congrFun h fun k => ⟨t k, h_mem_adjoin k⟩)
  obtain ⟨σ, h_sigma_exists, hσ⟩ := uniform_valuation_bound_valuation_bound_construction ℚ finite_place_set (abs_or_padic_absolute_value w) b (fun f => X.z.val (f : X.K)) alg_hom_rename hj
  let h_pre : Fin b → X.K := fun k => (σ k : X.K)
  have h_val_bound_9 : ∀ k, h_pre k ∈ finite_place_set := fun k => (σ k).2
  have g_nonzero_tau : ∀ k, h_pre k ≠ 0 := fun k => ((h_mem_iff _).1 (h_val_bound_9 k)).2.1
  have h_update_col : ∀ a (f : finite_place_set), (fun k => (Function.update σ a f k : X.K)) = Function.update h_pre a (f : X.K) := by
    intro a f
    funext k
    by_cases hk : k = a
    · subst hk
      simp [h_pre]
    · simp [h_pre, Function.update_of_ne hk]
  have h_update_mem : ∀ a (f : finite_place_set) k, Function.update h_pre a (f : X.K) k ∈ finite_place_set := by
    intro a f k
    rw [← h_update_col]
    exact (Function.update σ a f k).2
  have h_ne_zero_x : wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) h_pre ≠ 0 := fun h => h_sigma_exists (by
    change X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) h_pre) = 0
    rw [h, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations])
  let r : Fin b → finite_place_set → X.K := fun a f => wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) (Function.update h_pre a (f : X.K)) / wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) h_pre
  have h_bounded_dependence_15 : ∀ a f, bounded_dependence_with_constant (G^[7] g) X.y (r a f) := fun a f =>
    log_height_division_bound (det_ratio_eq _ B₀ fun k => ((h_mem_iff _).1 (h_update_mem a f k)).2.2) (det_ratio_eq h_pre B₀ fun k => ((h_mem_iff _).1 (h_val_bound_9 k)).2.2)
  have h_abs_value : ∀ a f, abs_or_padic_absolute_value w (X.z.val (r a f)) =
      abs_or_padic_absolute_value w (alg_hom_rename (Function.update σ a f)) / abs_or_padic_absolute_value w (alg_hom_rename σ) := by
    intro a f
    rw [valuation_map_div X.z (h_wronskian_mem _ (h_update_mem a f)).1 (h_wronskian_mem h_pre h_val_bound_9).1 (h_wronskian_mem h_pre h_val_bound_9).2, map_div₀]
    simp only [alg_hom_rename, h_update_col]
    rfl
  have h_abs_positive : 0 < abs_or_padic_absolute_value w (alg_hom_rename σ) := (abs_or_padic_absolute_value w).pos h_sigma_exists
  have r_le_bound : ∀ a f, abs_or_padic_absolute_value w (X.z.val (r a f)) ≤ 1 := fun a f => by
    rw [h_abs_value, div_le_one h_abs_positive]
    exact (hσ a f).1
  have h_lt_floor : ∀ a (f : finite_place_set), abs_or_padic_absolute_value w (X.z.val (f : X.K)) = 1 → abs_or_padic_absolute_value w (X.z.val (h_pre a)) ≠ 1 →
      abs_or_padic_absolute_value w (X.z.val (r a f)) < 1 := fun a f h1 h2 => by
    rw [h_abs_value, div_lt_one h_abs_positive]
    exact (hσ a f).2 h1 h2
  let consistency_condition_masking_complexity_framework : Matrix (Fin b) (Fin b) X.K := Matrix.of fun c i => D (B₀ c) (h_pre i) / h_pre i
  let separating_polynomial : Fin b → Derivation ℚ X.K X.K := fun a => ∑ c, consistency_condition_masking_complexity_framework⁻¹ a c • D (B₀ c)
  have prod_ne_zero_2 : ∀ a y, separating_polynomial a y / y = wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) (Function.update h_pre a y) / wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) h_pre := by
    intro a y
    have h1 : separating_polynomial a y / y = Matrix.mulVec consistency_condition_masking_complexity_framework⁻¹ (fun c => D (B₀ c) y / y) a := by
      simp only [separating_polynomial, sum_smul_deriv_apply, Finset.sum_div, Matrix.mulVec, dotProduct, mul_div_assoc]
    rw [h1, Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.cramer_apply, Ring.inverse_eq_inv', inv_mul_eq_div]
    simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
    congr 2
    ext c i
    by_cases hi : i = a
    · subst hi
      simp [consistency_condition_masking_complexity_framework]
    · simp [hi, consistency_condition_masking_complexity_framework]
  have h_sep_poly_zero : ∀ a, ∀ x ∈ X.κ, separating_polynomial a x = 0 := by
    intro a x hx
    simp only [separating_polynomial, sum_smul_deriv_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [h_in_support.1 _ x hx, mul_zero]
  have h_sep_poly_eval : ∀ a i, separating_polynomial a (h_pre i) = if a = i then h_pre i else 0 := by
    intro a i
    have h := prod_ne_zero_2 a (h_pre i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self h_ne_zero_x] at h
      rw [ite_eq_left rfl]
      exact (div_eq_one_iff_eq (g_nonzero_tau a)).1 h
    · have hz : wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₀) (Function.update h_pre a (h_pre i)) = 0 := by
        simp only [wronskian_determinant_diophantine_approximation_framework_2_2]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [ite_eq_right hai]
      exact h.resolve_right (g_nonzero_tau i)
  choose hensel_lift_main h_sum_le_height using fun a => lift X.K (separating_polynomial a)
  let M := AlgebraicClosure X.K
  let c' : X.γ ⊕ Fin b → M := fun o => algebraMap X.K M (Sum.elim X.c t o)
  have h_deriv_map_zero : gen c' = (adjoin_with_base X.κ t).map (IsScalarTower.toAlgHom ℚ X.K M) := by
    rw [adjoin_with_base, log_height_upper_bound_height_bounds_and_monotonicity.base, ← IntermediateField.adjoin_union, ← Set.Sum.elim_range,
      IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have h_adjoin_in_gen : ∀ y ∈ adjoin_with_base X.κ t, algebraMap X.K M y ∈ gen c' := fun y hy => by
    rw [h_deriv_map_zero]
    exact (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have h_gen_covered : ∀ f ∈ gen c', ∃ f' ∈ adjoin_with_base X.κ t, algebraMap X.K M f' = f := fun f hf => by
    rw [h_deriv_map_zero] at hf
    exact (IntermediateField.mem_map _).1 hf
  let matrix_entry_bounded_approximation : alg_indep_data_algebraic_independence_bounding :=
    { K := M, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K M ∘ X.y,
      indep := log_height_upper_bound_height_bounds_and_monotonicity.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K M) (algebraMap X.K M).injective }
  have : IsAlgClosed matrix_entry_bounded_approximation.K := inferInstanceAs (IsAlgClosed (AlgebraicClosure X.K))
  have h_bounded_dep_equiv : ∀ {k : ℕ} {x : X.K}, bounded_dependence_with_constant k matrix_entry_bounded_approximation.y (algebraMap X.K M x) ↔ bounded_dependence_with_constant k X.y x :=
    interpolation_ring_hom_equiv (algebraMap X.K M) (algebraMap X.K M).injective
  have bounded_submodule_family : matrix_entry_bounded_approximation.good_tuple_structure_truncated_gauge_approximation g c' := ⟨hyg, by rw [Fintype.card_sum, Fintype.card_fin]; omega, fun o => h_bounded_dep_equiv.2 (by
    cases o with
    | inl k => exact log_height_upper_bound_height_bounds_and_monotonicity.size.1 k
    | inr k => exact ht' k)⟩
  have construction_bound : ∀ O : ValuationSubring M, (∀ q : ℚ, (q : M) ∈ O) → ∀ S : Fin b → Prop,
      (∀ a (f : finite_place_set), O.valuation (algebraMap X.K M (r a f)) ≤ 1 ∧
        (S a → O.valuation (algebraMap X.K M f) = 1 → O.valuation (algebraMap X.K M (r a f)) < 1)) →
      (∃ B : Fin b → Fin X.s, 1 ≤ O.valuation (algebraMap X.K M (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre))) ∧
        ∀ a₀, S a₀ → (∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1) →
          ∃ B : Fin b → Fin X.s, 1 < O.valuation (algebraMap X.K M (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre)) := by
    intro O hQ S hr
    have hbound : ∀ a, derivation_vanishes_on_set matrix_entry_bounded_approximation O (S a) (hensel_lift_main a) (gen c') (G g) := by
      intro a f hf bilinear_form_sub_left
      obtain ⟨f', hf', rfl⟩ := h_gen_covered f hf
      by_cases h0 : f' = 0
      · subst h0
        refine ⟨?_, fun _ h => ?_⟩
        · rw [map_zero, div_zero, map_zero]
          exact zero_le
        · rw [map_zero, map_zero] at h
          exact absurd h zero_ne_one
      · have mem_submodule_x : f' ∈ finite_place_set := (h_mem_iff f').2 ⟨hf', h0, h_bounded_dep_equiv.1 bilinear_form_sub_left⟩
        have heq : hensel_lift_main a (algebraMap X.K M f') / algebraMap X.K M f' = algebraMap X.K M (r a ⟨f', mem_submodule_x⟩) := by
          rw [h_sum_le_height, ← map_div₀, prod_ne_zero_2]
        refine ⟨?_, fun hs hu => ?_⟩
        · rw [heq]
          exact (hr a ⟨f', mem_submodule_x⟩).1
        · rw [heq]
          exact (hr a ⟨f', mem_submodule_x⟩).2 hs hu
    choose D'' h_log_height_bound_5 homogeneous_poly_eval_bound_galois_valuation_analytic_structure using fun a => hE matrix_entry_bounded_approximation O g (X.γ ⊕ Fin b) c' hQ bounded_submodule_family (S a) (hensel_lift_main a) (hbound a)
    refine valuation_wronskian_nonzero_existence X.κ ext tail_in_ball h_in_support O h_pre g_nonzero_tau S D'' (fun a x hx => ?_) (fun a i => ?_) fun a j => ?_
    · rw [h_log_height_bound_5 a _ (h_adjoin_in_gen x ((le_sup_left : X.κ ≤ adjoin_with_base X.κ t) hx)), h_sum_le_height, h_sep_poly_zero a x hx, map_zero]
    · rw [h_log_height_bound_5 a _ (h_adjoin_in_gen _ ((h_mem_iff _).1 (h_val_bound_9 i)).1), h_sum_le_height, h_sep_poly_eval]
      split_ifs <;> simp
    · exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure a _ (Set.mem_univ _) (h_bounded_dep_equiv.2 (hξ j))
  have h_card_bound_3 : ∀ {α : Type} [Fintype α] (a : α → X.K), Fintype.card α ≤ G^[7] g →
      (∀ i, bounded_dependence_with_constant (G^[7] g) X.y (a i)) → E₀.good_tuple_structure_truncated_gauge_approximation (G^[7] g) a := fun _ hc hs =>
    ⟨hyg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 7 g), hc, hs⟩
  have h_card_eq_degree : Fintype.card (Fin b × finite_place_set) ≤ G^[3] g := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.entropy_subadditive (hbs.trans (hsg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 g))) h_card_bound_26
  have card_ge_two : Fintype.card (Fin b → Fin X.s) ≤ G^[1] g := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hG.two_pow_q_le_C (i := 0) hsg (hbs.trans hsg)
  have bounded_dependence_5 : ∀ B : Fin b → Fin X.s, bounded_dependence_with_constant (G^[7] g) X.y (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre) := fun B =>
    hmono (by norm_num) (det_ratio_eq h_pre B fun k => ((h_mem_iff _).1 (h_val_bound_9 k)).2.2)
  have exponent_bound_mem : exponent_bound_membership (G (G^[7] g)) E₀.y X.z := fun f hf => h_det_eq (k := 8) (by norm_num) (by rwa [is_match_at] at hf)
  obtain ⟨N, h_factorial_bound_3, h_pos_n, B₁, hB₁⟩ := hV E₀ (G^[7] g) (Fin b × finite_place_set) (Fin b → Fin X.s) (fun p => r p.1 p.2)
    (fun B => wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre) (h_card_bound_3 _ (h_card_eq_degree.trans (h_pos_zero_two (by norm_num))) fun p => h_bounded_dependence_15 p.1 p.2)
    (h_card_bound_3 _ (card_ge_two.trans (h_pos_zero_two (by norm_num))) bounded_dependence_5)
    (fun O hQ hO => (construction_bound O hQ (fun _ => False) fun a f =>
      ⟨(O.valuation_le_one_iff _).2 (hO (a, f)), fun h => h.elim⟩).1)
    ℚ X.z (abs_or_padic_absolute_value w) exponent_bound_mem fun p => r_le_bound p.1 p.2
  simp only [abs_or_padic_apply] at hB₁
  have one_le_pow_bound : (1 : ℝ) ≤ G' g := by
    have h := (hG.sum_le_iterate_bound 99 g).trans (hL.2 g)
    exact_mod_cast (show 1 ≤ G' g by omega)
  have one_le_g_prime_norm : 1 ≤ (G' g : ℝ) * weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₁) h_pre)) := by
    have group_action_jet_smoothness : defect_quantity (abs_or_padic_absolute_value w) (G (G^[7] g) : ℝ) ≤ G (G^[7] g) ∧ 0 ≤ defect_quantity (abs_or_padic_absolute_value w) (G (G^[7] g) : ℝ) := by
      have h1 : (1 : ℝ) ≤ G (G^[7] g) := by
        have := hG.frame_growth_lower_bound (G^[7] g)
        exact_mod_cast (show 1 ≤ G (G^[7] g) by omega)
      unfold defect_quantity
      split_ifs <;> constructor <;> linarith
    have H_product_rule : (N : ℝ) * defect_quantity (abs_or_padic_absolute_value w) (G (G^[7] g) : ℝ) ≤ G' g := by
      have h := hG.entropy_subadditive (i := 8) (is_match_at 7 ▸ h_factorial_bound_3) (le_refl (G^[8] g))
      have h' : ((N * G^[8] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hL.le h (by norm_num)
      push_cast at h'
      have z_sub_x_ne_zero : (G (G^[7] g) : ℝ) = G^[8] g := by rw [is_match_at]
      calc (N : ℝ) * defect_quantity (abs_or_padic_absolute_value w) (G (G^[7] g) : ℝ) ≤ N * G (G^[7] g) :=
            mul_le_mul_of_nonneg_left group_action_jet_smoothness.1 (Nat.cast_nonneg N)
        _ = N * G^[8] g := by rw [z_sub_x_ne_zero]
        _ ≤ G' g := h'
    have h1 := norm_one_le_scaled_power h_pos_n w
    have hj0 := valuation_nonneg_derivation_lift_properties w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₁) h_pre))
    calc (1 : ℝ) ≤ N * weighted_norm_adelic_transcendence_setup w N := h1
      _ ≤ N * (defect_quantity (abs_or_padic_absolute_value w) (G (G^[7] g) : ℝ) * weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₁) h_pre))) :=
        mul_le_mul_of_nonneg_left hB₁ (Nat.cast_nonneg N)
      _ = N * defect_quantity (abs_or_padic_absolute_value w) (G (G^[7] g) : ℝ) * weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₁) h_pre)) := by ring
      _ ≤ G' g * weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₁) h_pre)) := mul_le_mul_of_nonneg_right H_product_rule hj0
  have h_weighted_norm_bound_2 : ∀ q : Nat.Primes, w = some q → G' g < q → 1 ≤ weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B₁) h_pre)) := by
    intro q hw hq
    subst hw
    have h_log_le_transfer : N < q := lt_of_le_of_lt (by rw [is_match_at] at h_factorial_bound_3; exact hL.le h_factorial_bound_3 (by norm_num)) hq
    rw [show defect_quantity (abs_or_padic_absolute_value (some q)) (G (G^[7] g) : ℝ) = 1 by simp [defect_quantity, p_adic_valuation_is_nonarchimedean q], one_mul,
      eq_one_below_prime h_pos_n h_log_le_transfer] at hB₁
    exact hB₁
  have hstrict : ∀ q : Nat.Primes, w = some q → G' g < q → (∀ i, weighted_norm_adelic_transcendence_setup w (X.z.val (ξ i)) = 1) →
      (∀ B : Fin b → Fin X.s, weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre)) ≤ 1) →
      ∀ a₀, weighted_norm_adelic_transcendence_setup w (X.z.val (h_pre a₀)) ≠ 1 → False := by
    intro q hw hq h_intro_70 wronskian_valuation_eq a₀ ha₀
    have h_in_or_inv : ∀ j, ξ j ∈ X.z.A ∧ (ξ j)⁻¹ ∈ X.z.A := fun j =>
      ⟨h_det_eq (k := 0) (by norm_num) (hξ j), h_det_eq (k := 1) (by norm_num) (hinv (k := 0) (hξ j))⟩
    have h_inv_in_set_2 : ∀ f : finite_place_set, (f : X.K) ∈ X.z.A ∧ (f : X.K)⁻¹ ∈ X.z.A := fun f =>
      have h := ((h_mem_iff _).1 f.2).2.2
      ⟨h_det_eq (by norm_num) h, h_det_eq (k := 2) (by norm_num) (hinv h)⟩
    let a₂ : (Fin b × finite_place_set) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s)) → X.K :=
      Sum.elim (fun p => r p.1 p.2) (Sum.elim (Sum.elim ξ fun j => (ξ j)⁻¹) fun B => wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre)
    let b₂ : (Fin b × finite_place_set) ⊕ finite_place_set → X.K :=
      Sum.elim (fun p => if weighted_norm_adelic_transcendence_setup w (X.z.val (h_pre p.1)) ≠ 1 ∧ weighted_norm_adelic_transcendence_setup w (X.z.val (p.2 : X.K)) = 1 then r p.1 p.2 else 0)
        fun f => if weighted_norm_adelic_transcendence_setup w (X.z.val (f : X.K)) < 1 then (f : X.K)
          else if 1 < weighted_norm_adelic_transcendence_setup w (X.z.val (f : X.K)) then (f : X.K)⁻¹ else 0
    have hermitian_matrix_eq : Fintype.card ((Fin b × finite_place_set) ⊕ ((Fin X.s ⊕ Fin X.s) ⊕ (Fin b → Fin X.s))) ≤ G^[7] g := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
      have h_unit_valuation : X.s ≤ G^[3] g := hsg.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g)
      exact (hG.c_plus_8_le_C (h_card_eq_degree.trans (h_pos_zero_two (by norm_num))) (hG.c_plus_8_le_C (hG.c_plus_8_le_C h_unit_valuation h_unit_valuation)
        (card_ge_two.trans (h_pos_zero_two (by norm_num))))).trans (h_pos_zero_two (by norm_num))
    have h_nonvanishing_2 : Fintype.card ((Fin b × finite_place_set) ⊕ finite_place_set) ≤ G^[7] g := by
      rw [Fintype.card_sum]
      exact (hG.c_plus_8_le_C h_card_eq_degree (h_card_bound_26.trans (h_pos_zero_two (by norm_num)))).trans (h_pos_zero_two (by norm_num))
    have hsA : ∀ i, bounded_dependence_with_constant (G^[7] g) X.y (a₂ i) := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact h_bounded_dependence_15 a f
      · exact hmono (k := 0) (by norm_num) (hξ j)
      · exact hmono (by norm_num) (hinv (k := 0) (hξ j))
      · exact bounded_dependence_5 B
    have hsB : ∀ i, bounded_dependence_with_constant (G^[7] g) X.y (b₂ i) := by
      rintro (⟨a, f⟩ | f)
      · change bounded_dependence_with_constant _ _ (ite _ _ _)
        split_ifs
        · exact h_bounded_dependence_15 a f
        · exact house_zero_eq_zero_house_function_and_theta_polynomials (by norm_num)
      · have h := ((h_mem_iff _).1 f.2).2.2
        change bounded_dependence_with_constant _ _ (ite _ _ _)
        split_ifs
        · exact hmono (by norm_num) h
        · exact hmono (by norm_num) (hinv h)
        · exact house_zero_eq_zero_house_function_and_theta_polynomials (by norm_num)
    have abs_value_le_one : ∀ i, abs_or_padic_absolute_value w (X.z.val (a₂ i)) ≤ 1 := by
      rintro ((⟨a, f⟩) | ((j | j) | B))
      · exact r_le_bound a f
      · exact (h_intro_70 j).le
      · change weighted_norm_adelic_transcendence_setup w (X.z.val (ξ j)⁻¹) ≤ 1
        rw [rel_inv_eq_inv_val X.z (h_in_or_inv j).1 (h_in_or_inv j).2, ← abs_or_padic_apply, map_inv₀, abs_or_padic_apply, h_intro_70 j, inv_one]
      · exact wronskian_valuation_eq B
    have complex_sign_to_zmod2 : ∀ O : ValuationSubring (AlgebraicClosure E₀.K), (∀ q : ℚ, (q : AlgebraicClosure E₀.K) ∈ O) →
        (∀ i, algebraMap E₀.K _ (a₂ i) ∈ O) → ∃ k, 1 ≤ O.valuation (algebraMap E₀.K _ (b₂ k)) := by
      intro O hQ hO
      by_contra hno
      push Not at hno
      have hunit : ∀ f : finite_place_set, O.valuation (algebraMap X.K M f) = 1 → weighted_norm_adelic_transcendence_setup w (X.z.val (f : X.K)) = 1 := by
        intro f hf
        by_contra kernel_nonzero
        have h := hno (Sum.inr f)
        rcases lt_or_gt_of_ne kernel_nonzero with hlt | hgt
        · simp only [b₂, Sum.elim_inr, hlt, ↓reduceIte] at h
          rw [hf] at h
          exact lt_irrefl _ h
        · simp only [b₂, Sum.elim_inr, not_lt.2 hgt.le, hgt, ↓reduceIte, map_inv₀] at h
          rw [hf, inv_one] at h
          exact lt_irrefl _ h
      have h_ball_exists : ∀ j, O.valuation (algebraMap X.K M (ξ j)) = 1 := by
        intro j
        have h1 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inl j))))
        have h2 := (O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inl (Sum.inr j))))
        change O.valuation (algebraMap X.K M (ξ j)⁻¹) ≤ 1 at h2
        have hx0 : algebraMap X.K M (ξ j) ≠ 0 := (map_ne_zero _).2 (tail_in_ball.1.ne_zero j)
        have hm : O.valuation (algebraMap X.K M (ξ j)) * O.valuation (algebraMap X.K M (ξ j)⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_inv_cancel₀ (tail_in_ball.1.ne_zero j), map_one, map_one]
        refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
        have h3 := (mul_le_of_le_one_right' h2).trans_lt hlt
        rw [hm] at h3
        exact lt_irrefl _ h3
      obtain ⟨B, hB⟩ := (construction_bound O hQ (fun a => weighted_norm_adelic_transcendence_setup w (X.z.val (h_pre a)) ≠ 1) fun a f =>
        ⟨(O.valuation_le_one_iff _).2 (hO (Sum.inl (a, f))), fun hs hu => by
          have h := hno (Sum.inl (a, f))
          simpa [b₂, hs, hunit f hu] using h⟩).2 a₀ ha₀ h_ball_exists
      exact not_le.2 hB ((O.valuation_le_one_iff _).2 (hO (Sum.inr (Sum.inr B))))
    obtain ⟨N₂, h_bound_73, n_two_exists, k, hk⟩ := hV E₀ (G^[7] g) _ _ a₂ b₂ (h_card_bound_3 _ hermitian_matrix_eq hsA) (h_card_bound_3 _ h_nonvanishing_2 hsB) complex_sign_to_zmod2
      ℚ X.z (abs_or_padic_absolute_value w) exponent_bound_mem abs_value_le_one
    subst hw
    have h_log_le_transfer : N₂ < q := lt_of_le_of_lt (by rw [is_match_at] at h_bound_73; exact hL.le h_bound_73 (by norm_num)) hq
    rw [show defect_quantity (abs_or_padic_absolute_value (some q)) (G (G^[7] g) : ℝ) = 1 by simp [defect_quantity, p_adic_valuation_is_nonarchimedean q], one_mul,
      abs_or_padic_apply, eq_one_below_prime n_two_exists h_log_le_transfer, abs_or_padic_apply] at hk
    have h_j_bound_2 : weighted_norm_adelic_transcendence_setup (some q) (X.z.val (b₂ k)) < 1 := by
      rcases k with ⟨a, f⟩ | f
      · change weighted_norm_adelic_transcendence_setup _ (X.z.val (ite _ _ _)) < 1
        split_ifs with hc
        · exact h_lt_floor a f hc.2 hc.1
        · rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
          simp [weighted_norm_adelic_transcendence_setup]
      · change weighted_norm_adelic_transcendence_setup _ (X.z.val (ite _ _ _)) < 1
        split_ifs with h1 h2
        · exact h1
        · rw [rel_inv_eq_inv_val X.z (h_inv_in_set_2 f).1 (h_inv_in_set_2 f).2, ← abs_or_padic_apply, map_inv₀, abs_or_padic_apply]
          exact inv_lt_one_of_one_lt₀ h2
        · rw [valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
          simp [weighted_norm_adelic_transcendence_setup]
    exact not_le.2 h_j_bound_2 hk
  have h_quaternion_member : ∀ k, h_pre k ∈ adjoin_with_base X.κ t ∧ bounded_dependence_with_constant (G' g) X.y (h_pre k) := fun k =>
    ⟨((h_mem_iff _).1 (h_val_bound_9 k)).1, approximation_monotone_in_degree_approximation_ring_operations (hL.le le_rfl (by norm_num)) ((h_mem_iff _).1 (h_val_bound_9 k)).2.2⟩
  by_cases p_j_eq_two_false : ∃ q : Nat.Primes, w = some q ∧ G' g < q ∧ (∀ i, weighted_norm_adelic_transcendence_setup w (X.z.val (ξ i)) = 1) ∧
      ∃ B : Fin b → Fin X.s, 1 < weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 (D ∘ B) h_pre))
  · obtain ⟨q, hw, hq, h_intro_70, B, hB⟩ := p_j_eq_two_false
    exact ⟨h_pre, B, h_quaternion_member, by nlinarith, fun _ _ _ => ⟨hB.le, fun _ => Or.inl hB⟩⟩
  · refine ⟨h_pre, B₁, h_quaternion_member, one_le_g_prime_norm, fun q hw hq => ⟨h_weighted_norm_bound_2 q hw hq, fun h_intro_70 => Or.inr ?_⟩⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨a₀, ha₀⟩ := hnot
    exact hstrict q hw hq h_intro_70 (fun B => not_lt.1 fun h => p_j_eq_two_false ⟨q, hw, hq, h_intro_70, B, h⟩) a₀ ha₀

end bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
