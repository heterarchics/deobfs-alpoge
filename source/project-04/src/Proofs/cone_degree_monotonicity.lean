import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.cone_degree_bounds
import Proofs.cone_scaling_surjectivity
import Proofs.growing_function_iterate

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding reduction_axioms


section
variable {n : ℕ}

private theorem evaluation_bound_monotone_kahler_differential_scheme_theory {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, ⟨hB.1.trans h, hB.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem cone_field_degree_monotone {g g' : ℕ} {K : Type} [Field K] [CharZero K] {z : Fin n → K} (h : g ≤ g')
    (hz : has_rational_expansion g z) : has_rational_expansion g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hgen⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => evaluation_bound_monotone_kahler_differential_scheme_theory h (hw l), hgen⟩

private theorem cone_struct_degree_monotone {X : transcendence_cone_data n} {r g g' : ℕ} {e : Fin r → X.K} (h : g ≤ g') (he : X.good_tuple_structure_truncated_gauge_approximation g e) :
    X.good_tuple_structure_truncated_gauge_approximation g' e := ⟨he.1.trans h, fun i => evaluation_bound_monotone_kahler_differential_scheme_theory h (he.2 i)⟩

private theorem ring_hom_commutes_with_aeval_cone_fundamental_theory_2 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : f (aeval v P) = aeval (f ∘ v) P := by
  simp only [aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private theorem surjective_onto_intermediate_field {A C : Type} [Field A] [Field C] [CharZero C] (f : A →+* C)
    {K : IntermediateField ℚ C} (h : Set.range f = (K : Set C)) {y : C} (hy : y ∈ K) : ∃ b, f b = y := by
  have : y ∈ Set.range f := by rw [h]; exact hy
  exact this

private theorem g_dominates_identity_bounded_complexity_framework {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b := by
  have h := hG.2 b
  have : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega : b < b + 2) (Nat.le_self_pow (by omega) _)
  omega

private theorem le_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k generalizing b with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (g_dominates_identity_bounded_complexity_framework hG b).trans (ih (G b))

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact le_iterate_self hG d _

end


theorem cone_property_9_holds : cone_property_9 := by
  intro h_covariance h_left_kernel h_intro_hyp G G' h_inj_result h_size_param hSub h_dichotomy h_3 s n Q X x intro_hypothesis_2 h_intro_6 h_index_var
  have hG := h_inj_result.1
  obtain ⟨hQs, h_card_2, h_smooth_number_bound, h_intro_84⟩ := id h_index_var
  obtain ⟨h_bound_42, -, -, ⟨p₀, hp₀, hx₀⟩, hτ⟩ := id h_smooth_number_bound
  have hxF : X.good_tuple_structure_truncated_gauge_approximation s x := (h_intro_84 _ (intro_hypothesis_2.point X.K x h_bound_42).1).1
  have h_w_nonneg : 0 < Q.W := intro_hypothesis_2.weights.1
  have hWs : Q.W ≤ s := by have := hQs.1; omega
  have h_family_bound : Q.N + 1 ≤ s := by have := hQs.1; omega
  have hns : n ≤ s := h_card_2.2.1
  obtain ⟨i, F, hi, hF0, eval_map_span_condition, h_bound_43⟩ := h_intro_hyp Q n s (s * ((n + 5) * Q.E + 1)) X x intro_hypothesis_2 h_intro_6 h_smooth_number_bound
  obtain ⟨omega1_relation, he0, norm_sum_eq_m, h_iterate_bound_19, h_iterate_bound_25, hsum⟩ := growing_function_iterate_bounds.graph_system_iterate_bound hG (i := i) hQs hns hi h_w_nonneg
  set M := (s * ((n + 5) * Q.E + 1) * Q.step_three s + (n + 5) * Q.E + 1) * Q.W with hM
  set e := (s * ((n + 5) * Q.E + 1) * Q.step_three s + i) * Q.W with he
  set s₁ := G^[10] s with hs₁
  have h_q_2 : ∀ k ≤ 10, G^[k] s ≤ s₁ := fun k hk => iterate_monotone_teichmuller_lift_construction_3 hG hk
  have one_le_dim : Q.pow x p₀ = 1 := by simp [System.pow, hp₀, hx₀]
  let K₀ : IntermediateField ℚ X.K := ⨅ a : {a : X.K // a ≠ 0}, gen (Q.loc_scale (a : X.K)⁻¹ x)
  have h_gen_subset : ∀ y, (∀ a : X.K, a ≠ 0 → y ∈ gen (Q.loc_scale a⁻¹ x)) → y ∈ K₀ := fun y hy => by
    show y ∈ (K₀ : Set X.K)
    rw [IntermediateField.coe_iInf]
    exact Set.mem_iInter.2 fun a => hy a a.2
  have h_mem_gen_scale : ∀ y ∈ K₀, ∀ a : X.K, a ≠ 0 → y ∈ gen (Q.loc_scale a⁻¹ x) := fun y hy a ha => by
    have : y ∈ (K₀ : Set X.K) := hy
    rw [IntermediateField.coe_iInf] at this
    exact Set.mem_iInter.1 this ⟨a, ha⟩
  have gen_scale_step : ∀ a : X.K, a ≠ 0 → ∀ p k, Q.pow x p * a ^ (k * Q.W) ∈ gen (Q.loc_scale a⁻¹ x) :=
    fun a ha p k => cone_scaling_and_factorization.cone_power_scaling_membership h_left_kernel intro_hypothesis_2 h_bound_42 hp₀ hx₀ ha p k
  have h_q_pow_in_k0 : ∀ p, Q.pow x p ∈ K₀ := fun p => h_gen_subset _ fun a ha => by
    simpa using gen_scale_step a ha p 0
  have h_all_in_k : ∀ l, X.τ l ∈ K₀ := fun l => by
    obtain ⟨p, hp⟩ := hτ l; rw [← hp]; exact h_q_pow_in_k0 p
  obtain ⟨B, ιB, h_in_weight_submodule_2, log_height_bound_4⟩ := (h_covariance n X).2 K₀ h_all_in_k
  choose Y_function_t_eq_s_plus_one h_choose_4 using fun p => surjective_onto_intermediate_field ιB log_height_bound_4 (h_q_pow_in_k0 p)
  obtain ⟨frobenius_lift_theta_axioms_bundle, h_witness_75⟩ := surjective_onto_intermediate_field ιB log_height_bound_4 (h_gen_subset F fun a ha => eval_map_span_condition a ha)
  have h_equivariant_perm : ∀ g b, bounded_dependence_with_constant g B.τ b ↔ bounded_dependence_with_constant g X.τ (ιB b) := fun g b =>
    (((h_covariance n X).1 B ιB h_in_weight_submodule_2).2.2.1 g b).symm
  have h_abs_val_bound : ∀ p, bounded_dependence_with_constant (G s) X.τ (Q.pow x p) := cone_height_bounds.cone_system_pow_height_bound h_size_param hWs hxF.2
  have haS : ∀ a, bounded_dependence_with_constant s X.τ a → ∀ p, bounded_dependence_with_constant s₁ X.τ (Q.pow x p * a ^ e) := fun a ha p =>
    evaluation_bound_monotone_kahler_differential_scheme_theory h_iterate_bound_25 (cone_height_bounds.cone_pow_times_power_height_bound h_size_param hWs hxF.2 ha p e)
  let neighborhood_filter_valuation_decomposition_conditions : Set (noether_normalization_data B) := {C | has_rational_expansion s₁ C.Y.τ ∧ C.Y.good_tuple_structure_truncated_gauge_approximation s₁ C.t ∧ bounded_dependence_with_constant s₁ C.Y.τ C.a ∧ C.a ≠ 0 ∧
    ∀ i, C.Y.cone_valuation_bounded_lift C.t M (C.a * C.ι (Y_function_t_eq_s_plus_one i * frobenius_lift_theta_axioms_bundle))}
  let h_filtration_set : Set (noether_normalization_data B) := {C | C ∈ neighborhood_filter_valuation_decomposition_conditions ∧ ∀ i, C.Y.unit_valuation_bound_exists C.t M (C.a * C.ι (Y_function_t_eq_s_plus_one i * frobenius_lift_theta_axioms_bundle))}
  have bounded_dependence_8 : ∀ p a (r : ℕ) (t : Fin r → X.K), Q.pow x p ≠ 0 → a ≠ 0 → bounded_dependence_with_constant s X.τ a →
      X.good_tuple_structure_truncated_gauge_approximation (G s) t → (∀ O, rationals_and_elements_in_valuation_subring O t → Q.equiv_structure x O a) →
      (⟨X, ιB, h_in_weight_submodule_2, r, t, Q.pow x p * a ^ e⟩ : noether_normalization_data B) ∈ neighborhood_filter_valuation_decomposition_conditions := by
    intro p a r t hp ha map_4 ht h_vars_subset_3
    refine ⟨cone_field_degree_monotone (h_q_2 0 (by norm_num)) h_card_2, cone_struct_degree_monotone (h_q_2 1 (by norm_num)) ht, haS a map_4 p,
      mul_ne_zero hp (pow_ne_zero _ ha), fun i' O hO hc => ?_⟩
    obtain ⟨u, hu⟩ := (h_bound_43 p i').1 O a ha hO (h_vars_subset_3 O hc)
    refine ⟨u, ?_⟩
    have : Q.pow x p * a ^ e * ιB (Y_function_t_eq_s_plus_one i' * frobenius_lift_theta_axioms_bundle) =
        Q.pow x p * Q.pow x i' * a ^ ((s * ((n + 5) * Q.E + 1) * Q.step_three s + i) * Q.W) * F := by
      rw [map_mul, h_choose_4, h_witness_75]; ring
    show X.Le O M _ u
    rw [this]; exact hu

  have bounded_dep_prop_2 : ∀ p a (z : Fin Q.r × (Fin Q.N → X.K)) l, Q.pow x p ≠ 0 → a ≠ 0 → bounded_dependence_with_constant s X.τ a →
      z ∈ Q.triple_from_pair x → aeval (Q.loc_scale a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : transcendence_cone_data n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (κ : B.K →+* Y.K) (hκ : κ ∘ B.τ = Y.τ) (coefficient_inl : Y.K),
        Q.system_embedding_compatibility ι x a z l x' z' ∧ gen (Fin.append x' z') = ⊤ ∧ (∀ b, ι (κ b) = ιB b) ∧
        ι coefficient_inl = Q.pow x p * a ^ e ∧
        (⟨Y, κ, hκ, Q.N + 1, Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z', coefficient_inl⟩ : noether_normalization_data B) ∈ h_filtration_set := by
    intro p a z l hp ha map_4 hz hδ
    have hsub : ∀ y ∈ gen (Q.loc_scale a⁻¹ x), y ∈ gen (Fin.append (Q.loc_scale a⁻¹ x) (Q.loc_scale a⁻¹ z.2)) := by
      intro y hy
      refine IntermediateField.adjoin.mono _ _ _ ?_ hy
      rintro _ ⟨q, rfl⟩
      exact ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩
    have hτ₁ : ∀ l, X.τ l ∈ gen (Fin.append (Q.loc_scale a⁻¹ x) (Q.loc_scale a⁻¹ z.2)) := fun l =>
      hsub _ (h_mem_gen_scale _ (h_all_in_k l) a ha)
    obtain ⟨Y, ι, hyp_cond, h_exp_neg_small⟩ := (h_covariance n X).2 _ hτ₁
    have surj_onto_intermediate : ∀ q, ∃ b, ι b = Q.loc_scale a⁻¹ x q := fun q => surjective_onto_intermediate_field ι h_exp_neg_small
      (IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ q, Fin.append_left _ _ q⟩)
    have h_scale_step_surj : ∀ q, ∃ b, ι b = Q.loc_scale a⁻¹ z.2 q := fun q => surjective_onto_intermediate_field ι h_exp_neg_small
      (IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ q, Fin.append_right _ _ q⟩)
    choose x' hx' using surj_onto_intermediate
    choose z' hz' using h_scale_step_surj
    obtain ⟨coefficient_inl, h_scaled_bound_11⟩ := surjective_onto_intermediate_field ι h_exp_neg_small (hsub _ (gen_scale_step a ha p (s * ((n + 5) * Q.E + 1) * Q.step_three s + i)))
    obtain ⟨κ, h_card_le_2⟩ := cone_scaling_and_factorization.ring_hom_factorization_cone_scaling_and_factorization ιB ι (by
      rintro _ ⟨b, rfl⟩
      have : ιB b ∈ K₀ := by
        have : ιB b ∈ Set.range ιB := ⟨b, rfl⟩
        rw [log_height_bound_4] at this; exact this
      rw [h_exp_neg_small]; exact hsub _ (h_mem_gen_scale _ this a ha))
    have hκ : κ ∘ B.τ = Y.τ := funext fun l => ι.injective (by
      rw [Function.comp_apply, h_card_le_2]
      exact (congrFun h_in_weight_submodule_2 l).trans (congrFun hyp_cond l).symm)
    have h_comp_eq : ι ∘ x' = Q.loc_scale a⁻¹ x := funext hx'
    have h_scale_step_eq : ι ∘ z' = Q.loc_scale a⁻¹ z.2 := funext hz'
    have h_delta_prime_bound : ι (aeval z' (Q.δ z.1 l)) = aeval (Q.loc_scale a⁻¹ z.2) (Q.δ z.1 l) := by
      rw [ring_hom_commutes_with_aeval_cone_fundamental_theory_2, h_scale_step_eq]
    have cone_satisfaction : Q.system_embedding_compatibility ι x a z l x' z' := ⟨hyp_cond, ha, hz, h_comp_eq, h_scale_step_eq, fun h => hδ (by rw [← h_delta_prime_bound, h, map_zero])⟩
    have hTY : ∀ g b, bounded_dependence_with_constant g Y.τ b ↔ bounded_dependence_with_constant g X.τ (ι b) := fun g b =>
      (((h_covariance n X).1 Y ι hyp_cond).2.2.1 g b).symm
    obtain ⟨h_witness_5, h_delta_le_s⟩ := cone_height_bounds.cone_four_iterate_height_bound hG h_size_param intro_hypothesis_2 hQs (h_intro_84 z hz).1.2 map_4
    have hreg : ∀ i', Y.unit_valuation_bound_exists (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') M (coefficient_inl * κ (Y_function_t_eq_s_plus_one i' * frobenius_lift_theta_axioms_bundle)) := by
      intro i'
      refine (h_bound_43 p i').2 Y ι a z l x' z' _ cone_satisfaction ?_
      rw [map_mul, h_scaled_bound_11, h_card_le_2, map_mul, h_choose_4, h_witness_75, he]
      ring
    refine ⟨Y, ι, x', z', κ, hκ, coefficient_inl, cone_satisfaction, cone_scaling_and_factorization.generated_ideal_surjectivity ι _ _ x' z' h_exp_neg_small h_comp_eq h_scale_step_eq, h_card_le_2, h_scaled_bound_11, ⟨?_, ?_, ?_, ?_, ?_⟩, hreg⟩
    · exact cone_field_degree_monotone (h_q_2 1 (by norm_num)) (hSub s n Y X ι hyp_cond h_card_2)
    · refine ⟨h_family_bound.trans (h_q_2 0 (by norm_num)), fun q => ?_⟩
      dsimp only
      refine Fin.cases ?_ (fun q => ?_) q
      · rw [Fin.cons_zero, hTY, map_inv₀, h_delta_prime_bound]
        exact evaluation_bound_monotone_kahler_differential_scheme_theory (h_q_2 4 (by norm_num)) (h_delta_le_s _ _)
      · rw [Fin.cons_succ, hTY, hz' q]
        exact evaluation_bound_monotone_kahler_differential_scheme_theory (h_q_2 4 (by norm_num)) (h_witness_5 q)
    · rw [hTY, h_scaled_bound_11]; exact haS a map_4 p
    · intro h
      exact mul_ne_zero hp (pow_ne_zero e ha) (by rw [← h_scaled_bound_11]; exact (congrArg ι (show coefficient_inl = 0 from h)).trans (map_zero ι))
    · intro i' O hO hc
      obtain ⟨u, -, hu⟩ := hreg i' O hO hc
      exact ⟨u, hu⟩

  have house_one_le_one_house_function_and_theta_polynomials : bounded_dependence_with_constant s X.τ 1 := hx₀ ▸ hxF.2 p₀
  obtain ⟨l₀, hl₀⟩ := h_bound_42.2
  have h_scale : Q.loc_scale (1 : X.K)⁻¹ x = x := funext fun q => by simp [System.loc_scale]
  have kernel_nonzero : h_filtration_set.Nonempty := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC⟩ := bounded_dep_prop_2 p₀ 1 (Q.base, x) l₀ (by rw [one_le_dim]; exact one_ne_zero)
      one_ne_zero house_one_le_one_house_function_and_theta_polynomials (intro_hypothesis_2.point X.K x h_bound_42).1 (by rw [h_scale]; exact hl₀)
    exact ⟨_, hC⟩
  let P : cone_cover_data n :=
    { B := B, N := Q.N, y := Y_function_t_eq_s_plus_one, m := M, log := neighborhood_filter_valuation_decomposition_conditions, reg := h_filtration_set
      one := ⟨p₀, ιB.injective (by rw [h_choose_4, one_le_dim, map_one])⟩
      basis := fun l => by
        obtain ⟨p, hp⟩ := hτ l
        exact ⟨p, ιB.injective (by rw [h_choose_4, hp]; exact (congrFun h_in_weight_submodule_2 l).symm)⟩
      sub := fun C hC => hC.1
      nonempty := kernel_nonzero
      ne := fun C hC => hC.2.2.2.1
      cover := fun O hO => by
        obtain ⟨O', h_comap_bound⟩ := ((h_covariance n X).1 B ιB h_in_weight_submodule_2).2.2.2 O
        obtain ⟨a, r, c, ha0, map_4, -, h_map_property, fatou_component, h_vars_subset_3, -⟩ :=
          h_dichotomy s n Q X x O'.ValueGroup (fun y => O'.valuation y) intro_hypothesis_2 h_index_var
        refine ⟨_, bounded_dependence_8 p₀ a r _ (by rw [one_le_dim]; exact one_ne_zero) ha0 map_4 h_map_property h_vars_subset_3, O', ⟨fun q => ?_, fun k => ?_⟩, h_comap_bound⟩
        · have : ((q : B.K)) ∈ O.comap (RingHom.id _) := hO q
          rw [← h_comap_bound] at this
          simpa using this
        · show a / c k ∈ O'
          rw [← O'.valuation_le_one_iff, map_div₀]
          have hc : O'.valuation (c k) ≠ 0 := (Valuation.ne_zero_iff _).2 (fatou_component k).1
          exact (div_le_one₀ (zero_lt_iff.2 hc)).2 (fatou_component k).2 }
  have size_param_class : P.size_bound_class s₁ := ⟨cone_field_degree_monotone (h_q_2 1 (by norm_num)) (hSub s n B X ιB h_in_weight_submodule_2 h_card_2),
    ⟨(Nat.le_succ _).trans (h_family_bound.trans (h_q_2 0 (by norm_num))),
      fun p => (h_equivariant_perm _ _).2 (by rw [h_choose_4]; exact evaluation_bound_monotone_kahler_differential_scheme_theory (h_q_2 1 (by norm_num)) (h_abs_val_bound p))⟩,
    h_iterate_bound_19, fun C hC => ⟨hC.1, hC.2.1, hC.2.2.1⟩⟩
  have h_frobenius_nonzero : frobenius_lift_theta_axioms_bundle ≠ 0 := fun h => hF0 (by rw [← h_witness_75, h, map_zero])
  have h_valid_transition : ∀ k, P.valid_transition 1 (P.y k * frobenius_lift_theta_axioms_bundle) := fun k =>
    ⟨fun C hC => by simpa only [mul_one, pow_one] using hC.2.2.2.2 k,
      fun C hC => by simpa only [mul_one, pow_one] using hC.2 k⟩
  obtain ⟨L, F', l_pos, h_valuation_comap, h_f_prime_ne_zero, h_frobenius_prop_2, h_last_component_31⟩ := h_3 s₁ n P frobenius_lift_theta_axioms_bundle size_param_class h_frobenius_nonzero h_valid_transition
  have lie_decomp : L ≤ G^[11] s := by
    have : G^[11] s = G s₁ := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact h_valuation_comap
  refine ⟨M * L, e * L, L, ιB F', Nat.mul_pos omega1_relation l_pos, Nat.mul_pos he0 l_pos, l_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsum L lie_decomp).trans ((iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 14 ≤ 99)).trans (h_inj_result.2 s))
  · calc s * (M * L) = s * M * L := by ring
      _ ≤ (s + 1) * e * L := Nat.mul_le_mul_right _ norm_sum_eq_m
      _ = (s + 1) * (e * L) := by ring
  · exact fun h => h_f_prime_ne_zero (ιB.injective (by rw [h, map_zero]))
  · refine evaluation_bound_monotone_kahler_differential_scheme_theory ?_ ((h_equivariant_perm _ _).1 h_frobenius_prop_2)
    have : G s₁ = G^[11] s := by rw [hs₁, ← Function.iterate_succ_apply' G 10 s]
    rw [this]; exact (iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num : 11 ≤ 99)).trans (h_inj_result.2 s)
  · intro p a ha hp map_4
    refine ⟨fun r t ht h_vars_subset_3 => ?_, fun z hz l hδ => ?_⟩
    · have hC := bounded_dependence_8 p a r t hp ha map_4 (cone_struct_degree_monotone (g_dominates_identity_bounded_complexity_framework hG s) ht) h_vars_subset_3
      have h := h_last_component_31.1 _ hC
      have : (Q.pow x p * a ^ e) ^ L * ιB F' = Q.pow x p ^ L * a ^ (e * L) * ιB F' := by ring
      rw [← this]; exact h
    · obtain ⟨Y, ι, x', z', κ, hκ, coefficient_inl, cone_satisfaction, hgen, h_card_le_2, h_scaled_bound_11, hC⟩ := bounded_dep_prop_2 p a z l hp ha map_4 hz hδ
      refine ⟨Y, ι, x', z', coefficient_inl ^ L * κ F', cone_satisfaction, hgen, ?_, h_last_component_31.2 _ hC⟩
      rw [map_mul, map_pow, h_scaled_bound_11, h_card_le_2]; ring

end bounded_height_framework.height_bound_conjectures_2.Cone
