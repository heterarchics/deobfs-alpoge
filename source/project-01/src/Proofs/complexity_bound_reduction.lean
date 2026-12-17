module

public import Proofs.permutation_state_matching
public import Proofs.witt_vector_fixed_points

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {l T T' z D₀ equiv_fin_to_finsupp km σ₁ degree_param_2 : ℕ} [hz : Fact (2 ≤ z)] {𝓜 : decision_tree_structure l} {vector_entries_in_subring : Val} {Pl U C : Type} [Fintype Pl]
  [Fintype U] [Fintype C]

abbrev make_problem_instance (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) (D₀ equiv_fin_to_finsupp z : ℕ) [Fact (2 ≤ z)] (P : approx_params) (p : parameter_tuple_circuit_complexity_encoding) (km σ₁ degree_param_2 : ℕ) {delta_integrality_condition : Type}
    [Fintype delta_integrality_condition] (f : (delta_integrality_condition → galois_setting l) → weight_data) : augmented_filter_structure :=
  ⟨make_model_from_predicate h D₀ equiv_fin_to_finsupp, delta_integrality_condition, z, ⟨1, 0, z, .refl _, le_rfl⟩, P, p, 0, km, σ₁, degree_param_2, f⟩

def good_data_structure_homogeneous_approximation_4.lift_operator {A : Type} (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (arg : C → A → bool_vec T × (Pl ⊕ U)) (φ : C → (A → F) → weight_data)
    (t₀ : A) : good_data_structure_homogeneous_approximation_4 C A Pl U → Bool → (Option A → galois_setting l) → weight_data
  | .inl c, false => fun a => is_unit_of_is_unit_submodule (a (some c.2) = a none)
  | .inl c, true => if c.2 = t₀ then fun a => ∏ q, φ c.1 fun r => a (some r) (q + (ε.symm (arg c.1 r).1).2) else 1
  | .inr _, _ => 1

lemma good_data_structure_homogeneous_approximation_4.product_decomposition_of_per_col {A : Type} [Fintype A] (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (arg : C → A → bool_vec T × (Pl ⊕ U))
    (φ : C → (A → F) → weight_data) (t₀ : A) (a : good_data_structure_homogeneous_approximation_4 C A Pl U × bool_vec T' → Option A → galois_setting l) :
    ∏ v, ∏ b, good_data_structure_homogeneous_approximation_4.lift_operator ε arg φ t₀ v.1 b (a v) = is_unit_of_is_unit_submodule (∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none) *
      ∏ g, ∏ c, ∏ q, φ c fun r => a (.inl (c, t₀), g) (some r) (q + (ε.symm (arg c r).1).2) := by
  rw [Fintype.prod_prod_type_right]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, good_data_structure_homogeneous_approximation_4.lift_operator, ite_apply, Pi.one_apply,
    prod_const_one, mul_one, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_ite_eq_ite_all]
  rw [mul_comm]
  exact congrArg (· * _) (prop_to_field_indicator_iff ⟨fun h c t g => h g (c, t), fun h g c => h c.1 c.2 g⟩)

lemma card_of_index_set : card (@mass_structure vector_entries_in_subring) = vector_entries_in_subring.a + 3 := by simp [add_comm]

lemma main_symmetry_reduction (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) (hm : 2 * 2 ^ l ≤ equiv_fin_to_finsupp) (ha : vector_entries_in_subring.a + 3 ≤ z) {P : approx_params} {p : parameter_tuple_circuit_complexity_encoding}
    (hV : vector_entries_in_subring.density_condition_good_points_density D₀ 0 P.i₀) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) (arg : C → @mass_structure vector_entries_in_subring → bool_vec T × (Pl ⊕ U))
    (rel : C → @circuit_element vector_entries_in_subring) {f : (bool_vec T → Pl → F) → weight_data}
    (hf : ∀ x, f x = ∑ u : bool_vec T → U → F, ∏ g, ∏ c, @circuit_element.ev vector_entries_in_subring (rel c) fun t =>
      Sum.elim (x (g + (arg c t).1)) (u (g + (arg c t).1)) (arg c t).2)
    {σ : Equiv.Perm (good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U)} {ρ : Equiv.Perm (@mass_structure vector_entries_in_subring)} (s1 : ∀ p, good_data_structure_homogeneous_approximation_4.family_restrict_to_inr arg (σ p) = good_data_structure_homogeneous_approximation_4.family_restrict_to_inr arg p)
    (s2 : ∀ (β : Type) (w : _ → β), (∀ p, w p = w (σ p)) → ∀ p q, good_data_structure_homogeneous_approximation_4.family_restrict_to_inr arg q = good_data_structure_homogeneous_approximation_4.family_restrict_to_inr arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : _ → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') (full_data_transcendence_bounded_freeness : (Empty → F) → Prop)
    {f' : (Pl × bool_vec T' → galois_setting l) → weight_data} (hf' : ∀ x, f' x = f fun g q => x (q, (ε.symm g).1) (ε.symm g).2) :
    valuation_compatible_data (make_problem_instance h D₀ equiv_fin_to_finsupp z P p km σ₁ degree_param_2 f') 0 (card (good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U × bool_vec T') * (vector_entries_in_subring.a + 6)) full_data_transcendence_bounded_freeness (fun _ => f')
      fun _ (a : good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U × bool_vec T' → Option (@mass_structure vector_entries_in_subring) → galois_setting l) =>
        is_unit_of_is_unit_submodule ((∀ p g, a (p, g) none = a (σ p, g + (good_data_structure_homogeneous_approximation_4.sqrt_2 ε arg p - good_data_structure_homogeneous_approximation_4.sqrt_2 ε arg (σ p))) none) ∧
          ∀ p g r, a (p, g) (some r) = a (good_data_structure_homogeneous_approximation_4.primrec_mod_three ρ p, g) (some r)) := by
  have total_scale := hz.out
  refine ⟨Bool, inferInstance, fun v i _ => good_data_structure_homogeneous_approximation_4.succ_from_bound v i, fun v b _ => good_data_structure_homogeneous_approximation_4.lift_operator ε arg (fun c => @circuit_element.ev vector_entries_in_subring (rel c))
    (.inl 0) v.1 b, by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]; omega, by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]; omega,
    fun _ _ => (computable_with_exp_bound.const _).mono (by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]) zero_le, fun _ _ => (computable_with_exp_bound.const _).mono (by simp [growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]) zero_le,
    ?_, fun κ _ => ?_, fun κ o => good_data_structure_homogeneous_approximation_4.unique_preimage_of_pl_pair o, fun κ x => ?_⟩
  · rintro ⟨c | c, g⟩ (_ | _) _
    · exact bounded_module_condition_bounded_approximation_arrays.eq h ..
    · simp only [good_data_structure_homogeneous_approximation_4.lift_operator]
      split_ifs
      exacts [bounded_module_condition_bounded_approximation_arrays.factorization_into_roots h hV hm (rel c.1) some _, bounded_module_condition_bounded_approximation_arrays.one_2]
    all_goals exact bounded_module_condition_bounded_approximation_arrays.one_2
  · refine (sum_le_card_nsmul _ _ (card (Option (@mass_structure vector_entries_in_subring)) + card Bool) fun v _ =>
      add_le_add (card_le_univ _) (card_le_univ _)).trans ?_
    rw [Fintype.card_option, card_of_index_set, Fintype.card_bool]
    exact le_rfl
  · dsimp only
    rw [hf', hf]
    simp only [← good_data_structure_homogeneous_approximation_4.product_reindexing_identity_state_evaluation_encoding_2 ε arg x (fun c => @circuit_element.ev vector_entries_in_subring (rel c)) (.inl 0)]
    refine (good_data_structure_homogeneous_approximation_4.sum_reindexing_lemma ε arg x s1 s2 r2 fun a => ∏ g, ∏ c, ∏ q, @circuit_element.ev vector_entries_in_subring (rel c) fun r =>
      a (.inl (c, .inl 0), g) (some r) (q + (ε.symm (arg c r).1).2)).trans (sum_congr rfl fun a _ => ?_)
    rw [prod_mul_distrib, prod_ite_eq_ite_all, good_data_structure_homogeneous_approximation_4.product_decomposition_of_per_col, ← mul_assoc, mul_right_comm, prop_to_field_indicator_mul, prop_to_field_indicator_mul]
    exact congrArg (· * _) (prop_to_field_indicator_iff ⟨fun k => ⟨⟨k.1, k.2⟩, k.3, k.4⟩, fun k => ⟨k.1.1, k.1.2, k.2.1, k.2.2⟩⟩)

lemma bound_on_cardinality {A : Type} [Fintype A] {y : ℕ} (hA : 3 ≤ card A) (hy : 1 ≤ y) (hP : card Pl ≤ y) (hU : card U ≤ y)
    (hC : card C ≤ y) : card (good_data_structure_homogeneous_approximation_4 C A Pl U) ≤ 2 * card A * y := by
  have := Nat.mul_le_mul_right (card A) hC
  have := Nat.mul_le_mul_right y hA
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  nlinarith

theorem index_pair_zero_level (h : module_satisfies_condition_at_valuation 𝓜 vector_entries_in_subring) (hm : 2 * 2 ^ l ≤ equiv_fin_to_finsupp) (ha : vector_entries_in_subring.a + 3 ≤ z) {P : approx_params} {p : parameter_tuple_circuit_complexity_encoding}
    (hV : vector_entries_in_subring.density_condition_good_points_density D₀ 0 P.i₀) {D : Type} [Fintype D] (hD : 4 ≤ card D) (ε : bool_vec T' × bool_vec l ≃+ bool_vec T) {y : ℕ}
    (hy : 1 ≤ y) (hP : card Pl ≤ y) {f : (bool_vec T → Pl → F) → weight_data} (hf : @expressible_by_small_shifted_circuit vector_entries_in_subring _ _ y f) {B : ℕ}
    (hB : B = card D * (2 * ((vector_entries_in_subring.a + 3) ^ 2 * y * 2 ^ T'))) :
    T_structure (make_problem_instance h D₀ equiv_fin_to_finsupp z P p km σ₁ degree_param_2 fun x : Pl × bool_vec T' → galois_setting l => f fun g q => x (q, (ε.symm g).1) (ε.symm g).2)
      0 D 0 B (vector_entries_in_subring.a + 3) (2 * (vector_entries_in_subring.a + 3) * y) T' B (B ^ 2) := by
  obtain ⟨U, C, _, _, arg, rel, h1, h2, h3⟩ := hf
  obtain ⟨σ, s1, s2⟩ := exists_perm_preserving_v (good_data_structure_homogeneous_approximation_4.family_restrict_to_inr arg)
  obtain ⟨ρ, r2⟩ := projection_preserves_submodule (@mass_structure vector_entries_in_subring)
  obtain ⟨β, hβ⟩ : ∃ β : D → Bool, β.Surjective := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Bool) (β := D) (le_trans (by simp) hD)
    exact ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨α, hα⟩ : ∃ α, α = vector_entries_in_subring.a + 3 := ⟨_, rfl⟩
  let en : Fin α ≃ @mass_structure vector_entries_in_subring := (Fintype.equivFinOfCardEq (card_of_index_set.trans hα.symm)).symm
  have hY : card (good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U) ≤ 2 * α * y := by
    simpa only [card_of_index_set, hα] using bound_on_cardinality (A := @mass_structure vector_entries_in_subring) (card_of_index_set ▸ Nat.le_add_left ..) hy hP h1 h2
  have hX : card (good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U × bool_vec T') * α ≤ 2 * (α ^ 2 * y * 2 ^ T') := by
    rw [Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hY (by simp : _ ≤ 2 ^ T'))).trans_eq (by ring)
  have hS := main_symmetry_reduction (km := km) (σ₁ := σ₁) (degree_param_2 := degree_param_2) (p := p) h hm ha hV ε arg rel h3 s1 s2 r2 (good_basis_data σ₁ nofun)
    fun _ => rfl
  rw [← hα] at hB ha ⊢
  generalize hN : card (good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U × bool_vec T') = w_field_2 at hX hS
  have hB' : card D * (w_field_2 * α) ≤ B := hB ▸ Nat.mul_le_mul_left _ hX
  have integrality_adjoint_kernel : 4 * (w_field_2 * α) ≤ B := (Nat.mul_le_mul_right _ hD).trans hB'
  have hl : ∀ k, cond (β k) α 1 ≤ α := fun k => by cases β k; exacts [by simp; omega, le_rfl]
  let π : Bool → Equiv.Perm (good_data_structure_homogeneous_approximation_4 C (@mass_structure vector_entries_in_subring) Pl U × bool_vec T') := fun b => Equiv.prodShear (cond b (good_data_structure_homogeneous_approximation_4.primrec_mod_three ρ) σ) fun p =>
    Equiv.addRight (cond b 0 (good_data_structure_homogeneous_approximation_4.sqrt_2 ε arg p - good_data_structure_homogeneous_approximation_4.sqrt_2 ε arg (σ p)))
  let cell : Bool → Fin z → Option (@mass_structure vector_entries_in_subring) := fun b j =>
    cond b (if e : j.1 < α then some (en ⟨j, e⟩) else none) none
  refine ⟨_, _, ⟨(.inr none, 0)⟩, fun k => π (β k), card D * (w_field_2 * α ^ 2), ?_, ⟨_, _, .refl _, hY, fun k =>
    mem_centralizer_iff_sorting_network_permutation_bounds.2 ⟨_, fun p => cond (β k) 0 (good_data_structure_homogeneous_approximation_4.sqrt_2 ε arg p - good_data_structure_homogeneous_approximation_4.sqrt_2 ε arg (σ p)), fun _ _ => rfl⟩⟩,
    ⟨Empty, Option (@mass_structure vector_entries_in_subring), inferInstance, inferInstance, fun k _ => cell (β k), fun k _ _ => cond (β k) α 1, nofun,
      _, by simp, main_data_structure_sieve_bilinear_intersection_axioms_2.Le_refl _, (hS.mono le_rfl ?_).congr fun ω a => prop_to_field_indicator_iff ?_, fun _ _ => with_gamma_bound.const _,
      fun k _ _ => ?_, fun ω _ => ?_⟩, ?_⟩
  · rw [hN, Nat.cast_le]
    nlinarith [Nat.zero_le (w_field_2 * vector_entries_in_subring.a)]
  · nlinarith [Nat.zero_le (w_field_2 * vector_entries_in_subring.a)]
  · refine (hβ.forall (p := fun b => ∀ o (j : Fin z), j.1 < cond b α 1 →
      a o (cell b j) = a (π b o) (cell b j))).symm.trans (Bool.forall_bool.trans (and_congr ?_ ?_))
    · exact ⟨fun k p g => k (p, g) ⟨0, by omega⟩ one_pos, fun k o _ _ => k o.1 o.2⟩
    · refine ⟨fun k p g r => ?_, fun k o j hj => ?_⟩
      · simpa [cell, π] using k (p, g) ⟨en.symm r, (en.symm r).2.trans_le ha⟩ (en.symm r).2
      · simpa [cell, π, show j.1 < α from hj] using k o.1 o.2 (en ⟨j, hj⟩)
  · exact hl k
  · refine (sum_le_card_nsmul _ _ (w_field_2 * α ^ 2 : ℝ) fun k _ => (sum_le_card_nsmul _ _ (α ^ 2 : ℝ) fun o _ => ?_).trans
      (by rw [card_univ, hN, nsmul_eq_mul])).trans (by rw [card_univ, nsmul_eq_mul])
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hl k)) 2
  · rw [hN]
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 hB') 2)
    push_cast
    ring

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
