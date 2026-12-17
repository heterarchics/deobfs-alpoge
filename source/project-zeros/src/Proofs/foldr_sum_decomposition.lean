module

public import Proofs.sieve_predicate_ops
public import Proofs.predicate_height_bounds
public import Proofs.product_type_equivalence
public import Proofs.approximation_transfer_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

section Flat

variable {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {K : Set X}

theorem foldr_binary_op_membership (hK : convex_hull_like_set K) {l : List X} (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact hK.zero
  | cons a l ih =>
    exact hK.box _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldr_permutation_invariance_admissible_function_sieve (hK : convex_hull_like_set K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    simp only [List.foldr_cons]
    have hf : l.foldr (· ⊞₂ ·) 0 ∈ K := foldr_binary_op_membership hK fun x hx => hl x (by simp [hx])
    rw [← hK.associativity_x (hl b (by simp)) (hl a (by simp)) hf, ← hK.associativity_x (hl a (by simp)) (hl b (by simp)) hf,
      op_commutativity a b]
  | trans e₁ _ ih₁ ih₂ =>
    exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

theorem foldr_append_decomposition (hK : convex_hull_like_set K) {l l' : List X} (hl : ∀ x ∈ l, x ∈ K)
    (hl' : ∀ x ∈ l', x ∈ K) :
    (l ++ l').foldr (· ⊞₂ ·) 0 = l.foldr (· ⊞₂ ·) 0 ⊞₂ l'.foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih fun x hx => hl x (by simp [hx]), hK.associativity_x (hl a (by simp))
      (foldr_binary_op_membership hK fun x hx => hl x (by simp [hx])) (foldr_binary_op_membership hK hl')]

theorem sum_decomposition_via_equiv_admissible_function_sieve {σ σ' σ'' : Type} [Fintype σ] [Fintype σ'] [Fintype σ''] (hK : convex_hull_like_set K)
    (d : σ' ⊕ σ'' ≃ σ) {u : σ → X} (hu : ∀ α, u α ∈ K) :
    span_of_finset_pairwise Finset.univ u =
      span_of_finset_pairwise Finset.univ (fun a => u (d (Sum.inl a))) ⊞₂ span_of_finset_pairwise Finset.univ (fun b => u (d (Sum.inr b))) := by
  unfold span_of_finset_pairwise
  have e₁ : (Finset.univ : Finset σ').toList.map (fun a => u (d (Sum.inl a))) =
      ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).map u := by
    simp [List.map_map, Function.comp_def]
  have e₂ : (Finset.univ : Finset σ'').toList.map (fun b => u (d (Sum.inr b))) =
      ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).map u := by
    simp [List.map_map, Function.comp_def]
  rw [e₁, e₂, ← foldr_append_decomposition hK (by simp [hu]) (by simp [hu]), ← List.map_append]
  refine foldr_permutation_invariance_admissible_function_sieve hK (List.Perm.map u ?_) (by simp [hu])
  have hn₁ : ((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inl_injective)
  have hn₂ : ((Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup :=
    (Finset.nodup_toList _).map (d.injective.comp Sum.inr_injective)
  have hn : (((Finset.univ : Finset σ').toList.map (fun a => d (Sum.inl a))) ++
      (Finset.univ : Finset σ'').toList.map (fun b => d (Sum.inr b))).Nodup := by
    refine List.nodup_append.2 ⟨hn₁, hn₂, ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    simp
  rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn]
  intro α
  simp only [Finset.mem_toList, Finset.mem_univ, true_iff, List.mem_append, List.mem_map]
  rcases hα : d.symm α with a | b
  · exact Or.inl ⟨a, by simp, by rw [← hα]; simp⟩
  · exact Or.inr ⟨b, by simp, by rw [← hα]; simp⟩

end Flat

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem section_map_identity {Γ : Type} {Z : product_finite_type → Γ} {u : w.A.M.F} (hu : probabilistic_independence_bounds.stabilizer_of_coloring Z u) : preserves_truncation Z u = u := by
  unfold preserves_truncation
  exact katet_metric_space.proj_of_mem_eq_self (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed Z).1 (fixed_set_of_cocycle_nonempty_closed Z).2) hu

section Drop

variable {σ σ' σ'' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ'']
  [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ) {q : σ → ℕ} [∀ α, NeZero (q α)]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem box_eval_left_injection (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (a : σ') : box_sum_decompose d V (d (Sum.inl a)) = V.1 a := by
  simp [box_sum_decompose]

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem box_eval_right_injection (V : Box (fun a : σ' => q (d (Sum.inl a))) × Box (fun b : σ'' => q (d (Sum.inr b))))
    (b : σ'') : box_sum_decompose d V (d (Sum.inr b)) = V.2 b := by
  simp [box_sum_decompose]

theorem y_component_sum_decomposition (F : ∀ α, approximation_data_field_sieve_construction w (ZMod (q α))) (X : product_finite_type → Box fun a : σ' => q (d (Sum.inl a)))
    (hX : uniform_random_variable X) : (map_box_to_summand d (approximation_data_field_sieve_construction.iInf_mem_x F)).Y X = (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU, hUX⟩ := exists_independent_rename (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  have h_x_le_u : uniform_random_variable (shifted_pair X U) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hU, hUX.symm⟩
  have hV : uniform_random_variable fun o => box_sum_decompose d (shifted_pair X U o) := composition_preserves_property_predicate_height_bounds (box_sum_decompose_is_valid d) _ h_x_le_u
  have one_point_weighted_sum_probabilistic_independence_bounds := indep_pi_iff (E := fun α o => box_sum_decompose d (shifted_pair X U o) α) |>.1 hV
  have h_alpha_coord_eq : ∀ α, is_nonpositive_on_special_set ((F α).Y fun o => box_sum_decompose d (shifted_pair X U o) α) ∧
      probabilistic_independence_bounds.stabilizer_of_coloring (fun o => box_sum_decompose d (shifted_pair X U o) α) ((F α).Y fun o => box_sum_decompose d (shifted_pair X U o) α) :=
    fun α => ⟨zero_norm_implies_special_property ((F α).mean _ (one_point_weighted_sum_probabilistic_independence_bounds.1 α)), (F α).fix _ (one_point_weighted_sum_probabilistic_independence_bounds.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := exists_normed_set_containing_family one_point_weighted_sum_probabilistic_independence_bounds.2 h_alpha_coord_eq
  have h_weyl_norm : (fun a => (F (d (Sum.inl a))).Y fun o => box_sum_decompose d (shifted_pair X U o) (d (Sum.inl a))) =
      fun a => (F (d (Sum.inl a))).Y fun o => X o a := by
    funext a
    congr 1
    funext o
    exact box_eval_left_injection d _ a
  have h_annulus_bound : (fun b => (F (d (Sum.inr b))).Y fun o => box_sum_decompose d (shifted_pair X U o) (d (Sum.inr b))) =
      fun b => (F (d (Sum.inr b))).Y fun o => U o b := by
    funext b
    congr 1
    funext o
    exact box_eval_right_injection d _ b
  have hfix : probabilistic_independence_bounds.stabilizer_of_coloring X ((approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))).Y X) :=
    (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))).fix X hX
  have stabilizer_fixed_pt_2 : probabilistic_independence_bounds.stabilizer_of_coloring U ((approximation_data_field_sieve_construction.iInf_mem_x fun b => F (d (Sum.inr b))).Y U) :=
    (approximation_data_field_sieve_construction.iInf_mem_x fun b => F (d (Sum.inr b))).fix U hU
  have h_param_bound_7 : is_nonpositive_on_special_set ((approximation_data_field_sieve_construction.iInf_mem_x fun b => F (d (Sum.inr b))).Y U) :=
    zero_norm_implies_special_property ((approximation_data_field_sieve_construction.iInf_mem_x fun b => F (d (Sum.inr b))).mean U hU)
  rw [map_box_to_summand, push_y_evaluates_component _ X U h_x_le_u]
  change preserves_truncation X (span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => box_sum_decompose d (shifted_pair X U o) α) = _
  rw [sum_decomposition_via_equiv_admissible_function_sieve hK d hxK, h_weyl_norm, h_annulus_bound, op_commutativity]
  change preserves_truncation X ((approximation_data_field_sieve_construction.iInf_mem_x fun b => F (d (Sum.inr b))).Y U ⊞₂ (approximation_data_field_sieve_construction.iInf_mem_x fun a => F (d (Sum.inl a))).Y X) = _
  rw [projection_ignores_independent_summand hUX (fun _ _ e => e) h_param_bound_7 stabilizer_fixed_pt_2 hfix, section_map_identity hfix]

theorem map_congruence_equal_functions {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {f g : Γ' → Γ} (hfg : f = g)
    (hf : probabilistic_independence_bounds.uniform_fiber_cardinality f) (hg : probabilistic_independence_bounds.uniform_fiber_cardinality g) (y : approximation_data_field_sieve_construction w Γ) : preimage_2 f hf y = preimage_2 g hg y := by
  subst hfg
  rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
theorem box_map_inverse_characterization : (box_sum_decompose d (q := q)) = fun V => (zmod_equidistribution_main.pi_zmod_sum_equiv_prod d.symm q).symm V := by
  funext V α
  obtain ⟨s, rfl⟩ := d.surjective α
  rcases s with a | b
  · rw [box_eval_left_injection]
    show V.1 a = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inl a))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl
  · rw [box_eval_right_injection]
    show V.2 b = Equiv.piCongrLeft (fun α => ZMod (q α)) d.symm.symm
      ((Equiv.sumPiEquivProdPi fun s => ZMod (q (d.symm.symm s))).symm V) (d.symm.symm (Sum.inr b))
    rw [Equiv.piCongrLeft_apply_apply]
    rfl

theorem transform_equals_symm_map (y : approximation_data_field_sieve_construction w (Box q)) : map_box_to_summand d y = zmod_equidistribution_main.project_to_left_summand d.symm y := by
  unfold map_box_to_summand zmod_equidistribution_main.project_to_left_summand
  congr 1
  exact map_congruence_equal_functions (box_map_inverse_characterization d) _ _ _

end Drop

theorem concentration_bound_monotone {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))} {lo U U' δ δ' : ℝ} (hy : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U δ)
    (hU : U' ≤ U) (hδ : δ ≤ δ') : zmod_equidistribution_main.lwe_rounding_error_bound sc p y lo U' δ' := by
  intro Q _ hQ hQl J
  obtain ⟨hb, hd⟩ := hy Q hQ (fun α => ⟨(hQl α).1, (hQl α).2.trans hU⟩) J
  exact ⟨hb, fun A X h_mul_le_16 => (hd A X h_mul_le_16).trans (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))⟩

theorem exists_log_bounded_integer {q : ℕ} (hq : 1 ≤ q) {T lo U : ℝ} (hT : 100 ≤ T)
    (tail_in_u : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have t_pow_le_truncation : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have ha : (1 : ℝ) ≤ q * T ^ 10 := by nlinarith
  set M := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hM1 : 1 ≤ M := ha.trans (le_max_left _ _)
  have m_q_transpose_inv : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have le_maximal : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    linarith
  have q_pos_3 : (0 : ℝ) < ⌈M⌉₊ := by linarith
  refine ⟨⌈M⌉₊, by exact_mod_cast q_pos_3, (le_max_left _ _).trans m_q_transpose_inv, ?_, ?_⟩
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log ⌈M⌉₊ := Real.log_le_log (Real.exp_pos lo) ((le_max_right _ _).trans m_q_transpose_inv)
  · have h_log_abs_norm : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have h_log_nonneg_30 : 0 ≤ Real.log T := Real.log_nonneg analytic_approx
    have h_log_nonneg_16 : Real.log M ≤ max (Real.log q + 10 * Real.log T) lo := by
      rcases le_total ((q : ℝ) * T ^ 10) (Real.exp lo) with hle | hle
      · rw [hM, max_eq_right hle, Real.log_exp]
        exact le_max_right _ _
      · rw [hM, max_eq_left hle, Real.log_mul (by linarith : (0 : ℝ) < q).ne'
          (pow_pos (by linarith : (0 : ℝ) < T) 10).ne', Real.log_pow]
        push_cast
        exact le_max_left _ _
    calc Real.log ⌈M⌉₊ ≤ Real.log (2 * M) := Real.log_le_log q_pos_3 le_maximal
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) (by linarith)
      _ ≤ U := by
        rcases le_total (Real.log q + 10 * Real.log T) lo with hle | hle
        · rw [max_eq_right hle] at h_log_nonneg_16
          linarith
        · rw [max_eq_left hle] at h_log_nonneg_16
          linarith

end spectral_character_approximation.canonical_submodule_pair
