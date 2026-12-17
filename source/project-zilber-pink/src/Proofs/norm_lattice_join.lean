module

public import Proofs.bounded_linear_equivalence
public import Proofs.poly_module_submodule_basis

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.Top
open normed_smul_metric_space

section Cone
variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X]
theorem norm_separation_implies_equality {x y : X} (hx : p_adic_norm_formula x ^ 2 ≤ fin_sum_inclusion x y) (hy : p_adic_norm_formula y ^ 2 ≤ fin_sum_inclusion x y) : x = y :=
  dist_le_zero.1 (by nlinarith [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure x y, dist_nonneg (x := x) (y := y)])

variable [katet_metric_space X]
theorem norm_addition_formula (x y : X) : fin_sum_inclusion x (x ⊞₂ y) = p_adic_norm_formula x ^ 2 + fin_sum_inclusion x y := by
  have h := normed_smul_metric_space.dist_sq_expansion_normed_cone_structure x (x ⊞₂ y)
  rw [normed_smul_metric_space.dist_op_right, normed_smul_metric_space.norm_sq_expansion] at h
  linarith

theorem lattice_swap_under_triangle_inequality {x y z : X} (hx : fin_sum_inclusion x (y ⊞₂ z) ≤ fin_sum_inclusion x y + fin_sum_inclusion x z)
    (hy : fin_sum_inclusion y (x ⊞₂ z) ≤ fin_sum_inclusion y x + fin_sum_inclusion y z) :
    x ⊞₂ (y ⊞₂ z) = y ⊞₂ (x ⊞₂ z) := by
  refine norm_separation_implies_equality ?_ ?_ <;> linarith [additive_pairing (x ⊞₂ (y ⊞₂ z)) y (x ⊞₂ z), additive_pairing x y z,
    additive_pairing (x ⊞₂ (y ⊞₂ z)) x z, norm_addition_formula x (y ⊞₂ z), additive_pairing y x (y ⊞₂ z), norm_addition_formula y z,
    additive_pairing z x (y ⊞₂ z), additive_pairing z y z, norm_sq_eq_sq_norm z, norm_sq_expansion x (y ⊞₂ z), norm_sq_expansion y z,
    norm_sq_expansion y (x ⊞₂ z), norm_sq_expansion x z,
    hermitian_trace_form_symmetric x y, hermitian_trace_form_symmetric x z, hermitian_trace_form_symmetric y z, hermitian_trace_form_symmetric (x ⊞₂ (y ⊞₂ z)) x, hermitian_trace_form_symmetric (x ⊞₂ (y ⊞₂ z)) y,
    hermitian_trace_form_symmetric (x ⊞₂ (y ⊞₂ z)) z]

end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M}
  (Q : single_map_equivalence_data a)

def e_is_idempotent : ℝ := p_adic_norm_formula (Q.F (e p 0)) ^ 2

private theorem equivariant_map_additive (g : eventually_basis_fixing_subgroup p) (z w : M.F) : a.to_module_map g (z ⊞₂ w) = a.to_module_map g z ⊞₂ a.to_module_map g w :=
  map_preserves_addition_matroid_filtration_valuation _ _ z w


theorem F_d_equals_f0 {d : finsupp_zmod_p p} (hd : d ≠ 0) : p_adic_norm_formula (Q.F d) ^ 2 = e_is_idempotent Q := by
  obtain ⟨g, hg, -⟩ := eventually_disjoint_from_finite_set (B := ⊥) (d := d) (by simpa using hd)
  rw [e_is_idempotent, ← hg, ← Q.module_map_equiv g _ (basis_ne_zero_x 0)]
  exact congrArg (· ^ 2) (isometry_preserves_norm_probabilistic_independence_bounds_4 _ _ _)

theorem norm_nonneg_on_nonzero {u v : finsupp_zmod_p p} (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) : 0 ≤ fin_sum_inclusion (Q.F u) (Q.F v) := by
  by_cases huv : v ∈ row_update_single u
  · obtain ⟨c, rfl⟩ := mem_span_singleton.1 huv
    rw [Q.f_map_smul c u fun hc => boolean_component_weight (by simp [hc]), normed_smul_metric_space.norm_sq_eq_sq_norm]
    positivity
  obtain ⟨g, h0, h1⟩ := pair_sum_bound hu huv
  rw [← h0, ← h1, ← Q.module_map_equiv g _ (basis_ne_zero_x 0), ← Q.module_map_equiv g _ (basis_ne_zero_x 1), hermitian_trace_form_symmetric]
  exact ((preserves_inner_product _ _ _ _).trans Q.inner_product_zero).ge

theorem flat {u v : finsupp_zmod_p p} (boolean_component_weight : v ≠ 0) (hu : u ∉ row_update_single v) :
    Q.F (u + v) ⊞₂ Q.F v = Q.F u ⊞₂ Q.F v := by
  obtain ⟨g, h0, h1⟩ := pair_sum_bound boolean_component_weight hu
  have := congrArg (a.to_module_map g) Q.f_add_indep_swap
  rwa [equivariant_map_additive, equivariant_map_additive, Q.module_map_equiv g _ fun h => by simpa using congrArg (dual_eval_map p 0) h,
    Q.module_map_equiv g _ (basis_ne_zero_x 1), Q.module_map_equiv g _ (basis_ne_zero_x 0),
    map_add, h0, h1] at this

inductive greedy_basis_inductive : multiplicative_submultiplicative p → M.F → Prop
  | bot : greedy_basis_inductive ⊥ 0
  | step {B x d} : greedy_basis_inductive B x → d ∉ B → greedy_basis_inductive (row_update_single d ⊔ B) (Q.F d ⊞₂ x)

variable {Q} {B C : multiplicative_submultiplicative p} {x y ξ : M.F} {d : finsupp_zmod_p p}
theorem not_in_basis_implies_nonzero (hd : d ∉ B) : d ≠ 0 := by
  rintro rfl
  exact hd (zero_mem _)

theorem exists_good_vector (Q : single_map_equivalence_data a) (B : multiplicative_submultiplicative p) [FiniteDimensional (ZMod p) B] : ∃ x, greedy_basis_inductive Q B x :=
  induction_from_shifted_base (P := fun D => ∃ x, greedy_basis_inductive Q D x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, hx⟩ =>
    ⟨_, hx.step hd⟩

namespace greedy_basis_inductive
theorem fin (h : greedy_basis_inductive Q B x) : FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step => exact Submodule.finiteDimensional_sup _ _

theorem map (h : greedy_basis_inductive Q B x) (g : eventually_basis_fixing_subgroup p) : greedy_basis_inductive Q (B.map g.1.toLinearMap) (a.to_module_map g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, show a.to_module_map g 0 = 0 from map_preserves_zero_matroid_filtration_valuation _ _]; exact .bot
  | @step B x d h hd ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, equivariant_map_additive,
      Q.module_map_equiv g d (not_in_basis_implies_nonzero hd)]
    exact ih.step fun hm => hd (by obtain ⟨w, hw, h_wd_eq⟩ := mem_map.1 hm; rwa [← g.1.injective h_wd_eq])

theorem group_action_fixes_z (h : greedy_basis_inductive Q B x) {g : eventually_basis_fixing_subgroup p} (hg : ∀ v ∈ B, g.1 v = v) : a.to_module_map g x = x := by
  induction h with
  | bot => exact map_preserves_zero_matroid_filtration_valuation _ _
  | @step B x d h hd ih =>
    rw [equivariant_map_additive, Q.module_map_equiv g d (not_in_basis_implies_nonzero hd), hg d (mem_sup_left (mem_span_singleton_self d)),
      ih fun w hw => hg w (mem_sup_right hw)]

theorem metric_inequality_base_case (h : greedy_basis_inductive Q B x) {t : ℝ} (ht : ∀ u ∈ B, u ≠ 0 → t ≤ fin_sum_inclusion ξ (Q.F u)) :
    t * finrank (ZMod p) B ≤ fin_sum_inclusion ξ x := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [adjoin_vector_increases_dim_by_one hd, mul_add, mul_one]
    linarith [ht d (mem_sup_left (mem_span_singleton_self d)) (not_in_basis_implies_nonzero hd),
      ih fun w hw => ht w (mem_sup_right hw), additive_pairing ξ (Q.F d) x]

theorem good_vector_norm_nonneg (h : greedy_basis_inductive Q B x) (hd : d ≠ 0) : 0 ≤ fin_sum_inclusion (Q.F d) x := by
  simpa using h.metric_inequality_base_case fun w _ hw => norm_nonneg_on_nonzero Q hd hw

variable (hQ : Q.support_function_maximizer_membership)
include hQ
theorem multidim_character_sum (h : greedy_basis_inductive Q B x) (hd : d ∉ B) : fin_sum_inclusion (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.good_vector_norm_nonneg (not_in_basis_implies_nonzero hd))
  obtain ⟨g, hg, h_integrable_10⟩ := eventually_disjoint_from_finite_set hd
  rw [← hg, ← Q.module_map_equiv g _ (basis_ne_zero_x 0), ← group_action_on_matroid.group_action_identity_group_action_on_filtration (a := a) (x := x), ← mul_inv_cancel g,
    group_action_on_matroid.group_action_mul_group_action_on_filtration]
  exact (preserves_inner_product _ _ _ _).trans_le <| hQ _ <| by
    filter_upwards [h_integrable_10] with n hn using (h.map g⁻¹).group_action_fixes_z hn

theorem norm_sq_of_G_eq_j_times_v (h : greedy_basis_inductive Q B x) : p_adic_norm_formula x ^ 2 = e_is_idempotent Q * finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | @step B x d h hd ih =>
    have := h.fin
    rw [norm_sq_expansion, ih, F_d_equals_f0 Q (not_in_basis_implies_nonzero hd), h.multidim_character_sum hQ hd, adjoin_vector_increases_dim_by_one hd]
    ring

theorem swap {u v : finsupp_zmod_p p} (h : greedy_basis_inductive Q C x) (hu : u ∉ C) (boolean_component_weight : v ∉ row_update_single u ⊔ C) :
    Q.F v ⊞₂ (Q.F u ⊞₂ x) = Q.F u ⊞₂ (Q.F v ⊞₂ x) := by
  have hu0 := not_in_basis_implies_nonzero hu
  have cons_le_sum_pairs := not_in_basis_implies_nonzero boolean_component_weight
  apply lattice_swap_under_triangle_inequality
  · rw [(h.step hu).multidim_character_sum hQ boolean_component_weight]
    linarith [norm_nonneg_on_nonzero Q cons_le_sum_pairs hu0, h.good_vector_norm_nonneg cons_le_sum_pairs]
  · rw [(h.step fun h_v_cond => boolean_component_weight (mem_sup_right h_v_cond)).multidim_character_sum hQ (span_membership_asymmetry hu boolean_component_weight)]
    linarith [norm_nonneg_on_nonzero Q hu0 cons_le_sum_pairs, h.good_vector_norm_nonneg hu0]

private theorem unique_solution_with_bound (h : greedy_basis_inductive Q B x) (lines : ∀ u ∈ B, u ≠ 0 → e_is_idempotent Q ≤ fin_sum_inclusion x (Q.F u))
    (h' : greedy_basis_inductive Q B y) :
    x = y := by
  have := h'.metric_inequality_base_case lines
  exact norm_separation_implies_equality (by rwa [h.norm_sq_of_G_eq_j_times_v hQ]) (by rwa [h'.norm_sq_of_G_eq_j_times_v hQ])

theorem bound_from_predicate (h : greedy_basis_inductive Q B x) : ∀ d ∈ B, d ≠ 0 → e_is_idempotent Q ≤ fin_sum_inclusion x (Q.F d) := by
  suffices ∀ n, ∀ {B x}, greedy_basis_inductive Q B x → finrank (ZMod p) B = n → ∀ d ∈ B, d ≠ 0 →
      e_is_idempotent Q ≤ fin_sum_inclusion x (Q.F d) from this _ h rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro D z h hn w hw hw0
  cases h with
  | bot => exact absurd ((mem_bot _).1 hw) hw0
  | @step B x v h boolean_component_weight =>
  have := h.fin
  have cons_le_sum_pairs := not_in_basis_implies_nonzero boolean_component_weight
  have hlt : finrank (ZMod p) B < n := by
    rw [← hn, ← Nat.cast_lt (α := ℝ), adjoin_vector_increases_dim_by_one boolean_component_weight]
    linarith
  have extract_solution_from_related_config : ∀ u Y, u ≠ 0 → e_is_idempotent Q ≤ fin_sum_inclusion Y (Q.F w) → e_is_idempotent Q ≤ fin_sum_inclusion (Q.F u ⊞₂ Y) (Q.F w) :=
      fun u Y hu hY => by
    rw [hermitian_trace_form_symmetric] at hY ⊢
    linarith [additive_pairing (Q.F w) (Q.F u) Y, norm_nonneg_on_nonzero Q hw0 hu]
  by_cases hwB : w ∈ B
  · exact extract_solution_from_related_config v x cons_le_sum_pairs (ih _ hlt h rfl _ hwB hw0)
  obtain ⟨s, hs, t, ht, rfl⟩ := mem_sup.1 hw
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hs
  have hr : r ≠ 0 := fun h0 => hwB (by simpa [h0] using ht)
  by_cases height_of_finite_family_nonneg : t = 0
  · rw [height_of_finite_family_nonneg, add_zero, Q.f_map_smul r v hr, hermitian_trace_form_symmetric, norm_addition_formula, F_d_equals_f0 Q cons_le_sum_pairs]
    linarith [h.good_vector_norm_nonneg cons_le_sum_pairs]
  by_cases hle : B ≤ row_update_single t
  · have hB : B = row_update_single t := le_antisymm hle ((span_singleton_le_iff_mem _ _).2 ht)
    have hx : x = Q.F t := unique_solution_with_bound hQ h (ih _ hlt h rfl) (by
      rw [hB]; simpa [op_zero_right] using greedy_basis_inductive.bot.step (Q := Q) (d := t) (by simpa using height_of_finite_family_nonneg))
    rw [hx, ← Q.f_map_smul r v hr,
      ← flat Q height_of_finite_family_nonneg fun hm => hwB (hB ▸ add_mem hm (mem_span_singleton_self t)),
      hermitian_trace_form_symmetric, norm_addition_formula, F_d_equals_f0 Q hw0]
    linarith [norm_nonneg_on_nonzero Q hw0 height_of_finite_family_nonneg]
  obtain ⟨w', h_witness_exists, hwt⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨φ, -, hφ, hφt⟩ := nonzero_element_has_nonvanishing_functional hwt
  have phi_bound : φ w' ≠ 0 := hφ ▸ one_ne_zero
  have hsup := span_meet_kernel_eq_subspace h_witness_exists phi_bound
  set D := B ⊓ LinearMap.ker φ
  have : FiniteDimensional (ZMod p) D := Submodule.finiteDimensional_of_le inf_le_left
  have h_witness_67 : w' ∉ D := fun hm => phi_bound (mem_inf.1 hm).2
  have h_denominator_one : v ∉ D := fun hm => boolean_component_weight (mem_inf.1 hm).1
  obtain ⟨z, hz⟩ := exists_good_vector Q D
  rw [unique_solution_with_bound hQ h (ih _ hlt h rfl) (hsup ▸ hz.step h_witness_67), hz.swap hQ h_witness_67 (by rwa [hsup])]
  refine extract_solution_from_related_config w' _ (not_in_basis_implies_nonzero h_witness_67) (ih _ ?_ (hz.step h_denominator_one) rfl _ ?_ hw0)
  · rw [← Nat.cast_lt (α := ℝ), adjoin_vector_increases_dim_by_one h_denominator_one, ← kernel_intersection_dim_decreases_by_one_epsilon_choice_greedy_basis_3 h_witness_exists phi_bound]
    exact_mod_cast hlt
  · exact add_mem (mem_sup_left (smul_mem _ _ (mem_span_singleton_self v)))
      (mem_sup_right (mem_inf.2 ⟨ht, hφt t (mem_span_singleton_self t)⟩))

theorem lift_ae_eq_implies_eq (h : greedy_basis_inductive Q B x) (h' : greedy_basis_inductive Q B y) : x = y :=
  unique_solution_with_bound hQ h (h.bound_from_predicate hQ) h'

end greedy_basis_inductive

end entropy_decomposition_determinant.probabilistic_independence_bounds.Top
