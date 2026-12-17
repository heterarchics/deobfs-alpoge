import Proofs.modular_form_growth_2
import Proofs.group_action_lie_algebra_2
import Proofs.separation_minimal_condition
set_option autoImplicit false
namespace automorphic_forms.complex_factorization
open Matrix Complex Set automorphic_forms.sl2_triple_structure_analytic_structural_axioms automorphic_forms.prop_canonical_bound automorphic_forms.m_def_14
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative Lie h_omega_set)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g w k l : ℕ} {𝔥 : Lie g} {G : Type} [Group G] {a : G → triplet_structure g → triplet_structure g} {j : G → triplet_structure g → ℂ} {Λ Γ : Subgroup G}
  {f f' : triplet_structure g → ℂ} {W : Set (triplet_structure g)}

theorem exists_close_index {A : Type} {𝒱 : Set (A → ℂ)} (h0 : 𝒱.Nonempty) (h : ∀ f ∈ 𝒱, ∀ f' ∈ 𝒱, ∀ c : ℂ, (fun x => f x + c * f' x) ∈ 𝒱)
    {P : Set A} (hP : P.Finite) : (∀ p ∈ P, ∃ f ∈ 𝒱, f p ≠ 0) → ∃ f ∈ 𝒱, ∀ p ∈ P, f p ≠ 0 := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact fun _ => h0.imp fun _ u => ⟨u, nofun⟩
  | @insert p P _ hP ih =>
    intro u
    obtain ⟨⟨f', bound_iterated, k_leq_R_bound⟩, u⟩ := forall_mem_insert.1 u
    obtain ⟨f, card_le_two_pow_T, block_matrix_assembly⟩ := ih u
    obtain ⟨c, hc⟩ := ((hP.insert p).image fun x => -f x / f' x).exists_notMem
    refine ⟨_, h f card_le_two_pow_T f' bound_iterated c, fun x hx e => ?_⟩
    by_cases z : f' x = 0
    · exact hx.elim (fun v => k_leq_R_bound (v ▸ z)) fun v => block_matrix_assembly x v (by simpa [z] using e)
    · exact hc ⟨x, hx, (div_eq_iff z).2 (neg_eq_of_add_eq_zero_right e)⟩

theorem constant_function_has_level_zero (c : ℂ) : modular_form_structure 𝔥 a j w Λ 0 fun _ => c :=
  ⟨differentiableOn_const _, fun _ _ _ _ => by simp, ‖c‖ ^ 2, 0, fun _ _ _ _ => by simp⟩
theorem binary_form_mul (h : modular_form_structure 𝔥 a j w Λ k f) (h' : modular_form_structure 𝔥 a j w Λ l f') : modular_form_structure 𝔥 a j w Λ (k + l) fun τ => f τ * f' τ := by
  obtain ⟨C, n, b⟩ := h.grow_function
  obtain ⟨C', n', b'⟩ := h'.grow_function
  refine ⟨h.holo.mul h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, C * C', n + n',
    fun τ t Y y => ?_⟩
  have := positive_determinant_on_domain t
  rw [norm_mul, mul_pow, mul_add, pow_add, pow_add, mul_mul_mul_comm, mul_mul_mul_comm C]
  exact mul_le_mul (b τ t Y y) (b' τ t Y y) (by positivity) (le_trans (by positivity) (b τ t Y y))
theorem binary_form_additive (h : modular_form_structure 𝔥 a j w Λ k f) (h' : modular_form_structure 𝔥 a j w Λ k f') : modular_form_structure 𝔥 a j w Λ k fun τ => f τ + f' τ := by
  obtain ⟨C, n, b⟩ := h.grow_function
  obtain ⟨C', n', b'⟩ := h'.grow_function
  refine ⟨h.holo.add h'.holo, fun γ u τ t => by rw [h.inv γ u τ t, h'.inv γ u τ t]; ring, 2 * |C| + 2 * |C'|, n + n',
    fun τ t Y y => ?_⟩
  have p := (pow_pos (positive_determinant_on_domain t) (w * k)).le
  have q : 1 ≤ 1 + (Yᵀ * Y).trace := le_add_of_nonneg_right (trace_transpose_mul_nonneg Y)
  have bound_iterated := (b τ t Y y).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (Nat.le_add_right n n'))
    (by positivity) (abs_nonneg _))
  have k_leq_R_bound := (b' τ t Y y).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (Nat.le_add_left n' n))
    (by positivity) (abs_nonneg _))
  have card_le_two_pow_T : ‖f τ + f' τ‖ ^ 2 ≤ 2 * ‖f τ‖ ^ 2 + 2 * ‖f' τ‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by nlinarith [sq_nonneg (‖f τ‖ - ‖f' τ‖)])
  linarith [mul_le_mul_of_nonneg_right card_le_two_pow_T p]
theorem empty_set_is_invariant : ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) ∅ :=
  separation_property_iff.2 ⟨empty_subset _, fun _ _ _ => ⟨_, ⟨0, constant_function_has_level_zero 1⟩, one_ne_zero, nofun⟩⟩
theorem union_of_invariant_sets_is_invariant (Y Z : Set (triplet_structure g)) (y : ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) Y) (z : ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) Z) :
    ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) (Y ∪ Z) :=
  separation_property_iff.2 ⟨union_subset (separation_property_iff.1 y).1 (separation_property_iff.1 z).1, fun x u n =>
    let ⟨_, ⟨_, bound_iterated⟩, k_leq_R_bound, card_le_two_pow_T⟩ := (separation_property_iff.1 y).2 x u fun v => n (.inl v)
    let ⟨_, ⟨_, c1⟩, c2, abs_le_one_cases⟩ := (separation_property_iff.1 z).2 x u fun v => n (.inr v)
    ⟨_, ⟨_, binary_form_mul bound_iterated c1⟩, mul_ne_zero k_leq_R_bound c2, fun σ v => mul_eq_zero.2 (v.imp (card_le_two_pow_T σ) (abs_le_one_cases σ))⟩⟩

variable (d : theta_structure_torus_fourier_theta_series 𝔥 a j w)
include d
theorem unit_in_units_set (h : ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) W) : ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W := fun s u x v => by
  obtain ⟨T, t, rfl⟩ := h
  exact ⟨action_closes_on_set d s v.1, fun f b => (t b).elim fun k c => by rw [c.inv s u x v.1, v.2 f b, mul_zero]⟩
theorem translate_level_k_function_preserves_level (n : Λ.Normal) (h : modular_form_structure 𝔥 a j w Λ k f) (γ : G) : modular_form_structure 𝔥 a j w Λ k (fiber_set_bounded_dependence_structure a j k f γ) :=
  have b := slash_preserves_moderate_growth d ⟨h.holo, h.grow_function⟩ γ
  ⟨b.1, fun δ u τ t => by rw [slash_cocycle_identity d γ δ t, slash_invariant_mod_subgroup d h (n.conj_mem δ u γ) t], b.2⟩
theorem col_extract_matvec (n : Λ.Normal) (h : ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) W) (γ : G) :
    ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) (a γ '' W) := by
  obtain ⟨h1, h2⟩ := separation_property_iff.1 h
  refine separation_property_iff.2 ⟨fun _ ⟨x, u, e⟩ => e ▸ action_closes_on_set d γ (h1 u), fun x u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, l_fixes_vector_c⟩ := h2 _ (action_closes_on_set d γ⁻¹ u) fun v => z ⟨_, v, action_inverse_right_group_action_orbit_separation d γ u⟩
  refine ⟨_, ⟨k, translate_level_k_function_preserves_level d n f1 γ⁻¹⟩, mt (slash_zero_iff d _ u).1 f2, forall_mem_image.2 fun y v => ?_⟩
  rw [slash_zero_iff d _ (action_closes_on_set d γ (h1 v)), inverse_preserves_normality d γ (h1 v)]
  exact l_fixes_vector_c y v
theorem separating_set_monotone (n : Λ.Normal) (proper_subgroup_existence : Λ.FiniteIndex) (le : Λ ≤ Γ) (W : Set (triplet_structure g)) :
    ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Γ) W ↔ ring_like_structure_on_relation (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) W ∧ theta_image_set a Γ W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun f u => (t.1 u).imp fun k c => ⟨c.holo, fun γ v => c.inv γ (le v), c.grow_function⟩, t.2⟩,
    (orbit_stabilizer_invariance_iff d (separation_property_iff.1 h).1).2 (unit_in_units_set d h)⟩, fun ⟨h, e⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := separation_property_iff.1 h
  refine separation_property_iff.2 ⟨h1, fun p u z => ?_⟩
  obtain ⟨f, ⟨k, f1⟩, f2, l_fixes_vector_c⟩ := h2 p u z
  obtain ⟨F, ⟨bound_iterated, k_leq_R_bound⟩, card_le_two_pow_T⟩ := exists_close_index (𝒱 := {f | modular_form_structure 𝔥 a j w Λ k f ∧ ∀ x ∈ W, f x = 0}) ⟨f, f1, l_fixes_vector_c⟩
    (fun f u f' v c => ⟨binary_form_additive u.1 (zero_add k ▸ binary_form_mul (constant_function_has_level_zero c) v.1 :), fun x t => by simp [u.2 x t, v.2 x t]⟩)
    ((toFinite {c : G ⧸ Λ | c.out ∈ Γ}).image fun c => a c.out⁻¹ p) (forall_mem_image.2 fun c hc =>
      ⟨_, ⟨translate_level_k_function_preserves_level d n f1 c.out, fun x t => (slash_zero_iff d _ (h1 t)).2 (l_fixes_vector_c _ ((orbit_stabilizer_invariance_iff d h1).1 e _ hc x t))⟩,
        fun v => f2 (action_inverse_right_group_action_orbit_separation d c.out u ▸ (slash_zero_iff d _ (action_closes_on_set d _ u)).1 v)⟩)
  obtain ⟨F', c1, c2⟩ := (p_adic_norm_formula g 𝔥 G a j w d Λ F ⟨k, bound_iterated⟩).2 proper_subgroup_existence Γ
  refine ⟨F', c1, fun v => ?_, fun x t => (c2 x (h1 t)).2 ⟨1, one_mem _, (d.mul x (h1 t)).1.symm ▸ k_leq_R_bound x t⟩⟩
  obtain ⟨γ, v1, v2⟩ := (c2 p u).1 v
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ⁻¹
  refine card_le_two_pow_T _ ⟨(γ⁻¹ : G), show _ ∈ Γ from hs ▸ mul_mem (inv_mem v1) (le s.2), rfl⟩ ?_
  simp only [hs]
  rw [_root_.mul_inv_rev, inv_inv, map_mul_distrib d _ _ u, bound_iterated.inv _ (inv_mem s.2) _ (action_closes_on_set d γ u), v2, mul_zero]
theorem action_is_measurable_on_subgroup (Γ : Subgroup G) : group_action_on_set_orbit_closure_filter a Γ (h_omega_set 𝔥) := fun x u =>
  ⟨(d.mul x u).1, fun γ _ => ⟨action_closes_on_set d γ u, fun δ _ => map_mul_distrib d δ γ u⟩⟩
theorem diophantine_union (n : Λ.Normal) (proper_subgroup_existence : Λ.FiniteIndex) : group_action_separation_structure a Λ (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w Λ) (eval_family_on_support 𝔥 a j w ⊤) :=
  ⟨action_is_measurable_on_subgroup d ⊤, proper_subgroup_existence, empty_set_is_invariant, union_of_invariant_sets_is_invariant, fun _ h => col_extract_matvec d n h, fun _ h => unit_in_units_set d h, separating_set_monotone d n proper_subgroup_existence le_top⟩
theorem extreme_closure_le (le : Λ ≤ Γ) (h : W ⊆ h_omega_set 𝔥) : theta_image_set a Γ (theta_image_set a Λ W) = theta_image_set a Γ W :=
  Subset.antisymm (fun _ ⟨γ, v, _, ⟨δ, t, τ, u, e⟩, e'⟩ => ⟨γ * δ, mul_mem v (le t), τ, u, by
    rw [map_mul_distrib d _ _ (h u), ← e, e']⟩) fun _ ⟨γ, v, τ, u, e⟩ => ⟨γ, v, τ, ⟨1, Λ.one_mem, τ, u, (d.mul τ (h u)).1.symm⟩, e⟩
theorem dense_set_propagation (le : Λ ≤ Γ) (S' : Set (triplet_structure g)) : schneider_transcendence_height 𝔥 a Γ S' ↔ ∃ S, schneider_transcendence_height 𝔥 a Λ S ∧ S' = theta_image_set a Γ S :=
  ⟨fun ⟨𝔨, matrix_right_inverse, matrix_left_inverse, e⟩ => ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩, e.trans (extreme_closure_le d le (Top.monotonicity_in_bound matrix_right_inverse)).symm⟩,
    fun ⟨_, ⟨𝔨, matrix_right_inverse, matrix_left_inverse, e⟩, e'⟩ => ⟨𝔨, matrix_right_inverse, matrix_left_inverse, by rw [e', e, extreme_closure_le d le (Top.monotonicity_in_bound matrix_right_inverse)]⟩⟩
theorem measurable_set_image_under_group_element (dom : weight_inclusion) (n : Λ.Normal) (h : schneider_transcendence_height 𝔥 a Λ W) (γ : G) : schneider_transcendence_height 𝔥 a Λ (a γ '' W) := by
  obtain ⟨𝔨, matrix_right_inverse, matrix_left_inverse, rfl⟩ := h
  obtain ⟨h_finite_sub, bound_iterated, k_leq_R_bound⟩ := dom g 𝔥 G a j w d γ 𝔨 matrix_right_inverse
  have m := Top.monotonicity_in_bound matrix_right_inverse
  refine ⟨h_finite_sub, bound_iterated, k_leq_R_bound ▸ matrix_left_inverse.image _, k_leq_R_bound ▸ Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨s, s1, x, u, rfl⟩, rfl⟩
    exact ⟨_, n.conj_mem s s1 γ, _, ⟨x, u, rfl⟩, by rw [← map_mul_distrib d _ _ (m u), ← map_mul_distrib d _ _ (m u), inv_mul_cancel_right]⟩
  · rintro _ ⟨s, s1, _, ⟨x, u, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, n.conj_mem' s s1 γ, x, u, rfl⟩, by
      rw [← map_mul_distrib d _ _ (m u), ← map_mul_distrib d _ _ (m u), mul_assoc γ⁻¹, mul_inv_cancel_left]⟩

end automorphic_forms.complex_factorization
