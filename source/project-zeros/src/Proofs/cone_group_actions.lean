module
public import Proofs.tower_action_fiber_map

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation

section Closed

variable {T : ring_like_structure_on_relation} {Λ : T.Sub Unit} (h : is_unit_sub T Λ) {Γ Γ' : Type} [Group Γ] [Group Γ'] (a : T.group_action_on_matroid Γ')
  (f : Γ →* Γ')

private theorem app_pow_le (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) : a.app g (Λ₀.pow ι) ≤ Λ₁.pow ι := by
  have key : ∀ i : ι, a.app g (Λ₀.pow ι) ≤ Λ₁.preimage_2 (ite_choice ℤ fun _ : Unit => i) := by
    intro i
    have hle : Λ₀.pow ι ≤ Λ₀.preimage_2 (ite_choice ℤ fun _ : Unit => i) := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap]
      exact Finset.inf_le (Finset.mem_univ i)
    have e := a.inf_map_2 g (ite_choice ℤ fun _ : Unit => i) (Λ₀.pow ι) hP Λ₀ h₀
    rw [inf_eq_left.mpr hle, hg] at e
    rw [e]
    exact inf_le_right
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_unit_pow_eq_inf_comap Λ₁]
  exact Finset.le_inf fun i _ => key i

private theorem app_pow_eq (g : Γ') {Λ₀ Λ₁ : T.Sub Unit} (h₀ : Λ₀ ∈ T.C Unit) (hg : a.app g Λ₀ = Λ₁)
    (ι : Type) [Fintype ι] (hP : Λ₀.pow ι ∈ T.C ι) (hP' : Λ₁.pow ι ∈ T.C ι) :
    a.app g (Λ₀.pow ι) = Λ₁.pow ι := by
  apply le_antisymm (app_pow_le a g h₀ hg ι hP)
  have h₁ : Λ₁ ∈ T.C Unit := hg ▸ a.mem g Λ₀ h₀
  have hg' : a.app g⁻¹ Λ₁ = Λ₀ := by
    rw [← hg]
    exact a.group_action_left_inverse g h₀
  have hle := app_pow_le a g⁻¹ h₁ hg' ι hP'
  calc Λ₁.pow ι = a.app g (a.app g⁻¹ (Λ₁.pow ι)) := (a.group_action_right_inverse g hP').symm
    _ ≤ a.app g (Λ₀.pow ι) := (a.phi_app_le_iff g (a.mem g⁻¹ _ hP') hP).mpr hle

include h in
theorem app_pow_fixed_eq {g : Γ'} (hg : a.app g Λ = Λ) (ι : Type) [Fintype ι] : a.app g (Λ.pow ι) = Λ.pow ι := by
  have hΛ : Λ ∈ T.C Unit := T.pointwise_bound Unit h.1
  have hP : Λ.pow ι ∈ T.C ι := T.pointwise_bound ι (pow_mem_lattice h ι)
  exact app_pow_eq a g hΛ hg ι hP hP

def induced_action_def (hf : ∀ g, a.app (f g) Λ = Λ) : (T.make_from_power Λ h).group_action_on_matroid Γ where
  app g := a.app (f g)
  mem g := a.mem (f g)
  one := fun S hS => by rw [map_one]; exact a.one S hS
  mul := fun g g' _ _ S hS => by rw [map_mul]; exact a.mul _ _ S hS
  rel g := a.rel (f g)
  o := fun g ι _ => app_pow_fixed_eq h a (hf g) ι
  sup g := a.sup (f g)
  map g := a.map (f g)
  inf_map_2 g := a.inf_map_2 (f g)
  sum_submodule g := a.sum_submodule (f g)
  power_2 g := a.power_2 (f g)

private theorem app_preserves (g : Γ') {Λ₀ : T.Sub Unit} (h₀ : is_unit_sub T Λ₀) : is_unit_sub T (a.app g Λ₀) := by
  obtain ⟨hL, φ, h₁, h₂⟩ := h₀
  have hC : Λ₀ ∈ T.C Unit := T.pointwise_bound Unit hL
  have ho : T.o.pow Unit = T.o := entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id T.o
  have hφ : T.power_2 φ (T.o.pow Unit) ∈ T.C Unit := T.power_in_span_2 φ _ entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class
  have hφ' : T.power_2 (-φ) (T.o.pow Unit) ∈ T.C Unit := T.power_in_span_2 (-φ) _ entropy_decomposition_determinant.ring_like_structure_on_relation.pow_in_class
  refine ⟨a.step_function_in_lower_set g hL, φ, ?_, ?_⟩
  · have e := (a.phi_app_le_iff g hφ hC).mpr (by rw [ho]; exact h₁)
    rw [a.smul_pow_decomposition, ho] at e
    exact e
  · have e := (a.phi_app_le_iff g hC hφ').mpr (by rw [ho]; exact h₂)
    rw [a.smul_pow_decomposition, ho] at e
    exact e

private theorem app_reflects (g : Γ') {Λ₀ : T.Sub Unit} (hC : Λ₀ ∈ T.C Unit) (h₀ : is_unit_sub T (a.app g Λ₀)) :
    is_unit_sub T Λ₀ := by
  have e := app_preserves a g⁻¹ h₀
  rwa [a.group_action_left_inverse g hC] at e

end Closed

section Block

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {Γ : Type} [Group Γ] (a : B.T.group_action_on_matroid Γ)
  (rescaled_y_flow : finite_strict_complete_distance.group_action_on_matroid Γ M)

private theorem commutes_with_action_approximation_and_galois_module_lifting (g : Γ) (z : M.F) : (rescaled_y_flow.to_module_map g z).is_rat_of = rescaled_y_flow.to_module_map g z.is_rat_of := by
  have hm : (rescaled_y_flow.to_module_map g z).step_mean = z.step_mean := by
    unfold step_function_structure_entropy_decomposition_determinant.step_mean
    rw [show (rescaled_y_flow.to_module_map g z).pushforward_measure = z.pushforward_measure from finite_strict_complete_distance.map_preserves_matroid_filtration_valuation_4 (rescaled_y_flow.hom g) (rescaled_y_flow.is_pow_of_succ g Unit) z]
  unfold step_function_structure_entropy_decomposition_determinant.is_rat_of
  rw [hm]
  apply step_function_structure_entropy_decomposition_determinant.step_eq_on_dense_implies_eq dense_univ
  intro c _
  simp [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, finite_strict_complete_distance.group_action_on_matroid.step_eval_eq]

private theorem action_commutes_with_step (scaled_eval_bound_2 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.stab_preserved_under S) = B.stab_preserved_under ((rescaled_y_flow.hom g).app κ S))
    (g : Γ) {n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X} (hn : is_unit_sub B.T n.pt.1) (hn' : is_unit_sub B.T (a.map_X_group_action_on_points g n).pt.1)
    (y : M.F) (hy : (Set.range y.step).Finite) :
    application hn' ((B.make_from_power (a.map_X_group_action_on_points g n).pt.1 hn').pair_equiv_fin_mul.step_function_map (rescaled_y_flow.to_module_map g y)) =
      a.map_X_group_action_on_points g (application hn ((B.make_from_power n.pt.1 hn).pair_equiv_fin_mul.step_function_map y)) := by
  set v₁ := (B.make_from_power n.pt.1 hn).pair_equiv_fin_mul with hv₁
  set v₂ := (B.make_from_power (a.map_X_group_action_on_points g n).pt.1 hn').pair_equiv_fin_mul with hv₂
  have hfy : (Set.range (rescaled_y_flow.to_module_map g y).step).Finite := by
    have e : (rescaled_y_flow.to_module_map g y).step = (rescaled_y_flow.hom g).app Unit ∘ y.step := funext fun c => rescaled_y_flow.step_eval_eq g y c
    rw [e, Set.range_comp]
    exact hy.image _
  have l₁ := v₁.range_finite_x y hy
  have l₂ := v₂.range_finite_x (rescaled_y_flow.to_module_map g y) hfy
  have hmem : ∀ β : ℝ, B.T.power_2 (-β) (truncate_sub hn (B.stab_preserved_under (y.step β))) ∈ B.T.C Unit := fun β =>
    B.T.power_in_span_2 (-β) _ (v₁.pure (y.step β)).1
  have h_set_eq_singleton : ∀ β : ℝ, B.T.power_2 (-β) (truncate_sub hn' (B.stab_preserved_under ((rescaled_y_flow.hom g).app Unit (y.step β)))) =
      a.app g (B.T.power_2 (-β) (truncate_sub hn (B.stab_preserved_under (y.step β)))) := by
    intro β
    have hX := (B.approx_dual_basis (y.step β)).1
    have hX' := (B.approx_dual_basis ((rescaled_y_flow.hom g).app Unit (y.step β))).1
    set E := max (norm_cone_card_bound hn) (norm_cone_card_bound hn')
    rw [← truncate_sub_eq hn hX (le_max_left _ _), ← truncate_sub_eq hn' hX' (le_max_right _ _), ← scaled_eval_bound_2,
      entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id, entropy_decomposition_determinant.ring_like_structure_on_relation.sub_pow_unit_eq_id]
    have hXC : B.stab_preserved_under (y.step β) ∈ B.T.C Unit := hX.1
    have e_le_c : B.T.power_2 (-E) (B.stab_preserved_under (y.step β)) ∈ B.T.C Unit := B.T.power_in_span_2 (-E) _ hXC
    have cost_bound_scaled : n.pt.1 ∈ B.T.C Unit := B.T.pointwise_bound Unit n.pt.2
    rw [a.power_2 g (-β) _ ((B.T.C Unit).inf_mem cost_bound_scaled e_le_c), a.inf_2 g cost_bound_scaled e_le_c, a.power_2 g (-E) _ hXC]
    rfl
  have hℓ₁ : (v₁.step_function_map y).pt.1 ∈ B.T.C Unit := B.T.pointwise_bound Unit (v₁.step_function_map y).pt.2
  have hℓ₂ : (v₂.step_function_map (rescaled_y_flow.to_module_map g y)).pt.1 ∈ B.T.C Unit := B.T.pointwise_bound Unit (v₂.step_function_map (rescaled_y_flow.to_module_map g y)).pt.2
  apply filtration_data_field_galois_approximation.ext
  apply Subtype.ext
  change (application hn' (v₂.step_function_map (rescaled_y_flow.to_module_map g y))).pt.1 = a.app g (application hn (v₁.step_function_map y)).pt.1
  have e₁ : (application hn' (v₂.step_function_map (rescaled_y_flow.to_module_map g y))).pt.1 = (v₂.step_function_map (rescaled_y_flow.to_module_map g y)).pt.1 := localization_map_fst hn' _
  have e₂ : (application hn (v₁.step_function_map y)).pt.1 = (v₁.step_function_map y).pt.1 := localization_map_fst hn _
  rw [e₁, e₂]
  apply le_antisymm
  · apply l₂.2
    rintro _ ⟨β, rfl⟩
    change B.T.power_2 (-β) (truncate_sub hn' (B.stab_preserved_under ((rescaled_y_flow.to_module_map g y).step β))) ≤ _
    rw [finite_strict_complete_distance.group_action_on_matroid.step_eval_eq, h_set_eq_singleton β]
    exact (a.phi_app_le_iff g (hmem β) hℓ₁).mpr (l₁.1 ⟨β, rfl⟩)
  · have bound_monotone_exponent : (v₁.step_function_map y).pt.1 ≤ a.app g⁻¹ (v₂.step_function_map (rescaled_y_flow.to_module_map g y)).pt.1 := by
      apply l₁.2
      rintro _ ⟨β, rfl⟩
      change B.T.power_2 (-β) (truncate_sub hn (B.stab_preserved_under (y.step β))) ≤ _
      rw [← a.group_action_left_inverse g (hmem β)]
      apply (a.phi_app_le_iff g⁻¹ (a.mem g _ (hmem β)) hℓ₂).mpr
      rw [← h_set_eq_singleton β]
      have hβ := l₂.1 ⟨β, rfl⟩
      change B.T.power_2 (-β) (truncate_sub hn' (B.stab_preserved_under ((rescaled_y_flow.to_module_map g y).step β))) ≤ _ at hβ
      rwa [finite_strict_complete_distance.group_action_on_matroid.step_eval_eq] at hβ
    have e := (a.phi_app_le_iff g hℓ₁ (a.mem g⁻¹ _ hℓ₂)).mpr bound_monotone_exponent
    rwa [a.group_action_right_inverse g hℓ₂] at e

theorem action_commutes_with_approximation_and_galois_module_lifting (scaled_eval_bound_2 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ),
      a.app g (B.stab_preserved_under S) = B.stab_preserved_under ((rescaled_y_flow.hom g).app κ S))
    (g : Γ) (n : B.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) (z : M.F) : a.map_X_group_action_on_points g (upper_set B n z) = upper_set B (a.map_X_group_action_on_points g n) (rescaled_y_flow.to_module_map g z) := by
  by_cases hn : is_unit_sub B.T n.pt.1
  · have hn' : is_unit_sub B.T (a.map_X_group_action_on_points g n).pt.1 := app_preserves a g hn
    rw [tower_action_unfold hn, tower_action_unfold hn']
    have h_filter_eq : Isometry (rescaled_y_flow.to_module_map g) := finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation (rescaled_y_flow.hom g) (rescaled_y_flow.is_pow_of_succ g Unit)
    have cubic_diophantine_bound_for_helper_fn : (fun y => application hn' ((B.make_from_power (a.map_X_group_action_on_points g n).pt.1 hn').pair_equiv_fin_mul.step_function_map (rescaled_y_flow.to_module_map g y))) =
        fun y => a.map_X_group_action_on_points g (application hn ((B.make_from_power n.pt.1 hn).pair_equiv_fin_mul.step_function_map y)) :=
      Continuous.ext_on step_function_structure_entropy_decomposition_determinant.finite_step_dense
        ((application hn').continuous.comp ((B.make_from_power (a.map_X_group_action_on_points g n).pt.1 hn').pair_equiv_fin_mul.continuous_map_x.comp h_filter_eq.continuous))
        ((a.action_is_isometry_group_action_on_points g).continuous.comp ((application hn).continuous.comp (B.make_from_power n.pt.1 hn).pair_equiv_fin_mul.continuous_map_x))
        (fun y hy => action_commutes_with_step B a rescaled_y_flow scaled_eval_bound_2 g hn hn' y hy)
    unfold theory_with_continuous_lub.base_point
    rw [commutes_with_action_approximation_and_galois_module_lifting rescaled_y_flow g z]
    exact (congrFun cubic_diophantine_bound_for_helper_fn z.is_rat_of).symm
  · have hn' : ¬ is_unit_sub B.T (a.map_X_group_action_on_points g n).pt.1 := fun h' =>
      hn (app_reflects a g (B.T.pointwise_bound Unit n.pt.2) h')
    unfold upper_set
    rw [dif_neg hn, dif_neg hn']

end Block

end spectral_character_approximation.matroid_extension
