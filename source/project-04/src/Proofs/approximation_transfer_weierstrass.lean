import Proofs.valuation_covering_conditions
import Proofs.valuation_ring_adjoin
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.valuation_approximation_interpolation.W
open Set IntermediateField derivation_approximation_framework transcendence_main_conjectures.W
open reduction_valuation_roth (Over)
open scoped Classical
variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k K]

theorem reindex_hom_x {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {T : Set K} {A : Finset K} {β : K} {h : σ → K} (c : valuation_triviality_structure k T A β h) (ε : τ ≃ σ) :
    valuation_triviality_structure k T A β (h ∘ ε) :=
  ⟨⟨c.mem.1, c.mem.2.1, fun i => c.mem.2.2 (ε i)⟩, fun O o m b x p => c.unit O o m b x (p.imp_right fun ⟨i, e⟩ => ⟨ε i, e⟩),
    c.shift_deriv.elim fun D d => ⟨D ∘ ε, tangent_space_structure_reindexing_equivariance d.1 ε, fun i => d.2 (ε i)⟩⟩

variable [CharZero k] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
theorem over_comap_algebra_map_valuation_approximation_and_interpolation {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c => by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact o c

theorem invert_coordinate (algebraic_integral_closure_valuation_characterization : algebraic_integral_closure) (weierstrass_main_theorem : reduction_condition_transcendence_bounded_freeness) (instance_derivation : derivation_scaling_condition) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) {n : ℕ} {u w : K} {S T : Set F} {A : Finset F} {β : F} {h : Fin n → F} {A' : Finset K}
    (predicate_closed_under_iterate : Transcendental F w) (top : adjoin F {w} = ⊤) (adjusted_weight : u = w ∨ u = w⁻¹) (hS : ∀ b ∈ S, b ≠ 0 → b ∈ T) (norm_ratio_bound_special : valuation_triviality_structure k T A β h)
    (hA : ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y) :
    valuation_triviality_structure k (algebraMap F K '' T ∪ (fun b => u - algebraMap F K b) '' S) A' (algebraMap F K β * w) (Sum.elim (algebraMap F K ∘ h) fun _ : Fin 1 => w) := by
  have kronecker_delta_index : w ≠ 0 := fun e => predicate_closed_under_iterate (e ▸ isAlgebraic_zero)
  have tower_bounded_by_base_polynomial_evaluation_and_height : Transcendental F u := by
    rcases adjusted_weight with rfl | rfl
    exacts [predicate_closed_under_iterate, fun a => predicate_closed_under_iterate (IsAlgebraic.inv_iff.1 a)]
  have ub : ∀ b, u - algebraMap F K b ≠ 0 := fun b e => tower_bounded_by_base_polynomial_evaluation_and_height (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have h_beta_3 : algebraMap F K β ≠ 0 := (map_ne_zero _).2 norm_ratio_bound_special.mem.2.1
  have m1 : w ∈ A' := (hA _).2 (.inl rfl)
  have implication_chain : ∀ c ∈ A, algebraMap F K c ∈ A' := fun c m => (hA _).2 (.inr (.inr (.inl ⟨c, m, rfl⟩)))
  have galois_division_valuation : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ A' := fun b m => (hA _).2 (.inr (.inr (.inr ⟨b, m, rfl⟩)))
  have mul_height_exp_bound_algebraic_dependence_transfer_3 : ∀ i, Sum.elim (algebraMap F K ∘ h) (fun _ : Fin 1 => w) i ∈ A' := fun i => by
    cases i with
    | inl i => exact implication_chain _ (norm_ratio_bound_special.mem.2.2 i)
    | inr i => exact m1
  have up : ∀ c, stabilized_up_to_n k A c → stabilized_up_to_n k A' (algebraMap F K c) := fun c p O o m => p (O.comap (algebraMap F K)) (over_comap_algebra_map_valuation_approximation_and_interpolation o) fun b q => m _ (implication_chain b q)
  refine ⟨⟨(hA _).2 (.inr (.inl rfl)), mul_ne_zero h_beta_3 kronecker_delta_index, mul_height_exp_bound_algebraic_dependence_transfer_3⟩, fun O o m b => ?_, ?_⟩
  · have valuation_power_set_bound : O.valuation w = 1 := value_group_of_finset (m _ m1) (m _ (implication_chain _ norm_ratio_bound_special.mem.1)) (by rw [mul_comm]; exact b)
    have h_theta_vanishing : ∀ τ ∈ T ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun τ p => (pi_coding _).1
      (norm_ratio_bound_special.unit (O.comap (algebraMap F K)) (over_comap_algebra_map_valuation_approximation_and_interpolation o) (fun c q => m _ (implication_chain c q)) ((pi_coding _).2 (value_group_of_finset (m _ (implication_chain _ norm_ratio_bound_special.mem.1)) (m _ m1) b)) τ p)
    have valuation_one_iff_unit : O.valuation u = 1 := by
      rcases adjusted_weight with e | e
      · rw [e, valuation_power_set_bound]
      · rw [e, map_inv₀, valuation_power_set_bound, inv_one]
    rintro _ ((⟨τ, p, rfl⟩ | ⟨c, p, rfl⟩) | ⟨i | i, rfl⟩)
    · exact h_theta_vanishing τ (.inl p)
    · have c_in_o : algebraMap F K c ∈ O := by
        by_cases z : c = 0
        · rw [z, map_zero]
          exact zero_mem _
        · exact (bound_g_lt_J_beta.1 (h_theta_vanishing c (.inl (hS c p z)))).2.1
      exact value_group_of_finset (sub_mem (bound_g_lt_J_beta.1 valuation_one_iff_unit).2.1 c_in_o) (m _ (galois_division_valuation c p)) (by rw [mul_div_cancel₀ _ (ub c)]; exact valuation_one_iff_unit)
    · exact h_theta_vanishing _ (.inr ⟨i, rfl⟩)
    · exact valuation_power_set_bound
  obtain ⟨D, linear_combination_derivatives_root_height_bounds_3, hD⟩ := norm_ratio_bound_special.shift_deriv
  have fg : field_extension_finitely_generated k K := field_extension_finitely_generated.trans linear_combination_derivatives_root_height_bounds_3.fg ⟨{w}, by rw [Finset.coe_singleton]; exact top⟩
  obtain ⟨D', h_d_exists_2, -⟩ := (lifted_char_poly_eval k K fg _ _ (transcendence_basis_glue linear_combination_derivatives_root_height_bounds_3.tb (singleton_transcendence_basis predicate_closed_under_iterate top))).1
  obtain ⟨s, hs⟩ : ∃ s : Set K, ∀ y, y ∈ s ↔ y = w ∨ (∃ c, stabilized_up_to_n k A c ∧ algebraMap F K c = y) ∨ ∃ b ∈ S, u / (u - algebraMap F K b) = y := ⟨_, fun _ => Iff.rfl⟩
  have r1 : w ∈ Algebra.adjoin k s := Algebra.subset_adjoin ((hs _).2 (.inl rfl))
  have r2 : ∀ c, stabilized_up_to_n k A c → algebraMap F K c ∈ Algebra.adjoin k s := fun c p => Algebra.subset_adjoin ((hs _).2 (.inr (.inl ⟨c, p, rfl⟩)))
  have real_inequality_convexity : ∀ b ∈ S, u / (u - algebraMap F K b) ∈ Algebra.adjoin k s := fun b p => Algebra.subset_adjoin ((hs _).2 (.inr (.inr ⟨b, p, rfl⟩)))
  have valuation_module : ∀ y ∈ A', y ∈ Algebra.adjoin k s := fun y p => by
    rcases (hA y).1 p with rfl | rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    exacts [r1, mul_mem (r2 β fun _ _ m => m β norm_ratio_bound_special.mem.1) r1, r2 c fun _ _ m => m c q, real_inequality_convexity b q]
  have h_sum_cube_bound : adjoin k (Algebra.adjoin k s : Set K) = ⊤ := adjoin_eq_top_from_subcover top _ (fun c => by
    obtain ⟨d, d0, p⟩ := den linear_combination_derivatives_root_height_bounds_3.tb.isAlgebraic c
    have q : ∀ O : ValuationSubring F, (∀ b ∈ A, b ∈ O) → ∀ a ∈ range h, a ∈ O := fun O m _ ⟨i, e⟩ => e ▸ m _ (norm_ratio_bound_special.mem.2.2 i)
    have := div_mem (subset_adjoin k _ (r2 (d * c) fun O o m => (p O o (q O m)).2)) (subset_adjoin k _ (r2 d fun O o m => (p O o (q O m)).1))
    rwa [← map_div₀, mul_div_cancel_left₀ _ d0] at this) (subset_adjoin k _ r1)
  have key : ∀ δ : Derivation k K K, (δ w = w ∨ δ w = 0) → (∀ c, ∃ c', δ (algebraMap F K c) = algebraMap F K c' ∧ (stabilized_up_to_n k A c → stabilized_up_to_n k A c') ∧ (c = β ∨ c ∈ T → stabilized_up_to_n k A (c' / c))) →
      stabilized_up_to_n k A' (δ (algebraMap F K β * w) / (algebraMap F K β * w)) ∧ ∀ a, stabilized_up_to_n k A' a → stabilized_up_to_n k A' (δ a) := fun δ p1 p2 => by
    refine ⟨fun O o m => ?_, fun a ia => algebraic_integral_closure_valuation_characterization k K fg _ _ D' h_d_exists_2 A' (algebraic_adjoin_superset (range_subset_iff.2 mul_height_exp_bound_algebraic_dependence_transfer_3) h_d_exists_2.tb.isAlgebraic_field) _ fun O pa => ?_⟩
    · obtain ⟨c', e, -, q⟩ := p2 β
      have : δ (algebraMap F K β * w) / (algebraMap F K β * w) = δ w / w + algebraMap F K (c' / β) := by
        rw [δ.leibniz, e, map_div₀, smul_eq_mul, smul_eq_mul]
        field_simp
      rw [this]
      refine add_mem ?_ (up _ (q (.inl rfl)) O o m)
      rcases p1 with p | p
      · rw [p, div_self kronecker_delta_index]
        exact one_mem _
      · rw [p, zero_div]
        exact zero_mem _
    have o : Over k O := pa.2.elim fun _ q => q.elim fun _ q => extend_by_default q.1
    obtain ⟨e, he⟩ := derivation_integer_multiple δ kronecker_delta_index adjusted_weight p1
    refine (weierstrass_main_theorem k K fg _ A' O δ pa).1 (Algebra.adjoin k s) valuation_module h_sum_cube_bound (fun x m => ⟨sub_2 o (fun y Y_sum_component => ?_) m, stab_u δ (fun y Y_sum_component => ?_) m⟩) a trivial (ia O o pa.1)
    · rcases (hs y).1 Y_sum_component with rfl | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
      exacts [pa.1 _ m1, up c q O o pa.1, pa.1 _ (galois_division_valuation b q)]
    rcases (hs y).1 Y_sum_component with e' | ⟨c, q, rfl⟩ | ⟨b, q, rfl⟩
    · rw [e']
      rcases p1 with p | p
      · rw [p]
        exact r1
      · rw [p]
        exact zero_mem _
    · obtain ⟨c', e, r, -⟩ := p2 c
      rw [e]
      exact r2 _ (r q)
    obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ : ∃ l ∈ Algebra.adjoin k s, δ (algebraMap F K b) = l * algebraMap F K b := by
      by_cases z : b = 0
      · exact ⟨0, zero_mem _, by rw [z, map_zero, map_zero, mul_zero]⟩
      · obtain ⟨c', e, -, r⟩ := p2 b
        exact ⟨_, r2 _ (r (.inr (hS b q z))), by rw [e, ← map_mul, div_mul_cancel₀ _ z]⟩
    rw [derivation_quotient_formula_valuation_approximation_and_interpolation δ (ub b) he q_times_H1_times_exp_le_H1_pi]
    exact mul_mem (mul_mem (real_inequality_convexity b q) (sub_mem (real_inequality_convexity b q) (one_mem _))) (sub_mem l1 (intCast_mem _ e))
  refine ⟨D', h_d_exists_2, fun i => ?_⟩
  have du := h_d_exists_2.dual i (.inr 0)
  cases i with
  | inl i =>
    refine key (algebraMap F K (h i) • D' (.inl i)) (.inr ?_) fun c => ⟨h i * D i c, ?_, (hD i).2 c, ?_⟩
    · exact (congrArg (algebraMap F K (h i) * ·) (du.trans (if_neg Sum.inl_ne_inr))).trans (mul_zero _)
    · exact (congrArg (algebraMap F K (h i) * ·) ((linear_combination_derivatives_root_height_bounds_3.pair_def h_d_exists_2 c).1 i)).trans (map_mul _ _ _).symm
    · rintro (rfl | m)
      exacts [(hD i).1, (instance_derivation k F linear_combination_derivatives_root_height_bounds_3.fg _ h D linear_combination_derivatives_root_height_bounds_3 T A β norm_ratio_bound_special).1 i c m]
  | inr i =>
    refine key (w • D' (.inr i)) (.inl ?_) fun c => ⟨0, ?_, fun _ O _ _ => zero_mem O, fun _ O _ _ => by rw [zero_div]; exact zero_mem O⟩
    · exact (congrArg (w * ·) (du.trans (if_pos (congrArg _ (Subsingleton.elim _ _))))).trans (mul_one _)
    · exact (congrArg (w * ·) ((linear_combination_derivatives_root_height_bounds_3.pair_def h_d_exists_2 c).2 i)).trans ((mul_zero _).trans (map_zero _).symm)

theorem weierstrass_main_theorem_application (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.W.transcendental_extension_step := by
  intro k F K _ _ _ _ _ _ _ _ n t S T Ξ tt top ne hS color_branch_selection j G O o
  obtain ⟨A, β, h, teichmuller_lift, bounded_degree_galois_centralizer, norm_ratio_bound_special⟩ := color_branch_selection (O.comap (algebraMap F K)) (over_comap_algebra_map_valuation_approximation_and_interpolation o)
  obtain ⟨a₀, m₀, extended_model⟩ := S.exists_min_image (fun a => O.valuation (t - algebraMap F K a)) ne
  obtain ⟨u, hu⟩ : ∃ u, u = t - algebraMap F K a₀ := ⟨_, rfl⟩
  have exists_derivative_operator : ∀ a, u - algebraMap F K (a - a₀) = t - algebraMap F K a := fun a => by rw [hu, map_sub]; ring
  have tower_bounded_by_base_polynomial_evaluation_and_height : Transcendental F u := fun a => tt (by
    have := a.add (isAlgebraic_algebraMap a₀)
    rwa [hu, sub_add_cancel] at this)
  have mem_g_inr : u ∈ G := .inr (.inl ⟨a₀, m₀, hu.symm⟩)
  obtain ⟨w, h_world, adjusted_weight, coeff_of_eval2_result⟩ : ∃ w ∈ O, (u = w ∨ u = w⁻¹) ∧ ∃ p ∈ G, ∃ q ∈ G, w = p / q := by
    rcases O.mem_or_inv_mem u with m | m
    · exact ⟨u, m, .inl rfl, u, mem_g_inr, 1, .inl rfl, (div_one u).symm⟩
    · exact ⟨u⁻¹, m, .inr (inv_inv u).symm, 1, .inl rfl, u, mem_g_inr, (one_div u).symm⟩
  have predicate_closed_under_iterate : Transcendental F w := fun a => tower_bounded_by_base_polynomial_evaluation_and_height (by
    rcases adjusted_weight with e | e
    · exact e ▸ a
    · exact e ▸ a.inv)
  have top' : adjoin F {w} = ⊤ := top_unique (top.ge.trans (adjoin_simple_le_iff.2 (by
    have m : u ∈ adjoin F {w} := by
      rcases adjusted_weight with e | e
      · exact e ▸ mem_adjoin_simple_self F _
      · rw [e]
        exact inv_mem (mem_adjoin_simple_self F w)
    have := add_mem m (IntermediateField.algebraMap_mem _ a₀)
    rwa [hu, sub_add_cancel] at this)))
  obtain ⟨A', hA⟩ : ∃ A' : Finset K, ∀ y, y ∈ A' ↔ y = w ∨ y = algebraMap F K β * w ∨ (∃ c ∈ A, algebraMap F K c = y) ∨
      ∃ b ∈ (· - a₀) '' (S : Set F), u / (u - algebraMap F K b) = y :=
    ⟨insert w (insert (algebraMap F K β * w) (A.image (algebraMap F K) ∪ (S.image (· - a₀)).image fun b => u / (u - algebraMap F K b))), fun y => by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, mem_image, Finset.mem_coe]⟩
  have c := reindex_hom_x (invert_coordinate algebraic_integral_closure_valuation_characterization weierstrass_main_theorem instance_derivation lifted_char_poly_eval predicate_closed_under_iterate top' adjusted_weight (T := T) (by
    rintro _ ⟨a, m, rfl⟩ z
    exact hS a m a₀ m₀ (sub_ne_zero.1 z)) norm_ratio_bound_special hA) (finSumFinEquiv (m := n) (n := 1)).symm
  rw [image_image, funext exists_derivative_operator] at c
  obtain ⟨p, section_map_morphism_pullback, q, h_third_component, e⟩ := coeff_of_eval2_result
  refine ⟨A', _, _, fun y m => ?_, fun y m => ?_, c⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact ⟨1, .inl rfl, p, section_map_morphism_pullback, q, h_third_component, by rw [map_one, one_mul]; exact e⟩
    · exact ⟨β, .inr (teichmuller_lift norm_ratio_bound_special.mem.1), p, section_map_morphism_pullback, q, h_third_component, by rw [e, mul_div_assoc]⟩
    · exact ⟨x, .inr (teichmuller_lift r), 1, .inl rfl, 1, .inl rfl, by rw [mul_one, div_one]⟩
    · exact ⟨1, .inl rfl, u, mem_g_inr, _, .inr (.inl ⟨a, r, (exists_derivative_operator a).symm⟩), by rw [map_one, one_mul]⟩
  · rcases (hA y).1 m with rfl | rfl | ⟨x, r, rfl⟩ | ⟨_, ⟨a, r, rfl⟩, rfl⟩
    · exact h_world
    · exact mul_mem (bounded_degree_galois_centralizer β norm_ratio_bound_special.mem.1) h_world
    · exact bounded_degree_galois_centralizer x r
    · beta_reduce
      rw [exists_derivative_operator, ← O.valuation_le_one_iff, map_div₀, hu]
      exact div_le_one_of_le₀ (extended_model a r) zero_le

end transcendence_main_conjectures.valuation_approximation_interpolation.W
