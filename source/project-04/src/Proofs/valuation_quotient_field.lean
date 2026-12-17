import Proofs.valuation_submodule_constructions
import Proofs.iterated_kernel_transcendence
import Proofs.dvr_transcendence_basis_2
set_option autoImplicit false

noncomputable section
namespace transcendence_main_conjectures.quotient_valuation_conditions.C
open IntermediateField Set derivation_approximation_framework transcendence_main_conjectures.C
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem property_monotone_in_set {U V : Set K} (h : U ⊆ V) (a : quotients_generate_top k U) : quotients_generate_top k V := iterated_kernel_field_generation.trivial_map_with_valuation one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (witt_vector_axioms_from_structural_hypotheses : transcendence_main_conjectures.C.witt_vector_compatibility_under_map) (all : transcendence_main_conjectures.C.tower_exponential_bound_valuation_submodule_constructions) (limit_property_implies_w0_condition : transcendence_main_conjectures.C.linear_witness_implies_w0_condition) [Algebra dual_algebraic_closure_Q k] (teichmuller_rep_eval : tangent_space_structure z D) (property_transfer_to_module : algebraic_elements_in_bottom k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : quotients_generate_top k (C_valuation_submodule_constructions_2 D μ m : Set K) := by
  obtain ⟨kronecker_delta_index, y, g, ty, degree_bound_s, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, h_phi_lattice_bound⟩ := make_instance dual_algebraic_closure_Q teichmuller_rep_eval.fg property_transfer_to_module (((finite_range z).union (finite_range y)).insert g)
  have := char_zero_extension dual_algebraic_closure_Q k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, h_char_poly_eval, -⟩ := (lifted_char_poly_eval k₁ K₁ f₂ (Fin n) z₁ ((basis_2 fr z₁).2 teichmuller_rep_eval.tb)).1
  obtain ⟨b, index_three, box_power⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (witt_vector_axioms_from_structural_hypotheses k₁ k K K₁ K₁.val h_phi_lattice_bound fr (Fin n) z₁ D₁ D h_char_poly_eval teichmuller_rep_eval).2 _ b μ w kronecker_delta_index p (by
    rintro (_ | i)
    · rw [index_three, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [box_power, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨pull_preserves_finite_type, mem⟩ := (C_implies_main_result k₁ K₁ f₂ (Fin n) z₁ D₁ h_char_poly_eval).2.1 _ b w kronecker_delta_index
  have p₁ : ∀ O, 0 < reduction_maps_element_into_image D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, h_lin_indep_7, subgroup_witness⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ h_char_poly_eval _ w f₁ False.elim (Fintype.card_fin n) p₁ pull_preserves_finite_type ⟨kronecker_delta_index, y₁, g₁, (basis_2 fr y₁).2 ty, fun e => degree_bound_s (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact index_three ▸ mem kl none
    · exact box_power i ▸ mem kl (some i)⟩
  refine property_monotone_in_set (Submodule.span_le.2 ?_) (iterated_kernel_field_generation.up K₁.val fr.1 (limit_property_implies_w0_condition k₁ K₁ f₂ (Fin n) z₁ D₁ h_char_poly_eval _ l f₁ p₁ subgroup_witness m (by rw [Fintype.card_fin]; exact le_of_le_default n _ m l rfl h_lin_indep_7 hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (witt_vector_axioms_from_structural_hypotheses : transcendence_main_conjectures.C.witt_vector_compatibility_under_map) (all : transcendence_main_conjectures.C.tower_exponential_bound_valuation_submodule_constructions) (limit_property_implies_w0_condition : transcendence_main_conjectures.C.linear_witness_implies_w0_condition) (teichmuller_rep_eval : tangent_space_structure z D) (property_transfer_to_module : algebraic_elements_in_bottom k K) (p : ∀ O, 0 < μ O)
    (pull_preserves_finite_type : finite_trivializing_set_exists k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : quotients_generate_top k (C_valuation_submodule_constructions_2 D μ m : Set K) := by
  obtain ⟨kronecker_delta_index, y, G, ty, quaternion_complex_linear_matrix, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra dual_algebraic_closure_Q F) := by
    have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : dual_algebraic_closure_Q →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := char_zero_extension k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := to_function.2 k K teichmuller_rep_eval.fg F
  obtain ⟨D', h_tangent_struct, -⟩ := (lifted_char_poly_eval F L (ultraproduct_transcendence_basis_valuation_bound.span_finite_generation j fr.1 teichmuller_rep_eval.fg) (Fin n) _ ((basis_2 fr z).1 teichmuller_rep_eval.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, C_valuation_submodule_constructions_2 D' ν m = Submodule.span F (j '' C_valuation_submodule_constructions_2 D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (witt_vector_axioms_from_structural_hypotheses k F L K j property_transfer_to_module fr (Fin n) z D D' teichmuller_rep_eval h_tangent_struct).1 μ m pull_preserves_finite_type⟩
  have t := mid (w := w) lifted_char_poly_eval C_implies_main_result witt_vector_axioms_from_structural_hypotheses all limit_property_implies_w0_condition h_tangent_struct (to_function.1 k F L K j teichmuller_rep_eval.fg property_transfer_to_module fr).1 p' ⟨kronecker_delta_index, j ∘ y, j G, (basis_2 fr y).1 ty, (map_ne_zero j).2 quaternion_complex_linear_matrix, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact iterated_kernel_field_generation.val_tendsto_inf j (to_function.1 k F L K j teichmuller_rep_eval.fg property_transfer_to_module fr).2.1 t

attribute [local irreducible] C_valuation_submodule_constructions_2
theorem mem_2 (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (teichmuller_rep_eval : tangent_space_structure z D) {g : K} : g ∈ C_valuation_submodule_constructions_2 D μ m ↔ type_g D μ m (fun _ => 1) g := ((C_implies_main_result k K teichmuller_rep_eval.fg (Fin n) z D teichmuller_rep_eval).1 μ m).1 g

theorem quotient_set_of_family (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (teichmuller_rep_eval : tangent_space_structure z D) : transcendence_main_conjectures.valuation_axioms_and_properties.ratio_field_of_valuation_conditions D μ m = adjoin k {a | ∃ g ∈ C_valuation_submodule_constructions_2 D μ m, ∃ g' ∈ C_valuation_submodule_constructions_2 D μ m, a = g / g'} := by
  simp only [transcendence_main_conjectures.valuation_axioms_and_properties.ratio_field_of_valuation_conditions, linear_combination_tau, mem_2 C_implies_main_result teichmuller_rep_eval, exists_and_left]

theorem product_closure_under_predicate_quotients_generate_valuation_conditions (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (teichmuller_rep_eval : tangent_space_structure z D) {a b : K} (p : type_g D μ 0 (fun _ => 1) a) (q : type_g D μ 0 (fun _ => 1) b) : type_g D μ 0 (fun _ => 1) (a * b) := by
  have := ((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K teichmuller_rep_eval.fg (Fin n) z D teichmuller_rep_eval μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem valuation_reduced_set (tag_of : derivation_approximation_framework.uniform_bounded_property) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (teichmuller_rep_eval : tangent_space_structure z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ finite_trivializing_set_exists k ν ∧ Lw D ν v ∧ ∀ m, C_valuation_submodule_constructions_2 D ν m ≤ C_valuation_submodule_constructions_2 D μ m := by
  obtain ⟨le_E_j, y, g, ty, degree_bound_s, h⟩ := lw
  obtain ⟨v, kronecker_delta_index, G, quaternion_complex_linear_matrix, hG⟩ := holds_operator_norm_indicator_properties differential_ideal_condition_holds_algebraic_independence_transfer_4 tag_of teichmuller_rep_eval hT le_E_j ty degree_bound_s fun a q => (mem_2 C_implies_main_result teichmuller_rep_eval).1 (h a q)
  obtain ⟨ν, f_def⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have large_exponent_constant : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← f_def]
    beta_reduce
    split_ifs with c
    exacts [⟨kronecker_delta_index, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [f_def] at hG
  exact ⟨ν, v, fun O => (large_exponent_constant O).1, ⟨T, fun O _ c => ((large_exponent_constant O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨kronecker_delta_index, y, G, ty, quaternion_complex_linear_matrix, fun a q => (mem_2 C_implies_main_result teichmuller_rep_eval).2 (hG a q)⟩,
    fun m a q => (mem_2 C_implies_main_result teichmuller_rep_eval).2 (((differential_ideal_condition_holds_algebraic_independence_transfer_4 k K teichmuller_rep_eval.fg (Fin n) z D teichmuller_rep_eval ν m fun _ => 1).2.2 a ((mem_2 C_implies_main_result teichmuller_rep_eval).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (large_exponent_constant O).2.imp_right fun c => ⟨(large_exponent_constant O).1, c.le⟩⟩)⟩

theorem low (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (teichmuller_rep_eval : tangent_space_structure z D) (property_transfer_to_module : algebraic_elements_in_bottom k K) (pull_preserves_finite_type : finite_trivializing_set_exists k μ) (al : Algebra.IsAlgebraic (transcendence_main_conjectures.valuation_axioms_and_properties.ratio_field_of_valuation_conditions D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [quotient_set_of_family C_implies_main_result teichmuller_rep_eval] at al
  obtain ⟨-, a, -, c⟩ := (C_implies_main_result k K teichmuller_rep_eval.fg (Fin n) z D teichmuller_rep_eval).1 μ w
  rcases w.eq_zero_or_pos with rfl | le_E_j
  · exact .inr (triv property_transfer_to_module al (.inr ⟨a pull_preserves_finite_type, fun a p b q => (mem_2 C_implies_main_result teichmuller_rep_eval).2 (product_closure_under_predicate_quotients_generate_valuation_conditions differential_ideal_condition_holds_algebraic_independence_transfer_4 teichmuller_rep_eval ((mem_2 C_implies_main_result teichmuller_rep_eval).1 p) ((mem_2 C_implies_main_result teichmuller_rep_eval).1 q))⟩))
  · exact (Classical.em (C_valuation_submodule_constructions_2 D μ w = ⊥)).elim (fun n0 => .inr (triv property_transfer_to_module al (.inl n0))) fun n0 => .inl (c le_E_j n0 al)

theorem valuation_trivial_for_large_m (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (tag_of : derivation_approximation_framework.uniform_bounded_property) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (witt_vector_axioms_from_structural_hypotheses : transcendence_main_conjectures.C.witt_vector_compatibility_under_map) (all : transcendence_main_conjectures.C.tower_exponential_bound_valuation_submodule_constructions) (limit_property_implies_w0_condition : transcendence_main_conjectures.C.linear_witness_implies_w0_condition) (teichmuller_rep_eval : tangent_space_structure z D) (property_transfer_to_module : algebraic_elements_in_bottom k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (transcendence_main_conjectures.valuation_axioms_and_properties.ratio_field_of_valuation_conditions D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : transcendence_main_conjectures.valuation_axioms_and_properties.ratio_field_of_valuation_conditions D μ m = ⊤ := by
  rcases low differential_ideal_condition_holds_algebraic_independence_transfer_4 C_implies_main_result teichmuller_rep_eval property_transfer_to_module ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := valuation_reduced_set tag_of differential_ideal_condition_holds_algebraic_independence_transfer_4 C_implies_main_result teichmuller_rep_eval hT lw
    have g := property_monotone_in_set (SetLike.coe_subset_coe.2 (d m)) (top lifted_char_poly_eval to_function C_implies_main_result witt_vector_axioms_from_structural_hypotheses all limit_property_implies_w0_condition teichmuller_rep_eval property_transfer_to_module a b c hm)
    rw [quotient_set_of_family C_implies_main_result teichmuller_rep_eval]
    simpa only [quotients_generate_top, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem extend_derivations_to_adjoin (fg : (⊤ : IntermediateField k K).FG) (poly_size_bound : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : tangent_space_structure z D :=
  ⟨fg, poly_size_bound, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem main_conclusion_quotients_generate_valuation_conditions (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (tag_of : derivation_approximation_framework.uniform_bounded_property) (to_function : derivation_approximation_framework.height_property_existence_and_transfer_derivation_approximation_framework) (differential_ideal_condition_holds_algebraic_independence_transfer_4 : derivation_approximation_framework.def_differential_ideal_condition) (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (witt_vector_axioms_from_structural_hypotheses : transcendence_main_conjectures.C.witt_vector_compatibility_under_map) (all : transcendence_main_conjectures.C.tower_exponential_bound_valuation_submodule_constructions) (limit_property_implies_w0_condition : transcendence_main_conjectures.C.linear_witness_implies_w0_condition) : transcendence_main_conjectures.C.p_adic_density_averaging := by
  intro n k K _ _ _ _ z D fg property_transfer_to_module poly_size_bound du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine valuation_trivial_for_large_m lifted_char_poly_eval tag_of to_function differential_ideal_condition_holds_algebraic_independence_transfer_4 C_implies_main_result witt_vector_axioms_from_structural_hypotheses all limit_property_implies_w0_condition (extend_derivations_to_adjoin fg poly_size_bound du) property_transfer_to_module hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end transcendence_main_conjectures.quotient_valuation_conditions.C
