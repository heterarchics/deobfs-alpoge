import Proofs.ultrafilter_limit_countable
import Proofs.automorphic_transfer_finite_cover
import Proofs.coprod_block_matrix

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L automorphic_transfer_framework.L augmented_filter_structure matrix_quadratic_form_bounds.F diophantine_approximation_structure_automorphic_transfer_framework MvPolynomial Module Matrix
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open theta_series_lie_algebra (chain_threshold_structure.mono chain_threshold_structure.tower_le_prod)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def p_adic_norm_formula (D : data_bundle_almost_complex_lattice_automorphic) (U W : nat_le_mul_class D.n) : nat_le_mul_class D.n where
  carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ W}
  add_mem' := fun a b x u => by rw [ad_additive_adjoint_structure_constants, add_mulVec]; exact add_mem (a x u) (b x u)
  zero_mem' := fun x _ => by rw [ad_zero_simultaneous_diagonalization_lie, zero_mulVec]; exact zero_mem _
  smul_mem' := fun c _ a x u => by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec]; exact W.smul_mem c (a x u)
theorem stabilizer_real_span_membership {D : data_bundle_almost_complex_lattice_automorphic} {U W : nat_le_mul_class D.n} {y : vec_2 D.n ℝ} : y ∈ real_span_lie (p_adic_norm_formula D U W) ↔ ∀ x ∈ U, ad D.L ℝ y *ᵥ int_to_rat_coe x ∈ real_span_lie W := by
  simp only [toR_mem_span_toR, ad_map_linear_eq]
  exact ⟨fun h x u φ => h φ x u, fun h φ x u => h x u φ⟩
theorem stabilizer_is_sub_automorphic_transfer_framework {D : data_bundle_almost_complex_lattice_automorphic} {U W : nat_le_mul_class D.n} (h : W ≤ U) : D.Sub (p_adic_norm_formula D U W) := fun a u b v x w => by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (h (v x w))) (v _ (h (u x w)))
theorem lifting_sub_with_compatibility {E E₂ : data_bundle_almost_complex_lattice_automorphic} {f f' : Fin E.n → Fin E₂.n} (i : L.separating_model_data E₂ E f) (i' : L.separating_model_data E₂ E f') {U : nat_le_mul_class E.n} (s : E.Sub U) (t : vec_2 E.n ℤ) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ real_span_lie G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ int_to_rat_coe x ∈ real_span_lie U) ∧ z ∘ f' - z ∘ f ∈ real_span_lie U ∧
      ∀ a ∈ U, ad E.L ℚ a *ᵥ cast_vec_int_to_rat t = 0 → transfer_structure_congruence.spectral_sl2_analytic E (z ∘ f') a := by
  let C := U ⊓ p_adic_norm_formula E (Submodule.span ℚ {cast_vec_int_to_rat t}) ⊥
  have hC : ∀ a, a ∈ C ↔ a ∈ U ∧ ad E.L ℚ a *ᵥ cast_vec_int_to_rat t = 0 := fun a => and_congr_right fun _ =>
    ⟨fun h => h _ (Submodule.mem_span_singleton_self _), fun h x u => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 u
      rw [mulVec_smul, h, smul_zero]; exact zero_mem _⟩
  refine ⟨make_tuple f (p_adic_norm_formula E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f) ⊓ make_tuple f' (p_adic_norm_formula E C ⊥),
    fun a u b v => ⟨⟨i.sub_2 (stabilizer_is_sub_automorphic_transfer_framework le_rfl) a u.1.1 b v.1.1, ?_⟩, i'.sub_2 (stabilizer_is_sub_automorphic_transfer_framework bot_le) a u.2 b v.2⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.1.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.1.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1.1 _ v1) (v.1.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [ad_antisymmetric_simultaneous_diagonalization_lie (b ∘ f)]
    simp only [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, mulVec_sub]; abel
  · rw [real_span_inf, real_span_inf, Submodule.mem_inf, Submodule.mem_inf, mem_comap_iff_comp, mem_comap_iff_comp, stabilizer_real_span_membership, stabilizer_real_span_membership, orbit_closure_of_bot, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ⟨fun h a u v => h a ((hC a).2 ⟨u, v⟩), fun h a u => h a ((hC a).1 u).1 ((hC a).1 u).2⟩
    simp only [toR_mem_span_toR]
    refine forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]
theorem block_diag_injective_block_matrix_bilinear {g r : ℕ} {a b c d : matrix_quadratic_form_bounds.triplet_structure (g + r)} (h : theta_series_lie_algebra.combine_integrals a b = theta_series_lie_algebra.combine_integrals c d) : a = c ∧ b = d := by
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  exact ⟨this.1, this.2.2.2⟩
theorem relation_trans_bounded_dependence_structure {κ : Type} {x y z : κ → ℂ} (h : valid_params_probabilistic_independence_bounds x y) (h' : valid_params_probabilistic_independence_bounds x z) (i j : κ) : y i / y j = z i / z j := by
  obtain ⟨s, a, rfl⟩ := h
  obtain ⟨s', a', rfl⟩ := h'
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ a, mul_div_mul_left _ _ a']
theorem countable_range_of_complex_function {κ : Type} [Fintype κ] (x : κ → ℂ) : Countable (theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C x) := by
  rw [theta_series_lie_algebra.pair_action_identity, ← Subfield.closure_eq algebraic_closure_Q_in_C, ← Subfield.closure_union, ← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max _).trans (max_le (Set.Countable.le_aleph0 (theta_series_lie_algebra.alg_closure_countable.union ?_)) le_rfl)
  exact (Set.countable_range fun p : κ × κ => x p.2 / x p.1).mono (by rintro _ ⟨a, b, e⟩; exact ⟨(a, b), e.symm⟩)

theorem lattice_relation_uniqueness (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x₀ : full_theorem_hypotheses) (y₀ : auxiliary_hypotheses_bundle_automorphic_transfer_framework) (from_a : submodule_correspondence_property) (trace_nonneg_from_posdef : local_contractibility) (l1 : dimension_and_lattice_properties) (basis_product : extension_compatibility_property) (sg : finite_set_linear_traversal) (monomial_to_poly : property_existence_and_separation) (algebraicity_transfer : bounded_entry_prop) (rel : product_zariski_membership)
    (w_is_grade_zero : countable_cover_property) (al : property_dimension_bound) : main_approximation_claim := by
  intro S g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (al g) (w_is_grade_zero g)) (chain_threshold_structure.tower_le_prod (monomial_to_poly g) (chain_threshold_structure.tower_le_prod (rel g) (a.b.sym_sub_nonempty g)))) ?_
  rintro M M0 ⟨⟨al, w_is_grade_zero⟩, monomial_to_poly, rel, mu⟩ h3 f b l x₁ n₁ u
  have bs := fun D => ((S.C D).base M M0 h3).1
  have L := (l1 g b.r b.B).2
  obtain ⟨𝔭, p1, p2⟩ := (a.l.orbit_stabilizer_axioms_2 g b.r).2.1
  have val_in_ring_of_int : ∀ T, theta_series_lie_algebra.compatible_tau_lie l.1 T ↔ theta_series_lie_algebra.good_sequence_properties (𝔭 ⊓ l.1.normalizer) T := fun T => ⟨fun h => (p2 T h.1).1.weight_meets_normalizer a.l h, fun h =>
    (((a.l.orbit_stabilizer_axioms_2 g b.r).2.2 T h.1).2.2.2.1 _ n₁.1.2.1).2 ((h.point_stabilizer_le_submodule a.l).trans inf_le_right)⟩
  obtain ⟨h_lie_subalgebra, theta_series_sub, -, s, -⟩ := a.l.sl_condition g b.r _ l.1 b.𝔲 _ ((val_in_ring_of_int _).1 n₁.1) (le_inf (fun A h => (p1 A).2 (n₁.1.2.1 A h)) l.1.le_normalizer) inf_le_right u
  have u₁ := le_inf_iff.1 s.le.2.2.2
  obtain ⟨h_cell_lifting⟩ := mu b.r theta_series_sub (theta_series_lie_algebra.subalgebra_elements_symmetric a.l u₁.2 n₁.1.2.1)
  obtain ⟨t₀, ht⟩ := y₀.space_nonempty b.B.E
  obtain ⟨N, hN⟩ := (x₀.le_H_plus_one_times_pi _ _ _ n₁.2).1
  obtain ⟨v, boolean_component_weight⟩ := ((x₀.le_H_plus_one_times_pi _ _ _ n₁.2).2.1 N).1 hN
  obtain ⟨E', e', h⟩ := y₀.pd b.B.transfer_structure_transfer_structure_and_integral_closure b.B.E
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd b.B.E E'
  have ex : ∀ x, compatible_tau_lie l x → ∃ x', bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) x x' := fun x n =>
    let ⟨T', a1, a2, _⟩ := s.ex _ ((val_in_ring_of_int _).1 n.1)
    let ⟨y', bound_iterated, k_leq_R_bound⟩ := y₀.t1 _ t₀ _ _ N v ht n.2 boolean_component_weight
    ⟨(T', y'), n, a1, a2, bound_iterated, k_leq_R_bound⟩
  have map_ofReal_formula : ∀ x, compatible_tau_lie l x → product_height l x = product_height l x₁ := fun x n => by
    obtain ⟨x', w⟩ := ex x n
    obtain ⟨x'', w'⟩ := ex x₁ n₁
    have e2 := (a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ s u ((val_in_ring_of_int _).1 n.1) w.2.1 w.2.2.1).2.1
    have eventually_property_c_at_top := (a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ s u ((val_in_ring_of_int _).1 n₁.1) w'.2.1 w'.2.2.1).2.1
    have bounded_height_and_index_main_implication := ((val_in_ring_of_int _).1 n.1).rank_formula_two_times_dim a.l ((val_in_ring_of_int _).1 n₁.1)
    have nonzero_weight_existence_main_implication_chains_2 := w.2.2.1.rank_formula_two_times_dim a.l w'.2.2.1
    obtain ⟨c1, c2, -⟩ := split_pi_fiber (B := b.B) a from_a n.1
    obtain ⟨d1, d2, -⟩ := split_pi_fiber (B := b.B) a from_a n₁.1
    have abs_le_one_cases := maximizer_dominates c1 d1.1
    have main_result_step_three := maximizer_dominates d1 c1.1
    have linear_bound_coefficient := maximizer_dominates (E_fiber_correspondence a from_a n).1 n₁.2.1
    have main_result_final := maximizer_dominates (E_fiber_correspondence a from_a n₁).1 n.2.1
    rw [automorphic_transfer_framework.L.rank_formula_two_times_dim a n.1.2.1, automorphic_transfer_framework.L.rank_formula_two_times_dim a n.1.2.1]; omega
  let b' : separating_model_data g M := ⟨b.r, theta_series_sub, h_cell_lifting, b.B.up h⟩
  let R := fun (p : b.B.P b.r) (p' : (b.B.up h).P b.r) => p ∈ b.B.X b.r ∧ p' ∈ (b.B.up h).X b.r ∧
    ∃ x ∈ jet_universe_contains_special_set M {p}, ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) x x'
  have cl : ring_like_structure_on_relation (b.B.X b.r ×ˢ (b.B.up h).X b.r) (homogeneous_poly_eval_set_irreducible_component_dimension_3 (fun x (i : _ × _) => b.θ S x.1 i.1 * b'.θ S x.2 i.2) algebraic_closure_Q_in_C) {p | R p.1 p.2} := by
    obtain ⟨𝔥, h_intro_96⟩ := (a.l.pair_product_compat g b.r g b.r).2.2.2 (𝔭 ⊓ l.1.normalizer) l.1 h_lie_subalgebra (fun A h => (p1 A).1 h.1) s.le.1 s.le.2.1 s.le.2.2.1
    obtain ⟨G, g1, g2⟩ := lifting_sub_with_compatibility (f' := (e₂ ∘ .inr) ∘ (e' ∘ .inr)) (left_inclusion_is_embedding h₂)
      (fun K _ c d => by rw [← Function.comp_assoc, right_inclusion_is_embedding h₂, right_inclusion_is_embedding h]; rfl) n₁.2.2.1 (v *ᵥ t₀)
    have := rel h3 b.r _ _ b.𝒟 h_cell_lifting b.B (b.B.up h) E₂ e₂ 𝔥 G _ _ _ _ _ _ algebraic_closure_Q_in_C h₂ (bs _) (bs _) le_rfl (fun y => algebraicity_transfer _ _ M y M0 h3)
      (fun y => algebraicity_transfer _ _ M y M0 h3) fun Y hY => by
        obtain ⟨T, T', e, a1, a2, a3⟩ := (h_intro_96 Y).1 hY
        refine ⟨T, T', e, fun Z z Z' z' => (h_intro_96 _).2 ⟨Z, Z', rfl, a1.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset (u.trans s.le.1) _ z),
          a2.kernel_membership_iff_stability.1 (theta_series_lie_algebra.lie_ideal_kernel_subset u₁.1 _ z'), z'.1, ?_⟩⟩
        simpa using sub_mem (add_mem (theta_series_lie_algebra.orthogonal_antitone u₁.2 z'.2) a3.2) (theta_series_lie_algebra.orthogonal_antitone u z.2)
    have iterated_power_tower_bounded_height_finiteness : ∀ z z', paired_relation_structure b.B (b.B.up h) e₂ 𝔥 G z z' ↔ bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) z z' := fun z z' => by
      have q_bracket_bound : transfer_structure_congruence.probability_x e₂ (b.B.shifted_value z) ((b.B.up h).shifted_value z') ∘ (e₂ ∘ .inl) = b.B.shifted_value z := funext fun i => coprod_map_apply_inl i
      have pm_identity : transfer_structure_congruence.probability_x e₂ (b.B.shifted_value z) ((b.B.up h).shifted_value z') ∘ ((e₂ ∘ .inr) ∘ (e' ∘ .inr)) = z'.2 := funext fun i => (coprod_map_apply_inr _).trans (coprod_map_apply_inr i)
      have ev_negation_identity := g2 (transfer_structure_congruence.probability_x e₂ (b.B.shifted_value z) ((b.B.up h).shifted_value z'))
      rw [q_bracket_bound, pm_identity] at ev_negation_identity
      refine ⟨fun ⟨c1, c2, _, abs_le_one_cases⟩ => ?_, fun w => ⟨(h_intro_96 _).2 ⟨_, _, rfl, (val_in_ring_of_int _).1 w.1.1, w.2.2.1, w.2.1⟩,
        (h₂.2.1 _ _).2 ⟨w.1.2.1, maps_into_E_X (B := b.B.up h) ⟨w.2.1.1, w.2.2.2.1.1⟩⟩, g1, ev_negation_identity.2 ⟨w.1.2.2.2, w.2.2.2.1.2, w.2.2.2.2.2⟩⟩⟩
      obtain ⟨T, T', e, a1, a2, a3⟩ := (h_intro_96 _).1 c1
      obtain ⟨rfl, rfl⟩ := block_diag_injective_block_matrix_bilinear e
      obtain ⟨m1, double_poly_map⟩ := (h₂.2.1 _ _).1 c2
      obtain ⟨d1, d2, d3⟩ := ev_negation_identity.1 abs_le_one_cases
      exact ⟨⟨(val_in_ring_of_int _).2 a1, m1, n₁.2.2.1, d1⟩, a3, a2, ⟨((h.2.1 _ _).1 double_poly_map).2, d2⟩, (boolean_component_weight.2 t₀).1, d3⟩
    simp only [iterated_power_tower_bounded_height_finiteness] at this
    convert this using 1
    exact Set.ext fun p => and_assoc.symm
  have h_in_closure_2 := ((sg _ _ _ _ _ _ _ _ _ _ (f b).model (f b').model).2 algebraic_closure_Q_in_C _ fun p q => ⟨q.1, q.2.1⟩).1 cl
  have ad := fun (b : separating_model_data g M) x hx => ((l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x hx).1
  have h_orbit_dim_eq : ∀ (b : separating_model_data g M), ∀ p ∈ b.B.X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, x ∈ b.B.X b.r ∧ (f b).closure_transfer_across_spans.sd p + finrank ℚ b.𝔲 = product_height (combined_lie_algebra b.𝔲 x) x := by
    rintro b p hp _ ⟨γ, c, δ, d, p₀, e, rfl⟩
    rw [show p₀ = p from e]
    obtain ⟨t1, -, t2⟩ := transport_preserves_fiber_and_metric trace_nonneg_from_posdef l1 b.𝒟.symm (theta_series_lie_algebra.bounded_element_satisfies_condition a.l c) (set_antitone_in_M x₀.lv _ h3 d) hp
    exact ⟨t1, (al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _) _ p (((l1 g b.r b.B).2 _ p).1 (ad b p hp)).1 le_sup_right).2.trans t2.symm⟩
  have inverse_right_mul_eq_one : ∀ p ∈ b.B.X b.r, ∀ p' ∈ (b.B.up h).X b.r, ∀ x ∈ jet_universe_contains_special_set M {p}, ∀ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) x x' →
      (f b').closure_transfer_across_spans.sd p' + product_height (l ⊓ combined_lie_algebra b.𝔲 x) x = (f b).closure_transfer_across_spans.sd p + finrank ℚ b.𝔲 := fun p hp p' hp' x c x' d w => by
    have one_le_y_x := (basis_product g b.r b.B _ _ h l _ _ b.𝔲 _ _ x x' s u ((val_in_ring_of_int _).1 w.1.1) w).1
    have y2 := (h_orbit_dim_eq b p hp x c).2
    have h_zero_set_cover : (f b').closure_transfer_across_spans.sd p' + finrank ℚ theta_series_sub = product_height (combined_lie_algebra theta_series_sub x') x' := (h_orbit_dim_eq b' p' hp' x' d).2
    omega
  have lie_subalgebra_from_embedding : finrank ℚ b.𝔲 ≤ product_height l x₁ := by
    obtain ⟨-, c1, c2, -⟩ := (l1 g b.r b.B).1 b.𝔲 b.𝒟.symm x₁ (((L l x₁).2 n₁).2.1 ((L l x₁).2 n₁).1)
    have := (((L l x₁).2 n₁).2.2.2 _ c1).2.2.1
    rwa [inf_eq_right.2 (show (theta_series_lie_algebra.pair_well_formed g b.𝔲, ⊥) ≤ l from ⟨u, bot_le⟩), c2] at this
  refine ⟨_, h_lie_subalgebra, theta_series_sub, h_cell_lifting, _, E', e', h, s, fun x n => ⟨(val_in_ring_of_int _).1 n.1, map_ofReal_formula x n, ex x n⟩,
    ⟨R, product_height l x₁ - finrank ℚ b.𝔲, fun p p' r => ⟨r.1, r.2.1, ?_, ?_, ?_⟩, h_in_closure_2⟩, Nat.sub_add_cancel lie_subalgebra_from_embedding,
    fun p hp p' hp' => ⟨fun r => r.2.2, fun r => ⟨hp, hp', r⟩⟩⟩
  · intro c₀ c
    obtain ⟨t₁, -, t2, sum_bounded_by_next_growth⟩ := special_set_factorization_property (S := (f b).closure_transfer_across_spans) (S' := (f b').closure_transfer_across_spans) (R := R) h_in_closure_2
    have sep := (monomial_to_poly b.r theta_series_sub h_cell_lifting h3 (b.B.up h) _ _ _ (bs _)).2
    choose! φ hφ using ex
    refine (a.G.f.galois_irred_dim _ (countable_range_of_complex_function _)).2.1 _ ((Set.countable_range fun q : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + b.r) × gl_int b.B.D.n =>
      b'.θ S (φ (map_submodule_by_linear q.1 q.2 p)) c / b'.θ S (φ (map_submodule_by_linear q.1 q.2 p)) c₀).mono ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    have hq : ∀ z ∈ algebraic_closure_Q_in_C, σ z = z := fun z q => hσ z (le_sup_left (a := algebraic_closure_Q_in_C) q)
    obtain ⟨p₁, c1, -⟩ := (f b').spec.p_adic_main_theorem σ (hq _ (theta_series_lie_algebra.iff_is_algebraic.2 (f b').alg)) p' r.2.1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b).model.ne p r.1)
    have kappa_injective : σ (b.θ S p k) ≠ 0 := (map_ne_zero σ).2 hk
    obtain ⟨-, -, _, ⟨γ, -, δ, -, p₀, e, rfl⟩, x', d, w⟩ := sum_bounded_by_next_growth σ (fun z q => hq z (t2 q)) p p' p p₁ r ⟨r.1, r.1, b.θ S p k / σ (b.θ S p k),
      div_ne_zero hk kappa_injective, funext fun i => by
        have : σ (b.θ S p i / b.θ S p k) = b.θ S p i / b.θ S p k := hσ _ (le_sup_right (a := algebraic_closure_Q_in_C) (Subfield.subset_closure ⟨k, i, rfl⟩))
        rw [map_div₀, div_eq_div_iff kappa_injective hk] at this
        show b.θ S p i = b.θ S p k / σ (b.θ S p k) * σ (b.θ S p i)
        rw [div_mul_eq_mul_div, eq_div_iff kappa_injective, ← this, mul_comm]⟩ c1
    rw [show p₀ = p from e] at w
    have w' := hφ _ w.1
    have combined_left_adjustment : x' ∈ (b.B.up h).X b.r := ⟨w.2.1.1, w.2.2.2.1.1⟩
    obtain ⟨p₂, e₂', o, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 c1.2.1) d
    rw [show p₂ = p₁ from e₂'] at o
    have nu := ((l1 g b.r (b.B.up h)).1 theta_series_sub h_cell_lifting.symm x' combined_left_adjustment).2.1
    have integer_matrix_one := (sep x' combined_left_adjustment p₁ c1.2.1).2 (orbit_map_monotone (Set.singleton_subset_iff.2 (((l1 g b.r _).2 _ _).2 nu).1) o)
    have formal_deriv_coeff := (a.l.rank_exchange g b.r _ _ _ b.𝔲 _ _ _ s u ((val_in_ring_of_int _).1 w.1.1) w.2.1 w.2.2.1).2.2.le ⟨w'.2.1, w.2.2.1.kernel_membership_iff_stability.2 w'.2.2.1⟩
    have e2 := (basis_product g b.r b.B _ _ h l _ _ b.𝔲 _ _ _ x' s u ((val_in_ring_of_int _).1 w.1.1) w).2.2 _ w'
    have e1 := (split_pi_fiber (B := b.B.up h) a from_a nu.1).2.2 _ formal_deriv_coeff
    have total_scale := (sep x' combined_left_adjustment _ ⟨w'.2.1.1, w'.2.2.2.1.1⟩).2 (element_in_closure ⟨formal_deriv_coeff, by
      have index_three : p_is_unit (b.B.up h) (theta_series_lie_algebra.pair_well_formed g theta_series_sub) ≤ ⊥ := fun c hc => b.B.pi_single_one_degree_bound.1 (((LieSubalgebra.mem_bot _).1
        (map_le_self_coproduct_maps_and_lie_subalgebra_structure a (project_lie_subalgebra_monotone ((bounded_and_property a nu.1.2.1).1.trans eq_bottom_of.le) hc))).trans (map_zero _).symm)
      have g_inverse_lipschitz := sub_eq_zero.1 (orbit_closure_of_bot.le (real_span_mono.2 index_three e1.2))
      rw [show (b.B.up h).shifted_value (φ _) = (b.B.up h).shifted_value x' from congrArg₂ (transfer_structure_congruence.probability_x e') g_inverse_lipschitz e2]
      exact ⟨nu.2.1, by simp⟩⟩)
    refine ⟨(γ, δ), (relation_trans_bounded_dependence_structure total_scale integer_matrix_one c c₀).trans ?_⟩
    rw [map_div₀]
    exact relation_trans_bounded_dependence_structure c1.2.2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩ c c₀
  · obtain ⟨hp, hp', x, c, x', d, w⟩ := r
    have one_le_y_x := inverse_right_mul_eq_one p hp p' hp' x c x' d w
    have y2 := (((L l x).2 w.1).2.2.2 _ ((L _ x).1 (ad b x (h_orbit_dim_eq b p hp x c).1)).1).2.2.1
    have h_zero_set_cover := map_ofReal_formula x w.1
    exact (by omega : ∀ s s' k u m m', s' + k = s + u → k ≤ m → m = m' → u ≤ m' → s ≤ s' + (m' - u)) _ _ _ _ _ _ one_le_y_x y2 h_zero_set_cover lie_subalgebra_from_embedding
  · obtain ⟨k, hk⟩ := Function.ne_iff.1 ((f b').model.ne p' r.2.1)
    have := countable_range_of_complex_function (b'.θ S p')
    obtain ⟨K, K1, K2, base_case_prop⟩ : ∃ K : Subfield ℂ, IsAlgClosed K ∧ theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p') ≤ K ∧ ∀ t ∈ K, IsAlgebraic (theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p')) t :=
      ⟨(algebraicClosure (theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p')) ℂ).toSubfield, (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed,
        fun z q => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨z, q⟩ : theta_series_lie_algebra.pair_action_identity algebraic_closure_Q_in_C (b'.θ S p'))), fun _ q => mem_algebraicClosure_iff.1 q⟩
    have n0 := (f b).model.ne p r.1
    have s0 := theta_in_specialization_locus (S := (f b).closure_transfer_across_spans) (K := K) a.G r.1
    have h_integral_5 : algebraic_closure_Q_in_C ≤ K := le_sup_left.trans K2
    have h_bounded_dependence : ∀ w ∈ (f b).closure_transfer_across_spans.cluster_set_def K p, R w p' := fun w hw => by
      obtain ⟨𝓕, f1, f2⟩ := cl
      refine (Set.ext_iff.1 f2 (w, p')).2 ⟨⟨hw.1, r.2.1⟩, fun F hF => ?_⟩
      have z := ((Set.ext_iff.1 f2 (p, p')).1 r).2 F hF
      obtain ⟨j, P, q_bracket_bound, pm_identity, rfl⟩ := f1 hF
      have ev : ∀ w, eval (b.θ S w) (bind₁ (fun i => MvPolynomial.X i.1 * C (proportional_entries_from (b'.θ S) k p' i.2)) P) =
          (b'.θ S p' k)⁻¹ ^ j * eval (fun i => b.θ S w i.1 * b'.θ S p' i.2) P := fun w => by
        rw [theta_series_lie_algebra.eval_bind_eval, ← theta_series_lie_algebra.hom_preserves_smul q_bracket_bound]
        congr 2; funext i; simp only [map_mul, eval_X, eval_C, proportional_entries_from, Pi.smul_apply, smul_eq_mul]; ring
      have := hw.2 _ ⟨1 * j, _, q_bracket_bound.aeval _ fun i => (isHomogeneous_X ℂ i.1).mul (isHomogeneous_C _ _),
        theta_series_lie_algebra.over_bind1 (fun m => h_integral_5 (pm_identity m)) _ fun i => (theta_series_lie_algebra.over_X K _).mul (theta_series_lie_algebra.over_C (K2 (le_sup_right (a := algebraic_closure_Q_in_C)
          (Subfield.subset_closure ⟨k, i.2, rfl⟩)))), rfl⟩ ((ev p).trans (mul_eq_zero_of_right _ z))
      exact (mul_eq_zero.1 ((ev w).symm.trans this)).resolve_left (pow_ne_zero _ (inv_ne_zero hk))
    have h_al_bound := al b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)
    have block_to_move_alt := (w_is_grade_zero b.r b.𝔲 b.𝒟 h3 b.B _ _ _ (bs _)).2
    have joint_condition_transfer : ∀ x z x', bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) x x' → bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) z x' → z ∈ shifted_set l x := fun x z x' c d =>
      ⟨⟨d.1.1.1, by simpa using sub_mem c.2.1.2 d.2.1.2⟩, d.1.2.1, by simpa using sub_mem c.2.2.2.1.2 d.2.2.2.1.2⟩
    obtain ⟨_, ⟨x', d, x, w, rfl⟩, one_point_weighted_sum_probabilistic_independence_bounds⟩ := block_to_move_alt _ {Z | ∃ x' ∈ jet_universe_contains_special_set (B := b.B.up h) M {p'}, ∃ x, bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) x x' ∧ Z = jet_universe_contains_special_set M (shifted_set l x)} s0
      ((Set.countable_range fun q : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + b.r) × gl_int b.B.E.n =>
        jet_universe_contains_special_set M {x | bounded_by_s_class l h_lie_subalgebra (v *ᵥ t₀) x (map_submodule_by_linear (B := b.B.up h) q.1 q.2 p')}).mono (by
          rintro _ ⟨_, ⟨γ, -, δ, -, p₀, e, rfl⟩, x, w, rfl⟩
          rw [show p₀ = p' from e] at w
          exact ⟨(γ, δ), congrArg _ (Set.ext fun z => ⟨joint_condition_transfer x z _ w, w.move l1⟩)⟩))
      (by rintro _ ⟨_, -, x, w, rfl⟩; exact (h_al_bound l x w.1 u).1.1) fun w hw => by
        obtain ⟨c1, -, x, c, x', d, q⟩ := h_bounded_dependence w hw
        obtain ⟨w₀, e, o, -⟩ := hull_pairwise_connection a (Set.singleton_subset_iff.2 c1) c
        rw [show w₀ = w from e] at o
        exact ⟨_, ⟨x', d, x, q, rfl⟩, orbit_map_monotone (Set.singleton_subset_iff.2 ((L l x).2 q.1).1) o⟩
    obtain ⟨z, integer_matrix_one, total_scale, -, power_p_minus_one_in_closure, four_vector_interleave⟩ := orbit_set_def a x₀.lv trace_nonneg_from_posdef l1 b.𝒟.symm h3 (fun l x u v => (h_al_bound l x u v).1.1) (bdd_above_implies a.G (f b).closure_transfer_across_spans).empty block_to_move_alt
      w.1 u r.1 s0 (theta_series_lie_algebra.element_in_own_fiber _ _ r.1) one_point_weighted_sum_probabilistic_independence_bounds (theta_series_lie_algebra.trunc_sub_x (theta_series_lie_algebra.uniform_eqicontinuity_widen_family h_integral_5 (theta_is_specialization_of (S := (f b).closure_transfer_across_spans) a.G r.1)) ((f b).spec.least p r.1).1.2)
    have one_le_y_x := inverse_right_mul_eq_one p r.1 p' r.2.1 z total_scale x' d (w.move l1 integer_matrix_one)
    have y2 := (h_al_bound _ z power_p_minus_one_in_closure (le_inf u le_sup_right)).2
    have h_zero_set_cover := mono (S := (f b).closure_transfer_across_spans) a.G four_vector_interleave
    have def_delta_weighted_term := (specialization_measure_eq_theta_val (S := (f b).closure_transfer_across_spans) (K := K) a.G a.k r.1).trans (((a.k.hRK _ _ _ _ _ n0 n0).2.2.2 K K2).2 base_case_prop)
    exact (by omega : ∀ s s' k u d o e, s' + k = s + u → d + u = k → o ≤ d → o = e → s' + e ≤ s) _ _ _ _ _ _ _ one_le_y_x y2 h_zero_set_cover def_delta_weighted_term
end automorphic_transfer_framework
