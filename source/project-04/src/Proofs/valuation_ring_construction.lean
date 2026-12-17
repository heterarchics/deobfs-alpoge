import Proofs.valuation_submodule_constructions
import Proofs.approximation_transfer_weierstrass
import Proofs.integral_subalgebra_valuation
import Proofs.valuation_height_bounds_11
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.valuation_height_quasi_finite.C
open IntermediateField Set Filter
open derivation_approximation_framework (tangent_space_structure field_extension_finitely_generated)
open transcendence_main_conjectures.W (valuation_triviality_structure stabilized_up_to_n valuation_derivation_degree)
open reduction_valuation_roth (Over)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open transcendence_bounded_freeness.Val (Top)
open transcendence_main_conjectures.dvr_valuation_independence.W (subalgebra_of_integral_elements adjoin_integral_set_is_top member_is_integral valuation_subring_over)
open transcendence_main_conjectures.valuation_integral_closure_2.W (algebraic_identity_TEPQ)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem invert_coordinate (W_property_transfer : transcendence_main_conjectures.W.uniform_bounded_configuration) (teichmuller_rep_eval : tangent_space_structure h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ valuation_triviality_structure k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := W_property_transfer
  obtain ⟨y, θ, tb, e⟩ := exists_factor_nonzero_map teichmuller_rep_eval
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => quotient_finite_rank tb τ)).exists
  obtain ⟨Ξ, -, -, color_branch_selection⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := color_branch_selection O o
  exact ⟨A, β, _, m, transcendence_main_conjectures.valuation_approximation_interpolation.W.reindex_hom_x c (Fintype.equivFin σ)⟩

theorem ext (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (fg : field_extension_finitely_generated k K) (teichmuller_rep_eval : tangent_space_structure h D) {T : Set K} {A : Finset K} {β x : K} (c : valuation_triviality_structure k T A β h)
    (hx : (∀ i a, stabilized_up_to_n k A a → stabilized_up_to_n k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), stabilized_up_to_n k A r ∧ h i * D i x = r * x ^ e) : valuation_triviality_structure k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.shift_deriv
  obtain rfl : D = D' := (lifted_char_poly_eval k K fg σ h teichmuller_rep_eval.tb).1.unique teichmuller_rep_eval f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have mul_height_exp_bound_algebraic_dependence_transfer_3 : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, mul_height_exp_bound_algebraic_dependence_transfer_3⟩, fun O o m => c.unit O o (up m), D, teichmuller_rep_eval, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => algebraic_integral_closure_valuation_characterization k K fg σ h D teichmuller_rep_eval _ (algebraic_identity_TEPQ teichmuller_rep_eval.tb mul_height_exp_bound_algebraic_dependence_transfer_3) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => valuation_subring_over d.1
  refine (weierstrass_main_theorem k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (subalgebra_of_integral_elements k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id member_is_integral))
    (top_le_iff.1 ((adjoin_integral_set_is_top teichmuller_rep_eval.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (stab_u _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem valuation_main_construction_from_hypotheses (W_property_transfer : transcendence_main_conjectures.W.uniform_bounded_configuration) (algebraic_integral_closure_valuation_characterization : transcendence_main_conjectures.W.algebraic_integral_closure) (weierstrass_main_theorem : transcendence_main_conjectures.W.reduction_condition_transcendence_bounded_freeness) (instance_derivation : transcendence_main_conjectures.W.derivation_scaling_condition) (chart_data_nonempty : derivation_approximation_framework.valuation_ring_division_property) (main_result_12 : transcendence_main_conjectures.valuation_discriminant_nonzero_bound) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (d2 : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.C.valuation_subring_implication_valuation_submodule_constructions := by
  intro F K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ι κ _ _ Θ b f m m0 h_theta_ne_zero H O o
  refine or_iff_not_imp_left.2 fun reduction_map_nonvanishing_coefficient => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 reduction_map_nonvanishing_coefficient
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have pair_zero_eq_encode_decode_state : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), wronskian_det_derivation_valuation_bounds_6 D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, ring_int_embedding, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := uniform_power_bound_for_valuation_units t (nonzero_discriminant_implies_nonzero_entries ring_int_embedding)
    refine ⟨ε, l, h, B, ring_int_embedding, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => density_zero_filter pair_zero_eq_encode_decode_state ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := exists_factor_nonzero_map teichmuller_rep_eval
  obtain ⟨a, ta⟩ := transcendence_bounded_freeness.Val.exists_Top_element tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, main_conclusion_quotients_generate_valuation_conditions⟩ := ta.edge_div_nat_map
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, parameter_y_at_least_one⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => parameter_y_at_least_one (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨pair_zero_eq_encode_decode_state, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, A_j_le_F, c⟩ := invert_coordinate W_property_transfer teichmuller_rep_eval T t0 o
  obtain ⟨D', f', -⟩ := c.shift_deriv
  have ring_int_embedding := ((lifted_char_poly_eval F K fg σ h f'.tb).2 z D teichmuller_rep_eval).1
  have C := instance_derivation F K fg σ h D' f' T
  have P : ∀ A, valuation_triviality_structure F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, valuation_derivation_degree F σ A U → f j * Θ ^ m / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have height_data_distance := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U height_data_distance j ((sigma_tendsto_at_top pair_zero_eq_encode_decode_state).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat ring_int_embedding (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((main_result_12 F K fg σ z D teichmuller_rep_eval U h height_data_distance.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (bound_on_bind_one_pow_lie_lattice_entry_bounds i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U height_data_distance.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := eventually_prime_residue_ring_homomorphism fg teichmuller_rep_eval height_function_diameter_properties_from_analyticity lifted_char_poly_eval d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨step_indicator_diff_orthogonal_pair_lattice_steps un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, valuation_triviality_structure F (T : Set K) A β h → (f j)⁻¹ ∈ A → stabilized_up_to_n F A (f j * Θ ^ m / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m) := fun A c q =>
    algebraic_integral_closure_valuation_characterization F K fg σ z D teichmuller_rep_eval A (algebraic_identity_TEPQ f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext algebraic_integral_closure_valuation_characterization weierstrass_main_theorem lifted_char_poly_eval fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (subalgebra_of_integral_elements F A).neg_mem ((C A β c).1 i _ t2), (derivation_inverse_formula _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(sigma_tendsto_at_top pair_zero_eq_encode_decode_state).2 v1.le, A_j_le_F⟩
  have q_bracket_bound := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 q_bracket_bound
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, ring_int_embedding, main_conclusion_quotients_generate_valuation_conditions _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 q_bracket_bound O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have degree_bound_s := mul_ne_zero pair_zero_eq_encode_decode_state (pow_ne_zero m h_theta_ne_zero)
  have l : O₁.valuation (f j * Θ ^ m / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have quaternion_complex_linear_matrix := div_ne_zero degree_bound_s (pow_ne_zero m (div_ne_zero ring_int_embedding (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => nonzero_discriminant_implies_nonzero_entries ring_int_embedding a)))
    have c2 := ext algebraic_integral_closure_valuation_characterization weierstrass_main_theorem lifted_char_poly_eval fg f' c1 fun d i => ⟨_, 2, (subalgebra_of_integral_elements F A).neg_mem (d i _ (G A c1 q_bracket_bound)), (derivation_inverse_formula _ _ _).1⟩
    have matrix_divisibility_implies_subspace_preservation : ∀ S : Finset K, ↑S ⊆ range b → valuation_triviality_structure F (T : Set K) (S ∪ insert (f j * Θ ^ m / (wronskian_det_derivation_valuation_bounds_6 D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext algebraic_integral_closure_valuation_characterization weierstrass_main_theorem lifted_char_poly_eval fg f' (ih s) fun _ a => (bound_on_bind_one_pow_lie_lattice_entry_bounds i).elim (fun e => ⟨0, 0, (subalgebra_of_integral_elements F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have four_element_fin_vector := matrix_divisibility_implies_subspace_preservation _ (finite_range b).coe_toFinset.le
    have galois_division_valuation := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(sigma_tendsto_at_top quaternion_complex_linear_matrix).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (sigma_tendsto_at_top c.mem.2.1).1 (algebraic_integral_closure_valuation_characterization F K fg σ z D teichmuller_rep_eval _ (algebraic_identity_TEPQ f'.tb four_element_fin_vector.mem.2.2) β⁻¹ (fun U pa => (sigma_tendsto_at_top c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ four_element_fin_vector (Finset.mem_union_right _ (Finset.mem_insert_of_mem q_bracket_bound)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((sigma_tendsto_at_top quaternion_complex_linear_matrix).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ galois_division_valuation)
    exact parameter_y_at_least_one ((O₁.valuation_le_one_iff _).1 (four_element_fin_vector.unit O₁ o₁ galois_division_valuation (((O₁.valuation_le_one_iff _).2 (galois_division_valuation _ four_element_fin_vector.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, ring_int_embedding, t, e⟩ := defect_quantity fg teichmuller_rep_eval chart_data_nonempty o le main_conclusion_quotients_generate_valuation_conditions m0 degree_bound_s (fun height_data_distance => (H O₁ height_data_distance j ((sigma_tendsto_at_top pair_zero_eq_encode_decode_state).1 (le (m1 _ q_bracket_bound)))).2 r) ring_int_embedding l
  exact ⟨ε, ε, h, ring_int_embedding, t, .inl rfl, e⟩
end transcendence_main_conjectures.valuation_height_quasi_finite.C
