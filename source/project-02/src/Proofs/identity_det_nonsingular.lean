import Proofs.schmidt_frame_properties
import Proofs.frame_weight_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem identity_matrix_nonsingular {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem opaque_prop_a4_holds : prop_a4_implication_chain := by
  intro cl sp deg_lex_monomial_order I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, eventually_inverse_shift_identity hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.exists_derivation_unit k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact frame_point_not_in_base_image (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.nonempty_extension_existence_valuation_ideal_multiplicative_properties I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.conn_near_roots I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (eventually_constant_main_conjecture_and_valuation_frame sp hl hX).and hl.const.zero_2).exists
  have hg : genus_2 k₀ F₀ = g := a2.symm.trans a1.genus_2
  have hb : tower_solution X₀ b := a3.mp a1.branch
  have mm := (sp.fiber_cardinality_bound_weierstrass_curve_lattice_embedding I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ weight_set n₀ n₁ → (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, weighted_step_sum X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ weight_set n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (weight_in_range_bounds a1.low.2.1 a1.low.2.2 hw).1
    have instance_schmidt_bass_valuation_theory_3 := sp.triple_from_pair I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, left_kernel_of_one_minus_eps, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, weighted_step_sum (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (deg_lex_monomial_order k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (identity_matrix_nonsingular h.2.2)
    obtain ⟨f, hf₀⟩ := (exists_power_basis sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold, poly_struct_invariance, p_adic_quotient_comp⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => eventually_nonmembership_preserved hl.const b (J j).1).and <|
      (instance_schmidt_bass_valuation_theory_3.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.zero_2.and <|
      (hl.const.det (Matrix.of fun i j => weighted_step_sum X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (card_le_two_pow_threshold j).mp (exponential_size_bound.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (deg_lex_monomial_order k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => product_le_exponential.2.1 _ complex_expression_le_bound (by
      rw [h0, bound_le_two_pow_threshold] at poly_struct_invariance
      simp only [p_adic_quotient_comp]
      exact poly_struct_invariance.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨left_kernel_of_one_minus_eps j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, eventually_preserves_if_one_zero hl.const, eventually_all.mpr fun a => instance_schmidt_bass_valuation_theory_3.1 _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 two_le_W3_two_pow_2 complex_sum_le derivation_six_is_zero a
    exact d3.2.2 _ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3.mem_3 (d1.basis w hw).1 a) _ (complex_sum_le a) fun j => by rw [d2.2, derivation_six_is_zero, c2, two_le_W3_two_pow_2]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, ackermann_bound_by_A]), ⟨?_, a1.submodule_family_from_aux.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.submodule_family_from_aux.1
  rwa [approximation_conditions_one_point_action_gl_transform, a_le_t_minus_invR_times_J_with_Q] at this

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
