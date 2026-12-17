import Proofs.real_matrix_complex_embedding

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_factorization_inductive.S
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT.M
open W (integrality_conditions_main over_morphism_component_properties commutant_of_lie_element height_growth_structure)
open matrix_determinant_diophantine_approximation (map_ofReal_formula complex_matrix_linear_combination commutes_with_all_tovs)
open LT.A (fixed_weight_structure transcendental_witness)
open Top.U (p_adic_val map_int_poly_to_rat)
variable {D : data_bundle_almost_complex_lattice_automorphic} {J : vec_2 D.n ℝ} {E : filtration_structure_filtration_weight_decomposition} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : fixed_weight_structure → ι → ℤ}
  {𝔪 : Submodule ℂ (algebraic_structure_data_centralizer_adjoin_approximation ι)} {ρ : vec_2 D.n ℂ →ₗ[ℂ] algebraic_structure_data_centralizer_adjoin_approximation ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → sq_matrix m ℚ} {ψ a : sq_matrix m ℚ}
  {z : sq_matrix m ℝ} {n : fixed_weight_structure → ℤ} {K : normal_basis_data E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : fixed_weight_structure → algebraic_structure_data_centralizer_adjoin_approximation ι} {c : sq_matrix m ℂ}

theorem complement_measure_identity (U : Finset ι) : linear_map_lift Uᶜ = 1 - linear_map_lift U := by
  rw [linear_map_lift, linear_map_lift, ← diagonal_one, diagonal_sub]; congr; funext p; by_cases d : p ∈ U <;> simp [d]
theorem measure_rank_equals_cardinality (U : Finset ι) : (linear_map_lift U).rank = U.card := by
  classical
  rw [linear_map_lift, rank_diagonal]; simp
theorem representation_preserves_rank (σ : fixed_weight_structure) (Y : algebraic_structure_data_centralizer_adjoin_approximation ι) : (block_diag σ Y).rank = Y.rank := rank_preserved_under_field_map σ.toRingHom Y
theorem orbit_set_def (k : hensel_lift_structure J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {G G' : algebraic_structure_data_centralizer_adjoin_approximation ι} (i : G * G' = 1) {U : Finset ι} {t e} {g : sq_matrix D.n ℝ}
    {A : sq_matrix m ℝ} (b : ∀ x, ρ (map_ofReal_formula t *ᵥ x) * (G * trace_sequence U * G') = G * trace_sequence U * G' * ρ x) (r : point_satisfies_conditions β (G * linear_map_lift U * G') e)
    (o : g * over_morphism_component_properties t = over_morphism_component_properties t * g ∧ IsUnit A ∧ A * over_morphism_component_properties a = over_morphism_component_properties a * A ∧ ∀ j, A * over_morphism_component_properties (ϱ j) = (∑ l, g l j • over_morphism_component_properties (ϱ l)) * A) :
    ∃ X X', Q β X (real_cast_bound_at_level A) ∧ Q β X' (real_cast_bound_at_level A⁻¹) ∧ ∀ σ, X' σ * X σ = 1 ∧ ∃ V, (V = U ∨ (V = Uᶜ ∧ V.card = U.card)) ∧
      X σ * block_diag σ (G * linear_map_lift U * G') = block_diag σ (G * linear_map_lift V * G') * X σ ∧ block_diag σ (G * linear_map_lift U * G') * X' σ = X' σ * block_diag σ (G * linear_map_lift V * G') := by
  obtain ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by, k_times_Co_le⟩ := o
  have i' := mul_eq_one_comm.1 i
  have u := congrArg real_cast_bound_at_level (nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 one_le_two_pow_nat))
  replace one_le_I_one := congrArg real_cast_bound_at_level one_le_I_one
  replace positive_definite_preserved_by := congrArg real_cast_bound_at_level positive_definite_preserved_by
  simp only [map_mul, map_one, ofReal_conj_compatibility] at u one_le_I_one positive_definite_preserved_by
  have u' := mul_eq_one_comm.1 u
  have v : ∀ x, real_cast_bound_at_level A * complex_matrix_linear_combination ϱ x = complex_matrix_linear_combination ϱ (real_cast_bound_at_level g *ᵥ x) * real_cast_bound_at_level A := fun x => by
    have := fun j => congrArg real_cast_bound_at_level (k_times_Co_le j)
    simp only [map_mul, ofReal_conj_compatibility, approx_sum_type_extend fun l => g l _] at this
    simp only [complex_matrix_linear_combination, Finset.mul_sum, mul_smul_comm, this, ← smul_mul_assoc, ← Finset.sum_mul, Finset.smul_sum, smul_smul, mulVec,
      dotProduct, Finset.sum_smul, mul_comm (x _)]
    rw [Finset.sum_comm]; rfl
  generalize real_cast_bound_at_level A⁻¹ = B', real_cast_bound_at_level A = B at u u' v positive_definite_preserved_by
  obtain ⟨X, q⟩ := k.int_to_rat_coe positive_definite_preserved_by
  obtain ⟨X', q'⟩ := k.int_to_rat_coe (c := B') (by linear_combination (norm := noncomm_ring) u * map_ofReal_formula a * B' - B' * map_ofReal_formula a * u' - B' * positive_definite_preserved_by * B')
  have w : G * trace_sequence U * G' = 1 - (G * linear_map_lift U * G' + G * linear_map_lift U * G') := by 
    rw [complement_indicator_formula, mul_sub, sub_mul, mul_one, i, mul_add, add_mul]
  have pp : ∀ σ, block_diag σ (G * linear_map_lift U * G') * block_diag σ (G * linear_map_lift U * G') = block_diag σ (G * linear_map_lift U * G') := fun σ => by
    rw [← map_mul, mul_assoc, ← mul_assoc G', ← mul_assoc G', i', one_mul, ← mul_assoc, mul_assoc G, indicator_idempotent_lie_rep_solution]
  have root_of_unity_map : Q β (fun σ => block_diag σ (G * linear_map_lift U * G')) (map_ofReal_formula e) := Q.proportional_entries_from r
  have finite_tiling_existence := Q.one_2.sub_2 (root_of_unity_map.add root_of_unity_map)
  have t2 := k.f.ext (finite_tiling_existence.mul finite_tiling_existence) .one_2 fun σ => by linear_combination (norm := noncomm_ring) pp σ + pp σ + pp σ + pp σ
  have commutator_defect_with_ab := fun x => k.f.ext ((k.map_to_real_x (map_ofReal_formula t *ᵥ x)).mul finite_tiling_existence) (finite_tiling_existence.mul (k.map_to_real_x x)) fun σ => by
    have := congrArg (block_diag σ) (b (σ.symm ∘ x))
    rwa [w, map_mul, map_mul, map_sub, map_add, map_one, ← gal_commutes_with_matrix_mulVec] at this
  generalize 1 - (map_ofReal_formula e + map_ofReal_formula e) = T at finite_tiling_existence t2 commutator_defect_with_ab
  refine ⟨X, X', q, q', fun σ => ?_⟩
  have y := k.f.inj (q'.mul q) .one_2 u σ
  obtain ⟨l, hl⟩ := k.scalar_form_under_central_commutation (((finite_tiling_existence.mul q').mul finite_tiling_existence).mul q) (fun x => by
    have := commutator_defect_with_ab (real_cast_bound_at_level g *ᵥ x)
    rw [mulVec_mulVec, ← one_le_I_one, ← mulVec_mulVec] at this
    have s : B' * complex_matrix_linear_combination ϱ (real_cast_bound_at_level g *ᵥ map_ofReal_formula t *ᵥ x) = complex_matrix_linear_combination ϱ (map_ofReal_formula t *ᵥ x) * B' := by
      linear_combination (norm := noncomm_ring) u * complex_matrix_linear_combination ϱ (map_ofReal_formula t *ᵥ x) * B' - B' * complex_matrix_linear_combination ϱ (real_cast_bound_at_level g *ᵥ map_ofReal_formula t *ᵥ x) * u' - B' * v _ * B'
    have s' : T * complex_matrix_linear_combination ϱ (map_ofReal_formula t *ᵥ x) = complex_matrix_linear_combination ϱ x * T := by
      linear_combination (norm := noncomm_ring) T * commutator_defect_with_ab x * T + t2 * complex_matrix_linear_combination ϱ x * T - T * complex_matrix_linear_combination ϱ (map_ofReal_formula t *ᵥ x) * t2
    linear_combination (norm := noncomm_ring) T * B' * T * v x - T * B' * this * B + T * s * T * B + s' * B' * T * B) σ
  obtain ⟨P, rfl | rfl, p1, p2⟩ := pm (pp σ) y hl
  · exact ⟨y, U, .inl rfl, p2⟩
  have s : block_diag σ (G * linear_map_lift Uᶜ * G') = 1 - block_diag σ (G * linear_map_lift U * G') := by rw [complement_measure_identity, mul_sub, sub_mul, mul_one, i, map_sub, map_one]
  have d : ∀ V : Finset ι, (block_diag σ (G * linear_map_lift V * G')).trace = V.card := fun V => by
    rw [mapMatrix_trace, trace_mul_cycle, i', one_mul]; simp [linear_map_lift]
  rw [← s] at p1 p2
  exact ⟨y, Uᶜ, .inr ⟨rfl, Nat.cast_injective (R := ℂ) (by rw [← d, ← d, p1])⟩, p2⟩
theorem gen : adjoin_closure_property := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M U G G' t e o cr mem_A_zero_iff A1 height_zero_real r1 => by
  classical
  obtain ⟨K, γ, α, δ, k⟩ := main_structure_holds M
  have cm := M.matrix_int_to_zmod.1.mem.2.1
  have := cm.1
  have := index_type_nonempty M.matrix_int_to_zmod.1
  have i := o.inv.1
  have cone_membership_divisibility : ∀ {Y Y' : algebraic_structure_data_centralizer_adjoin_approximation ι}, Y * Y' = 1 → Y.det ≠ 0 ∧ Y'.det ≠ 0 := fun e =>
    mul_ne_zero_iff.1 (by rw [← det_mul, e, det_one]; exact one_ne_zero)
  replace height_zero_real : point_satisfies_conditions β (1 * linear_map_lift (U 0) * 1) (e 0) := by rwa [one_mul, mul_one]
  replace r1 : point_satisfies_conditions β (G * linear_map_lift (U 1) * G') (e 1) := by
    rw [point_satisfies_conditions, Matrix.mul_assoc, Matrix.mul_assoc, ← r1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
  have q0 : Q β (fun σ => block_diag σ (1 * linear_map_lift (U 0) * 1)) (map_ofReal_formula (e 0)) := Q.proportional_entries_from height_zero_real
  have q_bracket_bound : Q β (fun σ => block_diag σ (G * linear_map_lift (U 1) * G')) (map_ofReal_formula (e 1)) := Q.proportional_entries_from r1
  have c : ∀ σ V₀ V₁, (V₀ = U 0 ∨ (V₀ = (U 0)ᶜ ∧ V₀.card = (U 0).card)) → (V₁ = U 1 ∨ (V₁ = (U 1)ᶜ ∧ V₁.card = (U 1).card)) →
      (block_diag σ (1 * linear_map_lift (U 0) * 1)).rank ≤ (block_diag σ (G * linear_map_lift V₁ * G') * block_diag σ (1 * linear_map_lift V₀ * 1)).rank + 1 := fun σ V₀ V₁ u v => by
    rw [← map_mul, representation_preserves_rank, representation_preserves_rank, one_mul, one_mul, mul_one, mul_one, measure_rank_equals_cardinality, mul_assoc G, mul_assoc G,
      rank_mul_eq_right_of_det_ne_zero _ _ (cone_membership_divisibility i).1]
    exact cr.2 ![V₀, V₁] (Fin.forall_fin_two.2 ⟨u, v⟩)
  have integrality_conditions_main : ∀ c : sq_matrix m ℚ, c.rank = (map_ofReal_formula c).rank := fun c => (rank_preserved_under_field_map (Rat.castHom ℂ) c).symm
  have rr : ∀ c : sq_matrix m ℝ, c.rank = (real_cast_bound_at_level c).rank := fun c => (rank_preserved_under_field_map ofRealHom c).symm
  obtain ⟨p, (qp : Q β _ (real_cast_bound_at_level p))⟩ := k.f.exists_real_coefficient (X := fun σ => (if transcendental_witness E σ (.refl ℂ) then 1 else 0 : ℂ) • 1) (fun σ τ d => by
    simp only [show transcendental_witness E σ (.refl ℂ) ↔ transcendental_witness E τ (.refl ℂ) from forall₃_congr fun x u _ => by rw [d x u]]) fun σ => by
    simp only [show transcendental_witness E (conjugate_tau σ) (.refl ℂ) ↔ transcendental_witness E σ (.refl ℂ) from forall₃_congr fun x u v => by
      rw [show conjugate_tau σ x = σ x from (cm.2.2 σ x u).2.symm.trans (congrArg σ v)], map_star_one_smul, apply_ite star, star_one, star_zero]
  obtain ⟨f, hf⟩ := k.f.poly_eval_comp k.pr k.semiconj_map qp fun t => ⟨_, rfl⟩
  refine ⟨⟨?_, ?_⟩, p, hensel_lemma_style (p := f) (hf.trans (congrArg (f.aeval ·) (ofReal_conj_compatibility a).symm)), fun d => ?_, map_r_matrix_injective ((map_mul real_cast_bound_at_level _ _).trans
    (k.f.ext (qp.mul qp) qp fun σ => by split_ifs <;> simp)), fun g A b => ?_⟩
  · simp only [integrality_conditions_main, k.f.matrix_full_rank q0, k.f.matrix_full_rank q_bracket_bound, representation_preserves_rank, one_mul, mul_one, rank_mul_eq_left_of_det_ne_zero _ _ (cone_membership_divisibility i).2,
      rank_mul_eq_right_of_det_ne_zero _ _ (cone_membership_divisibility i).1, measure_rank_equals_cardinality, cr.1]
  · rw [integrality_conditions_main, integrality_conditions_main, mapMatrix_mul, k.f.matrix_full_rank q0, k.f.matrix_full_rank (q_bracket_bound.mul q0)]
    refine (Finset.sum_le_sum fun t _ => c _ _ _ (.inl rfl) (.inl rfl)).trans ?_
    rw [Finset.sum_add_distrib]
    simpa using (k.f.minimal_degree_none_coefficient k.al.1 k.pr k.semiconj_map).2
  · simpa [transcendental_witness] using k.f.inj qp .integrable_zero_2 (d ▸ map_zero real_cast_bound_at_level) (.refl ℂ)
  obtain ⟨schwarz_form_and_metric_smoothness, h_smoothness_3, a0, -, index_three⟩ := orbit_set_def k (mul_one 1) (fun x => by rw [one_mul, mul_one]; exact mem_A_zero_iff x) height_zero_real (b 0).2
  obtain ⟨span_of_bilinear_pair, term_sgbxzz, -, a1, bound_iterated⟩ := orbit_set_def k i (fun x => by
    have : G' * (ρ (map_ofReal_formula (t 1) *ᵥ x) * G) * trace_sequence (U 1) = trace_sequence (U 1) * (G' * (ρ x * G)) := A1 x
    linear_combination (norm := noncomm_ring) G * this * G' - i * ρ (map_ofReal_formula (t 1) *ᵥ x) * G * trace_sequence (U 1) * G' +
      G * trace_sequence (U 1) * G' * ρ x * i) r1 (b 1).2
  obtain ⟨t₀, u₀⟩ := K.block_to_move_alt (.refl ℂ)
  obtain ⟨t₁, u₁⟩ := K.block_to_move_alt starRingAut
  simp only [rr, map_mul, ofReal_conj_compatibility]
  rw [k.f.matrix_full_rank (q0.mul qp), k.f.matrix_full_rank ((((q_bracket_bound.mul a1).mul a0).mul q0).mul qp)]
  refine (Finset.sum_le_sum (g := fun t => _ + if transcendental_witness E (K.s t) (.refl ℂ) then 1 else 0) fun t _ => ?_).trans
    (Finset.sum_add_distrib.le.trans (Nat.add_le_add_left ?_ _))
  · split_ifs
    · obtain ⟨y0_in_domain_X, V₀, v0, w_is_grade_zero, -⟩ := index_three (K.s t)
      obtain ⟨one_le_y_x, V₁, v1, -, w_of_EE_identity⟩ := bound_iterated (K.s t)
      rw [one_smul, mul_one (block_diag _ _), mul_one (_ * block_diag _ _), w_of_EE_identity, mul_assoc _ (schwarz_form_and_metric_smoothness _), w_is_grade_zero, ← mul_assoc _ _ (schwarz_form_and_metric_smoothness _),
        rank_mul_eq_left_of_det_ne_zero _ _ (cone_membership_divisibility y0_in_domain_X).2, mul_assoc (term_sgbxzz _), rank_mul_eq_right_of_det_ne_zero _ _ (cone_membership_divisibility one_le_y_x).1]
      exact c _ _ _ v0 v1
    · simp
  · rw [← Finset.card_filter]
    refine (Finset.card_le_card fun t d => ?_).trans (Finset.card_le_two (a := t₀) (b := t₁))
    exact Finset.mem_insert.2 (((Finset.mem_filter.1 d).2.symm.iterate_R_ge_two cm).imp (fun y => normal_basis_data.relation_B_unique fun x v => (y x v).trans (u₀ x v))
      fun y => Finset.mem_singleton.2 (normal_basis_data.relation_B_unique fun x v => (y x v).trans (u₁ x v)))
end almost_complex_lattice_automorphic.matrix_factorization_inductive.S
