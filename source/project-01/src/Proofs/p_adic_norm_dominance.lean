import Proofs.p_adic_norm_condition

namespace matrix_quadratic_forms_2

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure

def p_adic_norm_dominance_condition {p g : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  ∀ a b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8, ∃ b' t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 2 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

theorem p_adic_norm_dominance_equivalence {p g : ℕ} [Fact p.Prime] {ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic} : p_adic_norm_dominance_condition ι y ↔
    ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8, ∃ b', (∃ l, 4 • (scaled_y0 b' - scaled_y0 b) = lattice_span l) ∧ y b' ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have of_target (b b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) (t) : approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 2 • t ↔ 4 • (scaled_y0 b' - scaled_y0 b) = lattice_span t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h b => ?_, fun h a b => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨c, t, q, z, le⟩ := h a b
    exact ⟨c, ⟨t, (of_target b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h b
    exact ⟨c, t, (of_target b c t).2 q, z, le a⟩

theorem abelian_variety_multiplicative_structure.property_transfer_via_forget {K : field_structure_def} [NumberField K] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ}
    (F : abelian_variety_multiplicative_structure A e g) {Ω} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic} (k₀ : k ≠ 0) (cover : lattice_matrix_approximation F.exp.ker Ω k)
    (rep : residue_pair_def e y (evaluate_quadratic_form 8 Ω)) {w : galois_stabilizer_spec.rule_entry K} (odd : ¬ galois_stabilizer_spec.derivation_structure_standard_etale_charts w 2) :
    galois_stabilizer_spec.ramification_condition_ramification_uniformization A w ↔ ∀ E : galois_stabilizer_spec.padic_data w, p_adic_norm_dominance_condition E.e y ∧ ∀ s : galois_stabilizer_spec.stabilizer_of_intermediate_field K, galois_stabilizer_spec.p_adic_power_condition E.e 1 s.1 →
      ∀ P : galois_stabilizer_spec.main_structure_unitary_approximation_setup A, 4 • P = 0 → s • P = P := by
  obtain ⟨s, N, N₀, low, up⟩ := cover
  obtain ⟨κ, infinite_place_coefficient_data, hy⟩ := rep
  simp only [p_adic_norm_dominance_equivalence]
  obtain ⟨ε, hε⟩ := lattice_reindexing_linear_maps.K.exists_rational_lift_of_complex_ex e
  obtain ⟨P, hP⟩ := s.lift_equiv_from_images
  let j : V (Fin g) →+ low_rank_decomposition_circuit_complexity_encoding_3 (embed_real_vector A) e := (F.exp.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = F.exp (N *ᵥ affine_transform Ω a) := by rw [← hP]; rfl
  obtain ⟨M, _, X, π, b, rfl, -⟩ := existence_of_number_field_model (A := embed_real_vector A) (j := j) ⟨F.dim_eq, s, ⟨fun a z => by
      obtain ⟨l, q⟩ := low _ ((hj a).symm.trans z)
      exact mem_lattice_iff_exists_index.2 ⟨_, P.injective (by rw [hP]; exact q.symm.trans (matrix_column_identity_galois_lattice_torsion _ l).symm)⟩, k, k₀, fun l hl => by
      obtain ⟨a, rfl⟩ := mem_lattice_iff_exists_index.1 hl
      rw [map_nsmul, hj]
      exact (F.exp.map_nsmul _ _).symm.trans (up _ ⟨Sum.elim a.1 a.2, (matrix_column_identity_galois_lattice_torsion _ _).symm⟩)⟩,
    _, F.parameter, F.exp, N, ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩, N₀, hj⟩ hε
  have point (c : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : replace_form (project_to_tail c) = scaled_y0 c := by ext <;> simp [scaled_y0, replace_form, project_to_tail]
  have value (c) : κ * e (y c) = X.c * e (X.θ (project_to_tail c)) := (congrFun hy c).symm.trans (point c ▸ X.ex_mem_degree_sum.coefficient_true_branch (project_to_tail c) :)
  have c₀ : X.c ≠ 0 := (nonvanishing_bilinear_form X.ex_mem_degree_sum 0).elim fun _ => left_ne_zero_of_mul
  have of_target (c c' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) : 4 • (project_to_tail c' - project_to_tail c) ∈ vanishing_ideal_cone_geometry.growth_condition_transcendence_degree_bounds_6 _ ↔ ∃ l, 4 • (scaled_y0 c' - scaled_y0 c) = lattice_span l := by
    rw [integral_lattice_valuation.integral_iff_image_in_lattice, show replace_form (4 • (project_to_tail c' - project_to_tail c)) = 4 • (scaled_y0 c' - scaled_y0 c) by ext <;> simp [scaled_y0, replace_form, project_to_tail]]
  have adjugate_times_eval (E : galois_stabilizer_spec.padic_data w) (m : ℕ) : galois_stabilizer_spec.derivation_structure_standard_etale_charts w m ↔ E.p ∣ m :=
    (padic_data.divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ _).trans Int.natCast_dvd_natCast
  have key (E : galois_stabilizer_spec.padic_data w) := p_odd_torsion_fixed_iff_4_torsion (ι := E.e) b (fun q => odd ((adjugate_times_eval E 2).2 q.dvd)) (r := 8)
    (by decide) dvd_rfl
  refine ⟨fun h E => ?_, fun h γ ⟨E, f⟩ m R o => (key E).2 ⟨(h E).2, fun c => ((h E).1 c).imp fun c' q =>
    ⟨(of_target c c').2 q.1, p_adic_norm_max_preserved_under_scaling _ infinite_place_coefficient_data value q.2⟩⟩ γ f m R fun d => o ((adjugate_times_eval E m).2 d)⟩
  obtain ⟨four, argmax_index⟩ := (key E).1 fun γ f m R o => h γ ⟨E, f⟩ m R fun d => o ((adjugate_times_eval E m).1 d)
  exact ⟨fun c => (argmax_index c).imp fun c' q =>
    ⟨(of_target c c').1 q.1, p_adic_norm_max_preserved_under_scaling E.e c₀ (fun a => (value a).symm) q.2⟩, four⟩

end matrix_quadratic_forms_2
