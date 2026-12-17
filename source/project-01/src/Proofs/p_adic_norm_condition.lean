import Proofs.torsion_fixed_point_galois
import Proofs.quadratic_form_auxiliary_data
import Proofs.abelian_variety_number_field

namespace matrix_quadratic_forms_2

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure

theorem p_adic_norm_max_preserved_under_scaling {I : Type} {p : ℕ} [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {c c' : ℂ}
    {y y' : I → algebraic_closure_Q_galois_stabilizer_arithmetic} (z : c ≠ 0) (h : ∀ a, c * e (y a) = c' * e (y' a)) {b} (k : y b ≠ 0 ∧ ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b)‖) :
    y' b ≠ 0 ∧ ∀ a, ‖ι (y' a)‖ ≤ ‖ι (y' b)‖ := by
  refine ⟨fun o => k.1 (by simpa [o, z] using h b), fun a => ?_⟩
  have : y b * y' a = y a * y' b := e.injective (mul_left_cancel₀ z (by
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h, h]
    ring))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 ((map_ne_zero ι).2 k.1))
  rw [← norm_mul, ← map_mul, this, map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (k.2 a) (norm_nonneg _)

theorem condition_n_iff_local_max_norm_existence {n g : ℕ} {y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8 → algebraic_closure_Q_galois_stabilizer_arithmetic} : period_lattice_shift_condition n y ↔ ∀ (p : ℕ) [Fact p.Prime]
    (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), n < p → ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8, ∃ b', (∃ l, 4 • (scaled_y0 b' - scaled_y0 b) = lattice_span l) ∧ y b' ≠ 0 ∧
      ∀ a, ‖ι (y a)‖ ≤ ‖ι (y b')‖ := by
  have one (u v : ℕ) (t : ℤ) : (u : ℤ) = v + 2 • t ↔ 4 • ((u : ℝ) / (8 : ℕ) - v / (8 : ℕ)) = t := by
    rw [← Int.cast_inj (α := ℝ)]
    simp only [nsmul_eq_mul]
    push_cast
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have of_target (b b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 8) (t) : approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up b + 2 • t ↔ 4 • (scaled_y0 b' - scaled_y0 b) = lattice_span t := by
    simp only [Prod.ext_iff, funext_iff]
    exact and_congr (forall_congr' fun i => one _ _ _) (forall_congr' fun i => one _ _ _)
  refine ⟨fun h p _ ι lt b => ?_, fun h a b p _ ι lt => ?_⟩
  · obtain ⟨a, ha⟩ := Finite.exists_max fun a => ‖ι (y a)‖
    obtain ⟨_, ⟨c, ⟨t, q⟩, rfl⟩, z, le⟩ := h a b p ι lt
    exact ⟨c, ⟨t, (of_target b c t).1 q⟩, z, fun a' => (ha a').trans le⟩
  · obtain ⟨c, ⟨t, q⟩, z, le⟩ := h p ι lt b
    exact ⟨_, ⟨c, ⟨t, (of_target b c t).2 q⟩, rfl⟩, z, le a⟩

theorem holds_matrix_quadratic_forms_3 : period_relation_characterization := by
  rintro K _ A e g F Ω k n y n₂ k₀ ⟨s, N, N₀, low, up⟩ ⟨κ, infinite_place_coefficient_data, hy⟩
  rw [condition_n_iff_local_max_norm_existence]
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
  refine ⟨fun h => ?_, fun h => ⟨F.dim_eq.le, fun w E lt γ ⟨E', f⟩ m R o => ?_⟩⟩
  · have key (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (lt : n < p) :=
      (p_odd_torsion_fixed_iff_4_torsion (ι := ι) b (by omega) (by decide) dvd_rfl).1 fun γ f m R o =>
        let E : padic_data (padic_norm_roots_of_unity.height_one_ideal (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, ι, fun _ => Iff.rfl⟩
        h.2 _ ⟨p, ι, E.above⟩ lt γ ⟨⟨p, ι, E.above⟩, f⟩ m R fun d => o (Int.natCast_dvd_natCast.1 ((E.divisibility_iff_dvd _).1 d))
    exact ⟨fun p _ ι lt c => ((key p ι lt).2 c).imp fun c' q => ⟨(of_target c c').1 q.1, p_adic_norm_max_preserved_under_scaling ι c₀
      (fun a => (value a).symm) q.2⟩, fun w E γ R lt f => (key E.p E.e lt).1 γ f R⟩
  let D : padic_data w := ⟨E'.p, E'.e, E'.above⟩
  have eq : E'.p = E.p := (Nat.prime_dvd_prime_iff_eq E'.prime.out E.prime.out).1 (Int.natCast_dvd_natCast.1
    ((D.divisibility_iff_dvd _).1 ((padic_data.divisibility_iff_dvd ⟨E.p, E.e, E.above⟩ _).2 dvd_rfl)))
  replace lt : n < E'.p := lt.trans_eq eq.symm
  exact (p_odd_torsion_fixed_iff_4_torsion (ι := E'.e) b (by omega) (by decide) dvd_rfl).2 ⟨fun γ f R => h.2 w E' γ R lt f, fun c =>
    (h.1 _ E'.e lt c).imp fun c' q => ⟨(of_target c c').2 q.1, p_adic_norm_max_preserved_under_scaling _ infinite_place_coefficient_data value q.2⟩⟩ γ f m R
      fun d => o ((D.divisibility_iff_dvd _).2 (Int.natCast_dvd_natCast.2 d))

end matrix_quadratic_forms_2
