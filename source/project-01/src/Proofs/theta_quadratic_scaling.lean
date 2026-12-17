import Proofs.empty_module_placeholder

open galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module

noncomputable section
namespace lattice_reindexing_linear_maps.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : pair_of_rational_vectors n → k}
open vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice

theorem quadratic_form_scaling_identity_algebraic_lattice_fourier_analysis (h : theta_function_axiomatization 2 E θ) (a : pair_of_rational_vectors n) {l} (hl : l ∈ growth_condition_transcendence_degree_bounds_6 n) :
    theta_term_vanishing_ideal_cone_geometry 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + cross_term_matrix a l)) • theta_term_vanishing_ideal_cone_geometry 4 E θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * antisymmetric_bilinear_form _ (project_to_tail b) l = z := by
    obtain ⟨w, rfl⟩ := membership_via_pair_embedding.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, scalar_mul_via_pair_embedding four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← bilinear_form_equals_definition, cross_term_matrix, pair_to_vector_embedding, dotProduct]⟩
  rw [Pi.smul_apply, theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, smul_add, add_right_comm, h.affine_transform _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)), ← e_two_mul_eq_one_of_mem h z, ← h.add,
    ← hz]
  congr 2
  simp only [bilinear_form_equals_definition, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem den (a : pair_of_rational_vectors n) : ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ growth_condition_transcendence_degree_bounds_6 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _), integer_valued_sequences.mem_2.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end lattice_reindexing_linear_maps.K

namespace lattice_reindexing_linear_maps.finite_cover_structure

variable {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic}

theorem galois_equivariance_of_theta {n : Type} [Fintype n] [DecidableEq n] {L : field_structure_def} [NumberField L] (Y : Ab L e ε n) {τ : stabilizer_of_intermediate_field L}
    (f : phi_power_extension Y.Φ τ (2 * 4 ^ 2)) {a a' : pair_of_rational_vectors n} (u : Y.Φ τ a = a') :
    ∃ c : algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ b, τ.1 (vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε Y.θ a b) = c * vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry 4 ε Y.θ a' b := by
  have h := Y.to_algebra_object.left_mult_conjugation 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := K.den a
  obtain ⟨U, u₁, sum_problem_instance_parameters, u₃⟩ := decomposition_mod_N_sigma_decomposition_and_lattice Y.to_algebra_object τ (N := 2 * 4 ^ 2 * m) (by positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ growth_condition_transcendence_degree_bounds_6 n := divisor_preserves_torsion_sigma_decomposition_and_lattice (dvd_mul_left _ _) hm
  have w := K.quadratic_form_scaling_identity_algebraic_lattice_fourier_analysis h a' (QuotientAddGroup.eq_iff_sub_mem.1 ((sum_problem_instance_parameters a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := antisymmetric_bilinear_lattice.smul_representative_mem four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := linear_map_decomposition_sigma_decomposition_and_lattice h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 n := divisor_preserves_torsion_sigma_decomposition_and_lattice ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ growth_condition_transcendence_degree_bounds_6 n := smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, vanishing_ideal_cone_geometry.theta_term_vanishing_ideal_cone_geometry, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.affine_transform _ _ y₁, ← mul_assoc, ← h.add, ← mul_one (ε (cross_term_matrix (project_to_tail b) _)), ← y₃, ← h.add]
  congr 2
  simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, LinearMap.add_apply]
  linear_combination antisymmetric_bilinear_lattice.bilinear_form_antisymmetric_antisymmetric_bilinear_lattice y (4 • U a)

end lattice_reindexing_linear_maps.finite_cover_structure
