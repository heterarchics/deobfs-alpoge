import Proofs.torsion_subgroup_estimate
import Proofs.padic_roots_of_unity_norm
import Proofs.coprime_multiple_divisibility
import Proofs.eigenform_lattice_structure
import Proofs.exponential_lattice_decomp

namespace sigma_decomposition_and_lattice

open galois_stabilizer_arithmetic group_action_lifting vanishing_ideal_cone_geometry ring_automorphism_lifting.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField M] {E : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {θ : pair_of_rational_vectors n → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (pair_of_rational_vectors n)} {R : Finset (pair_of_rational_vectors n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def fixed_by_scalar_annihilator_sigma_decomposition_and_lattice (Φ : stabilizer_of_intermediate_field M →* AddMonoid.End (pair_of_rational_vectors n ⧸ integer_lattice_vanishing_ideal_cone_geometry n)) (g : stabilizer_of_intermediate_field M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem decomposition_mod_N_sigma_decomposition_and_lattice (h : galois_representation_structure_sigma_decomposition_and_lattice E θ Φ) (g : stabilizer_of_intermediate_field M) {N : ℕ} (hN : N ≠ 0) : ∃ U, linear_map_compatibility_group_action_lifting E θ g.1 N U ∧
    (∀ a : pair_of_rational_vectors n, N • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → Φ g a = U a) ∧
      ∀ A, A ∣ N → fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ g A → ∀ a, A • a ∈ integer_lattice_vanishing_ideal_cone_geometry n → U a - a ∈ integer_lattice_vanishing_ideal_cone_geometry n := by
  obtain ⟨U, u1, primrec_snd_unpair⟩ := h.law g N hN
  refine ⟨U, u1, primrec_snd_unpair, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← primrec_snd_unpair a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem divisor_preserves_torsion_sigma_decomposition_and_lattice {A B : ℕ} (h : A ∣ B) {a : pair_of_rational_vectors n} (ha : A • a ∈ integer_lattice_vanishing_ideal_cone_geometry n) : B • a ∈ integer_lattice_vanishing_ideal_cone_geometry n :=
  torsion_subgroup_estimates.torsion_subgroup_monotone_torsion_subgroup_estimates h ha

theorem fixed_point_from_double_square (h : galois_representation_structure_sigma_decomposition_and_lattice E θ Φ) {g : stabilizer_of_intermediate_field M} {m : ℕ} (hm : m ≠ 0) (f : fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ g (2 * m ^ 2))
    {a : pair_of_rational_vectors n} (ha : m • a ∈ integer_lattice_vanishing_ideal_cone_geometry n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, witt_vector_generator_root_height_bounds_3_2⟩ := decomposition_mod_N_sigma_decomposition_and_lattice h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := linear_map_decomposition_sigma_decomposition_and_lattice (h.left_mult_conjugation 2 le_rfl) hm (witt_vector_generator_root_height_bounds_3_2 _ dvd_rfl f) ha
  rw [(u1.2 a (divisor_preserves_torsion_sigma_decomposition_and_lattice ⟨2 * m, by ring⟩ ha)).1, y2, (h.left_mult_conjugation 2 le_rfl).affine_transform _ _ parameter_y_at_least_one, h_zero_set_cover, one_mul]

theorem power_of_two_extension {g : stabilizer_of_intermediate_field M} {A : ℕ} (hA : A ≠ 0) (h₁ : fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ g A)
    (h₂ : ∀ j, fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ g (2 ^ j)) (j : ℕ) : fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.coprime_power_divisibility.color_indicator (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem existence_of_number_field_extension_sigma_decomposition_and_lattice (h : galois_representation_structure_sigma_decomposition_and_lattice E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField K) (le : M ≤ K),
    ∀ g : stabilizer_of_intermediate_field K, fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ (project_x le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set algebraic_closure_Q_galois_stabilizer_arithmetic), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem p_adic_norm_maximization (h : galois_representation_structure_sigma_decomposition_and_lattice E θ Φ) (k : eigenform_compatibility_structure e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl l) (u : ∀ g : stabilizer_of_intermediate_field M, p_adic_power_condition ι 1 g.1 → ∀ j, fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ integer_lattice_vanishing_ideal_cone_geometry n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ integer_lattice_vanishing_ideal_cone_geometry n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, height_max_height_cardinality_instances⟩ := (exponential_ring_homomorphism_preservation (h.left_mult_conjugation 2 le_rfl) ι).support_function_set le_rfl (padic_norm_of_coprime h2)
    (multiplicative_function_from_gaussian k.sg le_rfl e k.sc_nnreal ι) fun N valuation_bound_submodule => by
      obtain ⟨K, _, le, hK⟩ := existence_of_number_field_extension_sigma_decomposition_and_lattice h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, product_triple_le, hρ⟩ := integral_lattice_valuation.abbrev_polynomial_in_X ι K
      refine ⟨ρ, product_triple_le, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := padic_norm_roots_of_unity.padic_norm_property_padic_norm_roots_of_unity K l ι (θ a) fun g hg =>
        fixed_point_from_double_square h (g := project_x le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact power_of_two_extension (by positivity) (hK g) (u _ hg) _) ha
      by_cases kronecker_delta_index : w = 0
      · left
        simpa [kronecker_delta_index] using hw
      · exact Or.inr (hw ▸ hρ w kronecker_delta_index)
  obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := (height_max_height_cardinality_instances 0).2
  rw [zero_add] at product_le_exponential
  refine ⟨b, exponential_size_bound, fun d => z0 (norm_eq_zero.1 (by rw [← product_le_exponential, d, map_zero, norm_zero])), ?_⟩
  rwa [product_le_exponential]

end sigma_decomposition_and_lattice
