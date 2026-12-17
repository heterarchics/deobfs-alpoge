import Proofs.number_field_torsion_lift
import Proofs.span_descent_fixed_points

namespace matrix_quadratic_forms_2

open discriminant_bound_number_field galois_stabilizer_arithmetic axiom_bundle group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.finite_cover_structure NumberField Height

variable {g k M : ℕ}

section
variable {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : abelian_variety_data g k C Γ)

theorem abelian_variety_data.scaling_action_existence {n : ℕ} (n₀ : n ≠ 0) : ∃ Y : abelian_variety_data g (k * n) C Γ, Y.Ω = X.Ω ∧ Y.action = X.action ∧
    ∀ a, Y.map a = X.map ((n : ℝ)⁻¹ • a) := by
  have r₀ : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have back (a : V (Fin g)) : n • (n : ℝ)⁻¹ • a = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ r₀]
  have down (a : V (Fin g)) (h : X.map ((n : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
    rw [← back a, map_nsmul, h, smul_zero]
  refine ⟨⟨X.Ω, X.map.comp (LinearMap.lsmul ℝ _ (n : ℝ)⁻¹).toAddMonoidHom, X.action, X.symm_implies,
    mul_ne_zero X.ne_zero n₀, fun y => ?_, fun a h => ?_, fun l => ?_, fun σ => ?_⟩, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨a, rfl⟩ := X.surjective y
    exact ⟨(n : ℝ) • a, congrArg X.map (inv_smul_smul₀ r₀ a)⟩
  · obtain ⟨l, hl⟩ := X.integral _ h
    exact ⟨(n : ℤ) • l, by rw [approximation_hypotheses_valuation_definitions.embed_int_smul, ← hl, Int.cast_natCast]; exact (smul_inv_smul₀ r₀ a).symm⟩
  · refine (congrArg X.map ?_).trans (X.exponent l)
    change (n : ℝ)⁻¹ • (k * n) • lattice_span l = _
    rw [mul_smul, smul_comm, smul_comm _ n, back]
  · obtain ⟨F, c_prime_is_valid, period, law⟩ := X.conjugate σ
    refine ⟨F, c_prime_is_valid, fun l h => period l (down l h), fun m m₀ => ?_⟩
    obtain ⟨U, d, h⟩ := law m m₀
    refine ⟨U, d, fun a o => ⟨?_, (h a (down _ o)).2.1, fun b q => (h a (down _ o)).2.2 b (down _ q)⟩⟩
    exact (h ((n : ℝ)⁻¹ • a) ((congrArg X.map (smul_comm _ _ _)).trans o)).1.trans (congrArg X.map (U.map_smul _ _))

theorem abelian_variety_data.map_kernel_characterization {u : (Fin g → ℂ) → C} (map : ∀ a, X.map a = u (affine_transform X.Ω a)) :
    (∀ z, u z = 0 → z ∈ lattice_from_period_matrix_abelian_variety_classification X.Ω) ∧ ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification X.Ω, k • u z = 0 := by
  have algebraic_element_periodic_under_ring_endo (m : frobenius_energy_measure g → ℤ) :
      affine_transform X.Ω (lattice_span (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, ring_automorphism_lifting.K.affine_transform]
    rfl
  refine ⟨fun z o => ?_, ?_⟩
  · obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, ((congrFun hP _).trans (algebraic_element_periodic_under_ring_endo (Sum.elim l.1 l.2))).symm⟩
  · rintro _ ⟨m, rfl⟩
    refine (congrArg (fun v => k • u v) (algebraic_element_periodic_under_ring_endo m)).symm.trans ?_
    rw [← map, ← map_nsmul, X.exponent]

private theorem abelian_variety_data.zero_locus_finiteness (M₀ : M ≠ 0) (d : 16 * k ∣ M) (κ : ℂ) :
    {z | ∃ b x, X.map (M • x) = 0 ∧ z = κ * X.sigma_eval_def b x}.Finite := by
  have pos : 0 < 2 * M ^ 2 := by positivity
  have one : ex (1 / M ^ 2) ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [← zpow_natCast, ← ex_mul_pow, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) 1 (by push_cast; field_simp; ring), approximation_hypotheses_valuation_definitions.ex_zero]
  refine (((Polynomial.nthRoots (2 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.image2
    (fun u r => κ * (u * evaluate_quadratic_form M X.Ω r)) Set.finite_univ).insert 0).subset ?_
  rintro _ ⟨b, x, hx, rfl⟩
  rcases X.torsion_annihilated_element_structure M₀ d b hx with v | ⟨n, r, v⟩
  · exact .inl (by rw [v, mul_zero])
  refine .inr ⟨ex (1 / M ^ 2) ^ n, ?_, r, trivial, by rw [v]⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots pos, ← zpow_natCast, ← _root_.zpow_mul,
    mul_comm n, _root_.zpow_mul, zpow_natCast, one, _root_.one_zpow]

end

variable {K : field_structure_def} [NumberField K] {A : galois_stabilizer_spec.proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {F : abelian_variety_multiplicative_structure A e g}
  {X : abelian_variety_data g k (galois_stabilizer_spec.valuation_ring_structure A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))}

omit [NumberField K] in
private theorem abelian_variety_multiplicative_structure.covering_structure.fixed_point_finset_existence (c : F.covering_structure X) {N : ℕ} (N₀ : N ≠ 0) : ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic,
    ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ y, N • y = 0 → X.action σ y = y := by
  obtain ⟨S, hS⟩ := lie_adjugation_intertwining.finite_set_fixed_point_via_finset (s := {P | N • P = 0}) (lie_adjugation_intertwining.nsmul_hom_kernel_is_finite vanishing_ideal_cone_geometry.summand_weight (embed_real_vector A) N₀)
  refine ⟨S, fun σ h y hy => ?_⟩
  obtain ⟨P, hP, rfl⟩ := F.torsion_element_lift N₀ hy
  obtain ⟨γ, hγ⟩ := lift_ring_aut_to_number_field e σ.1
  let s : galois_stabilizer_spec.stabilizer_of_intermediate_field K := ⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩
  exact (c.action_commutes_with_map_matrix_quadratic_forms_3 (γ := s) (fun z => (hγ z).symm) P).trans
    (congrArg _ (hS s (fun z m => e.injective ((hγ z).trans (h z m))) P hP))

theorem abelian_variety_multiplicative_structure.covering_structure.galois_invariant_construction (c : F.covering_structure X) (M₀ : M ≠ 0) (d : 16 * k ∣ M) :
    ∃ (B : ℕ) (κ ω : ℂ), κ ≠ 0 ∧ X.bounded_orbit_point M B ω ∧ ∀ b, X.algebraic_theta_values M B (κ • X.sigma_eval_def b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (κ * X.sigma_eval_def b x) = κ * X.sigma_eval_def b x := by
  obtain ⟨S, hS⟩ := c.fixed_point_finset_existence (N := (16 * M) ^ 2) (by positivity)
  obtain ⟨N, hN, map⟩ := c.1
  obtain ⟨ker, exp⟩ := X.map_kernel_characterization (u := fun z => F.exp (N *ᵥ z)) map
  obtain ⟨e', ε, _, _, Y, ρ, -, eq, -⟩ := existence_of_abelian_variety_with_torsion (A := embed_real_vector A) (u := F.exp) F.dim_eq
    ⟨F.schematization_data_2.1, F.schematization_data_2.2, F.schematization_data_2.3, F.schematization_data_2.4⟩ X.symm_implies hN X.ne_zero
    (fun z o => (ker z o).imp fun _ => Eq.symm) fun a => exp _ ⟨a, rfl⟩
  have ex_mem_degree_sum := eq ▸ Y.ex_mem_degree_sum
  have even : Even M := even_iff_two_dvd.2 (.trans (.mul_right (by decide) _) d)
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (nonvanishing_specialization_matrix_quadratic_forms X.symm_implies even M₀)
  have alg := fun b m x (m₀ : m ≠ 0) => X.torsion_element_is_algebraic M₀ d ex_mem_degree_sum n₀ b (x := x) m₀
  have fin := X.zero_locus_finiteness M₀ d (evaluate_quadratic_form M X.Ω b₀)⁻¹
  generalize hW : {z | ∃ b x, X.map (M • x) = 0 ∧ z = (evaluate_quadratic_form M X.Ω b₀)⁻¹ * X.sigma_eval_def b x} = W at fin
  have : Finite (W ∪ e '' S : Set ℂ) := fin.union (S.finite_toSet.image e)
  let L := IntermediateField.adjoin ℚ (W ∪ e '' S)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (h | ⟨z, -, rfl⟩)
    · obtain ⟨b, x, hx, rfl⟩ := hW.ge h
      exact (alg b M x M₀ hx).isIntegral
    · exact (((AlgebraicClosure.isAlgebraic ℚ).1 z).algHom e.toRatAlgHom).isIntegral)
  have : NumberField L := {}
  have mem {z} (h : z ∈ W ∪ e '' S) : z ∈ L := IntermediateField.subset_adjoin ℚ _ h
  have val {b x} (hx : X.map (M • x) = 0) : (evaluate_quadratic_form M X.Ω b₀)⁻¹ * X.sigma_eval_def b x ∈ W := hW.le ⟨b, x, hx, rfl⟩
  obtain ⟨ω, low, orbit, fix⟩ := number_field_embedding_conjugate_element (algebraMap L ℂ) (B := finrank ℚ L + (discr L).natAbs)
    le_self_add le_add_self
  generalize finrank ℚ L + (discr L).natAbs = B at low orbit
  obtain ⟨r, hr⟩ := ((fin.preimage (f := algebraMap L ℂ) (algebraMap L ℂ).injective.injOn).image logHeight₁).bddAbove
  obtain ⟨H, hH⟩ := exists_nat_ge r
  refine ⟨B * 2 ^ B + 2 + B + H, (evaluate_quadratic_form M X.Ω b₀)⁻¹, ω, inv_ne_zero n₀, ⟨low.mono (Nat.cast_le.2 (by omega)),
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (orbit.trans (Nat.cast_le.2 (by omega))),
    fun σ u => hS σ fun z m => fix _ u ⟨_, mem (.inr ⟨z, m, rfl⟩)⟩⟩, fun b => ⟨⟨alg b, fun x hx => ?_⟩,
    fun σ u x hx => fix σ u ⟨_, mem (.inl (val hx))⟩⟩⟩
  exact ⟨L, _, _, algebraMap L ℂ, ⟨_, mem (.inl (val hx))⟩, rfl, ((hr ⟨_, val hx, rfl⟩).trans hH).trans
    ((Nat.cast_le.2 le_add_self).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩

end matrix_quadratic_forms_2
