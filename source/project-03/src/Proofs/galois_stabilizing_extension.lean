import Proofs.quotient_group_action_lift
import Proofs.polarization_lattice_membership
import Proofs.eigenform_lattice_structure
import Proofs.galois_orbit_integer_forms

namespace sigma_decomposition_and_lattice.J

open Matrix galois_stabilizer_arithmetic group_action_lifting group_action_lifting.T vanishing_ideal_cone_geometry ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic}
  {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem exists_finite_set_stabilizing_galois_action {j : V (Fin g) →+ A} {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M) →* Module.End ℤ A} (h : galois_module_structure_galois_lattice_decomposition Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : pair_of_rational_vectors (Fin g), n • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ → φ σ (j (replace_form a)) = j (replace_form a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • energy_vector l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [energy_vector]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (mem_lattice_iff_exists_index.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := mem_lattice_iff_exists_index.1 (scalar_mul_lattice_membership_equiv.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (replace_form a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem galois_module_structure_galois_lattice_decomposition.galois_extension_and_compatibility [NumberField M] {j : V (Fin g) →+ A} {φ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M) →* Module.End ℤ A}
    (h : galois_module_structure_galois_lattice_decomposition Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField M')
      (Φ : stabilizer_of_intermediate_field M' →* AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ integer_lattice_vanishing_ideal_cone_geometry (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ eigenform_compatibility_structure e Ω c E θ ∧
      continuity_law_structure E θ Φ ∧ ∀ (γ : stabilizer_of_intermediate_field M') (σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : pair_of_rational_vectors (Fin g), φ σ (j (replace_form a)) = j (replace_form a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.C_measure_equals
  have k₁ := h.ker.1
  let π : pair_of_rational_vectors (Fin g) →+ A := j.comp (lattice_to_real_span_hom g)
  have hπ : ∀ a, π a = j (replace_form a) := fun _ => rfl
  have h_sym_replace : ∀ a b : pair_of_rational_vectors (Fin g), (sym (replace_form a) (replace_form b) : ℂ) = (alternating_dot_product a b : ℚ) := fun a b => by
    simp [sym, alternating_dot_product, replace_form, dotProduct]
  have key : ∀ σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ integer_lattice_vanishing_ideal_cone_geometry _ → φ σ (π b) = π b) →
      ∃ (U : pair_of_rational_vectors (Fin g) →ₗ[ℚ] pair_of_rational_vectors (Fin g)) (d : ℂ), (∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry _, U l ∈ integer_lattice_vanishing_ideal_cone_geometry _) ∧
        (∀ a, K • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ → σ.1 (gaussian_lattice_product Ω (replace_form a)) = d * gaussian_lattice_product Ω (replace_form a)) ∧ ∀ a, n • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ →
          φ σ (π a) = π (U a) ∧ σ.1 (gaussian_lattice_product Ω (replace_form a)) = d * gaussian_lattice_product Ω (replace_form (U a)) ∧
            ∀ b, n • b ∈ integer_lattice_vanishing_ideal_cone_geometry _ → σ.1 (ex (alternating_dot_product a b)) = ex (alternating_dot_product (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, sum_problem_instance_parameters⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := real_linear_map_descends_to_rational u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (sum_problem_instance_parameters _ (scalar_mul_lattice_membership_equiv.2 ha)).1]
    have up : ∀ {c : ℕ} {a : pair_of_rational_vectors (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ →
        (n * (2 * K ^ 2)) • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (sum_problem_instance_parameters _ (scalar_mul_lattice_membership_equiv.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(sum_problem_instance_parameters _ (scalar_mul_lattice_membership_equiv.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        weight_invariant_under_lattice_map h.sg K0 (fun b hb => ?_) ha]
      refine lattice_membership_iff_rational_lattice.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_sym_replace, ← h_sym_replace, v₁, v₁]
      exact (sum_problem_instance_parameters _ (scalar_mul_lattice_membership_equiv.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (scalar_mul_lattice_membership_equiv.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
      obtain ⟨S, hS⟩ := exists_finite_set_stabilizing_galois_action h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, C0prime_lower_bound⟩ := rational_points_dense_complex_exponential_fundamentals.exists_mem_open (isOpen_ne_fun h.sg.gaussians_is_gaussian.continuous_2
    continuous_const) (Function.ne_iff.1 h.sg.nonzero_complex_exponential_fundamentals)
  obtain ⟨a₀, rfl⟩ := integral_lattice_valuation.rational_element_has_preimage_integral_lattice_valuation x1
  replace C0prime_lower_bound : gaussian_lattice_product Ω (replace_form a₀) ≠ 0 := C0prime_lower_bound
  obtain ⟨n₀, n0, hn⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a₀
  choose θ hθ using fun a : pair_of_rational_vectors (Fin g) => fixed_by_all_auts_in_range e (x := gaussian_lattice_product Ω (replace_form a) / gaussian_lattice_product Ω (replace_form a₀)) fun σ hσ => by
    obtain ⟨k, drop_first_var_aeval, hk⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    let σ' : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero drop_first_var_aeval n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have ceiling_quotient_formula : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have degree_formula_local_embedding_approximation : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 C0prime_lower_bound (by rw [degree_formula_local_embedding_approximation, c, zero_mul])
    rw [map_div₀, ceiling_quotient_formula, degree_formula_local_embedding_approximation, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => algebraic_element_in_range_theta_function_analytic_lattice e (x := ex t)
    (let _ := e.toAlgebra; (approximation_hypotheses_valuation_definitions.ex_rational_is_algebraic t).tower_top algebraic_closure_Q_galois_stabilizer_arithmetic)
  obtain ⟨S, hS⟩ := exists_finite_set_stabilizing_galois_action h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) : Set algebraic_closure_Q_galois_stabilizer_arithmetic), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : stabilizer_of_intermediate_field M' => show ∃ σ : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := field_aut_extension_to_complex e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : galois_stabilizer_arithmetic.stabilizer_of_fixed_point (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : stabilizer_of_intermediate_field M') (N : ℕ), N ≠ 0 → ∃ U, linear_map_compatibility_group_action_lifting E θ γ.1 N U ∧
      ∀ a : pair_of_rational_vectors (Fin g), N • a ∈ integer_lattice_vanishing_ideal_cone_geometry _ → φ (s γ) (π a) = π (U a) := fun γ N valuation_bound_submodule => by
    obtain ⟨U, d, u₁, sum_problem_instance_parameters, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 valuation_bound_submodule
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 C0prime_lower_bound (by rw [sum_problem_instance_parameters a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, sum_problem_instance_parameters a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : stabilizer_of_intermediate_field M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ integer_lattice_vanishing_ideal_cone_geometry _ → a' ∈ integer_lattice_vanishing_ideal_cone_geometry _) := fun γ a => by
    obtain ⟨N, valuation_bound_submodule, hN⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, u1, primrec_snd_unpair⟩ := lw γ N valuation_bound_submodule
    exact ⟨U a, primrec_snd_unpair a hN, u1.1 a⟩
  let α : stabilizer_of_intermediate_field M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := lift_group_action_to_quotient_group_action_lifting (L := integer_lattice_vanishing_ideal_cone_geometry (Fin g)) π.rangeRestrict
    (fun a ha => lattice_membership_iff_rational_lattice.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : pair_of_rational_vectors (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, C0prime_lower_bound, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ C0prime_lower_bound]⟩, ⟨fun γ N valuation_bound_submodule => (lw γ N valuation_bound_submodule).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N valuation_bound_submodule => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ := exists_finite_set_stabilizing_galois_action h valuation_bound_submodule
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (morphism_evaluation_at_points _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end sigma_decomposition_and_lattice.J
