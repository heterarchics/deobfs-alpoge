import Proofs.eight_fold_decomposition_transfer
import Proofs.lattice_torsion_normal
import Proofs.eigenvalue_algebraicity
import Proofs.field_embedding_automorphism

namespace matrix_quadratic_forms_2.field_jacobian_criterion_main

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix galois_stabilizer_spec NumberField Height Module shimura_data_matrix_quadratic_forms height_approximation_main bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open scoped Polynomial AlgebraicGeometry

namespace galois_fixed_subalgebra_kernel

section Kernel
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : shimura_data_matrix_quadratic_forms g k Γ)

def kernel (n : ℕ) : Subgroup Γ where
  carrier := {σ | ∀ y, n • y = 0 → X.action σ y = y}
  one_mem' y _ := by rw [map_one]; rfl
  mul_mem' {a b} ha hb y hy := by
    calc X.action (a * b) y = X.action a (X.action b y) := by rw [map_mul]; rfl
      _ = y := by rw [hb y hy, ha y hy]
  inv_mem' {a} ha y hy := by
    calc X.action a⁻¹ y = X.action a⁻¹ (X.action a y) := by rw [ha y hy]
      _ = X.action (a⁻¹ * a) y := by rw [map_mul]; rfl
      _ = y := by rw [inv_mul_cancel, map_one]; rfl

end Kernel

variable {K : field_structure_def} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ}

def greedy_fix (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (H : Subgroup (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))) : field_structure_def where
  carrier := {x | ∀ σ ∈ H, σ.1 (e x) = e x}
  mul_mem' {a b} ha hb σ hσ := by rw [map_mul, map_mul, ha σ hσ, hb σ hσ]
  one_mem' σ _ := by rw [map_one, map_one]
  add_mem' {a b} ha hb σ hσ := by rw [map_add, map_add, ha σ hσ, hb σ hσ]
  zero_mem' σ _ := by rw [map_zero, map_zero]
  algebraMap_mem' q σ _ := by rw [eq_ratCast (algebraMap ℚ algebraic_closure_Q_galois_stabilizer_arithmetic) q, map_ratCast, map_ratCast]
  inv_mem' a ha σ hσ := by rw [map_inv₀, map_inv₀, ha σ hσ]

theorem mem_galois_group_iff_fixed_on_set {S : Set algebraic_closure_Q_galois_stabilizer_arithmetic} {σ : RingAut ℂ} : σ ∈ galois_stabilizer_spec.stabilizer_of_fixed_point (e '' S) ↔ ∀ x ∈ S, σ (e x) = e x :=
  Set.forall_mem_image

theorem surjectivity_from_fixed_subgroup {H : Subgroup (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} {N : field_structure_def} (hKN : K ≤ N)
    (hN : ∀ σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K), (∀ x ∈ N, σ.1 (e x) = e x) → σ ∈ H) {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) :
    ∃ x ∈ N, e x = z := by
  obtain ⟨n, hn⟩ := fixed_point_in_subfield 1 (N.toSubfield.map e) (x := z) fun σ hσ => by
    have hσ' : ∀ x ∈ N, σ (e x) = e x := fun x hx => hσ _ (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
    exact hz ⟨σ, mem_galois_group_iff_fixed_on_set.2 fun x hx => hσ' x (hKN hx)⟩ (hN _ hσ')
  rw [one_pow, pow_one] at hn
  obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hn
  exact ⟨x, hx, rfl⟩

theorem lift_group_action_through_injection (N : field_structure_def) [Normal ℚ N] (σ : RingAut ℂ) : ∃ s : N ≃ₐ[ℚ] N, ∀ x : N, σ (e x) = e (s x) := by
  let : Algebra N ℂ := (e.comp (algebraMap N algebraic_closure_Q_galois_stabilizer_arithmetic)).toAlgebra
  have : IsScalarTower ℚ N ℂ := IsScalarTower.of_algebraMap_eq fun q => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, eq_ratCast (algebraMap ℚ ℂ), eq_ratCast (algebraMap ℚ N),
      map_ratCast, map_ratCast]
  let ϕ : algebraic_closure_Q_galois_stabilizer_arithmetic →ₐ[ℚ] ℂ := ((σ : ℂ →+* ℂ).comp e).toRatAlgHom
  exact ⟨ϕ.restrictNormal' N, fun x => (ϕ.restrictNormal_commutes N x).symm⟩

theorem galois_correspondence_fixed_field_equality {H : Subgroup (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} {N : field_structure_def} [Normal ℚ N] [FiniteDimensional ℚ N]
    (hN : ∀ τ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K), (∀ x ∈ N, τ.1 (e x) = e x) → τ ∈ H) {σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)}
    (hσ : ∀ x ∈ greedy_fix e H, σ.1 (e x) = e x) : σ ∈ H := by
  let derivation_height_bounds : Subgroup (N ≃ₐ[ℚ] N) :=
    { carrier := {s | ∃ τ ∈ H, ∀ x : N, τ.1 (e x) = e (s x)}
      one_mem' := ⟨1, H.one_mem, fun _ => rfl⟩
      mul_mem' := by
        rintro s₁ s₂ ⟨τ₁, h₁, e₁⟩ ⟨τ₂, h₂, e₂⟩
        exact ⟨τ₁ * τ₂, H.mul_mem h₁ h₂, fun x => by
          change τ₁.1 (τ₂.1 (e x)) = e (s₁ (s₂ x))
          rw [e₂, e₁]⟩
      inv_mem' := by
        rintro s ⟨τ, h, h_ring_witness⟩
        refine ⟨τ⁻¹, H.inv_mem h, fun x => ?_⟩
        change τ.1.symm (e x) = e (s.symm x)
        rw [RingEquiv.symm_apply_eq, h_ring_witness, AlgEquiv.apply_symm_apply] }
  obtain ⟨s, hs⟩ := lift_group_action_through_injection (e := e) N σ.1
  have commute_on_span_extension (x : N) (hx : x ∈ IntermediateField.fixedField derivation_height_bounds) : (x : algebraic_closure_Q_galois_stabilizer_arithmetic) ∈ greedy_fix e H := fun τ hτ => by
    obtain ⟨t, ht⟩ := lift_group_action_through_injection (e := e) N τ.1
    rw [ht, (IntermediateField.mem_fixedField_iff _ _).1 hx t ⟨τ, hτ, ht⟩]
  have quadratic_form_bound_by_rank : s ∈ derivation_height_bounds := by
    rw [← IntermediateField.fixingSubgroup_fixedField derivation_height_bounds, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply Subtype.ext
    apply e.injective
    rw [← hs]
    exact hσ _ (commute_on_span_extension x hx)
  obtain ⟨τ, hτ, h_ring_witness⟩ := quadratic_form_bound_by_rank
  have hρ : τ⁻¹ * σ ∈ H := hN _ fun x hx => by
    change τ.1.symm (σ.1 (e x)) = e x
    rw [RingEquiv.symm_apply_eq]
    exact (hs ⟨x, hx⟩).trans (h_ring_witness ⟨x, hx⟩).symm
  simpa using H.mul_mem hτ hρ

theorem finrank_subgroup_bound [NumberField K] {H : Subgroup (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K))} (H₀ : H.index ≠ 0) (hKL : K ≤ greedy_fix e H)
    [FiniteDimensional ℚ (greedy_fix e H)] : finrank ℚ (greedy_fix e H) ≤ finrank ℚ K * H.index := by
  have : Finite (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) ⧸ H) := Nat.finite_of_card_ne_zero H₀
  have : Countable (greedy_fix e H) := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  choose stabilizer_fixed_points h_sigma_f_alg_map using fun φ : greedy_fix e H →ₐ[ℚ] ℂ => embeddings_differ_by_ring_aut (e.comp (algebraMap (greedy_fix e H) algebraic_closure_Q_galois_stabilizer_arithmetic)) (φ : _ →+* ℂ)
  choose alg_closure_automorphism h_sigma_12 using fun ψ : K →ₐ[ℚ] ℂ => embeddings_differ_by_ring_aut (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) (ψ : K →+* ℂ)
  let γ (φ : greedy_fix e H →ₐ[ℚ] ℂ) : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) :=
    ⟨(alg_closure_automorphism (φ.comp (IntermediateField.inclusion hKL)))⁻¹ * stabilizer_fixed_points φ, mem_galois_group_iff_fixed_on_set.2 fun x hx => by
      change (alg_closure_automorphism (φ.comp (IntermediateField.inclusion hKL))).symm (stabilizer_fixed_points φ (e x)) = e x
      rw [RingEquiv.symm_apply_eq]
      exact (h_sigma_f_alg_map φ ⟨x, hKL hx⟩).trans (h_sigma_12 (φ.comp (IntermediateField.inclusion hKL)) ⟨x, hx⟩).symm⟩
  have inj : Function.Injective fun φ : greedy_fix e H →ₐ[ℚ] ℂ =>
      (φ.comp (IntermediateField.inclusion hKL), (γ φ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K) ⧸ H)) := by
    intro φ φ' h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [QuotientGroup.eq] at h₂
    have e₁ : ((γ φ)⁻¹ * γ φ').1 = (stabilizer_fixed_points φ)⁻¹ * stabilizer_fixed_points φ' := by
      simp only [γ, Subgroup.coe_mul, Subgroup.coe_inv, h₁]
      group
    ext x
    have hx := x.2 _ h₂
    rw [e₁] at hx
    change (stabilizer_fixed_points φ).symm (stabilizer_fixed_points φ' (e x)) = e x at hx
    rw [RingEquiv.symm_apply_eq] at hx
    exact (h_sigma_f_alg_map φ x).symm.trans (hx.symm.trans (h_sigma_f_alg_map φ' x))
  have c := Nat.card_le_card_of_injective _ inj
  rwa [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := K →ₐ[ℚ] ℂ), AlgHom.card,
    AlgHom.card] at c


section Theta
variable {g M : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g 1 Γ}

theorem kernel_fixes_ex (g₀ : g ≠ 0) (M₀ : M ≠ 0) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    σ.1 (ex (1 / M ^ 2)) = ex (1 / M ^ 2) := by
  have M₁ : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  let u : Fin g → ℚ := (M : ℚ)⁻¹ • Pi.single i 1
  have lattice_span (m : ℕ) (c : pair_of_rational_vectors (Fin g)) (h : m • c ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : m • c ∈ X.lattice := by
    simpa using X.exponent _ h
  have int (m : ℕ) (j : Fin g) : ∃ z : ℤ, m * (M : ℚ) * u j = z := by
    by_cases h : j = i
    · exact ⟨m, by simp [u, h, M₁]⟩
    · exact ⟨0, by simp [u, h]⟩
  have ha : M • ((u, 0) : pair_of_rational_vectors (Fin g)) ∈ X.lattice := lattice_span _ _ (integer_valued_sequences.mem_2.2
    ⟨fun j => (int 1 j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩)
  have hb : M • ((0, u) : pair_of_rational_vectors (Fin g)) ∈ X.lattice := lattice_span _ _ (integer_valued_sequences.mem_2.2
    ⟨fun _ => ⟨0, by simp⟩, fun j => (int 1 j).imp fun z hz => by simpa using hz⟩)
  have mv (c : pair_of_rational_vectors (Fin g)) (hc : M ^ 3 • c ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : row_op_closed_property (X.action σ) (2 * M) c c := by
    refine hσ _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    convert lattice_span _ _ hc using 1
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    congr 1
    push_cast
    field_simp
  have hu (j : Fin g) : ∃ z : ℤ, ((M ^ 3 : ℕ) : ℚ) * u j = z := (int (M ^ 2) j).imp fun z hz => by
    rw [← hz]; push_cast; ring
  have p := action_relation_ex_compatibility (X := X) (σ := σ) M₀ ha hb
    (mv _ (integer_valued_sequences.mem_2.2 ⟨fun j => (hu j).imp fun z hz => by simpa using hz, fun _ => ⟨0, by simp⟩⟩))
    (mv _ (integer_valued_sequences.mem_2.2 ⟨fun _ => ⟨0, by simp⟩, fun j => (hu j).imp fun z hz => by simpa using hz⟩))
  have s : ((cross_term_matrix ((u, 0) : pair_of_rational_vectors (Fin g)) (0, u) : ℚ) : ℂ) = 1 / M ^ 2 := by
    simp [cross_term_matrix, u, i]
    ring
  rwa [s] at p

theorem kernel_eigenvalue_on_weierstrass (M₀ : M ≠ 0) (hM : Even M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) :
    ∃ μ : ℂ, ∀ b, σ.1 (evaluate_quadratic_form M X.Ω b) = μ * evaluate_quadratic_form M X.Ω b := by
  obtain ⟨d, -, hd⟩ := theta_series_eigenvalue_existence (X := X) (σ := σ) M₀ hM fun y hy => hσ y (by
    rwa [show 2 * (M ^ 2 * 1 ^ 2) ^ 2 = 2 * M ^ 4 by ring] at hy)
  refine ⟨d, fun b => ?_⟩
  obtain ⟨n, -, hn⟩ := hd _ (lattice_torsion_normal_core.lattice_membership_lattice_torsion_normal_core M₀ b) 0
  have h := hn 0 (by simp [row_op_closed_property])
  have e₀ : embed_option_sigma X.Ω M (project_to_tail b) (replace_form 0) = evaluate_quadratic_form M X.Ω b := by
    rw [← lattice_torsion_normal_core.omega_lattice_compatibility (X := X)]
    simp [cone_eval_at_scaled_point, replace_form, theta_shift_identity_matrix_quadratic_forms_2 X.symm_implies, sqrt_eight_lambda_eta, evaluate_quadratic_form, ← Pi.zero_def, Prod.mk_zero_zero, sym_zero_right, approximation_hypotheses_valuation_definitions.ex_zero]
  rw [← e₀]
  simpa using h

theorem kernel_fixes_four_torsion (hM : 4 ∣ M) {σ : Γ} (hσ : σ ∈ kernel X (2 * M ^ 4)) : X.good_matrix_predicate σ (cone_eval_at_scaled_point 4 X.Ω) := by
  obtain ⟨m, rfl⟩ := hM
  obtain ⟨d, d₀, hd⟩ := theta_series_eigenvalue_existence (X := X) (σ := σ) (r := 4) (by norm_num) ⟨2, rfl⟩
    fun y hy => hσ y (by rw [show 2 * (4 * m) ^ 4 = m ^ 4 * (2 * (4 ^ 2 * 1 ^ 2) ^ 2) by ring, mul_smul, hy, smul_zero])
  exact ⟨d, d₀, fun b => by rw [lattice_torsion_normal_core.omega_lattice_compatibility (X := X)]; exact hd _ (lattice_torsion_normal_core.lattice_membership_lattice_torsion_normal_core (by norm_num) b)⟩

end Theta

end galois_fixed_subalgebra_kernel

open galois_fixed_subalgebra_kernel in
theorem field_extension_realization_consequence : field_extension_realization := by
  intro K _ e G M W G₀ M₀ hM hW
  set H := kernel W (2 * M ^ 4)
  obtain ⟨H₁, h_orthogonal_exists, h_orthogonal_4, h_orthogonal_5⟩ := lattice_torsion_normal_core.torsion_fixed_subgroup W (n := 2 * M ^ 4) (by positivity)
  have le₁ : H₁ ≤ H := fun σ hσ => h_orthogonal_5 σ hσ
  have H₀ : H.index ≠ 0 := ne_zero_of_dvd_ne_zero h_orthogonal_exists (Subgroup.index_dvd_of_le le₁)
  have bound : H.index ≤ factorial_bound_gkn G 1 M := by
    refine (Nat.le_of_dvd (Nat.pos_of_ne_zero h_orthogonal_exists) (Subgroup.index_dvd_of_le le₁)).trans (h_orthogonal_4.trans_eq ?_)
    unfold factorial_bound_gkn
    congr 3
    ring
  obtain ⟨Z, morphism_evaluation_at_points⟩ := hW (2 * M ^ 4) (by positivity)
  let F : field_structure_def := K ⊔ IntermediateField.adjoin ℚ (Z : Set algebraic_closure_Q_galois_stabilizer_arithmetic)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Z : Set algebraic_closure_Q_galois_stabilizer_arithmetic)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let N : field_structure_def := IntermediateField.normalClosure ℚ F algebraic_closure_Q_galois_stabilizer_arithmetic
  have power_inequality_bounds_2 : F ≤ N := IntermediateField.le_normalClosure F
  have combinatorial_variance_and_discrepancy : K ≤ N := le_sup_left.trans power_inequality_bounds_2
  have hN (σ : galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)) (hσ : ∀ x ∈ N, σ.1 (e x) = e x) : σ ∈ H :=
    morphism_evaluation_at_points σ fun z hz => hσ z (power_inequality_bounds_2 (le_sup_right (a := K) (IntermediateField.subset_adjoin ℚ _ hz)))
  set L := greedy_fix e H
  have transcendence_and_degree_bounds : K ≤ L := fun x hx σ _ => mem_galois_group_iff_fixed_on_set.1 σ.2 x hx
  have strong_regular_det_property : L ≤ N := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := surjectivity_from_fixed_subgroup combinatorial_variance_and_discrepancy hN (z := e x) hx
    exact e.injective hyx ▸ hy
  have : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion strong_regular_det_property).toLinearMap (IntermediateField.inclusion strong_regular_det_property).injective
  have : NumberField L := {}
  have galois_fixes_algebraic_image {z : ℂ} (hz : ∀ σ ∈ H, σ.1 z = z) : z ∈ (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic)).range := by
    obtain ⟨x, -, rfl⟩ := surjectivity_from_fixed_subgroup combinatorial_variance_and_discrepancy hN hz
    exact ⟨⟨x, hz⟩, rfl⟩
  obtain ⟨ζ, hζ⟩ := galois_fixes_algebraic_image fun σ hσ => kernel_fixes_ex G₀ M₀ hσ
  have hM₂ : Even M := even_iff_two_dvd.2 ((by norm_num : (2 : ℕ) ∣ 4).trans hM)
  obtain ⟨y, hy⟩ := dual_height_comparison.eigenvalue_implies_algebraic (H.map (galois_stabilizer_spec.stabilizer_of_fixed_point (e '' K)).subtype) (e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic))
    (fun z hz => galois_fixes_algebraic_image fun σ hσ => hz _ (Subgroup.mem_map_of_mem _ hσ)) (evaluate_quadratic_form M W.Ω) fun σ hσ => by
      obtain ⟨τ, hτ, rfl⟩ := Subgroup.mem_map.1 hσ
      exact kernel_eigenvalue_on_weierstrass M₀ hM₂ hτ
  refine ⟨L, ‹_›, ⟨W.Ω, e.comp (algebraMap L algebraic_closure_Q_galois_stabilizer_arithmetic), y, W.symm_implies, ⟨ζ, hζ⟩, hy⟩, transcendence_and_degree_bounds,
    (finrank_subgroup_bound H₀ transcendence_and_degree_bounds).trans (Nat.mul_le_mul_left _ bound), rfl, rfl, fun σ => ⟨fun hσ => ?_, fun hσ => ?_⟩⟩
  · exact kernel_fixes_four_torsion hM (galois_correspondence_fixed_field_equality hN (mem_galois_group_iff_fixed_on_set.1 hσ))
  · exact mem_galois_group_iff_fixed_on_set.2 fun x hx => hx σ hσ


end matrix_quadratic_forms_2.field_jacobian_criterion_main
