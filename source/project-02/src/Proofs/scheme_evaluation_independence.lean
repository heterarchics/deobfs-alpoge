import Proofs.galois_descent_linear

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

variable {O A Ω P : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] [Field Ω]
  [Algebra (ResidueField O) Ω] (J : Ideal A) (ev : P → A →+* Ω) (m : P → ℕ) (s : ℝ)

variable (O) in
structure scheme_data_structure : Prop where
  is_galois_extension_galois_ring_of_integers : IsGalois (ResidueField O) Ω
  const : ∀ p a, ev p (algebraMap O A a) = algebraMap _ Ω (residue O a)
  upper_range_set_is_closed : ∀ p (σ : Ω ≃ₐ[ResidueField O] Ω), ∃ p', ∀ f, ev p' f = σ (ev p f)
  pos : ∀ p, 0 < m p
  zero : ∀ p, ∀ f ∈ J, ev p f = 0
  perturbed_point : ∀ p, m p = 1 ∨ ∀ (a : O) f, ev p f ≠ 0 → a • f ∈ J → a ∈ maximalIdeal O ^ m p
  count : ∀ T : Finset P, ∑ p ∈ T, (1 / m p : ℝ) ≤ s

variable {J ev m s}

theorem scheme_data_structure.growth_bound_finset_sum (h : scheme_data_structure O J ev m s) {N : ℕ} (g : Fin N → A) (x : Fin N → O) (p : P) :
    ev p (∑ k, x k • g k) = ∑ k, algebraMap _ Ω (residue O (x k)) * ev p (g k) := by
  simp only [map_sum, Algebra.smul_def, map_mul, h.const]

theorem scheme_data_structure.objective_function (h : scheme_data_structure O J ev m s) (hA : eigenbasis_span_condition) {N : ℕ} (g : Fin N → A) : ∃ (ν : ℕ) (p : Fin ν → P),
    (LinearIndependent Ω fun j k => ev (p j) (g k)) ∧ ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧
      ∀ j : Fin N, ν ≤ j → ∀ p, ev p (∑ k, γ j k • g k) = 0 := by
  obtain ⟨ι, q, -, q_bracket_bound, pm_identity⟩ := exists_linearIndependent' Ω fun p k => ev p (g k)
  have := pm_identity.finite
  obtain ⟨ν, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := h.is_galois_extension_galois_ring_of_integers
  obtain ⟨γ, h_gamma_lt, h_intro_113⟩ := hA O N ν (((⨅ p, RingHom.ker (ev p)).restrictScalars O).comap (Fintype.linearCombination O g))
    fun x => by
      obtain ⟨c, c1, j, c2⟩ := Fintype.not_linearIndependent_iff.1 fun hl : LinearIndependent Ω
        fun (k : Fin (ν + 1)) j => ev (q (e.symm j)) (∑ i, x k i • g i) => by simpa using hl.fintype_card_le_finrank
      obtain ⟨a, a1, a2⟩ := galois_descent_linear_relation (κ := ResidueField O) (fun p k => ev p (∑ i, x k i • g i))
        (fun p σ => (h.upper_range_set_is_closed p σ).imp fun _ h _ => h _) c (fun h => c2 (congrFun h j)) fun p => by
        have m1 : (fun k => ev p (g k)) ∈ _ := q_bracket_bound.ge (Submodule.subset_span ⟨p, rfl⟩)
        have := Submodule.span_le.2 (show Set.range ((fun p k => ev p (g k)) ∘ q) ⊆ (LinearMap.ker
          (∑ k, c k • Fintype.linearCombination Ω fun i =>
          algebraMap _ Ω (residue O (x k i))) : Set _) by
            rintro _ ⟨i, rfl⟩
            simpa [Fintype.linearCombination_apply, mul_comm, Algebra.smul_def, h.const] using congrFun c1 (e i)) m1
        simpa [Fintype.linearCombination_apply, mul_comm, Algebra.smul_def, h.const] using this
      choose b hb using fun k => residue_surjective (a k)
      obtain ⟨k, hk⟩ := Function.ne_iff.1 a1
      refine ⟨b, ⟨k, (residue_ne_zero_iff_isUnit _).1 (hb k ▸ hk)⟩, Ideal.mem_iInf.2 fun p => ?_⟩
      simp only [RingHom.mem_ker, map_sum (Fintype.linearCombination O g), map_smul, Fintype.linearCombination_apply]
      rw [h.growth_bound_finset_sum]
      simpa only [hb] using a2 p
  exact ⟨ν, q ∘ e.symm, pm_identity.comp _ e.symm.injective, γ, h_gamma_lt, fun j hj p => Ideal.mem_iInf.1 (h_intro_113 j hj) p⟩

theorem scheme_data_structure.borel_step (h : scheme_data_structure O J ev m s) {ν N N' N'' : ℕ} {p : Fin ν → P} {g : Fin N → A} {g' : Fin N' → A}
    {g'' : Fin N'' → A} (h1 : LinearIndependent Ω fun j k => ev (p j) (g k))
    (h2 : LinearIndependent Ω fun j k => ev (p j) (g' k)) (h3 : ∀ i l, ∃ x : Fin N'' → O, g i * g' l = ∑ k, x k • g'' k) :
    LinearIndependent Ω fun j k => ev (p j) (g'' k) := by
  refine Fintype.linearIndependent_iff.2 fun c hc j => by_contra fun hj => h1.ne_zero j (funext fun i => ?_)
  refine (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 h2 (fun j => c j * ev (p j) (g i)) (funext fun l => ?_)
    j)).resolve_left hj
  obtain ⟨x, hx⟩ := h3 i l
  have := fun k => congrFun hc k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  simp only [mul_assoc, ← map_mul, hx, h.growth_bound_finset_sum, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, this, mul_zero, Finset.sum_const_zero]

theorem scheme_data_structure.bool_injection (h : scheme_data_structure O J ev m s) {ν N : ℕ} {p : Fin ν → P} {g : Fin N → A}
    (h1 : LinearIndependent Ω fun j k => ev (p j) (g k)) : ∃ γ : Matrix (Fin N) (Fin N) O, IsUnit γ.det ∧
      ∀ (y : Fin N → O) (j : Fin N) (hj : j < ν), (∑ i, y i • ∑ k, γ i k • g k ∈ J → y j ∈ maximalIdeal O ^ m (p ⟨j, hj⟩)) ∧
        ((∀ p, ev p (∑ i, y i • ∑ k, γ i k • g k) = 0) → y j ∈ maximalIdeal O) := by
  obtain ⟨l, hl⟩ := maximal_irreducible_components (κ := ResidueField O) _ h1
  choose z hz using fun j k => residue_surjective (l j (ev (p j) (g k)))
  have ceiling_quotient_formula : ∀ j (x : Fin N → O), ev (p j) (∑ k, x k • g k) = 0 →
      Fintype.linearCombination O (z j) x ∈ maximalIdeal O := fun j x hx => by
    have := congrArg (l j) (h.growth_bound_finset_sum g x _ ▸ hx)
    rw [← residue_eq_zero_iff]
    simpa [← Algebra.smul_def, Fintype.linearCombination_apply, hz] using this
  choose r r1 r2 using fun j => approximate_linear_form_mod_maximal_ideal ((J.restrictScalars O).comap (Fintype.linearCombination O g))
    (Fintype.linearCombination O (z j)) (m (p j)) fun a ha x hx => ceiling_quotient_formula j x (by_contra fun h0 => ha (by
      rw [Submodule.mem_comap, map_smul] at hx
      rcases h.perturbed_point (p j) with e | e
      · have := h.zero (p j) _ hx
        rw [Algebra.smul_def, map_mul, h.const] at this
        rw [e, pow_one, ← residue_eq_zero_iff]
        exact (map_eq_zero _).1 ((mul_eq_zero.1 this).resolve_right h0)
      · exact e a _ h0 hx))
  obtain ⟨ρ, product_triple_le, rho_eq_s_on_G2⟩ := extend_to_invertible_matrix (fun j k => r j (Pi.single k 1)) (by
    convert hl using 3 with j k
    have := (residue_eq_zero_iff _).2 (r1 j (Pi.single k 1))
    rwa [map_sub, sub_eq_zero, Fintype.linearCombination_apply_single, one_smul, hz] at this)
  rw [← Matrix.det_transpose] at product_triple_le
  refine ⟨ρ.transpose⁻¹, Matrix.isUnit_nonsing_inv_det _ product_triple_le, fun y j hj => ?_⟩
  have e1 : ∑ i, y i • ∑ k, ρ.transpose⁻¹ i k • g k = ∑ k, Matrix.vecMul y ρ.transpose⁻¹ k • g k := by
    simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
    exact Finset.sum_comm
  have e2 : y j = r ⟨j, hj⟩ (Matrix.vecMul y ρ.transpose⁻¹) := by
    conv_lhs => rw [← Matrix.vecMul_one y, ← Matrix.nonsing_inv_mul _ product_triple_le, ← Matrix.vecMul_vecMul]
    rw [LinearMap.pi_apply_eq_sum_univ, Matrix.vecMul_transpose]
    simp only [Matrix.mulVec, dotProduct, rho_eq_s_on_G2 j hj, smul_eq_mul, mul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    exact funext fun i => by simp [Pi.single_apply, eq_comm]
  rw [e1, e2]
  exact ⟨fun left_kernel_of_one_minus_eps => r2 _ _ left_kernel_of_one_minus_eps, fun h0 => sub_add_cancel (r ⟨j, hj⟩ _) _ ▸ add_mem (r1 _ _) (ceiling_quotient_formula ⟨j, hj⟩ _ (h0 _))⟩

end bounded_height_framework.scheme_height_bounds.Scheme
