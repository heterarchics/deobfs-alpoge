import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace galois_fixed_rationality

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ}

theorem galois_fixed_element_is_rational_galois_fixed_rationality [NumberField F] (a : dual_algebraic_closure_Q) (h : ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, γ a = a) :
    is_rational_over F a := by
  have : IsScalarTower ℚ F dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F dual_algebraic_closure_Q := ⟨inferInstance, inferInstance⟩
  have : IsGalois F dual_algebraic_closure_Q := IsAlgClosure.isGalois F dual_algebraic_closure_Q
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed a).2 h)
  exact ⟨c, hc⟩

theorem rho_sum_compat (C : integral_data F K n) (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → dual_algebraic_closure_Q) (he : ∀ i, C.is_fixed F (e i)) :
    C.ρ γ (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, C.aeval_intertwining, he i γ (fun c => γ.commutes c), ← Algebra.smul_def]

theorem coeff [NumberField F] (C : integral_data F K n) {ι : Type} [Fintype ι] (e : ι → K)
    (a : ι → dual_algebraic_closure_Q) (hl : LinearIndependent dual_algebraic_closure_Q e) (he : ∀ i, C.is_fixed F (e i))
    (hs : C.is_fixed F (∑ i, a i • e i)) (i : ι) : is_rational_over F (a i) := by
  apply galois_fixed_element_is_rational_galois_fixed_rationality
  intro γ
  have h1 := hs γ (fun c => γ.commutes c)
  rw [rho_sum_compat C γ e a he] at h1
  have h2 : ∑ j, (γ (a j) - a j) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hl _ h2 i)

theorem algebraic_independent_cons [NumberField F] (C : integral_data F K n) {r : ℕ} (a : Fin r → dual_algebraic_closure_Q) (ψ : Fin r → K)
    (ha : LinearIndependent F a) (hψ : ∀ i, C.is_fixed F (ψ i)) (hs : ∑ i, a i • ψ i = 0)
    (i : Fin r) : ψ i = 0 := by
  obtain ⟨κ, f, hf, h_deformation, hli⟩ := exists_linearIndependent' dual_algebraic_closure_Q ψ
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have exp_nilpotent_intertiner : ∀ i, ∃ c : κ → dual_algebraic_closure_Q, ∑ j, c j • (ψ ∘ f) j = ψ i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun dual_algebraic_closure_Q).1 (h_deformation ▸ Submodule.subset_span ⟨i, rfl⟩)
  choose c hc using exp_nilpotent_intertiner
  have opaque_X_property_from_group_data : ∀ i j, is_rational_over F (c i j) := fun i j =>
    coeff C (ψ ∘ f) (c i) hli (fun j => hψ _) (by rw [hc i]; exact hψ i) j
  choose d hd using opaque_X_property_from_group_data
  have h3 : ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j = 0 := by
    calc ∑ j, (∑ i, a i * c i j) • (ψ ∘ f) j
          = ∑ i, a i • ∑ j, c i j • (ψ ∘ f) j := by
          simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]
          exact Finset.sum_comm
      _ = ∑ i, a i • ψ i := Finset.sum_congr rfl fun i _ => by rw [hc i]
      _ = 0 := hs
  have h4 : ∀ j, ∑ i, d i j • a i = 0 := fun j => by
    have := Fintype.linearIndependent_iff.1 hli _ h3 j
    simp only [Algebra.smul_def]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (congrArg (· * a i) (hd i j)).trans (mul_comm _ _)
  have h5 : ∀ j, c i j = 0 := fun j => by
    rw [← hd i j, Fintype.linearIndependent_iff.1 ha _ (h4 j) i]
    simp
  rw [← hc i]
  simp [h5]

theorem rho_commutes_with_derivative [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (hc : conjecture_bundle_reduced_basis_valuation) (C : integral_data F K n) (X : Frame dual_algebraic_closure_Q K)
    (hx : C.is_fixed F X.x) (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (φ : K) :
    C.ρ γ (X.D φ) = X.D (C.ρ γ φ) := by
  set σ := C.ρ γ with hσ
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ c : dual_algebraic_closure_Q, σ.symm (algebraMap dual_algebraic_closure_Q K (γ c)) = algebraMap dual_algebraic_closure_Q K c := fun c => by
    rw [RingEquiv.symm_apply_eq, hσ, C.aeval_intertwining]
  let L : K →ₗ[dual_algebraic_closure_Q] K :=
    { toFun := fun u => σ.symm (X.D (σ u))
      map_add' := fun u v => by simp only [map_add]
      map_smul' := fun c u => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        rw [map_mul, hσ, C.aeval_intertwining, ← hσ, Derivation.leibniz, X.D.map_algebraMap, smul_zero,
          add_zero, smul_eq_mul, map_mul, eval2_homogeneous_scaling_compatible_embedding_lifting] }
  let D' : Derivation dual_algebraic_closure_Q K K := Derivation.mk' L fun u v => by
    show σ.symm (X.D (σ (u * v))) = u • σ.symm (X.D (σ v)) + v • σ.symm (X.D (σ u))
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul]
  have h_d_le_iterate : D' X.x = 1 := by
    show σ.symm (X.D (σ X.x)) = 1
    rw [hσ, hx γ (fun c => γ.commutes c), X.hD, map_one]
  have hD := hc.derivation_scaling_value dual_algebraic_closure_Q K X.D D' X.x X.hD
  rw [h_d_le_iterate, one_smul] at hD
  have h1 : σ.symm (X.D (σ φ)) = X.D φ := by
    show D' φ = X.D φ
    rw [hD]
  rw [← h1, RingEquiv.apply_symm_apply]

end galois_fixed_rationality

theorem galois_fixed_rationality : scalar_compat_main := by
  intro hc _ F K _ _ _ _ _ _ n C
  exact ⟨fun X hx γ φ => galois_fixed_rationality.rho_commutes_with_derivative hc C X hx γ φ,
    fun r e a hl he hs i => galois_fixed_rationality.coeff C e a hl he hs i,
    fun r a ψ ha hψ hs i => galois_fixed_rationality.algebraic_independent_cons C a ψ ha hψ hs i⟩

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
