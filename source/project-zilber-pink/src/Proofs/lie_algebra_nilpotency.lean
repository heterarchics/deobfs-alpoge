import Proofs.galois_subgroup_conditions
import Proofs.ad_stable_ideal
import Proofs.lie_bracket_weight_vectors

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.LT almost_complex_lattice_automorphic.LT.A.K Module
open lie_adjugation_intertwining (is_symplectic_form top_divides_y0)

section
open LieAlgebra LieModule LieAlgebra.IsKilling
variable {K 𝔤 : Type} [Field K] [CharZero K] [IsAlgClosed K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
  (H : LieSubalgebra K 𝔤) [H.IsCartanSubalgebra]
theorem error_bound_for_injective_evaluation (α β : Weight K H 𝔤) (h : α.IsNonZero) : chainLength α β ≤ finrank K 𝔤 := by
  classical
  obtain ⟨t, ht : α t ≠ 0⟩ := Function.ne_iff.1 h
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → H → K := fun k => (k : ℤ) • (α : H → K) + β
  have i : Function.Injective f := fun a b e => Subtype.ext (smul_left_injective ℤ ht (congrFun (add_right_cancel e) t))
  have d : iSupIndep fun k => (genWeightSpace 𝔤 (f k)).toSubmodule :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace K H 𝔤)).comp i
  have z : ∀ k, (genWeightSpace 𝔤 (f k)).toSubmodule ≠ ⊥ := fun k => by
    have := (rootSpace_zsmul_add_ne_bot_iff α β h k).2 ⟨(Finset.mem_Icc.1 k.2).2, neg_le.1 (Finset.mem_Icc.1 k.2).1⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have k := d.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv z), Fintype.card_coe, Int.card_Icc] at k
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega
theorem cons_zero_extend : ∃ (m : ℕ) (z : Fin m → 𝔤) (α : Fin m → H →ₗ[K] K) (star_pair_index : Fin m → Fin m) (A : Fin m → Fin m → ℤ) (c : Fin m → H),
    Function.Injective α ∧ (∀ W : Submodule K 𝔤, H.toSubmodule ≤ W → (∀ i, z i ∈ W) → ∀ y, y ∈ W) ∧ ∀ i,
      (∀ s : H, ⁅s.1, z i⁆ = α i s • z i) ∧ α (star_pair_index i) = -α i ∧ ⁅z i, z (star_pair_index i)⁆ = c i ∧ A i i = 2 ∧
        ∀ j, α j (c i) = A i j ∧ |A i j| ≤ finrank K 𝔤 := by
  choose x x1 c0_prime_bound using fun α : Weight K H 𝔤 => α.exists_ne_zero
  have l : ∀ α : Weight K H 𝔤, α.IsNonZero → ∀ y ∈ rootSpace H α, ∃ t : K, t • x α = y := fun α h y m =>
    ((finrank_eq_one_iff_of_nonzero' (⟨x α, x1 α⟩ : rootSpace H α) fun e => c0_prime_bound α (congrArg Subtype.val e)).1
      (finrank_rootSpace_eq_one α h) ⟨y, m⟩).imp fun t e => congrArg Subtype.val e
  choose! t ht using fun (α : Weight K H 𝔤) (h : α.IsNonZero) => show ∃ t : K, t • ⁅x α, x (-α)⁆ = coroot α by
    obtain ⟨_, e, f, s, p, q⟩ := exists_isSl2Triple_of_weight_isNonZero h
    obtain rfl := s.h_eq_coroot h p q
    obtain ⟨a, rfl⟩ := l α h e p
    obtain ⟨b, rfl⟩ := l (-α) h.neg f q
    exact ⟨a * b, by rw [← s.lie_e_f, smul_lie, lie_smul, mul_smul]⟩
  have c0 : ∀ α : Weight K H 𝔤, α.IsNonZero → t α • ⁅x α, x (-α)⁆ ≠ 0 := fun α h e =>
    h (coroot_eq_zero_iff.1 (Subtype.ext ((ht α h).symm.trans e)))
  have mk_indexed_function : ∀ α : Weight K H 𝔤, α.IsNonZero → t (-α) = t α := fun α h => smul_left_injective K (right_ne_zero_of_smul (c0 α h)) (by
    have := ht _ h.neg
    rw [neg_neg, ← lie_skew, smul_neg, coroot_neg, NegMemClass.coe_neg, neg_inj] at this
    exact this.trans (ht α h).symm)
  choose r hr using IsAlgClosed.exists_eq_mul_self (k := K)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {α : Weight K H 𝔤 // α.IsNonZero}
  refine ⟨m, fun i => r (t (e.symm i)) • x (e.symm i), fun i => (e.symm i).1.toLinear, fun i => e ⟨-e.symm i, (e.symm i).2.neg⟩,
    fun i j => chainLength (e.symm i).1 (e.symm j).1 - 2 * chainTopCoeff (e.symm i).1 (e.symm j).1, fun i => coroot (e.symm i).1,
    fun i j k => e.symm.injective (Subtype.ext (Weight.ext fun s => LinearMap.congr_fun k s)), fun W p q y => ?_, fun i => ?_⟩
  · have : y ∈ (⨆ α : Weight K H 𝔤, genWeightSpace 𝔤 α).toSubmodule := (iSup_genWeightSpace_eq_top' K H 𝔤).symm ▸ trivial
    rw [LieSubmodule.iSup_toSubmodule] at this
    refine iSup_le (a := W) (fun α y k => ?_) this
    by_cases h : α.IsZero
    · exact p ((rootSpace_zero_eq K 𝔤 H).le (h.eq ▸ k :))
    · obtain ⟨a, rfl⟩ := l α h y k
      have := q (e ⟨α, h⟩)
      simp only [e.symm_apply_apply] at this
      exact W.smul_mem a ((W.smul_mem_iff fun z => left_ne_zero_of_smul (c0 α h) (by rw [hr (t α), z, mul_zero])).1 this)
  simp only [e.symm_apply_apply]
  obtain ⟨α, h⟩ := e.symm i
  dsimp only
  refine ⟨fun s => lie_eq_smul_of_mem_rootSpace (Submodule.smul_mem _ _ (x1 α)) s, rfl, by
    rw [smul_lie, lie_smul, mk_indexed_function α h, smul_smul, ← hr, ht α h], Int.cast_injective (α := K)
      ((apply_coroot_eq_cast' α α).symm.trans ((root_apply_coroot h).trans Int.cast_two.symm)),
    fun j => ⟨apply_coroot_eq_cast' α _, ?_⟩⟩
  have := error_bound_for_injective_evaluation H α (e.symm j).1 h
  have := chainTopCoeff_le_chainLength α (e.symm j).1
  rw [abs_le]; constructor <;> omega
omit H
theorem almost_complex_identity (a : 𝔤) (d : ∀ x : 𝔤, ⁅a, ⁅a, x⁆⁆ = 0 → ⁅a, x⁆ = 0) : ∃ T : Submodule K 𝔤, (∀ s ∈ T, ⁅a, s⁆ = 0 ∧ ∀ t ∈ T, ⁅s, t⁆ = 0) ∧
    ∀ x : 𝔤, (∀ t ∈ T, ⁅x, t⁆ ∈ T) → x ∈ T := by
  let Z : LieSubalgebra K 𝔤 := ⟨LinearMap.ker (LieAlgebra.ad K 𝔤 a), fun {x y} (p : ⁅a, x⁆ = 0) (q : ⁅a, y⁆ = 0) =>
    show ⁅a, ⁅x, y⁆⁆ = 0 by rw [leibniz_lie, p, q, zero_lie, lie_zero, add_zero]⟩
  obtain ⟨H, h⟩ : ∃ H : LieSubalgebra K Z, H.IsCartanSubalgebra := (exists_isCartanSubalgebra_engel K Z).elim fun _ h => ⟨_, h⟩
  have m : ∀ x : Z, x.1 ∈ (Z.incl.comp H.incl).range ↔ x ∈ H := fun x =>
    ⟨fun ⟨y, e⟩ => (Subtype.ext e : y.1 = x) ▸ y.2, fun k => ⟨⟨x, k⟩, rfl⟩⟩
  have z : ∀ s ∈ (Z.incl.comp H.incl).range, ⁅a, s⁆ = 0 := fun s ⟨y, e⟩ => e ▸ y.1.2
  have k : ∀ x : Z, (∀ t ∈ (Z.incl.comp H.incl).range, ⁅x.1, t⁆ ∈ (Z.incl.comp H.incl).range) → x.1 ∈ (Z.incl.comp H.incl).range :=
    fun x p => (m x).2 (h.self_normalizing.le ((H.mem_normalizer_iff x).2 fun y q => (m _).1 (p _ ((m y).2 q))))
  replace k : ∀ x : 𝔤, (∀ t ∈ (Z.incl.comp H.incl).range, ⁅x, t⁆ ∈ (Z.incl.comp H.incl).range) → x ∈ (Z.incl.comp H.incl).range :=
    fun x p => k ⟨x, d x (by
      rw [← lie_skew a x, lie_neg, z _ (p a (k ⟨a, lie_self a⟩ fun t q => (z t q).symm ▸ zero_mem _)), neg_zero])⟩ p
  have : (Z.incl.comp H.incl).range.IsCartanSubalgebra := ⟨LieHom.isNilpotent_range _, le_antisymm
    (fun x p => k x ((LieSubalgebra.mem_normalizer_iff _ x).1 p)) (LieSubalgebra.le_normalizer _)⟩
  exact ⟨(Z.incl.comp H.incl).range.toSubmodule, fun s p => ⟨z s p, fun t q => congrArg Subtype.val
    (trivial_lie_zero _ (Z.incl.comp H.incl).range (⟨s, p⟩ : (Z.incl.comp H.incl).range) ⟨t, q⟩)⟩, k⟩
end

theorem ad_kernel_isotropic_subspace {n : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) {a : vec_2 n ℂ} (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L ℂ a)) : ∃ T : is_symplectic_form n ℂ,
    (∀ s ∈ T, ad L ℂ a *ᵥ s = 0 ∧ ∀ t ∈ T, ad L ℂ s *ᵥ t = 0) ∧ top_divides_y0 L T ≤ T := by
  letI := left_right_mul L ℂ; letI := la L ℂ
  have := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  obtain ⟨M, -, k⟩ := d.action_preserves_membership 0
  simp only [zero_smul, sub_zero] at k
  exact (almost_complex_identity (K := ℂ) a fun x e => (k x).symm.trans ((congrArg (M *ᵥ ·) e).trans (mulVec_zero M))).imp
    fun T p => ⟨p.1, fun x q => p.2 x (mem_ad_stabilizer_iff.1 q)⟩
theorem nonempty_invariant_subspace_claim : nonempty_invariant_subspace := by
  intro n L K _ _ _ T ⟨J, left_kernel_of_one_minus_eps⟩ ad_orthogonality snoc_extend
  obtain ⟨m, z, α, star_pair_index, A, c, h1, h2, h3⟩ : ∃ (m : ℕ) (z : Fin m → vec_2 n K) (α : Fin m → T →ₗ[K] K) (star_pair_index : Fin m → Fin m)
      (A : Fin m → Fin m → ℤ) (c : Fin m → T), Function.Injective α ∧ (∀ W, T ≤ W → (∀ i, z i ∈ W) → ∀ y, y ∈ W) ∧ ∀ i,
      (∀ s : T, ad L K s *ᵥ z i = α i s • z i) ∧ α (star_pair_index i) = -α i ∧ ad L K (z i) *ᵥ z (star_pair_index i) = c i ∧ A i i = 2 ∧
        ∀ j, α j (c i) = A i j ∧ |A i j| ≤ finrank K (vec_2 n K) := by
    letI := left_right_mul L K; letI := la L K
    have := membership_implies_lie_property L K left_kernel_of_one_minus_eps
    let H : LieSubalgebra K (vec_2 n K) := ⟨T, fun {x y} p q => Set.mem_of_eq_of_mem (ad_orthogonality x p y q) T.zero_mem⟩
    have : IsLieAbelian H := ⟨fun x y => Subtype.ext (ad_orthogonality x x.2 y y.2)⟩
    have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun x m => snoc_extend (mem_ad_stabilizer_iff.2 ((H.mem_normalizer_iff x).1 m)))
      H.le_normalizer⟩
    exact cons_zero_extend H
  rw [finrank_fin_fun] at h3
  choose e1 e2 g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication using h3
  choose β hβ using fun i => (α i).exists_extend
  replace hβ : ∀ i (s : T), β i s = α i s := fun i => LinearMap.congr_fun (hβ i)
  have two : ∀ i, α i (c i) ≠ 0 := fun i => by rw [(bounded_height_and_index_main_implication i i).1, eventually_property_c_at_top, Int.cast_two]; exact two_ne_zero
  have one_le_I_one : ∀ i, ∀ s ∈ T, kappa_abs_sum L (z i) s = 0 := fun i s p => mul_left_cancel₀ (two i) (by
    rw [← smul_eq_mul, ← LinearMap.map_smul₂, ← e1, adjugate_relation_inverse, ad_orthogonality _ (c i).2 s p, map_zero, neg_zero, mul_zero])
  have one_le_two_pow_nat : ∀ i j, i ≠ j → kappa_abs_sum L (z (star_pair_index i)) (z j) = 0 := fun i j k => by_contra fun q => k (h1 (LinearMap.ext fun s =>
    mul_right_cancel₀ q (by
      have := adjugate_relation_inverse (L := L) s (z (star_pair_index i)) (z j)
      rwa [e1, e1, e2, LinearMap.map_smul₂, map_smul, LinearMap.neg_apply, neg_smul, neg_inj] at this)))
  have positive_definite_preserved_by : ∀ i, kappa_abs_sum L (z (star_pair_index i)) (z i) ≠ 0 := fun i q => two i (by
    rw [show c i = 0 from Subtype.ext ((g_inverse_lipschitz i).symm.trans (by
      rw [matrix_vector_product_trivial_kernel left_kernel_of_one_minus_eps (h2 (LinearMap.ker (kappa_abs_sum L (z (star_pair_index i)))) (one_le_I_one _) fun j => (eq_or_ne i j).elim (fun e => e ▸ q) (one_le_two_pow_nat i j)),
        mulVec_zero]; rfl)), map_zero])
  obtain ⟨π, hπ⟩ : ∃ π : Fin m → sq_matrix n K, ∀ i y, π i *ᵥ y = kappa_abs_sum L (z (star_pair_index i)) y • (kappa_abs_sum L (z (star_pair_index i)) (z i))⁻¹ • z i :=
    ⟨fun i => LinearMap.toMatrix' ((kappa_abs_sum L (z (star_pair_index i))).smulRight _), fun i y => LinearMap.toMatrix'_mulVec _ y⟩
  have p1 : ∀ i, π i *ᵥ z i = z i := fun i => by rw [hπ, smul_inv_smul₀ (positive_definite_preserved_by i)]
  have p2 : ∀ i j, j ≠ i → π j *ᵥ z i = 0 := fun i j k => by rw [hπ, one_le_two_pow_nat j i k, zero_smul]
  have two_pow_le_ack_three : ∀ i, ∀ s ∈ T, π i *ᵥ s = 0 := fun i s p => by rw [hπ, one_le_I_one _ s p, zero_smul]
  have q : ∀ y, y ∈ T.comap (1 - ∑ i, π i).mulVecLin ↔ y - ∑ i, π i *ᵥ y ∈ T := fun y => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec, sum_mulVec]
  exact ⟨⟨m, z, π, β, star_pair_index, A, fun y => ⟨(q y).1 (h2 _ (fun s p => (q s).2 (by simpa [two_pow_le_ack_three _ s p] using p)) (fun i => (q _).2 (by
    rw [Fintype.sum_eq_single i (p2 i), p1, sub_self]; exact zero_mem _)) y), fun i => Submodule.mem_span_singleton.2
      ⟨_, (mul_smul _ _ _).trans (hπ i y).symm⟩⟩, fun i => ⟨fun e => positive_definite_preserved_by i (by rw [e, map_zero]), p1 i, p2 i, two_pow_le_ack_three i⟩,
    fun s p => ⟨ad_orthogonality s p, fun i => ⟨hβ i ⟨s, p⟩ ▸ e1 i ⟨s, p⟩, by rw [hβ _ ⟨s, p⟩, hβ _ ⟨s, p⟩, e2]; rfl⟩⟩,
    fun i j k => h1 (LinearMap.ext fun s => by rw [← hβ, ← hβ, k s s.2]),
    fun i => (g_inverse_lipschitz i).symm ▸ ⟨(c i).2, eventually_property_c_at_top i, fun j => (hβ j _).symm ▸ bounded_height_and_index_main_implication i j⟩⟩⟩

end almost_complex_lattice_automorphic.valuation_integrality_spectral.germ_valuation_axioms
