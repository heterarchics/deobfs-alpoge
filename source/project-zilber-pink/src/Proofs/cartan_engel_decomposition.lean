import Proofs.spectral_functional_calculus

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.structure_equiv_lift
open Module Module.End Finset Complex LieAlgebra Polynomial LieSubalgebra LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {g σ : End ℂ 𝔤} {x y : 𝔤} {ζ : ℂ} {m : ℕ}

theorem rank_in_subset {γ : ℂ → End ℂ 𝔤} (h : γ ∈ commutant_of_J 𝔤) (l : ∀ z, commutes_with_ad (γ z)) (C : Submodule ℂ 𝔤) (q : ∀ c ∈ C, ∃ q : ℂ[X], ad ℂ 𝔤 c = aeval (γ 0) q * γ 0)
    (nd : ∀ v ∈ C, (∀ c ∈ C, killingForm ℂ 𝔤 c v = 0) → v = 0) : finrank ℂ C ≤ finrank ℂ (γ 1 - 1).ker := by
  choose q hq using fun i => q _ (finBasis ℂ C i).2
  obtain ⟨F, hF⟩ : ∃ F : ℂ → 𝔤 →ₗ[ℂ] _ → ℂ, ∀ z v i, F z v i = LinearMap.trace ℂ 𝔤 (aeval (γ z) (q i) * γ z * ad ℂ 𝔤 v) :=
    ⟨fun z => .pi fun i => LinearMap.trace ℂ 𝔤 ∘ₗ LinearMap.mulLeft ℂ (aeval (γ z) (q i) * γ z) ∘ₗ (ad ℂ 𝔤).toLinearMap, fun _ _ _ => rfl⟩
  obtain ⟨D, c⟩ := (γ 1 - 1).ker.exists_isCompl
  obtain ⟨δ, d1, d2, d3⟩ := kernel_triviality_local_nonvanishing (A := fun z => F z ∘ₗ C.subtype) (z₀ := 0) (fun v φ =>
    φ.toContinuousLinearMap.differentiable.comp (differentiable_pi.2 fun i => by
      have := linear_map_composed_with_adjoin_is_differentiable (mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℂ γ (p := q i))) h)
        (LinearMap.trace ℂ 𝔤 ∘ₗ LinearMap.mulRight ℂ (ad ℂ 𝔤 v))
      have e : ∀ z, aeval γ (q i) z = aeval (γ z) (q i) := fun z => (aeval_algHom_apply (Pi.evalAlgHom ℂ (fun _ => End ℂ 𝔤) z) γ (q i)).symm
      simpa only [LinearMap.comp_apply, hF, Pi.mul_apply, e, LinearMap.mulRight_apply, Submodule.subtype_apply] using this))
    (LinearMap.ker_eq_bot'.2 fun v e => Subtype.ext (nd v v.2 fun c m => LinearMap.congr_fun ((finBasis ℂ C).ext
      (f₁ := (killingForm ℂ 𝔤).flip v ∘ₗ C.subtype) (f₂ := 0) fun i => by
        have := (hF 0 v i).symm.trans (congrFun e i)
        rwa [← hq] at this) ⟨c, m⟩))
  obtain ⟨δ', e1, e2, g_inverse_lipschitz⟩ := kernel_triviality_local_nonvanishing (A := fun z => (γ z - 1) ∘ₗ D.subtype) (z₀ := 1)
    (fun v φ => linear_map_composed_with_adjoin_is_differentiable (sub_mem h (one_mem _)) (φ ∘ₗ LinearMap.applyₗ v.1))
    (LinearMap.ker_eq_bot'.2 fun v e => Subtype.ext (Submodule.disjoint_def.1 c.1 _ (LinearMap.mem_ker.2 e) v.2))
  obtain ⟨z, n⟩ : ∃ z, δ z * δ' z ≠ 0 := not_forall.1 fun a => (AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (fun z _ => d1.analyticAt z)
    (fun z _ => e1.analyticAt z) (fun z _ => a z) isPreconnected_univ).elim (fun a => d2 (a 0 trivial)) fun a => e2 (a 1 trivial)
  have k := LinearMap.finrank_le_finrank_of_injective (f := C.subtype.coprod ((γ z - 1) ∘ₗ D.subtype))
    ((injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ e => by
      change a.1 + (γ z b - b) = 0 at e
      have u : F z (γ z b) = F z b := funext fun i => by
        rw [hF, hF, mul_assoc _ _ (ad ℂ 𝔤 b.1), l, ← mul_assoc, LinearMap.trace_mul_comm ℂ _ (γ z), ← mul_assoc]
        congr 2
        simpa using congrArg (aeval (γ z)) (mul_comm (q i) X)
      obtain rfl := d3 z (left_ne_zero_of_mul n) a (by simpa [u] using congrArg (F z) e)
      obtain rfl := g_inverse_lipschitz z (right_ne_zero_of_mul n) b ((zero_add _).symm.trans e)
      rfl)
  rw [finrank_prod, ← Submodule.finrank_add_eq_of_isCompl c] at k
  omega
theorem exists_maximal_engel_element (P : LieSubalgebra ℂ 𝔤) : ∃ b ∈ P, ∀ x ∈ P, x ∈ engel ℂ b → engel ℂ b ≤ engel ℂ x := by
  obtain ⟨_, ⟨b, m, rfl⟩, k⟩ := (measure fun E : LieSubalgebra ℂ 𝔤 => finrank ℂ E.toSubmodule).wf.has_min (engel ℂ '' P) ⟨_, 0, zero_mem _, rfl⟩
  refine ⟨b, m, fun x a a' => engel_isBot_of_isMin (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk ℂ)) (P ⊓ engel ℂ b)
    ⟨_, b, ⟨m, self_mem_engel ℂ b⟩, rfl⟩ inf_le_right ?_ ⟨_, x, ⟨a, a'⟩, rfl⟩⟩
  rintro ⟨_, y, c, rfl⟩ d
  exact (Submodule.eq_of_le_of_finrank_le (S₁ := (engel ℂ y).toSubmodule) d (not_lt.1 (k _ ⟨y, c.1, rfl⟩))).ge
theorem engel_subalgebra_maximality : y ∈ engel ℂ x ↔ y ∈ (ad ℂ 𝔤 x).maxGenEigenspace 0 := by simp [mem_engel_iff, mem_maxGenEigenspace]
theorem exists_lie_subalgebra_eigenspace_decomp {h : 𝔤} (l : commutes_with_ad σ) (z : ζ ≠ 0) : ∃ W : LieSubalgebra ℂ 𝔤,
    W.toSubmodule = ⨆ k : ℤ, (ad ℂ 𝔤 h).eigenspace k ⊓ σ.eigenspace (ζ ^ k) := by
  refine ⟨⟨_, fun {x y} a b => ?_⟩, rfl⟩
  induction a using Submodule.iSup_induction' with
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ p q => rw [add_lie]; exact Submodule.add_mem _ p q
  | mem i x a =>
    induction b using Submodule.iSup_induction' with
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ p q => rw [lie_add]; exact Submodule.add_mem _ p q
    | mem j y b =>
      simp only [Submodule.mem_inf, mem_eigenspace_iff, ad_apply] at a b
      refine Submodule.mem_iSup_of_mem (i + j) ⟨mem_eigenspace_iff.2 ?_, mem_eigenspace_iff.2 ?_⟩
      · rw [ad_apply, leibniz_lie, a.1, b.1, smul_lie, lie_smul, Int.cast_add, add_smul]
      · rw [l.commutator_x, a.2, b.2, smul_lie, lie_smul, smul_smul, zpow_add₀ z]

variable [IsKilling ℂ 𝔤]
section
variable (C : LieSubalgebra ℂ 𝔤) [C.IsCartanSubalgebra]
theorem cartan_dim_le_kernel_dim (h : g ∈ transfer_structure_embedding_tower_proportionality 𝔤) : finrank ℂ C.toSubmodule ≤ finrank ℂ (g - 1).ker := by
  classical
  obtain ⟨γ, a, b, rfl, l⟩ := h
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun p : {p : Weight ℂ C 𝔤 × Weight ℂ C 𝔤 // p.1 ≠ p.2} =>
    LinearMap.eqLocus (Weight.toLinear ℂ C 𝔤 p.1.1) (Weight.toLinear ℂ C 𝔤 p.1.2)) fun p e => p.2 (Weight.ext fun x => e.ge (Submodule.mem_top (x := x)))
  obtain ⟨s, hs⟩ := inst_mem_setOf _ (Set.finite_range fun χ : Weight ℂ C 𝔤 => χ x)
  have inj : Function.Injective fun χ : Weight ℂ C 𝔤 => exp (s * χ x) := fun χ χ' e => by_contra fun n =>
    hx ⟨(χ, χ'), n⟩ (hs ⟨χ, rfl⟩ ⟨χ', rfl⟩ e)
  have := rank_in_subset (γ := γ * fun z => Φ (ad ℂ 𝔤 x) fun μ => exp ((1 - z) * (s * μ))) (mul_mem a (finite_sum_in_adjoin_algebra _ _ fun μ => by fun_prop))
    (fun z => (l z).mul ((ad_is_graded_by_addition _).log_house fun μ ν _ _ => by rw [mul_add, mul_add, exp_add])) C.toSubmodule (fun c m =>
      ⟨Lagrange.interpolate univ (fun χ : Weight ℂ C 𝔤 => exp (s * χ x)) fun χ => χ ⟨c, m⟩ / exp (s * χ x), ?_⟩) fun v m e =>
      congrArg Subtype.val ((IsKilling.traceForm_cartan_nondegenerate ℂ 𝔤 C).2 ⟨v, m⟩ fun c => e c c.2)
  · rwa [Pi.mul_apply, functional_calculus_one fun _ _ => by simp, mul_one] at this
  refine LinearMap.ext fun v => ?_
  have t := congrArg LieSubmodule.toSubmodule (iSup_genWeightSpace_eq_top' ℂ C 𝔤)
  rw [LieSubmodule.iSup_toSubmodule] at t
  refine (t.ge.trans (iSup_le (a := LinearMap.eqLocus _ _) fun χ v m' => ?_)) (Submodule.mem_top (x := v))
  have e := functional_calculus_on_eigenvector (T := ad ℂ 𝔤 x) (fun μ => exp (s * μ)) (IsKilling.lie_eq_smul_of_mem_rootSpace m' x)
  simp only [LinearMap.mem_eqLocus, Pi.mul_apply, b, one_mul, sub_zero, mul_apply]
  rw [e, map_smul, aeval_apply_of_mem_apply_eq_smul e, Lagrange.eval_interpolate_at_node _ inj.injOn (mem_univ χ), smul_smul,
    mul_div_cancel₀ _ (exp_ne_zero _)]
  exact IsKilling.lie_eq_smul_of_mem_rootSpace m' ⟨c, m⟩
theorem eigenspace_decomposition_full (l : commutes_with_ad σ) (m0 : 0 < m) (z : IsPrimitiveRoot ζ m) (o : σ ^ m = 1) (f : ∀ c ∈ C, σ c = c) :
    ∃ h, ⨆ k : ℤ, (ad ℂ 𝔤 h).eigenspace k ⊓ σ.eigenspace (ζ ^ k) = ⊤ := by
  haveI : NeZero m := ⟨m0.ne'⟩
  obtain ⟨b⟩ := (IsKilling.rootSystem C).nonempty_base
  have nz := fun α : b.support => C.isNonZero_coe_root α.1
  choose H e f' t he hf using fun α => IsKilling.exists_isSl2Triple_of_weight_isNonZero (nz α)
  have sc : ∀ (α : Weight ℂ C 𝔤) v, α.IsNonZero → v ≠ 0 → v ∈ rootSpace C α → ∃ c : ℂ, c • v = σ v := fun α v a n p =>
    Submodule.mem_span_singleton.1 ((IsKilling.toSubmodule_rootSpace_eq_span α a v n p).le ((mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
      have := congrArg σ (IsKilling.lie_eq_smul_of_mem_rootSpace p x)
      rw [map_smul, coe_bracket_of_module, l.commutator_x, f _ x.2] at this
      simpa [sub_eq_zero] using this⟩))
  have complex_analytic_bound := fun α => (t α).h_eq_coroot (nz α) (he α) (hf α)
  have : ∀ α, ∃ k : ℤ, σ (e α) = ζ ^ k • e α ∧ σ (f' α) = ζ ^ (-k) • f' α := fun α => by
    obtain ⟨c, p⟩ := sc _ _ (nz α) (t α).e_ne_zero (he α)
    obtain ⟨c', q⟩ := sc _ _ (nz α).neg (t α).f_ne_zero (hf α)
    obtain ⟨k, -, rfl⟩ := z.eq_pow_of_pow_eq_one (ξ := c) (smul_left_injective ℂ (t α).e_ne_zero ((HasEigenvector.pow_apply
      ⟨mem_eigenspace_iff.2 p.symm, (t α).e_ne_zero⟩ m).symm.trans (by rw [o]; exact (one_smul _ _).symm)))
    have := l.commutator_x (e α) (f' α)
    rw [← p, ← q, smul_lie, lie_smul, smul_smul, (t α).lie_e_f, f _ (complex_analytic_bound α ▸ Subtype.mem _)] at this
    exact ⟨k, p.symm, by rw [← q, zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_right
      (smul_left_injective ℂ (t α).h_ne_zero (this.symm.trans (one_smul _ _).symm))]⟩
  choose k matrix_right_inverse matrix_left_inverse using this
  obtain ⟨h, hh⟩ := (evalEquiv ℂ C).surjective (b.toWeightBasis.constr ℂ fun α => (k α : ℂ))
  have v : ∀ α : b.support, α.1.1 h = k α := fun α => by
    have := LinearMap.congr_fun hh (b.toWeightBasis α)
    rw [Basis.constr_basis, b.toWeightBasis_apply] at this
    exact this
  obtain ⟨W, hW⟩ := exists_lie_subalgebra_eigenspace_decomp (h := h.1) l (z.ne_zero m0.ne')
  refine ⟨h, hW ▸ congrArg LieSubalgebra.toSubmodule (top_unique ((lieSpan_range_union_eq_top_of_mem_rootSpace b e f'
    (fun α => complex_analytic_bound α ▸ t α) he hf).ge.trans (lieSpan_le.2 ?_)))⟩
  rintro _ (⟨α, rfl⟩ | ⟨α, rfl⟩)
  · exact hW.ge (Submodule.mem_iSup_of_mem (k α) ⟨mem_eigenspace_iff.2 (v α ▸ IsKilling.lie_eq_smul_of_mem_rootSpace (he α) h),
      mem_eigenspace_iff.2 (matrix_right_inverse α)⟩)
  · refine hW.ge (Submodule.mem_iSup_of_mem (-k α) ⟨mem_eigenspace_iff.2 ?_, mem_eigenspace_iff.2 (matrix_left_inverse α)⟩)
    rw [Int.cast_neg, ← v]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace (hf α) h
end
theorem polynomial_apply_ad_exists_element (x : 𝔤) : ∃ s, Φ (ad ℂ 𝔤 x) (fun μ => μ) = ad ℂ 𝔤 s := by
  obtain ⟨s, e⟩ := LieDerivation.IsKilling.exists_eq_ad (R := ℂ) ⟨Φ (ad ℂ 𝔤 x) fun μ => μ, fun a b => by
    have := matrix_bilinear_form_injective (ad ℂ 𝔤 x) (A := LinearMap.mulLeft ℂ (Φ (ad ℂ 𝔤 x) fun μ => μ) ∘ₗ (ad ℂ 𝔤).toLinearMap)
      (B := LinearMap.mulRight ℂ (Φ (ad ℂ 𝔤 x) fun μ => μ) ∘ₗ (ad ℂ 𝔤).toLinearMap + (ad ℂ 𝔤).toLinearMap ∘ₗ Φ (ad ℂ 𝔤 x) fun μ => μ)
      (fun μ ν _ _ a p b q => show Φ _ _ ⁅a, b⁆ = ⁅a, Φ _ _ b⁆ + ⁅Φ _ _ a, b⁆ by
        rw [functional_calculus_on_gen_eigenspace _ p, functional_calculus_on_gen_eigenspace _ q, functional_calculus_on_gen_eigenspace _ (ad_is_graded_by_addition x μ ν a p b q), smul_lie, lie_smul, add_smul, add_comm]) a
    rw [sub_eq_add_neg, lie_skew]
    exact LinearMap.congr_fun this b⟩
  exact ⟨s, LinearMap.ext fun y => (DFunLike.congr_fun e y).symm.trans (by simp)⟩
theorem kappa_injective : ∀ x : 𝔤, killingForm ℂ 𝔤 x = 0 → x = 0 := LinearMap.ker_eq_bot'.1 (IsKilling.ker_killingForm_eq_bot ℂ 𝔤)
theorem monotone_sub (l : commutes_with_ad g) (e : g x = x) : Commute (ad ℂ 𝔤 x) g := ((l x).trans (by rw [e])).symm
theorem exists_commute (l : commutes_with_ad g) (u : IsUnit g) (E : LieSubalgebra ℂ 𝔤) [LieRing.IsNilpotent E] (fx : ∀ x, x ∈ E ↔ g x = x)
    (nd : ∀ x ∈ E, (∀ y ∈ E, killingForm ℂ 𝔤 x y = 0) → x = 0) : ∀ x ∈ E, ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun x a y a' => by
  have ad_orthogonality : ∀ x ∈ E, ∀ y ∈ E, ⁅x, y⁆ = 0 := fun x a y a' => nd _ (lie_mem _ a a') fun z c => by
    have := traceForm_eq_sum_finrank_nsmul_mul ℂ E 𝔤 ⁅(⟨x, a⟩ : E), (⟨y, a'⟩ : E)⁆ ⟨z, c⟩
    simp only [Weight.apply_lie, zero_mul, smul_zero, sum_const_zero] at this
    exact this
  obtain ⟨s, e⟩ := polynomial_apply_ad_exists_element x
  have c := functional_calculus_commutes (monotone_sub l ((fx x).1 a)) fun μ => μ
  rw [e] at c
  have s0 : ad ℂ 𝔤 (g s - s) = 0 := by rw [map_sub, ← u.mul_right_cancel (c.eq.trans (l s)), sub_self]
  have s1 := sub_mem a ((fx s).2 (sub_eq_zero.1 (kappa_injective (g s - s) (LinearMap.ext fun y => by rw [killingForm_apply_apply, s0]; simp))))
  have n : IsNilpotent (ad ℂ 𝔤 (x - s)) := ad_nilpotent_small_degree (T := ad ℂ 𝔤 x) fun μ _ => ⟨1, fun y q => by
    rw [map_sub, ← e, LinearMap.sub_apply, functional_calculus_on_gen_eigenspace _ q, one_smul]⟩
  obtain rfl := sub_eq_zero.1 (nd _ s1 fun y q => by
    have : Commute (ad ℂ 𝔤 (x - s)) (ad ℂ 𝔤 y) := commute_iff_lie_eq.2 (by rw [← LieHom.map_lie, ad_orthogonality _ s1 y q, map_zero])
    rw [killingForm_apply_apply]
    exact (LinearMap.isNilpotent_trace_of_isNilpotent (this.isNilpotent_mul_right n)).eq_zero)
  rw [← ad_apply ℂ, ← e, functional_calculus_on_gen_eigenspace _ (engel_subalgebra_maximality.1 a'), zero_smul]
theorem fixes_extends_to_complex (h : σ ∈ transfer_structure_embedding_tower_proportionality 𝔤) (m0 : 0 < m) (o : σ ^ m = 1) : ∃ C : LieSubalgebra ℂ 𝔤, C.IsCartanSubalgebra ∧ ∀ c ∈ C, σ c = c := by
  have l := unipotent_submonoid_elements_are_unipotent h
  have u := IsUnit.of_pow_eq_one o m0.ne'
  have m1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0.ne'
  obtain ⟨P, hP⟩ : ∃ P : LieSubalgebra ℂ 𝔤, ∀ x, x ∈ P ↔ σ x = x :=
    ⟨⟨LinearMap.eqLocus σ 1, fun {x y} (a : σ x = x) (b : σ y = y) => (l.commutator_x x y).trans (by rw [a, b]; rfl)⟩, fun _ => Iff.rfl⟩
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := exists_maximal_engel_element P
  have tuple_x := monotone_sub l ((hP b).1 bound_iterated)
  obtain ⟨s, hs⟩ := inst_mem_setOf _ ((ad ℂ 𝔤 b).finite_hasEigenvalue.insert 0)
  replace hs : ∀ μ, (ad ℂ 𝔤 b).HasEigenvalue μ → exp (s / m * μ) ^ m = 1 → μ = 0 := fun μ a e => hs (.inr a) (.inl rfl) (by
    rw [← exp_nat_mul, ← mul_assoc, mul_div_cancel₀ _ m1] at e
    simpa using e)
  obtain ⟨t, ht⟩ : ∃ t, t = Φ (ad ℂ 𝔤 b) fun μ => exp (s / m * μ) := ⟨_, rfl⟩
  have complex_analytic_bound : t ∈ transfer_structure_embedding_tower_proportionality 𝔤 := ht ▸ (ad_is_graded_by_addition b).matrix_map_subtype fun _ _ _ _ => mul_add _ _ _
  have unit_l_adic_element : IsUnit t := .of_mul_eq_one (Φ (ad ℂ 𝔤 b) fun μ => (exp (s / m * μ))⁻¹) (by
    rw [ht, functional_calculus_mul, functional_calculus_one fun _ _ => mul_inv_cancel₀ (exp_ne_zero _)])
  have t0 : ∀ x ∈ engel ℂ b, t x = x := fun x a => by rw [ht, functional_calculus_on_gen_eigenspace _ (engel_subalgebra_maximality.1 a), mul_zero, exp_zero, one_smul]
  have nat_poly_bound_growth_bound_predicates : ∀ {g : End ℂ 𝔤} {x} (k : ℕ), g x = x → (g ^ k) x = x := fun k e => (pow_apply _ _ _).trans (Function.iterate_fixed e k)
  have fx : ∀ x, x ∈ P ⊓ engel ℂ b ↔ (σ * t) x = x := fun x => ⟨fun a => by rw [mul_apply, t0 x a.2, (hP x).1 a.1], fun a => by
    have e := nat_poly_bound_growth_bound_predicates m a
    rw [ht, (functional_calculus_commutes tuple_x _).symm.mul_pow, o, one_mul, functional_calculus_pow] at e
    have := engel_subalgebra_maximality.2 (functional_calculus_eigenspace_characterization hs e)
    exact ⟨(hP x).2 (by rwa [mul_apply, t0 x this] at a), this⟩⟩
  have nd : ∀ x ∈ P ⊓ engel ℂ b, (∀ y ∈ P ⊓ engel ℂ b, killingForm ℂ 𝔤 x y = 0) → x = 0 := fun x a e => kappa_injective x (ext1 (ad ℂ 𝔤 b) fun μ p y q => by
    rcases eq_or_ne μ 0 with rfl | n
    · have := e ((∑ i ∈ range m, σ ^ i) y) ⟨(hP _).2 (sub_eq_zero.1 ((LinearMap.congr_fun (mul_geom_sum σ m) y).trans (by simp [o]))),
        engel_subalgebra_maximality.2 (mapsTo_maxGenEigenspace_of_comm (Commute.sum_right _ _ _ fun i _ => tuple_x.pow_right i) 0 q)⟩
      rw [LinearMap.sum_apply, map_sum, sum_congr rfl fun i _ => (congrArg (killingForm ℂ 𝔤 · _) (nat_poly_bound_growth_bound_predicates i ((hP x).1 a.1)).symm).trans
        ((l.pow i).transpose_relation (u.pow i) x y), sum_const, card_range] at this
      exact (nsmul_eq_zero_iff.1 this).resolve_right m0.ne'
    · have := (unipotent_submonoid_elements_are_unipotent complex_analytic_bound).transpose_relation unit_l_adic_element x y
      rw [t0 x a.2, ht, functional_calculus_on_gen_eigenspace _ q, map_smul, smul_eq_mul, mul_left_eq_self₀] at this
      exact this.resolve_left fun e => n (hs μ p (by rw [e, one_pow])))
  haveI := isNilpotent_of_forall_le_engel (P ⊓ engel ℂ b) fun x a => inf_le_right.trans (k_leq_R_bound x a.1 a.2)
  have ce := fun x a y a' => exists_commute (l.mul (unipotent_submonoid_elements_are_unipotent complex_analytic_bound)) (u.mul unit_l_adic_element) _ fx nd x a y (k_leq_R_bound x a.1 a.2 a')
  obtain ⟨y, one_le_y_x, y2⟩ := exists_maximal_engel_element (engel ℂ b)
  have le : P ⊓ engel ℂ b ≤ engel ℂ y := fun x a => (mem_engel_iff _ _ _).2 ⟨1, by rw [pow_one, ad_apply, ← lie_skew, ce x a y one_le_y_x, neg_zero]⟩
  have c : (engel ℂ y).IsCartanSubalgebra := ⟨isNilpotent_of_forall_le_engel _ fun x a =>
    y2 x (y2 b (self_mem_engel ℂ b) (le ⟨bound_iterated, self_mem_engel ℂ b⟩) a) a, normalizer_engel ℂ y⟩
  exact ⟨_, c, fun x a => (hP x).1 ((fx x).2 (sub_eq_zero.1 ((Submodule.eq_of_le_of_finrank_le (S₁ := (σ * t - 1).ker)
    (fun x a => le ((fx x).2 (sub_eq_zero.1 a))) (cartan_dim_le_kernel_dim _ (mul_mem h complex_analytic_bound))).ge a))).1⟩
theorem root_of_unity_divisibility {a : ℂ} {k l : ℕ} (h : a ^ k = 1) (d : k ∣ l) : a ^ l = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [pow_mul, h, one_pow]
theorem invariance_under (h : g ∈ transfer_structure_embedding_tower_proportionality 𝔤) (u : IsUnit g) : ∃ (m : ℕ) (ζ : ℂ) (a : 𝔤) (σ : End ℂ 𝔤), 0 < m ∧ IsPrimitiveRoot ζ m ∧
    ⨆ k : ℤ, (ad ℂ 𝔤 a).eigenspace k ⊓ σ.eigenspace (ζ ^ k) = ⊤ ∧ ∀ x N, 0 < N → (g ^ N) x = x → σ x = g x := by
  obtain ⟨ℓ, l⟩ := jet_extension_exists
  choose! l1 choice_q_H_pi_bound m_divisible_by_three using l
  choose! M M0 hM using choice_q_H_pi_bound
  obtain ⟨-, -, v, a, -, e⟩ := partial_r_power_decomposition (unipotent_submonoid_elements_are_unipotent h) u
  have c := mul_mem (mul_mem a h) ((unipotent_submonoid_elements_are_unipotent h).to_onnf_abbrev.matrix_map_subtype fun μ ν p q => l1 μ (unit_eigenvalue_nonzero u p) ν (unit_eigenvalue_nonzero u q))
  rw [← e, functional_calculus_mul] at c
  have m0 := prod_pos (s := g.finite_hasEigenvalue.toFinset) fun μ p => M0 μ (unit_eigenvalue_nonzero u (g.finite_hasEigenvalue.mem_toFinset.1 p))
  have o := (functional_calculus_pow (T := g) _ _).trans (functional_calculus_one fun μ p => root_of_unity_divisibility (hM μ (unit_eigenvalue_nonzero u p))
    (dvd_prod_of_mem M (g.finite_hasEigenvalue.mem_toFinset.2 p)))
  obtain ⟨C, _, f⟩ := fixes_extends_to_complex c m0 o
  obtain ⟨b, hb⟩ := eigenspace_decomposition_full C (unipotent_submonoid_elements_are_unipotent c) m0 (isPrimitiveRoot_exp _ m0.ne') o f
  exact ⟨_, _, b, _, m0, isPrimitiveRoot_exp _ m0.ne', hb, fun x N triangular_action_conditions => functional_calculus_root_of_unity triangular_action_conditions fun μ p => by
    rw [m_divisible_by_three μ (ne_zero_pow triangular_action_conditions.ne' (p ▸ one_ne_zero)) N triangular_action_conditions p, exp_zero, mul_one]⟩
end almost_complex_lattice_automorphic.valuation_integrality_spectral.structure_equiv_lift
