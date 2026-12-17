import Mathlib

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integrality_spectral.structure_equiv_lift
open Module Module.End Finset Complex LieAlgebra Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] {T S A : End ℂ V}
  {μ : ℂ} {x : V} {f f' : ℂ → ℂ}
theorem coefficients_small_mod_p (T : End ℂ V) {P : Submodule ℂ V} (h : ∀ μ, T.HasEigenvalue μ → ∀ x ∈ T.maxGenEigenspace μ, x ∈ P) (x : V) : x ∈ P :=
  (T.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le fun μ x m => (eq_or_ne x 0).elim (fun e => e ▸ zero_mem P) fun n =>
    h μ (HasUnifEigenvalue.lt one_pos ((Submodule.ne_bot_iff _).2 ⟨x, m, n⟩)) x m)) trivial
theorem ext1 (T : End ℂ V) {A B : V →ₗ[ℂ] W} (h : ∀ μ, T.HasEigenvalue μ → ∀ x ∈ T.maxGenEigenspace μ, A x = B x) : A = B :=
  LinearMap.ext (coefficients_small_mod_p T (P := LinearMap.eqLocus A B) h)
theorem exists_compl_x (T : End ℂ V) (μ : ℂ) : IsCompl (T.maxGenEigenspace μ) (⨆ ν ≠ μ, T.maxGenEigenspace ν) :=
  ⟨T.independent_maxGenEigenspace μ, codisjoint_iff.2 ((iSup_split_single _ μ).symm.trans T.iSup_maxGenEigenspace_eq_top)⟩
def Φ (T : End ℂ V) (f : ℂ → ℂ) : End ℂ V := ∑ μ ∈ T.finite_hasEigenvalue.toFinset, f μ • LinearMap.ofIsCompl (exists_compl_x T μ) (Submodule.subtype _) 0
theorem functional_calculus_on_gen_eigenspace (f : ℂ → ℂ) (h : x ∈ T.maxGenEigenspace μ) : Φ T f x = f μ • x := by
  rcases eq_or_ne x 0 with rfl | n
  · rw [map_zero, smul_zero]
  rw [Φ, LinearMap.sum_apply, sum_eq_single_of_mem μ (T.finite_hasEigenvalue.mem_toFinset.2
    (HasUnifEigenvalue.lt one_pos ((Submodule.ne_bot_iff _).2 ⟨x, h, n⟩))) fun ν _ d => ?_, LinearMap.smul_apply,
    LinearMap.ofIsCompl_apply_left (exists_compl_x T μ) ⟨x, h⟩]
  · rfl
  rw [LinearMap.smul_apply, LinearMap.ofIsCompl_apply_right (exists_compl_x T ν) ⟨x, le_iSup₂_of_le (f := fun a (_ : a ≠ ν) => T.maxGenEigenspace a)
    μ d.symm le_rfl h⟩, LinearMap.zero_apply, smul_zero]
theorem functional_calculus_on_eigenvector (f : ℂ → ℂ) (h : T x = μ • x) : Φ T f x = f μ • x := functional_calculus_on_gen_eigenspace f ((mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [h]⟩)
theorem functional_calculus_congr (h : ∀ μ, T.HasEigenvalue μ → f μ = f' μ) : Φ T f = Φ T f' := ext1 T fun μ e x m => by rw [functional_calculus_on_gen_eigenspace f m, functional_calculus_on_gen_eigenspace f' m, h μ e]
theorem functional_calculus_one (h : ∀ μ, T.HasEigenvalue μ → f μ = 1) : Φ T f = 1 := ext1 T fun μ e x m => by rw [functional_calculus_on_gen_eigenspace f m, h μ e, one_smul, one_apply]
theorem functional_calculus_mul (f f' : ℂ → ℂ) : Φ T f * Φ T f' = Φ T fun μ => f μ * f' μ :=
  ext1 T fun μ e x m => by rw [mul_apply, functional_calculus_on_gen_eigenspace _ m, functional_calculus_on_gen_eigenspace _ m, map_smul, functional_calculus_on_gen_eigenspace _ m, smul_smul, mul_comm]
theorem functional_calculus_pow (f : ℂ → ℂ) (k : ℕ) : Φ T f ^ k = Φ T fun μ => f μ ^ k := by
  induction k with
  | zero => exact (functional_calculus_one fun _ _ => pow_zero _).symm
  | succ k i => simp only [pow_succ, i, functional_calculus_mul]
theorem functional_calculus_commutes (h : Commute T S) (f : ℂ → ℂ) : Commute (Φ T f) S := ext1 T fun μ e x m => by
  rw [mul_apply, mul_apply, functional_calculus_on_gen_eigenspace _ m, map_smul, functional_calculus_on_gen_eigenspace _ (mapsTo_maxGenEigenspace_of_comm h μ m)]
theorem functional_calculus_eigenspace_characterization (h : ∀ ν, T.HasEigenvalue ν → f ν = 1 → ν = μ) (e : Φ T f x = x) : x ∈ T.maxGenEigenspace μ := by
  have := coefficients_small_mod_p T (P := (T.maxGenEigenspace μ).comap (1 - Φ T (fun ν => (f ν - 1)⁻¹) * (Φ T f - 1) : End ℂ V)) (fun ν a y m => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, mul_apply, LinearMap.sub_apply, one_apply, functional_calculus_on_gen_eigenspace _ m, map_sub, map_smul, functional_calculus_on_gen_eigenspace _ m]
    by_cases c : f ν = 1
    · obtain rfl := h ν a c
      simpa [c] using m
    · rw [smul_smul, ← sub_smul, ← sub_one_mul, mul_inv_cancel₀ (sub_ne_zero.2 c), one_smul, sub_self]
      exact zero_mem _) x
  simpa [e] using this
theorem ad_nilpotent_small_degree (h : ∀ μ, T.HasEigenvalue μ → ∃ c : ℂ, ∀ x ∈ T.maxGenEigenspace μ, A x = c • (T x - μ • x)) : IsNilpotent A := by
  refine isNilpotent_iff_of_finite.2 fun x => ?_
  have := coefficients_small_mod_p T (P := A.maxGenEigenspace 0) (fun μ e x m => ?_) x
  · simpa using this
  obtain ⟨c, hc⟩ := h μ e
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 m
  have : ∀ k, ∀ x ∈ T.maxGenEigenspace μ, (A ^ k) x = c ^ k • ((T - μ • 1) ^ k) x := fun k => by
    induction k with
    | zero => simp
    | succ k i =>
      intro x m
      rw [pow_succ, mul_apply, hc x m, map_smul, i _ (sub_mem (mapsTo_maxGenEigenspace_of_comm (.refl T) μ m) (Submodule.smul_mem _ _ m)),
        smul_smul, ← pow_succ', pow_succ (T - _), mul_apply]
      rfl
  exact (mem_maxGenEigenspace _ _ _).2 ⟨k, by rw [zero_smul, sub_zero, this k x m, hk, smul_zero]⟩
theorem unit_eigenvalue_nonzero (u : IsUnit T) (e : T.HasEigenvalue μ) : μ ≠ 0 := by
  rintro rfl
  exact spectrum.zero_notMem ℂ u e.mem_spectrum
theorem functional_calculus_root_of_unity {N : ℕ} (triangular_action_conditions : 0 < N) (h : ∀ μ, μ ^ N = 1 → f μ = μ) (e : (T ^ N) x = x) : Φ T f x = T x := by
  have m : ∀ y ∈ LinearMap.eqLocus (T ^ N) 1, T y ∈ LinearMap.eqLocus (T ^ N) 1 := fun y a =>
    (LinearMap.congr_fun ((Commute.refl T).pow_left N) y).trans (congrArg T a)
  have s : IsSemisimple (T.restrict m) := isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.2 triangular_action_conditions.ne') one_ne_zero).squarefree (by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_one, sub_eq_zero, pow_restrict]
      exact LinearMap.ext fun y => Subtype.ext y.2)
  refine (s.iSup_eigenspace_eq_top.ge.trans (iSup_le (a := (LinearMap.eqLocus (Φ T f) T).comap (Submodule.subtype _)) fun μ y a => ?_))
    (Submodule.mem_top (x := ⟨x, e⟩))
  have b : T y = μ • y.1 := congrArg Subtype.val (mem_eigenspace_iff.1 a)
  rcases eq_or_ne y.1 0 with z | z
  · exact show Φ T f y = T y by rw [z, map_zero, map_zero]
  · exact (functional_calculus_on_eigenvector f b).trans (by
      rw [h μ (smul_left_injective ℂ z ((HasEigenvector.pow_apply ⟨mem_eigenspace_iff.2 b, z⟩ N).symm.trans (y.2.trans (one_smul _ _).symm)))]
      exact b.symm)

variable (V) in
def scalar_times_endomorphism_submonoid : Submonoid (ℂ → End ℂ V) where
  carrier := {γ | ∃ (f : ℂ → ℂ) (A : End ℂ V), Differentiable ℂ f ∧ γ = fun z => f z • A}
  one_mem' := ⟨1, 1, differentiable_const _, funext fun _ => (one_smul _ _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨f, A, a, rfl⟩ ⟨g, B, b, rfl⟩
    exact ⟨f * g, A * B, a.mul b, funext fun z => smul_mul_smul_comm _ _ _ _⟩
variable (V) in
def commutant_of_J : Subalgebra ℂ (ℂ → End ℂ V) := Algebra.adjoin ℂ (scalar_times_endomorphism_submonoid V)
theorem finite_sum_in_adjoin_algebra {ι : Type} (s : Finset ι) {F : ι → ℂ → ℂ} (A : ι → End ℂ V) (h : ∀ i, Differentiable ℂ (F i)) :
    (fun z => ∑ i ∈ s, F i z • A i) ∈ commutant_of_J V :=
  Set.mem_of_eq_of_mem (funext fun z => (Finset.sum_apply z s fun i z => F i z • A i).symm)
    (sum_mem fun i _ => Algebra.subset_adjoin ⟨_, _, h i, rfl⟩)
theorem linear_map_composed_with_adjoin_is_differentiable {γ : ℂ → End ℂ V} (h : γ ∈ commutant_of_J V) (φ : End ℂ V →ₗ[ℂ] ℂ) : Differentiable ℂ fun z => φ (γ z) := by
  have : γ ∈ Submodule.span ℂ (scalar_times_endomorphism_submonoid V) := by
    rw [← (scalar_times_endomorphism_submonoid V).closure_eq, ← Algebra.adjoin_eq_span]; exact h
  clear h
  induction this using Submodule.span_induction with
  | mem γ a =>
    obtain ⟨f, A, a, rfl⟩ := a
    simpa using a.mul_const (φ A)
  | zero => simp
  | add γ δ _ _ a b => simpa using a.fun_add b
  | smul c γ _ a => simpa using a.const_mul c
theorem kernel_triviality_local_nonvanishing {A : ℂ → V →ₗ[ℂ] W} (h : ∀ v (φ : W →ₗ[ℂ] ℂ), Differentiable ℂ fun z => φ (A z v)) {z₀ : ℂ} (i : (A z₀).ker = ⊥) :
    ∃ δ : ℂ → ℂ, Differentiable ℂ δ ∧ δ z₀ ≠ 0 ∧ ∀ z, δ z ≠ 0 → ∀ v, A z v = 0 → v = 0 := by
  obtain ⟨B, hB⟩ := (A z₀).exists_leftInverse_of_injective i
  refine ⟨fun z => (B ∘ₗ A z).det, ?_, by simp [hB], fun z n v e => LinearMap.ker_eq_bot'.1
    (not_not.1 (mt LinearMap.det_eq_zero_iff_ker_ne_bot.2 n)) v (by rw [LinearMap.comp_apply, e, map_zero])⟩
  simp only [← LinearMap.det_toMatrix (finBasis ℂ V), Matrix.det_apply', LinearMap.toMatrix_apply]
  exact Differentiable.fun_sum fun σ _ => (Differentiable.fun_finset_prod fun j _ => h _ ((finBasis ℂ V).coord _ ∘ₗ B)).const_mul _
end

theorem inst_mem_setOf (S : Set ℂ) (h : S.Finite) : ∃ s : ℂ, S.InjOn fun μ => exp (s * μ) := by
  obtain ⟨R, pair_relation_def, hR⟩ := h.isBounded.exists_pos_norm_le
  have k : ∀ μ ∈ S, |((R : ℂ)⁻¹ * μ).im| ≤ 1 := fun μ m => (abs_im_le_norm _).trans (by
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg pair_relation_def.le]
    exact inv_mul_le_one_of_le₀ (hR μ m) pair_relation_def.le)
  refine ⟨(R : ℂ)⁻¹, fun μ a ν b e => mul_left_cancel₀ (inv_ne_zero (ofReal_ne_zero.2 pair_relation_def.ne')) (exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ e)⟩ <;>
    linarith [abs_le.1 (k μ a), abs_le.1 (k ν b), Real.two_le_pi]
theorem jet_extension_exists : ∃ ℓ : ℂ → ℂ, ∀ μ ≠ 0, (∀ ν ≠ 0, ℓ (μ * ν) = ℓ μ + ℓ ν) ∧ (∃ m, 0 < m ∧ (μ * exp (ℓ μ)) ^ m = 1) ∧
    ∀ N, 0 < N → μ ^ N = 1 → ℓ μ = 0 := by
  obtain ⟨ψ, h⟩ := Projective.exists_dual_eq_one ℚ two_pi_I_ne_zero
  obtain ⟨p, hp⟩ : ∃ p : ℂ →ₗ[ℚ] ℂ, ∀ z, p z = ψ z * (2 * Real.pi * I) - z := ⟨ψ.smulRight _ - .id, fun z => congrArg (· - z) (Rat.smul_def _ _)⟩
  have k : ∀ z w, exp z = exp w → p z = p w := fun z w e => by
    obtain ⟨n, rfl⟩ := exp_eq_exp_iff_exists_int.1 e
    rw [map_add, ← zsmul_eq_mul, map_zsmul, hp (2 * _ * _), h]; simp
  refine ⟨fun μ => p (log μ), fun μ a => ⟨fun ν b => (k _ _ ?_).trans (map_add _ _ _), ⟨(ψ (log μ)).den, Rat.pos _, ?_⟩, fun N triangular_action_conditions e => ?_⟩⟩
  · rw [exp_add, exp_log a, exp_log b, exp_log (mul_ne_zero a b)]
  · beta_reduce
    rw [hp, exp_sub, exp_log a, mul_div_cancel₀ _ a, ← exp_nat_mul, ← mul_assoc, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num,
      Rat.cast_intCast, exp_int_mul_two_pi_mul_I]
  · have := k (N • log μ) 0 (by rw [exp_nsmul, exp_log a, e, exp_zero])
    rw [map_nsmul, map_zero] at this
    exact (nsmul_eq_zero_iff.1 this).resolve_right triangular_action_conditions.ne'
theorem lift {S : Set ℂˣ} (h : S.Finite) (t : ∀ z ∈ Subgroup.closure S, IsOfFinOrder z → z = 1) : ∃ ℓ : ℂ → ℂ,
    ∀ μ ∈ S, exp (ℓ μ) = μ ∧ ∀ ν ∈ S, ℓ (μ * ν) = ℓ μ + ℓ ν := by
  haveI := h.to_subtype
  haveI : IsMulTorsionFree (Subgroup.closure S) := isMulTorsionFree_iff_not_isOfFinOrder.2 fun a n o =>
    n (Subtype.ext (t a a.2 ((Subgroup.subtype _).isOfFinOrder o)))
  haveI : Module.Finite ℤ (Additive (Subgroup.closure S)) := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨E, hE⟩ : ∃ E : ℂ →+ Additive ℂˣ, ∀ z, (E z).toMul.1 = exp z :=
    ⟨.mk' (fun z => .ofMul (.mk0 _ (exp_ne_zero z))) fun z w => Units.ext (exp_add z w), fun _ => rfl⟩
  obtain ⟨l, hl⟩ := projective_lifting_property E.toIntLinearMap (MonoidHom.toAdditive (Subgroup.closure S).subtype).toIntLinearMap
    fun u => ⟨log u.toMul.1, Units.ext ((hE _).trans (exp_log u.toMul.ne_zero))⟩
  obtain ⟨ℓ, e⟩ : ∃ ℓ : ℂ → ℂ, ∀ a : Subgroup.closure S, ℓ a.1.1 = l (.ofMul a) :=
    ⟨_, (Units.val_injective.comp Subtype.val_injective).extend_apply (fun a : Subgroup.closure S => l (.ofMul a)) 0⟩
  refine ⟨ℓ, fun μ a => ⟨?_, fun ν b => (e (⟨μ, Subgroup.subset_closure a⟩ * ⟨ν, Subgroup.subset_closure b⟩)).trans ?_⟩⟩
  · rw [e ⟨μ, Subgroup.subset_closure a⟩, ← hE]
    exact congrArg (·.toMul.1) (LinearMap.congr_fun hl _)
  · rw [ofMul_mul, map_add, ← e, ← e]

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {g g' T : End ℂ 𝔤} {f : ℂ → ℂ} {x y : 𝔤}
def commutes_with_ad (g : End ℂ 𝔤) : Prop := ∀ x, g * ad ℂ 𝔤 x = ad ℂ 𝔤 (g x) * g
theorem commutes_with_ad.commutator_x (h : commutes_with_ad g) (x y : 𝔤) : g ⁅x, y⁆ = ⁅g x, g y⁆ := LinearMap.congr_fun (h x) y
theorem commutes_with_ad.mul (h : commutes_with_ad g) (h' : commutes_with_ad g') : commutes_with_ad (g * g') := fun x => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, mul_apply]
theorem log_house_of_one_is_zero : commutes_with_ad (1 : End ℂ 𝔤) := fun x => by simp
theorem commutes_with_ad.pow (h : commutes_with_ad g) (k : ℕ) : commutes_with_ad (g ^ k) := k.rec ((pow_zero g).symm ▸ log_house_of_one_is_zero) fun k i => (pow_succ g k).symm ▸ i.mul h
theorem commutes_with_ad.action_preserves_membership (h : commutes_with_ad g) (e : g * g' = 1) : commutes_with_ad g' := fun x => by
  have := congrArg (g' * · * g') (h (g' x))
  simp only [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this
  rw [this, mul_assoc, e, mul_one, ← mul_apply g, e, one_apply]
theorem commutes_with_ad.transpose_relation (h : commutes_with_ad g) (u : IsUnit g) (x y : 𝔤) : killingForm ℂ 𝔤 (g x) (g y) = killingForm ℂ 𝔤 x y := by
  obtain ⟨g', e⟩ := u.exists_right_inv
  rw [killingForm_apply_apply, killingForm_apply_apply, ← mul_eq_comp, ← mul_eq_comp, ← mul_one (ad ℂ 𝔤 (g y)), ← e, ← mul_assoc _ g, ← h,
    ← mul_assoc, ← mul_assoc, ← h, LinearMap.trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
def fast_growing_structure (T : End ℂ 𝔤) (o : ℂ → ℂ → ℂ) : Prop := ∀ μ ν, ∀ x ∈ T.maxGenEigenspace μ, ∀ y ∈ T.maxGenEigenspace ν, ⁅x, y⁆ ∈ T.maxGenEigenspace (o μ ν)
theorem ad_is_graded_by_addition (a : 𝔤) : fast_growing_structure (ad ℂ 𝔤 a) (· + ·) := fun _ _ _ p _ q => LieModule.lie_mem_maxGenEigenspace_toEnd (R := ℂ) p q
theorem commutes_with_ad.to_onnf_abbrev (h : commutes_with_ad g) : fast_growing_structure g (· * ·) := fun μ ν x p y q => by
  simp only [mem_maxGenEigenspace] at p q ⊢
  obtain ⟨a, p⟩ := p
  obtain ⟨b, q⟩ := q
  refine ⟨a + b, ?_⟩
  induction a generalizing x y b with
  | zero => rw [show x = 0 from p, zero_lie, map_zero]
  | succ a i =>
    induction b generalizing y with
    | zero => rw [show y = 0 from q, lie_zero, map_zero]
    | succ b j =>
      have e : (g - (μ * ν) • 1 : End ℂ 𝔤) ⁅x, y⁆ = ⁅(g - μ • 1 : End ℂ 𝔤) x, g y⁆ + μ • ⁅x, (g - ν • 1 : End ℂ 𝔤) y⁆ := by
        simp [h.commutator_x, smul_sub, smul_smul]
      rw [← add_assoc, pow_succ, mul_apply, e, map_add, map_smul, j _ (by rwa [pow_succ] at q), smul_zero, add_zero, add_right_comm]
      refine i _ _ (by rwa [pow_succ] at p) (b + 1) ?_
      rw [← mul_apply, (((Commute.refl g).sub_left ((Commute.one_left g).smul_left ν)).pow_left _).eq, mul_apply, q, map_zero]
theorem matrix_bilinear_form_injective (T : End ℂ 𝔤) {A B : 𝔤 →ₗ[ℂ] End ℂ 𝔤} (h : ∀ μ ν, T.HasEigenvalue μ → T.HasEigenvalue ν → ∀ x ∈ T.maxGenEigenspace μ,
    ∀ y ∈ T.maxGenEigenspace ν, A x y = B x y) (x : 𝔤) : A x = B x :=
  LinearMap.congr_fun (ext1 T fun μ a x p => ext1 T fun ν b y q => h μ ν a b x p y q) x
theorem fast_growing_structure.log_house {o} (G : fast_growing_structure T o) (h : ∀ μ ν, T.HasEigenvalue μ → T.HasEigenvalue ν → f (o μ ν) = f μ * f ν) : commutes_with_ad (Φ T f) :=
  matrix_bilinear_form_injective T (A := LinearMap.mulLeft ℂ (Φ T f) ∘ₗ (ad ℂ 𝔤).toLinearMap) (B := LinearMap.mulRight ℂ (Φ T f) ∘ₗ (ad ℂ 𝔤).toLinearMap ∘ₗ Φ T f)
    fun μ ν a b x p y q => show Φ T f ⁅x, y⁆ = ⁅Φ T f x, Φ T f y⁆ by
      rw [functional_calculus_on_gen_eigenspace _ p, functional_calculus_on_gen_eigenspace _ q, functional_calculus_on_gen_eigenspace _ (G μ ν x p y q), h μ ν a b, smul_lie, lie_smul, smul_smul]

variable (𝔤) in
def transfer_structure_embedding_tower_proportionality : Submonoid (End ℂ 𝔤) where
  carrier := {g | ∃ γ ∈ commutant_of_J 𝔤, γ 0 = 1 ∧ γ 1 = g ∧ ∀ z, commutes_with_ad (γ z)}
  one_mem' := ⟨1, one_mem _, rfl, rfl, fun _ => log_house_of_one_is_zero⟩
  mul_mem' := by
    rintro _ _ ⟨γ, a, b, rfl, c⟩ ⟨δ, a', b', rfl, c'⟩
    exact ⟨γ * δ, mul_mem a a', by rw [Pi.mul_apply, b, b', mul_one], rfl, fun z => (c z).mul (c' z)⟩
theorem unipotent_submonoid_elements_are_unipotent (h : g ∈ transfer_structure_embedding_tower_proportionality 𝔤) : commutes_with_ad g := let ⟨_, _, _, e, a⟩ := h; e ▸ a 1
theorem fast_growing_structure.matrix_map_subtype {o} (G : fast_growing_structure T o) (h : ∀ μ ν, T.HasEigenvalue μ → T.HasEigenvalue ν → f (o μ ν) = f μ + f ν) : Φ T (fun μ => exp (f μ)) ∈ transfer_structure_embedding_tower_proportionality 𝔤 :=
  ⟨fun z => Φ T fun μ => exp (z * f μ), finite_sum_in_adjoin_algebra _ _ fun μ => by fun_prop, functional_calculus_one fun _ _ => by simp, by simp,
    fun z => G.log_house fun μ ν a b => by rw [h μ ν a b, mul_add, exp_add]⟩
theorem trace_zero_norm_bound (h : commutes_with_ad g) (n : IsNilpotent (g - 1)) : g ∈ transfer_structure_embedding_tower_proportionality 𝔤 := by
  obtain ⟨N, rfl⟩ : ∃ N, g = N + 1 := ⟨g - 1, (sub_add_cancel _ _).symm⟩
  rw [add_sub_cancel_right] at n
  obtain ⟨n, z⟩ := n
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ[X], ∀ t k : ℕ, (b k).eval (t : ℂ) = t.choose k :=
    ⟨fun k => C (k.factorial : ℂ)⁻¹ * descPochhammer ℂ k, fun t k => by
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]⟩
  have p : ∀ t : ℕ, ∑ k ∈ range n, (b k).eval (t : ℂ) • N ^ k = (N + 1) ^ t := fun t => by
    rw [(Commute.one_right N).add_pow]
    simp only [hb, one_pow, mul_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ]
    exact (sum_subset (range_mono (by omega)) fun k _ a => by rw [pow_eq_zero_of_le (by simpa using a) z, smul_zero]).trans
      (sum_subset (range_mono (by omega : t + 1 ≤ t + n + 1)) fun k _ a => by
        rw [Nat.choose_eq_zero_of_lt (by simpa using a), Nat.cast_zero, zero_smul]).symm
  refine ⟨_, finite_sum_in_adjoin_algebra (range n) (N ^ ·) fun k => (b k).differentiable, by simpa using p 0, by simpa using p 1, fun z x => ?_⟩
  refine sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  obtain ⟨q, hq⟩ : ∃ q : ℂ[X], ∀ z γ, γ = ∑ k ∈ range n, (b k).eval z • N ^ k → φ (γ * ad ℂ 𝔤 x - ad ℂ 𝔤 (γ x) * γ) = q.eval z :=
    ⟨∑ k ∈ range n, b k * C (φ (N ^ k * ad ℂ 𝔤 x)) - ∑ k ∈ range n, ∑ l ∈ range n, b k * (b l * C (φ (ad ℂ 𝔤 ((N ^ l) x) * N ^ k))),
      fun z γ e => by simp only [e, map_sub, sum_mul, mul_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_mul_assoc,
        mul_smul_comm, smul_sum, smul_eq_mul, eval_sub, eval_finset_sum, eval_mul, eval_C]⟩
  rw [hq z _ rfl, q.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t =>
    (hq t _ (p t).symm).symm.trans (by rw [h.pow t, sub_self, map_zero])), eval_zero]
theorem partial_r_power_decomposition (h : commutes_with_ad g) (u : IsUnit g) : ∃ v ∈ transfer_structure_embedding_tower_proportionality 𝔤, ∃ v' ∈ transfer_structure_embedding_tower_proportionality 𝔤, g = v * Φ g (fun μ => μ) ∧ Φ g (fun μ => μ) = v' * g := by
  have l := h.mul (h.to_onnf_abbrev.log_house (f := Inv.inv) fun _ _ _ _ => mul_inv _ _)
  have n : IsNilpotent (g * Φ g Inv.inv - 1) := ad_nilpotent_small_degree (T := g) fun μ e => ⟨μ⁻¹, fun x m => by
    rw [LinearMap.sub_apply, mul_apply, functional_calculus_on_gen_eigenspace _ m, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (unit_eigenvalue_nonzero u e), one_smul, one_apply]⟩
  obtain ⟨v', e⟩ := (sub_add_cancel (g * Φ g Inv.inv) 1 ▸ n.isUnit_add_one).exists_right_inv
  have e' := mul_eq_one_comm.1 e
  have k : g = g * Φ g Inv.inv * Φ g (fun μ => μ) := by rw [mul_assoc, functional_calculus_mul, functional_calculus_one fun μ e => inv_mul_cancel₀ (unit_eigenvalue_nonzero u e), mul_one]
  refine ⟨_, trace_zero_norm_bound l n, v', trace_zero_norm_bound (l.action_preserves_membership e) ?_, k, by rw [← one_mul (Φ g (fun μ => μ)), ← e', mul_assoc, ← k]⟩
  rw [show v' - 1 = -(v' * (g * Φ g Inv.inv - 1)) by rw [mul_sub, e', mul_one, neg_sub]]
  exact ((Commute.sub_right (e'.trans e.symm) (Commute.one_right v')).isNilpotent_mul_left n).neg
theorem torsion_subgroup_trivial (h : commutes_with_ad g) (u : IsUnit g) (t : ∀ z ∈ Subgroup.closure {u : ℂˣ | g.HasEigenvalue u.1}, IsOfFinOrder z → z = 1) : g ∈ transfer_structure_embedding_tower_proportionality 𝔤 := by
  obtain ⟨ℓ, l⟩ := lift (g.finite_hasEigenvalue.preimage Units.val_injective.injOn) t
  obtain ⟨v, a, -, -, e, -⟩ := partial_r_power_decomposition h u
  rw [e, functional_calculus_congr (f' := fun μ => exp (ℓ μ)) fun μ e => (l (.mk0 μ (unit_eigenvalue_nonzero u e)) e).1.symm]
  exact mul_mem a (h.to_onnf_abbrev.matrix_map_subtype fun μ ν p q => (l (.mk0 μ (unit_eigenvalue_nonzero u p)) p).2 (.mk0 ν (unit_eigenvalue_nonzero u q)) q)
end almost_complex_lattice_automorphic.valuation_integrality_spectral.structure_equiv_lift
