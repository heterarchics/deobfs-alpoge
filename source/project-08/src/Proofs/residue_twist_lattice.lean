module
public import Proofs.restricted_eisenstein_series
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open UpperHalfPlane Matrix CongruenceSubgroup EisensteinSeries ModularForm Filter Complex
open scoped MatrixGroups Manifold

namespace eis_series_construction

variable {N : ℕ}

def residue_lift_set (N : ℕ) (a : Fin 2 → ZMod N) : Set (Fin 2 → ℤ) :=
  {v | (↑) ∘ v = a}

def matrix_action_mod_residue (a : Fin 2 → ZMod N) (M : Matrix (Fin 2) (Fin 2) ℤ) : Fin 2 → ZMod N :=
  a ᵥ* M.map (Int.castRingHom (ZMod N))

lemma vec_mul_preserves_lattice_membership {a : Fin 2 → ZMod N} {v : Fin 2 → ℤ} (boolean_component_weight : v ∈ residue_lift_set N a)
    (M : Matrix (Fin 2) (Fin 2) ℤ) : v ᵥ* M ∈ residue_lift_set N (matrix_action_mod_residue a M) := by
  change (↑) ∘ (v ᵥ* M) = a ᵥ* M.map (Int.castRingHom (ZMod N))
  ext i
  have hv' : (fun j => ((v j : ℤ) : ZMod N)) = a := boolean_component_weight
  have := (Int.castRingHom (ZMod N)).map_vecMul M v i
  rw [← hv']
  simpa [Function.comp_def] using this

lemma twist_mul_composition (a : Fin 2 → ZMod N) (M M' : Matrix (Fin 2) (Fin 2) ℤ) :
    matrix_action_mod_residue (matrix_action_mod_residue a M) M' = matrix_action_mod_residue a (M * M') := by
  simp only [matrix_action_mod_residue, vecMul_vecMul, Matrix.map_mul]

lemma twist_identity (a : Fin 2 → ZMod N) : matrix_action_mod_residue a 1 = a := by
  simp [matrix_action_mod_residue]

lemma twist_gamma_fixes_a (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) :
    matrix_action_mod_residue a γ = a := by
  rw [Gamma_mem] at hγ
  obtain ⟨h_val_bound_9, height_zero_one_bound, eval_sum_result, hd_one_one⟩ := hγ
  have h : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom (ZMod N)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_val_bound_9, height_zero_one_bound, eval_sum_result, hd_one_one]
  rw [matrix_action_mod_residue, h, vecMul_one]

lemma sl2_right_inverse_matrix (γ : SL(2, ℤ)) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) * ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.mul_adjugate]

lemma sl2_left_inverse_matrix (γ : SL(2, ℤ)) :
    ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [Matrix.adjugate_mul]

def lattice_equiv_of_sl2 (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    residue_lift_set N a ≃ residue_lift_set N (matrix_action_mod_residue a γ) where
  toFun v := ⟨v.1 ᵥ* γ, vec_mul_preserves_lattice_membership v.2 γ⟩
  invFun v := ⟨v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), by
      have := vec_mul_preserves_lattice_membership v.2 ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      rwa [twist_mul_composition, sl2_right_inverse_matrix, twist_identity] at this⟩
  left_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, sl2_right_inverse_matrix, vecMul_one]
  right_inv v := by
    apply Subtype.ext
    change (v.1 ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = v.1
    rw [vecMul_vecMul, sl2_left_inverse_matrix, vecMul_one]

lemma lattice_equiv_coe_vec_mul (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (v : residue_lift_set N a) :
    (lattice_equiv_of_sl2 a γ v : Fin 2 → ℤ) = v.1 ᵥ* γ := rfl

noncomputable def eis_series_sum (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) : ℂ :=
  ∑' x : residue_lift_set N a, eisSummand k x z

lemma eis_series_slash_action (a : Fin 2 → ZMod N) (k : ℤ) (γ : SL(2, ℤ)) :
    eis_series_sum a k ∣[k] γ = eis_series_sum (matrix_action_mod_residue a γ) k := by
  ext1 z
  simp_rw [SL_slash_apply, _root_.zpow_neg,
    mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero _ <| denom_ne_zero _ z),
    eis_series_sum, eisSummand_SL2_apply, tsum_mul_left, mul_comm (_ ^ k)]
  congr 1
  rw [← (lattice_equiv_of_sl2 a γ).tsum_eq (eisSummand k · z)]
  simp only [lattice_equiv_coe_vec_mul]

noncomputable def eis_series_as_slash_form (a : Fin 2 → ZMod N) (k : ℤ) : SlashInvariantForm (Gamma N) k where
  toFun := eis_series_sum a k
  slash_action_eq' A hA := by
    obtain ⟨A, (hA : A ∈ Γ(N)), rfl⟩ := hA
    simp [SpecialLinearGroup.mapGL, ← SL_slash, eis_series_slash_action, twist_gamma_fixes_a a hA]

lemma slash_form_coe_eis_series (a : Fin 2 → ZMod N) (k : ℤ) (z : ℍ) :
    eis_series_as_slash_form a k z = eis_series_sum a k z := rfl

lemma eis_series_partial_sums_converge {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformly (fun (s : Finset (residue_lift_set N a)) ↦ (∑ x ∈ s, eisSummand k x ·))
      (eis_series_sum a k ·) Filter.atTop := by
  have hk' : (2 : ℝ) < k := by norm_cast
  have primrec_rel_case_split : Summable fun x : residue_lift_set N a ↦ ‖x.val‖ ^ (-k) :=
    mod_cast (summable_one_div_norm_rpow hk').subtype (· ∈ residue_lift_set N a)
  simp only [tendstoLocallyUniformly_iff_forall_isCompact, eis_series_sum]
  intro K hK
  obtain ⟨A, B, hB, h_vertical_strip⟩ := subset_verticalStrip_of_isCompact hK
  refine (tendstoUniformlyOn_tsum (hu := primrec_rel_case_split.mul_left <| r ⟨⟨A, B⟩, hB⟩ ^ (-k : ℝ))
    (fun p z hz ↦ ?_)).mono h_vertical_strip
  simpa only [eisSummand, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
    Int.cast_neg] using summand_bound_of_mem_verticalStrip (by positivity) p hB hz

lemma eis_series_partial_sums_converge_on_upper_half_plane {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    TendstoLocallyUniformlyOn (fun (s : Finset (residue_lift_set N a)) ↦
      ↑ₕ(fun (z : ℍ) ↦ ∑ x ∈ s, eisSummand k x z)) (↑ₕ(eis_series_as_slash_form a k))
          Filter.atTop {z : ℂ | 0 < z.im} := by
  rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← Set.image_univ]
  apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
  · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
    exact eis_series_partial_sums_converge hk a
  · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
      Set.mapsTo_range_iff, Set.mem_univ, forall_const]

theorem eis_series_mdiff {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    MDiff (eis_series_as_slash_form a k) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕeis_series_as_slash_form a k) τ.1 by
    convert!
      MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (eis_series_as_slash_form a k) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  exact (eis_series_partial_sums_converge_on_upper_half_plane hk a).differentiableOn
    (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun _ _ ↦ eisSummand_extension_differentiableOn _ _) isOpen_upperHalfPlaneSet

lemma eis_series_norm_bound (a : Fin 2 → ZMod N) {k : ℤ} (hk : 3 ≤ k) (z : ℍ) :
    ‖eis_series_sum a k z‖ ≤ ∑' (x : Fin 2 → ℤ), ‖eisSummand k x z‖ :=
  le_trans (norm_tsum_le_tsum_norm ((summable_norm_eisSummand hk z).subtype _))
    (Summable.tsum_subtype_le (fun (x : Fin 2 → ℤ) ↦ ‖(eisSummand k x z)‖) _ (fun _ ↦ norm_nonneg _)
      (summable_norm_eisSummand hk z))

theorem is_bounded_at_infinity_slash [NeZero N] (a : Fin 2 → ZMod N) {k : ℤ}
    (hk : 3 ≤ k) (A : SL(2, ℤ)) : IsBoundedAtImInfty (eis_series_as_slash_form a k ∣[k] A) := by
  simp_rw [UpperHalfPlane.isBoundedAtImInfty_iff, eis_series_as_slash_form] at *
  refine ⟨∑'(x : Fin 2 → ℤ), r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k) * ‖x‖ ^ (-k), 2, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := (ModularGroup_T_zpow_mem_verticalStrip z (NeZero.pos N))
  rw [SlashInvariantForm.coe_mk, eis_series_slash_action, ← slash_form_coe_eis_series,
    ← SlashInvariantForm.T_zpow_width_invariant N k n (eis_series_as_slash_form (matrix_action_mod_residue a A) k) z]
  apply le_trans (eis_series_norm_bound (matrix_action_mod_residue a A) hk _)
  have hk' : (2 : ℝ) < k := by norm_cast
  apply (summable_norm_eisSummand hk _).tsum_le_tsum _
  · exact_mod_cast (summable_one_div_norm_rpow hk').mul_left <| r ⟨⟨N, 2⟩, Nat.ofNat_pos⟩ ^ (-k)
  · intro x
    simp_rw [eisSummand, norm_zpow]
    exact_mod_cast
      summand_bound_of_mem_verticalStrip (lt_trans two_pos hk').le x two_pos
      (verticalStrip_anti_right N hz hn)

noncomputable def modular_form_construction [NeZero N] {k : ℤ} (hk : 3 ≤ k) (a : Fin 2 → ZMod N) :
    ModularForm Γ(N) k where
  toFun := eis_series_as_slash_form a k
  slash_action_eq' := (eis_series_as_slash_form a k).slash_action_eq'
  holo' := eis_series_mdiff hk a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    exact fun γ _ ↦ is_bounded_at_infinity_slash a hk γ

end eis_series_construction

open eis_series_construction in
theorem restricted_eisenstein_is_modular_form_modular_forms_eisenstein_galois_3 : eis_series_construction := by
  intro p k _ hk a
  have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hc : (2 * (Real.pi : ℂ) * Complex.I) ^ k ≠ 0 := by
    apply pow_ne_zero
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨((2 * (Real.pi : ℂ) * Complex.I) ^ k)⁻¹ • modular_form_construction hk' a, fun τ => ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  change ∑' x : residue_lift_set p a, eisSummand k x τ = _
  rw [tsum_subtype (residue_lift_set p a) (fun v => eisSummand k v τ)]
  refine tsum_congr fun v => ?_
  by_cases boolean_component_weight : (fun i => (v i : ZMod p)) = a
  · simp [Set.indicator_of_mem (show v ∈ residue_lift_set p a from boolean_component_weight), boolean_component_weight]
  · simp [Set.indicator_of_notMem (show v ∉ residue_lift_set p a from boolean_component_weight), boolean_component_weight]

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
