import Mathlib
import Proofs.semisimple_lie_structure
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open LieAlgebra LieSubalgebra

theorem semisimple_kernel_trivial {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v boolean_component_weight
    simp only [LinearMap.mem_ker] at boolean_component_weight ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, boolean_component_weight, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v boolean_component_weight => hp' v boolean_component_weight
  have key : ∀ (m : ℕ) (v : LinearMap.ker (f ^ n)), (((f.restrict hp') ^ m) v : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, ← Module.End.mul_apply,
        ← pow_succ']
  have h0 : f.restrict hp' = 0 := by
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple _ (hf.restrict hp)
    refine ⟨n, ?_⟩
    ext v
    rw [key]
    simp
  have := congrArg (fun g : Module.End ℂ (LinearMap.ker (f ^ n)) => ((g ⟨y, hy⟩ : LinearMap.ker (f ^ n)) : V)) h0
  simpa [LinearMap.restrict_coe_apply] using this

theorem exists_cartan_subalgebra_containing_semisimple_element {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using semisimple_kernel_trivial _ hx n y hn
  obtain ⟨c, hc⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (engel ℂ x)
  have hxK : x ∈ (engel ℂ c).map (engel ℂ x).incl := by
    rw [mem_map]
    refine ⟨⟨x, self_mem_engel ℂ x⟩, (mem_engel_iff ℂ c _).mpr ⟨1, ?_⟩, rfl⟩
    apply Subtype.ext
    have h1 : ⁅x, (c : 𝔤)⁆ = 0 := hC c c.2
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, h1, neg_zero]
  refine ⟨(engel ℂ c).map (engel ℂ x).incl, ⟨?_, ?_⟩, hxK⟩
  · have e := LieSubalgebra.equivMapOfInjective (engel ℂ x).incl (engel ℂ c)
      (fun a b h => Subtype.ext h)
    exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro n hn
    rw [mem_normalizer_iff] at hn
    have h1 := hn x hxK
    rw [mem_map] at h1
    obtain ⟨z, -, hz⟩ := h1
    have cost_bound_scaled : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, cost_bound_scaled⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, cost_bound_scaled⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def exp_ad_nilpotent (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem nilpotent_end_pow_finrank_eq_zero (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance rat_module_inst : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def exp_ad_lie_equiv (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem exp_ad_lie_equiv_eq_exp_ad_series (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    exp_ad_lie_equiv e he y = exp_ad_nilpotent e y := by
  unfold exp_ad_lie_equiv
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (nilpotent_end_pow_finrank_eq_zero _ he), exp_ad_nilpotent, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def prod_exp_ad_list : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (prod_exp_ad_list w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (exp_ad_lie_equiv e (h e List.mem_cons_self))

theorem prod_exp_ad_list_eq_prod_series (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    prod_exp_ad_list w h y = (w.map exp_ad_nilpotent).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [prod_exp_ad_list, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [exp_ad_lie_equiv_eq_exp_ad_series, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem lie_equiv_maps_engel_subalgebra (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
    σ z ∈ LieSubalgebra.engel ℂ (σ y) := by
  rw [LieSubalgebra.mem_engel_iff] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have key : ∀ m (v : 𝔤), (LieAlgebra.ad ℂ 𝔤 (σ y) ^ m) (σ v) = σ ((LieAlgebra.ad ℂ 𝔤 y ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  rw [key, hn, map_zero]

theorem exp_ad_neg_eq_exp_ad_inverse (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (kernel_nonzero : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (exp_ad_lie_equiv e he).symm x = exp_ad_lie_equiv (-e) kernel_nonzero x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def cartan_subalgebra_contains_exp_ad_product : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map exp_ad_nilpotent).prod y ∈ H

def every_cartan_is_engel_of_some_element : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem cartan_subalgebra_is_abelian {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem cartan_properties_imply_main_result (hc : cartan_subalgebra_contains_exp_ad_product) (hg : every_cartan_is_engel_of_some_element) : rational_point_approximation_bound := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := exists_cartan_subalgebra_containing_semisimple_element x hx
  haveI := hK
  obtain ⟨y, y_hyp, h_vanishing_7⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (h_vanishing_7 ▸ hK)
  set σ := prod_exp_ad_list w hw
  have h_y_exists_2 : σ y ∈ H := by rw [prod_exp_ad_list_eq_prod_series]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_subalgebra_is_abelian H _ h_y_exists_2 _ hh⟩
    have h2 := lie_equiv_maps_engel_subalgebra σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, h_vanishing_7] at h2
    exact h2
  have h_uniform_zero_bound : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := cartan_subalgebra_is_abelian K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map exp_ad_nilpotent).prod x ∈ H
  rw [← prod_exp_ad_list_eq_prod_series w hw]
  exact h_uniform_zero_bound x hxK

theorem every_cartan_is_engel_proof : every_cartan_is_engel_of_some_element := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ y0_in_domain_X : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) y0_in_domain_X ≠ 0 := by
    obtain ⟨y0_in_domain_X, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨y0_in_domain_X, fun χ => hy0 χ⟩
  obtain ⟨y0_in_domain_X, hy0⟩ := hex
  refine ⟨(y0_in_domain_X : 𝔤), y0_in_domain_X.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (y0_in_domain_X : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 y0_in_domain_X = LieAlgebra.ad ℂ 𝔤 (y0_in_domain_X : 𝔤) := by
      ext v; simp
    have norm_nonneg_z : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) y0_in_domain_X := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ y0_in_domain_X := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have kernel_nonzero : χ y0_in_domain_X ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 y0_in_domain_X χ).trans
          (le_iSup₂_of_le (χ y0_in_domain_X) kernel_nonzero le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) y0_in_domain_X := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 y0_in_domain_X (0 : K → ℂ) ha
      simpa using this
    have corollary_Q : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) y0_in_domain_X := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem norm_nonneg_z ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 y0_in_domain_X) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨corollary_Q, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_subalgebra_is_abelian K _ y0_in_domain_X.2 _ hh⟩

theorem engel_to_cartan_implies_main_result (hc : cartan_subalgebra_contains_exp_ad_product) : rational_point_approximation_bound := cartan_properties_imply_main_result hc every_cartan_is_engel_proof

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def fin_basis_equiv_fun : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((fin_basis_equiv_fun.toLinearMap ∘ₗ A) ∘ₗ (fin_basis_equiv_fun (𝔤 := 𝔤)).symm.toLinearMap)

theorem matrix_rep_apply (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms A v = fin_basis_equiv_fun (A (fin_basis_equiv_fun.symm v)) := rfl

theorem matrix_rep_mul_lie_adjoint_and_bilinear_forms (A B : Module.End ℂ 𝔤) : matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (A * B) = matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms A * matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms B := by
  ext1 v; simp [matrix_rep_apply]

theorem matrix_rep_one_lie_adjoint_and_bilinear_forms : matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [matrix_rep_apply]

theorem matrix_rep_list_prod (l : List (Module.End ℂ 𝔤)) : matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms l.prod = (l.map matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms).prod := by
  induction l with
  | nil => simp [matrix_rep_one_lie_adjoint_and_bilinear_forms]
  | cons a l ih => simp [matrix_rep_mul_lie_adjoint_and_bilinear_forms, ih]

theorem matrix_rep_finset_sum_smul (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (A j) := by
  ext1 v; simp [matrix_rep_apply, map_sum, map_smul]

end Analytic

theorem exp_series_has_strict_deriv_at {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
    (A : ℕ → W) :
    HasStrictDerivAt (fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
      (A 1) 0 := by
  have h := HasStrictDerivAt.sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j c => (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
    (fun j _ => ((hasStrictDerivAt_pow j (0 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)).smul_const (A j))
  have hf : (∑ i ∈ Finset.range N, fun c : ℂ => (c ^ i * (i.factorial : ℂ)⁻¹) • A i) =
      fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j := by
    funext c; simp [Finset.sum_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | _ | j
    · simp
    · exact absurd rfl hj
    · simp
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem strict_deriv_prod_of_one_valued {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] {ι : Type*} (l : List ι) (f : ι → P → 𝔸) (f' : ι → P →L[ℂ] 𝔸) (x : P)
    (h1 : ∀ i, f i x = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun p => (l.map fun i => f i p).prod) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : 𝔸) x
  | cons i l ih =>
    have hg : (l.map fun i => f i x).prod = 1 := by
      rw [List.prod_eq_one]; intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact h1 j
    have h := (hd i).mul' ih
    rw [h1 i, hg, one_smul] at h
    have hf : (fun p => ((i :: l).map fun i => f i p).prod) =
        (f i * fun p => (l.map fun i => f i p).prod) := by
      funext p; simp
    rw [hf]
    refine h.congr_fderiv ?_
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 1
    ext1 v; simp

section section_start_8
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem exp_of_nilpotent_ad_formula (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    exp_ad_nilpotent (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold exp_ad_nilpotent
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := nilpotent_end_pow_finrank_eq_zero _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem ad_smul_nilpotent_lie_adjoint_and_bilinear_forms (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem basis_equiv_commutes_with_matrix_rep (A : Module.End ℂ 𝔤) (z : 𝔤) : fin_basis_equiv_fun (A z) = matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms A (fin_basis_equiv_fun z) := by
  rw [matrix_rep_apply, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem nilpotent_orbits_dense_near_regular [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (height_bound_with_discriminant_height_and_lattice_definitions : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    fin_basis_equiv_fun '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map exp_ad_nilpotent).prod z} ∈ nhds (fin_basis_equiv_fun h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e indicator_ratio_in_p h_ne_symm using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (indicator_ratio_in_p i)
  have commutator_in_r : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (indicator_ratio_in_p i) ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have complex_sign_to_zmod2 : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, commutator_in_r i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨indicator_ratio_in_p i, h2⟩)
    exact h_ne_symm i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨coeff_map_2, h_ih_result_6⟩ : ∃ coeff_map_2 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), coeff_map_2 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, coeff_map_2 i c = matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (exp_ad_nilpotent (c • e i)) := fun i c => by
    rw [h_ih_result_6, exp_of_nilpotent_ad_formula (e i) (hnil i) c, matrix_rep_finset_sum_smul]
  have base_case_eq_one : ∀ i, coeff_map_2 i 0 = 1 := fun i => by
    rw [h_ih_result_6]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [matrix_rep_one_lie_adjoint_and_bilinear_forms]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let good_structure_bundle : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (fin_basis_equiv_fun.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => coeff_map_2 i (p.1 i)).prod (fin_basis_equiv_fun (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have h_zero_locus_prop : ∀ p, F p ∈ fin_basis_equiv_fun '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map exp_ad_nilpotent).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map exp_ad_nilpotent).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem height_bound_with_discriminant_height_and_lattice_definitions (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact ad_smul_nilpotent_lie_adjoint_and_bilinear_forms _ (hnil i) _
    · rw [basis_equiv_commutes_with_matrix_rep, matrix_rep_list_prod, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have moller_column_decomposition : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => coeff_map_2 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := exp_series_has_strict_deriv_at (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => matrix_rep_of_endomorphism_lie_adjoint_and_bilinear_forms (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [h_ih_result_6, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have H_product_rule : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => coeff_map_2 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    strict_deriv_prod_of_one_valued l (fun i p => coeff_map_2 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => base_case_eq_one i) moller_column_decomposition
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      fin_basis_equiv_fun (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (good_structure_bundle.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => fin_basis_equiv_fun (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => fin_basis_equiv_fun h0 + (good_structure_bundle.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((good_structure_bundle.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := H_product_rule.clm_apply hu
  have hc0 : ∀ i, coeff_map_2 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => base_case_eq_one i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    good_structure_bundle.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (fin_basis_equiv_fun ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have h_g_formula : ∀ t s, G' (t, s) = good_structure_bundle s + ∑ k, t k • fin_basis_equiv_fun ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => coeff_map_2 i (p.1 i)).prod) 0).comp
      (good_structure_bundle.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (fin_basis_equiv_fun (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [h_g_formula]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matrix_rep_apply, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have zmod_two_2 := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, fin_basis_equiv_fun z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = fin_basis_equiv_fun z
      rw [h_g_formula]; simp [good_structure_bundle]⟩
  have hE : ∀ i, fin_basis_equiv_fun (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions⟩))⁻¹, 0) = fin_basis_equiv_fun (e i)
    rw [h_g_formula]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, commutator_in_r i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (complex_sign_to_zmod2 i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := fin_basis_equiv_fun.surjective v
    let polynomially_bounded_polynomial_bounded_homomorphism : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (fin_basis_equiv_fun : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ polynomially_bounded_polynomial_bounded_homomorphism from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ polynomially_bounded_polynomial_bounded_homomorphism := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have k_nonneg : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← k_nonneg]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, indicator_ratio_in_p i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => h_ne_symm i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show fin_basis_equiv_fun x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ polynomially_bounded_polynomial_bounded_homomorphism := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have is_unit_preserved_under_ring_map := zmod_two_2.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => coeff_map_2 i (p.1 i)).prod (fin_basis_equiv_fun (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [is_unit_preserved_under_ring_map] at hmem
  have h_val_ideal : (l.map fun i => coeff_map_2 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (fin_basis_equiv_fun (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = fin_basis_equiv_fun h0 := by
    simp [base_case_eq_one]
  rw [h_val_ideal] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact h_zero_locus_prop p
end section_start_8

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem exp_list_append_decompose (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : prod_exp_ad_list (w₁ ++ w₂) h x = prod_exp_ad_list w₁ (fun e he => h e (List.mem_append_left _ he))
      (prod_exp_ad_list w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [prod_exp_ad_list_eq_prod_series, prod_exp_ad_list_eq_prod_series, prod_exp_ad_list_eq_prod_series, List.map_append, List.prod_append,
    Module.End.mul_apply]

def is_lie_group_inner_automorphism (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = prod_exp_ad_list w h x

theorem is_lie_group_inner_automorphism_congruent {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : is_lie_group_inner_automorphism σ) (h : ∀ x, τ x = σ x) : is_lie_group_inner_automorphism τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem is_lie_group_inner_automorphism_trans {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : is_lie_group_inner_automorphism σ) (hτ : is_lie_group_inner_automorphism τ) : is_lie_group_inner_automorphism (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [exp_list_append_decompose, LieEquiv.trans_apply, e₁, e₂]

theorem nilpotent_ad_implies_inner_automorphism (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    is_lie_group_inner_automorphism (prod_exp_ad_list w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have kernel_nonzero : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : is_lie_group_inner_automorphism (exp_ad_lie_equiv e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact kernel_nonzero, fun x => by
        rw [exp_ad_neg_eq_exp_ad_inverse e he kernel_nonzero]; rfl⟩
    exact is_lie_group_inner_automorphism_congruent (is_lie_group_inner_automorphism_trans h1 (ih _)) fun x => rfl

theorem inner_automorphism_symm {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : is_lie_group_inner_automorphism σ) : is_lie_group_inner_automorphism σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = prod_exp_ad_list w h := LieEquiv.ext e
  subst this
  exact nilpotent_ad_implies_inner_automorphism w h

def orbit_under_inner_autos (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, is_lie_group_inner_automorphism σ ∧ σ v ∈ L}

theorem cartan_subalgebra_engel_characterization [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (boolean_component_weight : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have h_measure_bound_4 : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_subalgebra_is_abelian L _ boolean_component_weight _ hh⟩
    have h2 := lie_equiv_maps_engel_subalgebra σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact cartan_subalgebra_is_abelian (LieSubalgebra.engel ℂ v) _ hx _ (h_measure_bound_4 h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := h_measure_bound_4 _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem regular_element_engel_is_cartan (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set root_system_parameters : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot root_system_parameters from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) root_system_parameters le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem orbit_image_dense_near_cartan [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (boolean_component_weight : v ∈ orbit_under_inner_autos L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    fin_basis_equiv_fun '' orbit_under_inner_autos L ∈ nhds (fin_basis_equiv_fun v) := by
  obtain ⟨σ, hσ, h_supported_2⟩ := boolean_component_weight
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := lie_equiv_maps_engel_subalgebra σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (cartan_subalgebra_engel_characterization L σ v h_supported_2 hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_subalgebra_is_abelian L _ h_supported_2 _ hx⟩
  have h0 := nilpotent_orbits_dense_near_regular L (σ v) h_supported_2 hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map exp_ad_nilpotent).prod z} ⊆ orbit_under_inner_autos L := by
    rintro _ ⟨w, hw, z, z_not_in_lattice, rfl⟩
    refine ⟨(prod_exp_ad_list w hw).symm, nilpotent_ad_implies_inner_automorphism w hw, ?_⟩
    rw [← prod_exp_ad_list_eq_prod_series w hw, LieEquiv.symm_apply_apply]; exact z_not_in_lattice
  have h1 : fin_basis_equiv_fun '' orbit_under_inner_autos L ∈ nhds (fin_basis_equiv_fun (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((fin_basis_equiv_fun.symm.trans σ.symm.toLinearEquiv).trans fin_basis_equiv_fun).toContinuousLinearEquiv
  have hT : ∀ u, T (fin_basis_equiv_fun u) = fin_basis_equiv_fun (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (fin_basis_equiv_fun '' orbit_under_inner_autos L) ∈ nhds (T (fin_basis_equiv_fun (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, h_bool_weight⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, is_lie_group_inner_automorphism_trans hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact h_bool_weight

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem regular_iff_top_coeff_nonzero (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem charpoly_coeff_polynomial_in_tau (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
    q.eval τ = (LieAlgebra.ad ℂ 𝔤 (τ • d + a)).charpoly.coeff k := by
  classical
  let b := Module.finBasis ℂ 𝔤
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 a)
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 d)
  let MX : Matrix (Fin (Module.finrank ℂ 𝔤)) (Fin (Module.finrank ℂ 𝔤)) (Polynomial ℂ) :=
    A.map (Polynomial.C (R := ℂ)) + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C (R := ℂ))
  refine ⟨MX.charpoly.coeff k, fun τ => ?_⟩
  have h1 : MX.map (Polynomial.evalRingHom τ) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) := by
    rw [map_add, map_smul, map_add (LinearMap.toMatrix b b), map_smul]
    ext i j
    simp [MX, A, D]
    ring
  rw [← LinearMap.charpoly_toMatrix (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) b, ← h1, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

theorem regular_elements_dense_in_line (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (fin_basis_equiv_fun a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ fin_basis_equiv_fun (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, h_approx_3⟩ := charpoly_coeff_polynomial_in_tau a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have integral_valued_implies_bounded_denominator : q.eval 1 ≠ 0 := by
    rw [h_approx_3, one_smul, sub_add_cancel]; exact (regular_iff_top_coeff_nonzero b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at integral_valued_implies_bounded_denominator; simp at integral_valued_implies_bounded_denominator
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => fin_basis_equiv_fun a + τ • (fin_basis_equiv_fun b - fin_basis_equiv_fun a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, fin_basis_equiv_fun a + τ • (fin_basis_equiv_fun b - fin_basis_equiv_fun a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, tau_n_le_inv_j, imag_part_lower_bound_2, g_nonzero_tau⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [regular_iff_top_coeff_nonzero, ← h_approx_3]
    intro h; exact imag_part_lower_bound_2 ⟨h, g_nonzero_tau⟩
  · have : fin_basis_equiv_fun (τ • (b - a) + a) = fin_basis_equiv_fun a + τ • (fin_basis_equiv_fun b - fin_basis_equiv_fun a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact tau_n_le_inv_j

theorem regular_element_in_inner_aut_orbit_of_cartan [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ orbit_under_inner_autos H := by
  have hrefl : is_lie_group_inner_automorphism (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (fin_basis_equiv_fun (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ orbit_under_inner_autos H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (fin_basis_equiv_fun v), ∀ v', fin_basis_equiv_fun v' = p' → v' ∈ orbit_under_inner_autos H := by
    intro v boolean_component_weight hr
    refine Filter.mem_of_superset (orbit_image_dense_near_cartan H v boolean_component_weight (regular_element_engel_is_cartan v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ orbit_under_inner_autos H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (fin_basis_equiv_fun v), ∀ v', fin_basis_equiv_fun v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ orbit_under_inner_autos H := by
    intro v boolean_component_weight hr
    haveI hL := regular_element_engel_is_cartan v hr
    refine Filter.mem_of_superset (orbit_image_dense_near_cartan (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, h_supported_2⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, h_psi_eq_2⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := regular_element_engel_is_cartan v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (cartan_subalgebra_engel_characterization (LieSubalgebra.engel ℂ v) σ v' h_supported_2 hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (cartan_subalgebra_engel_characterization H ψ v' h_psi_eq_2 hc' _).mp h1
    exact boolean_component_weight ⟨σ.symm.trans ψ, is_lie_group_inner_automorphism_trans (inner_automorphism_symm hσ) hψ, h2⟩
  obtain ⟨h0, height_bound_with_discriminant_height_and_lattice_definitions, hreg⟩ := every_cartan_is_engel_proof 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨h_intro_56, hr1, hm1⟩ := regular_elements_dense_in_line h0 u hu _ (orbit_image_dense_near_cartan H h0 ⟨LieEquiv.refl, hrefl, height_bound_with_discriminant_height_and_lattice_definitions⟩ hc0)
  set h1 := h_intro_56 • (u - h0) + h0
  have norm_le_one_2 : h1 ∈ orbit_under_inner_autos H := by obtain ⟨v, boolean_component_weight, h_index_prop⟩ := hm1; rw [← hinj h_index_prop]; exact boolean_component_weight
  by_contra hnot
  obtain ⟨q, h_approx_3⟩ := charpoly_coeff_polynomial_in_tau h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have integral_valued_implies_bounded_denominator : q.eval 1 ≠ 0 := by
    rw [h_approx_3, one_smul, sub_add_cancel]; exact (regular_iff_top_coeff_nonzero u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at integral_valued_implies_bounded_denominator; simp at integral_valued_implies_bounded_denominator
  have h_is_regular : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [regular_iff_top_coeff_nonzero, ← h_approx_3]; exact h
  have hℓ : ∀ τ : ℂ, fin_basis_equiv_fun (τ • (u - h1) + h1) = fin_basis_equiv_fun h1 + τ • (fin_basis_equiv_fun u - fin_basis_equiv_fun h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', fin_basis_equiv_fun v' = p' → v' ∈ orbit_under_inner_autos H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', fin_basis_equiv_fun v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ orbit_under_inner_autos H}
  have h_comap_over : IsOpen ((fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have h_extra_hypothesis_2 : IsOpen ((fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases boolean_component_weight : τ • (u - h1) + h1 ∈ orbit_under_inner_autos H
    · exact Or.inl (hA1 _ boolean_component_weight (h_is_regular τ hτ))
    · exact Or.inr (hA2 _ boolean_component_weight (h_is_regular τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have zero_in_ball_2 : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, h_approx_3, zero_smul, zero_add] at h
      exact ((regular_iff_top_coeff_nonzero h1).mp hr1) h
    refine ⟨0, zero_in_ball_2, ?_⟩
    show (fin_basis_equiv_fun ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ norm_le_one_2 hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => fin_basis_equiv_fun (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => integral_valued_implies_bounded_denominator h, ?_⟩
    show (fin_basis_equiv_fun ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ h_comap_over h_extra_hypothesis_2 hcover hne1 hne2
  have hr := h_is_regular τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem main_result_29 : cartan_subalgebra_contains_exp_ad_product := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : is_lie_group_inner_automorphism (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := orbit_image_dense_near_cartan (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := regular_elements_dense_in_line y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, h_supported_2⟩, h_index_prop⟩ := hm
  have boolean_component_weight : v = τ • (b - y) + y := fin_basis_equiv_fun.injective h_index_prop
  subst boolean_component_weight
  obtain ⟨ψ, hψ, h_psi_eq_2⟩ := regular_element_in_inner_aut_orbit_of_cartan H _ hr
  have hc' := regular_element_engel_is_cartan _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (cartan_subalgebra_engel_characterization (LieSubalgebra.engel ℂ y) σ _ h_supported_2 hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (cartan_subalgebra_engel_characterization H ψ _ h_psi_eq_2 hc' _).mp h1
  obtain ⟨w, hw, h_eval_eq_16⟩ := is_lie_group_inner_automorphism_trans (inner_automorphism_symm hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← prod_exp_ad_list_eq_prod_series w hw, ← h_eval_eq_16]
  exact h2

theorem supplementary_result : rational_point_approximation_bound := engel_to_cartan_implies_main_result main_result_29

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
