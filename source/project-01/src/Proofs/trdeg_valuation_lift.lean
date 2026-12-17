module
public import Proofs.subalgebra_instances
public import Proofs.derivation_frame_quotient
public import Proofs.fraction_ring_integral_closure
public import Proofs.etale_derivations_smooth
public import Proofs.valuation_ball_rank
public import Proofs.localization_subalgebra_inclusion

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra TensorProduct

variable {g M : ℕ}

theorem trdeg_localization_away_eq {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] {a : A} (ha : a ≠ 0) :
    Algebra.trdeg ℚ (Localization.Away a) = Algebra.trdeg ℚ A := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors ha
  have := (faithfulSMul_iff_algebraMap_injective A (Localization.Away a)).2 (IsLocalization.injective _ hle)
  have : FaithfulSMul ℚ A := (faithfulSMul_iff_algebraMap_injective ℚ A).2 (algebraMap ℚ A).injective
  have := IsLocalization.isAlgebraic (Localization.Away a) (Submonoid.powers a)
  have : IsDomain (Localization.Away a) := IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away a) hle
  have h0 : Algebra.trdeg A (Localization.Away a) = 0 := trdeg_eq_zero
  rw [← trdeg_add_eq ℚ A (A := Localization.Away a), h0, add_zero]

theorem frame_update_vanishes {M : ℕ} (f : Frame g M) {i j : extended_domain_as_option g} (hij : i ≠ j) :
    residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i (theta_series_with_characteristic M (f j))) = 0 := by
  rw [residue_integral_transform, smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, Matrix.det_zero_of_row_eq hij]
  · simp
  · funext t
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hij.symm]

theorem derivation_preserves_subring {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    {h : localized_ring_gaussian_theta_transformations g} (hh : h ∈ generated_subalgebra_closure g M)
    (hB : ∀ x : complex_extension_type g, x ∈ (algebraMap B (complex_extension_type g)).range ↔
      ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M ∧ x * alg_hom_to_extension g h ^ m = alg_hom_to_extension g F)
    (f : Frame g M) (i : extended_domain_as_option g) (E : Derivation ℂ (complex_extension_type g) (complex_extension_type g))
    (hE : ∀ F : localized_ring_gaussian_theta_transformations g, E (alg_hom_to_extension g F) =
      alg_hom_to_extension g (residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i F)))
    {x : complex_extension_type g} (hx : x ∈ (algebraMap B (complex_extension_type g)).range) :
    E x ∈ (algebraMap B (complex_extension_type g)).range := by
  obtain ⟨m, F, hF, hxF⟩ := (hB x).1 hx
  set J : localized_ring_gaussian_theta_transformations g → localized_ring_gaussian_theta_transformations g := fun G => residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i G)
  have h1 := congrArg E hxF
  rw [Derivation.leibniz, Derivation.leibniz_pow, hE, hE, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul] at h1
  refine (hB _).2 ⟨m + m, J F * h ^ m - (m : localized_ring_gaussian_theta_transformations g) * F * h ^ (m - 1) * J h, ?_, ?_⟩
  · exact sub_mem (mul_mem (update_preserves_lattice hF f i) (pow_mem hh m))
      (mul_mem (mul_mem (mul_mem (Subalgebra.natCast_mem _ m) hF) (pow_mem hh _))
        (update_preserves_lattice hh f i))
  · rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hxF]
    linear_combination alg_hom_to_extension g h ^ m * h1

theorem trdeg_bound_via_denominator {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] [Algebra ℚ B]
    (hinj : Function.Injective (algebraMap B (complex_extension_type g))) {h : localized_ring_gaussian_theta_transformations g} (hh : h ∈ generated_subalgebra_closure g M)
    (hh₀ : h ≠ 0) (hB : ∀ b : B, ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M ∧
      algebraMap B (complex_extension_type g) b * alg_hom_to_extension g h ^ m = alg_hom_to_extension g F) :
    Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ (generated_subalgebra_closure g M) := by
  let h' : generated_subalgebra_closure g M := ⟨h, hh⟩
  have hh' : h' ≠ 0 := fun e => hh₀ (congrArg Subtype.val e)
  let φ : generated_subalgebra_closure g M →+* complex_extension_type g := (alg_hom_to_extension g).toRingHom.comp (generated_subalgebra_closure g M).val.toRingHom
  have hφ : Function.Injective φ := alg_hom_to_extension_injective.comp Subtype.val_injective
  have h_phi_nonzero : φ h' ≠ 0 := (map_ne_zero_iff φ hφ).2 hh'
  have hunit : ∀ s : Submonoid.powers h', IsUnit (φ s) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow φ h' n).symm ▸ (h_phi_nonzero.isUnit.pow n)
  let L := Localization.Away h'
  let ψ : L →+* complex_extension_type g := IsLocalization.lift (M := Submonoid.powers h') hunit
  have hle : Submonoid.powers h' ≤ nonZeroDivisors (generated_subalgebra_closure g M) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hh'
  have hL : Function.Injective (algebraMap (generated_subalgebra_closure g M) L) := IsLocalization.injective L hle
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff hunit).2 fun x y =>
    ⟨fun e => congrArg φ (hL e), fun e => congrArg _ (hφ e)⟩
  let psi_cast_compat : L →ₐ[ℚ] complex_extension_type g := ψ.toRatAlgHom
  have hmem : ∀ b : B, (algebraMap B (complex_extension_type g)).toRatAlgHom b ∈ psi_cast_compat.range := by
    intro b
    obtain ⟨m, F, hF, hbF⟩ := hB b
    let s : Submonoid.powers h' := ⟨h' ^ m, m, rfl⟩
    refine ⟨IsLocalization.mk' L (⟨F, hF⟩ : generated_subalgebra_closure g M) s, ?_⟩
    have hs := congrArg ψ (IsLocalization.mk'_spec L (⟨F, hF⟩ : generated_subalgebra_closure g M) s)
    rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hs
    have house_pow_le_pow_house : φ (s : generated_subalgebra_closure g M) = φ h' ^ m := map_pow φ h' m
    rw [house_pow_le_pow_house] at hs
    refine mul_right_cancel₀ (pow_ne_zero m h_phi_nonzero) ?_
    exact hs.trans hbF.symm
  calc Algebra.trdeg ℚ B ≤ Algebra.trdeg ℚ psi_cast_compat.range :=
        trdeg_le_of_injective (((algebraMap B (complex_extension_type g)).toRatAlgHom).codRestrict _ hmem)
          fun a b e => hinj (congrArg Subtype.val e)
    _ = Algebra.trdeg ℚ L := (AlgEquiv.ofInjective psi_cast_compat hψ).trdeg_eq.symm
    _ = Algebra.trdeg ℚ (generated_subalgebra_closure g M) := trdeg_localization_away_eq hh'

theorem valuation_mul_nat_le {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) : adjoin_inverse_eval K h ≤ adjoin_inverse_eval K ((N : R) * h) := by
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  have e : (algebraMap R K h)⁻¹ = algebraMap R K (N : R) * (algebraMap R K ((N : R) * h))⁻¹ := by
    rw [map_mul, map_natCast, mul_inv, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  rw [SetLike.mem_coe, e]
  exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)

theorem valuation_mul_nat_exists_power {R K : Type} [CommRing R] [Field K] [Algebra R K] (h : R) {N : ℕ}
    (hN : (N : K) ≠ 0) {t : K} (ht : t ∈ adjoin_inverse_eval K ((N : R) * h)) : ∃ k : ℕ, t * (N : K) ^ k ∈ adjoin_inverse_eval K h := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    refine ⟨1, ?_⟩
    have e : x * (N : K) ^ 1 = (algebraMap R K h)⁻¹ := by
      rw [hx, pow_one, map_mul, map_natCast, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
    rw [e]
    exact Algebra.subset_adjoin rfl
  | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : (x + z) * (N : K) ^ (k + l) = x * (N : K) ^ k * (N : K) ^ l + z * (N : K) ^ l * (N : K) ^ k := by
      ring
    have mem_adjoin_inverse_eval : (N : K) ∈ adjoin_inverse_eval K h := by
      rw [← map_natCast (algebraMap R K)]
      exact Subalgebra.algebraMap_mem _ _
    rw [e]
    exact add_mem (mul_mem hk (pow_mem mem_adjoin_inverse_eval l)) (mul_mem hl (pow_mem mem_adjoin_inverse_eval k))
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hz
    refine ⟨k + l, ?_⟩
    have e : x * z * (N : K) ^ (k + l) = x * (N : K) ^ k * (z * (N : K) ^ l) := by ring
    rw [e]
    exact mul_mem hk hl

theorem of_algebra_map_eq (F : localized_ring_gaussian_theta_transformations g) :
    fraction_ring_lift_to_target g (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F) = alg_hom_to_extension g F :=
  IsFractionRing.lift_algebraMap _ _

theorem linear_combination_gaussian_theta_transformations {κ : Type} [Fintype κ] (n : κ → ℤ) (F : κ → localized_ring_gaussian_theta_transformations g) :
    fraction_ring_lift_to_target g (∑ i, (n i : fraction_ring_of_integral_domain g) * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F i)) =
      alg_hom_to_extension g (∑ i, (n i : localized_ring_gaussian_theta_transformations g) * F i) := by
  have e : (∑ i, (n i : fraction_ring_of_integral_domain g) * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F i)) =
      algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) (∑ i, (n i : localized_ring_gaussian_theta_transformations g) * F i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_intCast]
    rfl
  exact (congrArg (fraction_ring_lift_to_target g) e).trans (IsFractionRing.lift_algebraMap _ _)

theorem algebra_map_nat_mul_eq_smul (c : ℕ) (F : localized_ring_gaussian_theta_transformations g) :
    fraction_ring_lift_to_target g ((c : fraction_ring_of_integral_domain g) * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F) = c * alg_hom_to_extension g F := by
  have e : (c : fraction_ring_of_integral_domain g) * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) F =
      algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) ((c : localized_ring_gaussian_theta_transformations g) * F) := by
    rw [map_mul, map_natCast]
    rfl
  exact (congrArg (fraction_ring_lift_to_target g) e).trans ((IsFractionRing.lift_algebraMap _ _).trans (by simp))

theorem ConeData.finite_type_of_component (T : ConeData g M) (N : ℕ) (k : Fin T.r) :
    Algebra.FiniteType ℤ (T.localization_away_type N k) := by
  have : Algebra.FiniteType ℤ T.cone.quotient_ring_2 := inferInstance
  have : Algebra.FiniteType T.cone.quotient_ring_2 (T.localization_away_type N k) := by
    unfold ConeData.localization_away_type adjoin_inverse_eval
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  exact Algebra.FiniteType.trans (S := T.cone.quotient_ring_2) inferInstance inferInstance

theorem lifting_data_structure_gaussian_theta_transformations.deriv_condition_implies_approximation {c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] [Algebra ℚ B]
    [Algebra.FiniteType ℚ B] (hM : 0 < M) (h2 : 2 ∣ M) (ht : transcendence_degree_bound_gaussian_theta_transformations_4 g M) (T : lifting_data_structure_gaussian_theta_transformations g M c B)
    {h : localized_ring_gaussian_theta_transformations g} (hh : h ∈ generated_subalgebra_closure g M) (hh₀ : h ≠ 0)
    (hB : ∀ x : complex_extension_type g, x ∈ (algebraMap B (complex_extension_type g)).range ↔
      ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M ∧ x * alg_hom_to_extension g h ^ m = alg_hom_to_extension g F)
    (W : Frame g M → B) (hW : ∀ f, algebraMap B (complex_extension_type g) (W f) = alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f))
    (h_deformation : Ideal.span (Set.range W) = ⊤) (P : structure_data_graded_localization_algebra B (derivation_rank_kernel_structure g M) g (algebra_map_coefficient M))
    (hP : ∀ j f, P.deriv j f = derivation_for_index j f) :
    smooth_at_all_points B (algebra_map_coefficient (g := g) M) ∧ ∀ a, P.kaehler_condition a := by
  have hBK : Function.Injective (algebraMap B (complex_extension_type g)) := T.injective
  have : FaithfulSMul B (complex_extension_type g) := (faithfulSMul_iff_algebraMap_injective _ _).2 hBK
  have hW' : ∀ f : Frame g M, alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) ∈ (algebraMap B (complex_extension_type g)).range :=
    fun f => ⟨W f, hW f⟩
  have h_teichmuller_zero : Algebra.trdeg ℚ B ≤ Fintype.card (extended_domain_as_option g) :=
    (trdeg_bound_via_denominator hBK hh hh₀ fun b => (hB _).1 ⟨b, rfl⟩).trans ht
  have htc : ∀ a, Algebra.trdeg B (fin2_decompose B (algebra_map_coefficient (g := g) M) a) ≤ g := fun a =>
    trdeg_bound_from_rank_growth (C := (M ^ 2) ^ g) (algebra_map_coefficient_nonzero M) (fun m hm => by
      have := T.filtration_module_rank_bound hM h2 hm
      rwa [mul_pow, mul_comm] at this) a
  have H : ∀ a, Algebra.Smooth B (fin2_decompose B (algebra_map_coefficient (g := g) M) a) ∧ P.kaehler_condition a := by
    intro a
    choose E hEF h_special_derivation using fun (l : Frame g M) (i : extended_domain_as_option g) => T.existence_of_special_derivation_gaussian_theta_transformations hM h2 hW' l i a
    refine P.x_is_smooth (algebra_map_coefficient_nonzero M) a (fun l s => T.null (l s)) W h_deformation
      (fun l i => (E l i).restrictScalars ℚ) ?_ ?_ (fun l i b => h_special_derivation l i b) h_teichmuller_zero (htc a)
    · intro l i j
      simp only [Derivation.coe_restrictScalars, T.lift_compat_3, hEF]
      split_ifs with hij
      · subst hij
        rw [Function.update_eq_self, hW]
        rfl
      · rw [frame_update_vanishes l hij, map_zero]
    · intro l i b
      exact derivation_preserves_subring hh hB l i (E l i) (hEF l i) ⟨b, rfl⟩
  exact ⟨fun a => (H a).1, fun a => (H a).2⟩

theorem independence_preserved_under_scaling {R K ι : Type} [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
    [Algebra R K] [Finite ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    (hs : smooth_at_all_points (annihilated_subgroup (adjoin_inverse_eval K h) K) y) :
    ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ N : ℕ, 0 < N → N₁ ∣ N → smooth_at_all_points (adjoin_inverse_eval K ((N : R) * h)) y := by
  classical
  have := Fintype.ofFinite ι
  have := (faithfulSMul_iff_algebraMap_injective (adjoin_inverse_eval K h) K).2 fun a b e => Subtype.ext e
  have : Algebra.FiniteType R (adjoin_inverse_eval K h) := by
    unfold adjoin_inverse_eval
    exact Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
  have : IsNoetherianRing (adjoin_inverse_eval K h) := Algebra.FiniteType.isNoetherianRing R _
  have : IsScalarTower (adjoin_inverse_eval K h) (annihilated_subgroup (adjoin_inverse_eval K h) K) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose a ha H using fun c => smooth_localization_stability (B := adjoin_inverse_eval K h) (B' := annihilated_subgroup (adjoin_inverse_eval K h) K)
    (Algebra.algebraMapSubmonoid (adjoin_inverse_eval K h) (nonZeroDivisors ℤ)) y c (hs c)
  choose n hn hna using ha
  refine ⟨∏ c, (n c).natAbs, Finset.prod_pos fun c _ => Int.natAbs_pos.2 (nonZeroDivisors.ne_zero (hn c)), ?_⟩
  intro N hN hdvd c
  have hh' : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).2 hh
  have noetherian_factorization : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hle := valuation_mul_nat_le (K := K) h noetherian_factorization
  let _ : Algebra (adjoin_inverse_eval K h) (adjoin_inverse_eval K ((N : R) * h)) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin_inverse_eval K h) (adjoin_inverse_eval K ((N : R) * h)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcoe : ∀ b : adjoin_inverse_eval K h, ((algebraMap (adjoin_inverse_eval K h) (adjoin_inverse_eval K ((N : R) * h)) b : adjoin_inverse_eval K ((N : R) * h)) : K) = b :=
    fun _ => rfl
  have h_nu_in_lattice : IsUnit (N : adjoin_inverse_eval K ((N : R) * h)) := by
    have hmem : algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹ ∈ adjoin_inverse_eval K ((N : R) * h) :=
      mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change (N : K) * (algebraMap R K h * (algebraMap R K ((N : R) * h))⁻¹) = 1
    rw [map_mul, map_natCast]
    field_simp
  have : IsLocalization (Submonoid.powers (N : adjoin_inverse_eval K h)) (adjoin_inverse_eval K ((N : R) * h)) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨_, k, rfl⟩
      rw [map_pow, map_natCast]
      exact h_nu_in_lattice.pow k
    · intro z
      obtain ⟨k, hk⟩ := valuation_mul_nat_exists_power h noetherian_factorization z.2
      refine ⟨(⟨_, hk⟩, ⟨(N : adjoin_inverse_eval K h) ^ k, k, rfl⟩), Subtype.ext ?_⟩
      change (z : K) * ((algebraMap (adjoin_inverse_eval K h) (adjoin_inverse_eval K ((N : R) * h)) ((N : adjoin_inverse_eval K h) ^ k) : adjoin_inverse_eval K ((N : R) * h)) : K) = _
      rw [hcoe]
      rfl
    · intro x z e
      exact ⟨1, by rw [(Subalgebra.inclusion_injective hle) e]⟩
  refine H c (Submonoid.powers (N : adjoin_inverse_eval K h)) (adjoin_inverse_eval K ((N : R) * h)) ?_
  rw [← hna c, eq_intCast, map_intCast]
  obtain ⟨k, hk⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2
    ((Finset.dvd_prod_of_mem (fun c => (n c).natAbs) (Finset.mem_univ c)).trans hdvd))
  have e : (N : adjoin_inverse_eval K ((N : R) * h)) = (n c : adjoin_inverse_eval K ((N : R) * h)) * (k : adjoin_inverse_eval K ((N : R) * h)) := by
    have := congrArg (fun z : ℤ => (z : adjoin_inverse_eval K ((N : R) * h))) hk
    push_cast at this
    exact this
  exact isUnit_of_mul_isUnit_left (e ▸ h_nu_in_lattice)

namespace ConeData

variable (T : ConeData g M)

theorem tower_deriv_implies_approximation (hM : 0 < M) (h2 : 2 ∣ M) (ht : transcendence_degree_bound_gaussian_theta_transformations_4 g M) {N : ℕ} (hN : 0 < N)
    (h : 2 * T.N₀ ∣ N) (k : Fin T.r)
    (P : structure_data_graded_localization_algebra (T.localized_ring_over_scaled_generator N k) (derivation_rank_kernel_structure g M) g (algebra_map_coefficient M))
    (hP : ∀ j f, P.deriv j f = derivation_for_index j f) :
    smooth_at_all_points (T.localized_ring_over_scaled_generator N k) (algebra_map_coefficient (g := g) M) ∧ ∀ a, P.kaehler_condition a := by
  obtain ⟨algebraically_closed_height_comparison⟩ := T.nonempty_quadratic_module hN h k
  obtain ⟨n, -, hn⟩ := T.height_function k
  set h₀ : localized_ring_gaussian_theta_transformations g := ∑ σ, (n σ : localized_ring_gaussian_theta_transformations g) * (product_over_parity_maps M σ).1 with h_def_8
  have hρ : fraction_ring_lift_to_target g (T.ρ (T.ch k)) = alg_hom_to_extension g h₀ := by
    rw [hn, h_def_8]
    exact linear_combination_gaussian_theta_transformations n fun σ => (product_over_parity_maps M σ).1
  have hh : h₀ ∈ generated_subalgebra_closure g M :=
    sum_mem fun σ _ => mul_mem (intCast_mem _ _) (product_over_parity_maps M σ).2
  have hh₀ : h₀ ≠ 0 := by
    intro h0
    have h1 : T.ρ (T.ch k) = 0 := (fraction_ring_lift_to_target g).injective (by rw [hρ, h0, map_zero]; exact (map_zero (fraction_ring_lift_to_target g)).symm)
    apply T.scaled_generator_nonzero hN k
    rw [ConeData.mk_n_pair, Ideal.Quotient.eq_zero_iff_mem, ← T.ker_eq_i, RingHom.mem_ker, map_mul, h1, mul_zero]
  have hB : ∀ x : complex_extension_type g, x ∈ (algebraMap (T.localized_ring_over_scaled_generator N k) (complex_extension_type g)).range ↔
      ∃ (m : ℕ) (F : localized_ring_gaussian_theta_transformations g), F ∈ generated_subalgebra_closure g M ∧ x * alg_hom_to_extension g h₀ ^ m = alg_hom_to_extension g F := by
    intro x
    rw [← hρ, ← T.membership_in_quadratic_module_iff hN k]
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have hc : (T.c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 T.quadratic_constant_positive.ne'
  let W : Frame g M → T.localized_ring_over_scaled_generator N k := fun f => algebraMap ℚ (T.localized_ring_over_scaled_generator N k) (T.c : ℚ)⁻¹ *
    algebraMap (T.localization_away_type N k) (T.localized_ring_over_scaled_generator N k)
      (algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k) (T.cone.int_to_zmod_map (T.cone.W (T.phi_equiv_frame.symm f))))
  have hW : ∀ f, algebraMap (T.localized_ring_over_scaled_generator N k) (complex_extension_type g) (W f) = alg_hom_to_extension g (frame_polynomial_gaussian_theta_transformations M f) := by
    intro f
    have e : algebraMap (T.localized_ring_over_scaled_generator N k) (complex_extension_type g) (W f) = algebraMap ℚ (complex_extension_type g) (T.c : ℚ)⁻¹ *
        algebraMap T.cone.quotient_ring_2 (complex_extension_type g) (T.cone.int_to_zmod_map (T.cone.W (T.phi_equiv_frame.symm f))) := by
      rw [map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h_alg_map_in_e : (T.c : complex_extension_type g) ≠ 0 := Nat.cast_ne_zero.2 T.quadratic_constant_positive.ne'
    rw [e, T.alg_map_poly_eq_eval, T.cone_image_eq, Equiv.apply_symm_apply, algebra_map_nat_mul_eq_smul, map_inv₀, map_natCast,
      ← mul_assoc, inv_mul_cancel₀ h_alg_map_in_e, one_mul]
  have h_deformation : Ideal.span (Set.range W) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap (T.localization_away_type N k) (T.localized_ring_over_scaled_generator N k)))
      (T.ideal_span_is_top_cone_fibration_approximation hN ((dvd_mul_left T.N₀ 2).trans h) k)
    rw [Ideal.map_span, Ideal.map_top] at h1
    rw [eq_top_iff, ← h1, Ideal.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    have e : algebraMap (T.localization_away_type N k) (T.localized_ring_over_scaled_generator N k)
        (algebraMap T.cone.quotient_ring_2 (T.localization_away_type N k) (T.cone.int_to_zmod_map (T.cone.W φ))) =
        algebraMap ℚ (T.localized_ring_over_scaled_generator N k) (T.c : ℚ) * W (T.phi_equiv_frame φ) := by
      simp only [W, Equiv.symm_apply_apply, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have := T.finite_type_of_component N k
  exact algebraically_closed_height_comparison.deriv_condition_implies_approximation hM h2 ht hh hh₀ hB W hW h_deformation P hP

theorem exists_tower_level_with_approximation (hM : 0 < M) (h2 : 2 ∣ M) (ht : transcendence_degree_bound_gaussian_theta_transformations_4 g M) :
    ∃ N : ℕ, 0 < N ∧ 2 * T.N₀ ∣ N ∧ ∀ k : Fin T.r, smooth_at_all_points (T.localization_away_type N k) (algebra_map_coefficient (g := g) M) := by
  have hN₀ : 0 < 2 * T.N₀ := Nat.mul_pos two_pos T.cone_pos
  have hR : ∀ k, smooth_at_all_points (T.localized_ring_over_scaled_generator (2 * T.N₀) k) (algebra_map_coefficient (g := g) M) := fun k => by
    obtain ⟨algebraically_closed_height_comparison⟩ := T.nonempty_quadratic_module hN₀ dvd_rfl k
    obtain ⟨P, hP, -⟩ := algebraically_closed_height_comparison.exists_polynomial_with_preserved_data hM h2
    exact (T.tower_deriv_implies_approximation hM h2 ht hN₀ dvd_rfl k P hP).1
  choose N₁ hN₁ H using fun k => independence_preserved_under_scaling (R := T.cone.quotient_ring_2) T.algebraMap_gen_injective
    (T.scaled_generator_nonzero hN₀ k) (hR k)
  have H_product_rule : 0 < ∏ l, N₁ l := Finset.prod_pos fun l _ => hN₁ l
  refine ⟨(∏ l, N₁ l) * (2 * T.N₀), Nat.mul_pos H_product_rule hN₀, dvd_mul_left _ _, fun k => ?_⟩
  have e : T.mk_n_pair ((∏ l, N₁ l) * (2 * T.N₀)) k =
      ((∏ l, N₁ l : ℕ) : T.cone.quotient_ring_2) * T.mk_n_pair (2 * T.N₀) k := by
    simp only [ConeData.mk_n_pair, Nat.cast_mul, mul_assoc, map_mul]
    congr 1
  show smooth_at_all_points (adjoin_inverse_eval (complex_extension_type g) (T.mk_n_pair _ k)) _
  rw [e]
  exact H k _ H_product_rule (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

end ConeData

end bounded_height_framework_2.gaussian_theta_transformations
