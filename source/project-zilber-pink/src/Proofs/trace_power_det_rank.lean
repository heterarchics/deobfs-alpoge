import Mathlib
import Proofs.semisimple_lie_structure
import Proofs.padic_log_convergence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Filter Topology

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

def trace_power_matrix_lie_adjoint_and_bilinear_forms {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (C : Matrix ι ι R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b => Matrix.trace (C ^ (a.1 + b.1))

def trace_power_det {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (C : Matrix ι ι R) : R :=
  (trace_power_matrix_lie_adjoint_and_bilinear_forms k C).det

theorem trace_power_det_ring_hom {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : R →+* S) (k : ℕ) (C : Matrix ι ι R) : φ (trace_power_det k C) = trace_power_det k (C.map φ) := by
  unfold trace_power_det
  rw [RingHom.map_det]
  congr 1
  ext a b
  have hp : ∀ n : ℕ, (C.map φ) ^ n = (C ^ n).map φ := fun n => (map_pow φ.mapMatrix C n).symm
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, trace_power_matrix_lie_adjoint_and_bilinear_forms, Matrix.of_apply, hp,
    Matrix.trace, Matrix.diag, map_sum]

theorem trace_power_det_continuous {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Continuous (fun C : Matrix ι ι ℚ_[l] => trace_power_det k C) := by
  unfold trace_power_det trace_power_matrix_lie_adjoint_and_bilinear_forms
  refine Continuous.matrix_det ?_
  exact continuous_pi fun a => continuous_pi fun b => (continuous_pow (a.1 + b.1)).matrix_trace

theorem rank_scalar_shift_invariance {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) (a : ℂ)
    (ha : a ≠ 0) : spectrum_ncard (a • (C - 1)) = spectrum_ncard C := by
  unfold spectrum_ncard
  have h1 : a • (C - 1) = (Units.mk0 a ha) • (C - algebraMap ℂ (Matrix ι ι ℂ) 1) := by
    rw [map_one, Units.smul_def, Units.val_mk0]
  rw [h1, spectrum.unit_smul_eq_smul, ← spectrum.sub_singleton_eq, Set.sub_singleton,
    ← Set.image_smul, Set.image_image, Set.ncard_image_of_injective]
  intro x y hxy
  simp only [Units.smul_def, Units.val_mk0, smul_eq_mul] at hxy
  have := mul_left_cancel₀ ha hxy
  linear_combination this

theorem trace_restricted_power_on_generalized_eigenspace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (μ : ℂ) (p : ℕ)
    (hh : ∀ x ∈ f.maxGenEigenspace μ, (f ^ p) x ∈ f.maxGenEigenspace μ) :
    LinearMap.trace ℂ _ ((f ^ p).restrict hh) =
      (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ p := by
  have h1 : ∀ x ∈ f.maxGenEigenspace μ, f x ∈ f.maxGenEigenspace μ := fun x hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
  have key : ∀ n (x : f.maxGenEigenspace μ),
      ((((f.restrict h1) ^ n) x : f.maxGenEigenspace μ) : V) = (f ^ n) x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, pow_succ',
        Module.End.mul_apply]
  have house_pow_le_pow_house : (f ^ p).restrict hh = (f.restrict h1) ^ p :=
    LinearMap.ext fun x => Subtype.ext (by rw [LinearMap.restrict_coe_apply, key])
  rw [house_pow_le_pow_house]
  set g : Module.End ℂ (f.maxGenEigenspace μ) := f.restrict h1 with hg
  set a : Module.End ℂ (f.maxGenEigenspace μ) := algebraMap ℂ _ μ with ha
  have hN : IsNilpotent (g - a) := by
    have := Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ
    convert this using 1
    refine LinearMap.ext fun x => Subtype.ext ?_
    change _ = (f - algebraMap ℂ (Module.End ℂ V) μ) (x : V)
    simp [hg, ha, LinearMap.coe_restrict_apply, Module.algebraMap_end_apply]
  have hc : Commute a g := Algebra.commutes μ g
  have hgy : Commute g (g - a) := (Commute.refl g).sub_right hc.symm
  have hay : Commute a (g - a) := hc.sub_right (Commute.refl a)
  have h_geom_sum := Commute.geom_sum₂_mul hc.symm p
  have hnil : IsNilpotent (g ^ p - a ^ p) := by
    rw [← h_geom_sum]
    refine Commute.isNilpotent_mul_left ?_ hN
    exact Commute.sum_left _ _ _ fun i _ => (hgy.pow_left i).mul_left (hay.pow_left _)
  have h_sqrt_nonneg_4 : LinearMap.trace ℂ _ (g ^ p - a ^ p) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hypotheses_imply_all_satisfying : LinearMap.trace ℂ _ (a ^ p) =
      μ ^ p * (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) := by
    rw [ha, ← map_pow, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one, smul_eq_mul]
  calc LinearMap.trace ℂ _ (g ^ p)
      = LinearMap.trace ℂ _ (g ^ p - a ^ p) + LinearMap.trace ℂ _ (a ^ p) := by
        rw [← map_add, sub_add_cancel]
    _ = _ := by rw [h_sqrt_nonneg_4, hypotheses_imply_all_satisfying, zero_add, mul_comm]

theorem trace_power_eigenvalue_decomposition {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) :
    ∃ (S : Finset ℂ) (d : ℂ → ℕ), (∀ μ, μ ∈ S ↔ μ ∈ spectrum ℂ C) ∧ (∀ μ ∈ S, d μ ≠ 0) ∧
      ∀ p : ℕ, Matrix.trace (C ^ p) = ∑ μ ∈ S, (d μ : ℂ) * μ ^ p := by
  classical
  set f : Module.End ℂ (ι → ℂ) := Matrix.toLin' C with hf
  have hds : DirectSum.IsInternal (fun μ : ℂ => f.maxGenEigenspace μ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace
      (Module.End.iSup_maxGenEigenspace_eq_top f)
  have hfin : {μ : ℂ | f.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have h_spectrum_eq : spectrum ℂ f = spectrum ℂ C := by
    ext μ
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← LinearMap.charpoly_toMatrix f (Pi.basisFun ℂ ι), LinearMap.toMatrix_eq_toMatrix', hf,
      LinearMap.toMatrix'_toLin', Matrix.mem_spectrum_iff_isRoot_charpoly]
  have hmem : ∀ μ, f.maxGenEigenspace μ ≠ ⊥ ↔ f.HasEigenvalue μ := by
    intro μ
    constructor
    · intro h
      exact (show f.HasUnifEigenvalue μ ⊤ from h).lt zero_lt_one
    · intro h h'
      apply h
      exact eq_bot_iff.mpr (le_trans ((f.genEigenspace μ).monotone (le_top : (1 : ℕ∞) ≤ ⊤))
        (le_of_eq h'))
  have e1 : ∀ M : Matrix ι ι ℂ, LinearMap.trace ℂ (ι → ℂ) (Matrix.toLin' M) = M.trace := by
    intro M
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ ι), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  have e2 : ∀ p : ℕ, Matrix.toLin' (C ^ p) = f ^ p := by
    intro p
    induction p with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ p ih => rw [pow_succ, Matrix.toLin'_mul, ih, pow_succ]; rfl
  refine ⟨hfin.toFinset, fun μ => Module.finrank ℂ (f.maxGenEigenspace μ), ?_, ?_, ?_⟩
  · intro μ
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hmem, Module.End.hasEigenvalue_iff_mem_spectrum,
      h_spectrum_eq]
  · intro μ hμ h0
    rw [Set.Finite.mem_toFinset] at hμ
    exact hμ (Submodule.finrank_eq_zero.mp h0)
  · intro p
    rw [← e1, e2, LinearMap.trace_eq_sum_trace_restrict' hds hfin
      (fun μ => Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right p) μ)]
    refine Finset.sum_congr rfl fun μ _ => ?_
    exact trace_restricted_power_on_generalized_eigenspace f μ p _

theorem rank_bound_via_trace_power_det_vanishing {ι : Type} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ) (m : ℕ) :
    spectrum_ncard C ≤ m ↔ ∀ k, m < k → trace_power_det k C = 0 := by
  classical
  obtain ⟨S, d, hS, hd, pred_trace⟩ := trace_power_eigenvalue_decomposition C
  have kernel_nonzero : spectrum_ncard C = S.card := by
    unfold spectrum_ncard
    rw [show spectrum ℂ C = (S : Set ℂ) from Set.ext fun μ => by simp [hS], Set.ncard_coe_finset]
  let e : Fin S.card ≃ S := S.equivFin.symm
  let v : Fin S.card → ℂ := fun i => ((e i : S) : ℂ)
  have boolean_component_weight : Function.Injective v := fun i i' h => e.injective (Subtype.ext h)
  have hfac : ∀ k, trace_power_matrix_lie_adjoint_and_bilinear_forms k C = (Matrix.of fun (a : Fin k) (i : Fin S.card) => v i ^ a.1) *
      Matrix.diagonal (fun i => (d (v i) : ℂ)) *
        (Matrix.of fun (i : Fin S.card) (b : Fin k) => v i ^ b.1) := by
    intro k
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.of_apply, trace_power_matrix_lie_adjoint_and_bilinear_forms]
    rw [pred_trace, ← Finset.sum_coe_sort S]
    refine (Fintype.sum_equiv e _ _ (fun i => ?_)).symm
    dsimp only [v]
    ring
  have h_j_bound_2 : ∀ k, S.card < k → trace_power_det k C = 0 := by
    intro k hk
    by_contra h0
    have hu : IsUnit (trace_power_matrix_lie_adjoint_and_bilinear_forms k C) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0)
    have h1 := Matrix.rank_of_isUnit _ hu
    have h2 : (trace_power_matrix_lie_adjoint_and_bilinear_forms k C).rank ≤ S.card := by
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))
    rw [h1, Fintype.card_fin] at h2
    omega
  have h_det_norm_lower_bound : trace_power_det S.card C ≠ 0 := by
    unfold trace_power_det
    rw [hfac]
    have hW : (Matrix.of fun (a : Fin S.card) (i : Fin S.card) => v i ^ a.1) =
        (Matrix.vandermonde v).transpose := by
      ext a i; simp [Matrix.vandermonde_apply]
    have hW' : (Matrix.of fun (i : Fin S.card) (b : Fin S.card) => v i ^ b.1) =
        Matrix.vandermonde v := by
      ext i b; simp [Matrix.vandermonde_apply]
    rw [hW, hW', Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hV : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr boolean_component_weight
    have hD : ∏ i, (d (v i) : ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hd _ (e i).2)
    exact mul_ne_zero (mul_ne_zero hV hD) hV
  rw [kernel_nonzero]
  constructor
  · intro h k hk
    exact h_j_bound_2 k (by omega)
  · intro h
    by_contra hlt
    exact h_det_norm_lower_bound (h _ (not_le.mp hlt))

theorem trace_power_det_linear_extension {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (x : Fin r → Matrix ι ι ℂ)
    (k : ℕ) (h : ∀ t : Fin r → ℕ, trace_power_det k (∑ i, (t i : ℂ) • x i) = 0) (z : Fin r → ℂ) :
    trace_power_det k (∑ i, z i • x i) = 0 := by
  classical
  set Y : Matrix ι ι (MvPolynomial (Fin r) ℂ) :=
    ∑ i, (MvPolynomial.X i : MvPolynomial (Fin r) ℂ) •
      (x i).map (MvPolynomial.C : ℂ →+* MvPolynomial (Fin r) ℂ) with h_diff_at_9
  have hY : ∀ w : Fin r → ℂ, Y.map (MvPolynomial.eval w) = ∑ i, w i • x i := by
    intro w
    ext a b
    simp [h_diff_at_9, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply]
  have hQ : trace_power_det k Y = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) ?_
    intro w hw
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_range, true_implies] at hw
    choose t ht using hw
    have hwt : w = fun i => (t i : ℂ) := funext fun i => (ht i).symm
    have := trace_power_det_ring_hom (MvPolynomial.eval w) k Y
    rw [hY, hwt] at this
    rw [map_zero, hwt, this]
    exact h t
  have := trace_power_det_ring_hom (MvPolynomial.eval z) k Y
  rw [hQ, map_zero, hY] at this
  exact this.symm

theorem p_adic_rank_bound_sum {l : ℕ} [Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (j : ℚ_[l] →+* ℂ) (G : Submonoid (Matrix ι ι ℚ_[l])) (m : ℕ)
    (hG : ∀ g ∈ G, spectrum_ncard (g.map j) ≤ m)
    (L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l])) (hL : ∀ p ∈ L, auxiliary_structure_hypotheses_transcendence_flatness_framework p.1 p.2)
    (gamma_reduced_eq : ∀ p ∈ L, p.1 ∈ G) : ∀ k, m < k → trace_power_det k (L.map Prod.snd).sum = 0 := by
  intro k hk
  have hlim := frobenius_product_convergence L hL
  have hc := ((trace_power_det_continuous (l := l) (ι := ι) k).tendsto _).comp hlim
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ n : ℕ,
      trace_power_det k (((l : ℚ_[l]) ^ n)⁻¹ • ((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod - 1)) = 0 := by
    intro n
    have hmem : (L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod ∈ G := by
      apply Submonoid.list_prod_mem
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact pow_mem (gamma_reduced_eq p hp) _
    have hc0 : j ((l : ℚ_[l]) ^ n)⁻¹ ≠ 0 := by
      rw [map_inv₀]
      exact inv_ne_zero ((map_ne_zero j).mpr
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)))
    have is_unit_preserved_under_ring_map : (((l : ℚ_[l]) ^ n)⁻¹ • ((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod - 1)).map j =
        j ((l : ℚ_[l]) ^ n)⁻¹ • (((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod).map j - 1) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, map_mul, map_sub]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    apply j.injective
    rw [map_zero, trace_power_det_ring_hom, is_unit_preserved_under_ring_map]
    refine (rank_bound_via_trace_power_det_vanishing _ m).mp ?_ k hk
    rw [rank_scalar_shift_invariance _ _ hc0]
    exact hG _ hmem
  refine tendsto_nhds_unique hc ?_
  have h_sum_elim_eq : ((fun C : Matrix ι ι ℚ_[l] => trace_power_det k C) ∘ fun n : ℕ =>
      ((l : ℚ_[l]) ^ n)⁻¹ • ((L.map fun p : Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l] => p.1 ^ l ^ n).prod - 1)) = fun _ => (0 : ℚ_[l]) :=
    funext fun n => house_zero_eq_zero_house_function_and_theta_polynomials n
  rw [h_sum_elim_eq]
  exact tendsto_const_nhds

theorem valuation_bound_transfer_lie_adjoint_and_bilinear_forms_3 : valuation_bound_transfer_lie_adjoint_and_bilinear_forms_2 := by
  intro l _ ι _ _ j G m hG A hA
  classical
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hA
  have hg : ∀ i, ∃ h ∈ G, ∃ B, auxiliary_structure_hypotheses_transcendence_flatness_framework h B ∧ (g i : Matrix ι ι ℂ) = B.map j := fun i => (g i).2
  choose h h_maps_to_set B hB hgB using hg
  rw [rank_bound_via_trace_power_det_vanishing]
  intro k hk
  have hs : ∑ i, f i • (g i : Matrix ι ι ℂ) = ∑ i, f i • (B i).map j :=
    Finset.sum_congr rfl fun i _ => by rw [hgB i]
  rw [hs]
  refine trace_power_det_linear_extension (fun i => (B i).map j) k (fun t => ?_) f
  show trace_power_det k (∑ i, (t i : ℂ) • (B i).map j) = 0
  have e : ∑ i, (t i : ℂ) • (B i).map j = (∑ i, t i • B i).map j := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.map_apply, map_sum, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_nsmul, nsmul_eq_mul]
  set L : List (Matrix ι ι ℚ_[l] × Matrix ι ι ℚ_[l]) :=
    List.ofFn fun i => (h i ^ t i, t i • B i) with h_theta_5
  have hL : ∀ p ∈ L, auxiliary_structure_hypotheses_transcendence_flatness_framework p.1 p.2 := by
    intro p hp
    rw [h_theta_5, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact log_of_power_scales (h i) (B i) (hB i) (t i)
  have gamma_reduced_eq : ∀ p ∈ L, p.1 ∈ G := by
    intro p hp
    rw [h_theta_5, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact pow_mem (h_maps_to_set i) _
  have hsum : (L.map Prod.snd).sum = ∑ i, t i • B i := by
    simp [h_theta_5, List.map_ofFn, List.sum_ofFn]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation := p_adic_rank_bound_sum j G m hG L hL gamma_reduced_eq k hk
  rw [hsum] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
  rw [e, ← trace_power_det_ring_hom, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, map_zero]

theorem adjoin_generator_property_holds : p_adic_log_spectrum_bound := adjoin_generator_from_valuation_bound valuation_bound_transfer_lie_adjoint_and_bilinear_forms_3

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
