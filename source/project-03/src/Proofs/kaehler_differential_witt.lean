module
public import Proofs.graded_reduction_smoothness
public import Proofs.smooth_kahler_approximation
public import Proofs.localization_subalgebra_inclusion
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.graded_localization_algebra TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem kaehler_differential_deriv_vanishing {y : ι → K} {P : structure_data_graded_localization_algebra B ν g y} {c : ι} (hP : P.kaehler_condition c) {α : Type}
    (s : Finset α) (u v : α → adjoin_subalgebra B y c) (h : ∀ j, ∑ a ∈ s, (u a : K) * P.deriv j (v a) = 0) :
    ∑ a ∈ s, u a • KaehlerDifferential.D B (adjoin_subalgebra B y c) (v a) = 0 := by
  let e := s.equivFin
  have key := hP s.card (fun k => u (e.symm k)) (fun k => v (e.symm k)) fun j =>
    (e.symm.sum_comp fun a : s => (u a : K) * P.deriv j (v a)).trans
      ((Finset.sum_coe_sort s fun a => (u a : K) * P.deriv j (v a)).trans (h j))
  rw [← Finset.sum_coe_sort s, ← key]
  exact (e.symm.sum_comp fun a : s => u a • KaehlerDifferential.D B (adjoin_subalgebra B y c) (v a)).symm

theorem ideal_smul_kaehler_differential {y : ι → K} {c : ι} (I : Ideal B) {t : adjoin_subalgebra B y c}
    (ht : t ∈ I.map (algebraMap B (adjoin_subalgebra B y c))) (ω : Ω[adjoin_subalgebra B y c⁄B]) :
    t • ω ∈ I • (⊤ : Submodule B Ω[adjoin_subalgebra B y c⁄B]) := by
  induction ht using Submodule.span_induction generalizing ω with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    rw [algebraMap_smul]
    exact Submodule.smul_mem_smul hb trivial
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_smul]
    exact add_mem (hx ω) (hz ω)
  | smul a x _ hx =>
    rw [smul_eq_mul, mul_comm, mul_smul]
    exact hx _

theorem kaehler_differential_ideal_membership {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : structure_data_graded_localization_algebra B ν g y) {c : ι}
    (hP : P.kaehler_condition c) (I : Ideal B) (f : adjoin_subalgebra B y c)
    (h : ∀ E i, P.field E i f ∈ I • (adjoin_subalgebra B y c).toSubmodule) :
    KaehlerDifferential.D B (adjoin_subalgebra B y c) f ∈ I • (⊤ : Submodule B Ω[adjoin_subalgebra B y c⁄B]) := by
  classical
  let d : Derivation B (adjoin_subalgebra B y c) (Fin g → K) :=
    { toFun := fun t j => P.deriv j t
      map_add' := fun a b => by ext j; simp
      map_smul' := fun r a => by ext j; simp
      map_one_eq_zero' := by ext j; simp
      leibniz' := fun a b => by ext j; simp [Subalgebra.smul_def] }
  let Φ := d.liftKaehlerDifferential
  have hΦ : ∀ t, Φ (KaehlerDifferential.D B (adjoin_subalgebra B y c) t) = fun j => P.deriv j t :=
    fun t => d.liftKaehlerDifferential_comp_D t
  have hinj : ∀ ω, Φ ω = 0 → ω = 0 := by
    intro ω hω
    have hmem : ω ∈ Submodule.span (adjoin_subalgebra B y c) (Set.range (KaehlerDifferential.D B (adjoin_subalgebra B y c))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    obtain ⟨u, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
    refine kaehler_differential_deriv_vanishing hP u.support (fun t => u t) id fun j => ?_
    have := congrFun hω j
    simpa [Finsupp.sum, map_sum, hΦ, Subalgebra.smul_def] using this
  have hcov : ∀ e, ∃ ω, Φ ω = P.grading_map e := by
    intro e
    have hle : Submodule.span (adjoin_subalgebra B y c) (Set.range fun a j => P.deriv j (y a / y c)) ≤
        LinearMap.range Φ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨_, hΦ ⟨_, ratio_in_valuation_ring_graded_localization_algebra y a c⟩⟩
    exact hle (P.deriv_ratio_in_span hy c e)
  choose ω hω using hcov
  have h1 : (1 : B) ∈ Ideal.span (Set.range P.minor) := P.h_span_eq_top ▸ Submodule.mem_top
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  let fixed_field_of_character_galois_fixed_field : (Fin g → ν) → Fin g → adjoin_subalgebra B y c := fun E i => ⟨P.field E i f, P.field_preserves_local_ring hy E i f.2⟩
  have h_omega_ge_half : ∑ E ∈ b.support, b E • ∑ i, fixed_field_of_character_galois_fixed_field E i • ω (E i) ∈ I • (⊤ : Submodule B Ω[adjoin_subalgebra B y c⁄B]) :=
    Submodule.sum_mem _ fun E _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      ideal_smul_kaehler_differential I ((ideal_smul_subalgebra_coe_iff _ I _).mp (h E i)) _)
  suffices e : KaehlerDifferential.D B (adjoin_subalgebra B y c) f = ∑ E ∈ b.support, b E • ∑ i, fixed_field_of_character_galois_fixed_field E i • ω (E i) by
    rw [e]
    exact h_omega_ge_half
  rw [← sub_eq_zero]
  apply hinj
  rw [map_sub, sub_eq_zero, hΦ]
  ext j
  have height_bound_bilinear : ∀ E, ∑ i, P.field E i f * P.grading_map (E i) j = algebraMap B K (P.minor E) * P.deriv j f := by
    intro E
    have := congrFun (P.minor_scalar_vector_decomposition E fun j => P.deriv j f) j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [structure_data_graded_localization_algebra.field]
  have hb' := congrArg (fun z => algebraMap B K z * P.deriv j f) hb
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, smul_eq_mul, map_mul, map_one, one_mul] at hb'
  simp only [map_sum, LinearMap.map_smul_of_tower, hω, Finset.sum_apply, Pi.smul_apply,
    Subalgebra.smul_def, smul_eq_mul, fixed_field_of_character_galois_fixed_field, height_bound_bilinear]
  refine hb'.symm.trans (Finset.sum_congr rfl fun E _ => ?_)
  rw [Algebra.smul_def]
  ring

theorem matrix_factor_selection {S κ L : Type} [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S)
    (boolean_component_weight : LinearIndependent S v) : ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0 := by
  have : Fintype L := Fintype.ofFinite L
  set A : Matrix L κ S := Matrix.of fun l j => v j l
  have hcol : LinearIndependent S A.col := boolean_component_weight
  have h_deformation : Submodule.span S (Set.range A.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_cols,
      finrank_span_eq_card hcol, Module.finrank_fintype_fun_eq_card]
  obtain ⟨ι', a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' S A.row
  have : Finite ι' := Finite.of_injective a ha
  have : Fintype ι' := Fintype.ofFinite ι'
  let b : Module.Basis ι' S (κ → S) := Module.Basis.mk hli (by rw [homogeneous_submodule_as_span, h_deformation])
  let e : κ ≃ ι' := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_fintype_fun_eq_card (R := S), Module.finrank_eq_card_basis b]
  refine ⟨a ∘ e, (Matrix.isUnit_iff_isUnit_det _).mp ?_ |>.ne_zero⟩
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

theorem uniform_linear_independence_localization {B' : Type} [CommRing B'] [Algebra B B']
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) B'] {J L : Type} [Finite J] [Finite L]
    (v : J → L → B) (r : ℕ)
    (h : ∀ (𝔪 : Ideal B') [𝔪.IsMaximal], ∃ β : Fin r → J,
      LinearIndependent (B' ⧸ 𝔪) fun b l => Ideal.Quotient.mk 𝔪 (algebraMap B B' (v (β b) l))) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 →
      ∃ β : Fin r → J, LinearIndependent A fun b l => x (v (β b) l) := by
  classical
  set S := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  let minor : (Fin r → J) × (Fin r → L) → B := fun p => (Matrix.of fun b c => v (p.1 b) (p.2 c)).det
  set I := Ideal.span (Set.range minor)
  have htop : I.map (algebraMap B B') = ⊤ := by
    by_contra kernel_nonzero
    obtain ⟨𝔪, h_ne_top_2, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
    obtain ⟨β, hβ⟩ := h 𝔪
    let := Ideal.Quotient.field 𝔪
    obtain ⟨γ, hγ⟩ := matrix_factor_selection (S := B' ⧸ 𝔪) _ hβ
    apply hγ
    let φ := (Ideal.Quotient.mk 𝔪).comp (algebraMap B B')
    have hmem : φ (minor (β, γ)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩)))
    rw [← hmem, RingHom.map_det, ← Matrix.det_transpose]
    congr 1
  have h1 : (1 : B') ∈ I.map (algebraMap B B') := htop ▸ Submodule.mem_top
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff S B').mp h1
  rw [one_mul] at hx
  obtain ⟨⟨t, ht⟩, hct⟩ := (IsLocalization.eq_iff_exists S B').mp hx
  obtain ⟨z, hz, h_mem_map⟩ := Submonoid.mem_map.mp (mul_mem ht hs)
  have norm_nonneg_z : z ≠ 0 := nonZeroDivisors.ne_zero hz
  refine ⟨z.natAbs, Int.natAbs_pos.mpr norm_nonneg_z, fun A _ x hN => ?_⟩
  have hxz : x (t * s) ≠ 0 := by
    rw [← h_mem_map, algebraMap_int_eq, eq_intCast, map_intCast]
    intro h0
    apply hN
    have h2 : ((z.natAbs : ℤ) : A) ^ 2 = (z : A) ^ 2 := by rw [← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [h0, zero_pow two_ne_zero, Int.cast_natCast] at h2
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have h_mem_iff_mul_eq_zero : t * s ∈ I := by
    rw [hct]
    exact I.mul_mem_left t ha
  by_contra hcon
  have cubic_diophantine_bound_for_helper_fn : ∀ p, x (minor p) = 0 := by
    intro p
    by_contra hp
    let M : Matrix (Fin r) (Fin r) A := Matrix.of fun b c => x (v (p.1 b) (p.2 c))
    have hM : M.det ≠ 0 := by
      rwa [show M = x.mapMatrix (Matrix.of fun b c => v (p.1 b) (p.2 c)) from rfl, ← RingHom.map_det]
    have hrows : LinearIndependent A fun b => M b :=
      Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM))
    exact hcon ⟨p.1, LinearIndependent.of_comp (LinearMap.funLeft A A p.2) hrows⟩
  have hbot : Ideal.map x I = ⊥ := by
    rw [Ideal.map_span, Ideal.span_eq_bot]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact cubic_diophantine_bound_for_helper_fn p
  have hxI := Ideal.mem_map_of_mem x h_mem_iff_mul_eq_zero
  rw [hbot, Ideal.mem_bot] at hxI
  exact hxz hxI

theorem submodule_le_span (y : ι → K) (m : ℕ) :
    span_power B y m ≤ Submodule.span B (Set.range fun β : Fin m → ι => finsupp_single_sum y β) := by
  induction m with
  | zero =>
    rw [span_power, pow_zero, Submodule.one_eq_span, Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Submodule.subset_span ⟨Fin.elim0, by simp [finsupp_single_sum]⟩
  | succ m ih =>
    rw [span_power, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [finsupp_single_sum, Fin.prod_univ_castSucc]⟩

theorem tensor_vanishing_mod_prime {B' : Type} [CommRing B'] [Algebra B' K] {y : ι → K} {m : ℕ} (𝔪 : Ideal B')
    [𝔪.IsPrime] (x : span_power B' y m) (hx : (x : K) ∈ 𝔪 • span_power B' y m) :
    (1 : 𝔪.ResidueField) ⊗ₜ[B'] x = 0 := by
  obtain ⟨x, hxm⟩ := x
  change x ∈ 𝔪 • span_power B' y m at hx
  revert hxm
  refine Submodule.smul_induction_on' hx
    (p := fun x _ => ∀ h : x ∈ span_power B' y m, (1 : 𝔪.ResidueField) ⊗ₜ[B'] (⟨x, h⟩ : span_power B' y m) = 0) ?_ ?_
  · intro r hr p hp h
    have e : (⟨r • p, h⟩ : span_power B' y m) = r • ⟨p, hp⟩ := rfl
    rw [e, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).mpr hr, zero_tmul]
  · intro x hx z hz ihx ihz h
    have e : (⟨x + z, h⟩ : span_power B' y m) = ⟨x, Submodule.smul_le_right hx⟩ + ⟨z, Submodule.smul_le_right hz⟩ := rfl
    rw [e, tmul_add, ihx, ihz, add_zero]

theorem lift_linear_independence_to_quotient {B' J L : Type} [CommRing B'] (𝔪 : Ideal B') [𝔪.IsMaximal]
    (w : J → L → B') (h : LinearIndependent 𝔪.ResidueField fun b l => algebraMap B' 𝔪.ResidueField (w b l)) :
    LinearIndependent (B' ⧸ 𝔪) fun b l => Ideal.Quotient.mk 𝔪 (w b l) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let φ : B' ⧸ 𝔪 →+* 𝔪.ResidueField :=
    Ideal.Quotient.lift 𝔪 (algebraMap B' 𝔪.ResidueField) fun a ha =>
      (Ideal.algebraMap_residueField_eq_zero).mpr ha
  rw [linearIndependent_iff'] at h ⊢
  intro s c hc i hi
  refine φ.injective ?_
  rw [map_zero]
  refine h s (fun b => φ (c b)) ?_ i hi
  ext l
  have := congrArg φ (congrFun hc l)
  simpa [Finset.sum_apply, map_sum, φ] using this

theorem uniform_independence_smooth_algebra {B' : Type} [CommRing B'] [Algebra ℚ B'] [IsNoetherianRing B']
    [Algebra B B'] [Algebra B' K] [IsScalarTower B B' K] [FaithfulSMul B' K]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) B'] [Finite ι] [Finite ν]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (P : structure_data_graded_localization_algebra B ν g y) (P' : structure_data_graded_localization_algebra B' ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.grading_map = P.grading_map) (boolean_component_weight : P'.volume = P.volume)
    (c₀ : ι) (hf : P'.kaehler_condition c₀) (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ c, Algebra.Smooth B' (adjoin_subalgebra B' y c)) {n r : ℕ}
    (hs : ∀ I, approximation_property_graded_localization_algebra B' y I n) (hi : ∀ I, ideal_divisibility_condition B' y I n)
    (cone_witt_cond : ∀ (𝔪 : Ideal B') [𝔪.IsMaximal], ∃ s : Algebra.adjoin B' (Set.range y) →ₐ[B'] B',
      s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hp : Module.Projective B (span_power B y n)) (hr : Module.finrank B (span_power B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → span_power B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → span_power B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y (β b))⟩) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set S := Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)
  have h_injective_12 : Function.Injective (algebraMap B K) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    by_contra corollary_Q
    have : Nontrivial B := nontrivial_of_ne b 0 corollary_Q
    have hrank : Module.rank B (span_power B y n) = 0 :=
      rank_eq_zero_iff.mpr fun x => ⟨b, corollary_Q, Subtype.ext (by simp [Algebra.smul_def, hb])⟩
    have h0 : Module.finrank B (span_power B y n) = 0 := by simp [Module.finrank, hrank]
    omega
  have ab_second_property : Function.Injective (algebraMap B' K) := FaithfulSMul.algebraMap_injective B' K
  have : IsDomain B' := ab_second_property.isDomain (algebraMap B' K)
  have h_algebra_map_injective : Function.Injective (algebraMap B B') := by
    intro a b hab
    apply h_injective_12
    rw [IsScalarTower.algebraMap_apply B B' K, hab, ← IsScalarTower.algebraMap_apply]
  have : FaithfulSMul B B' := (faithfulSMul_iff_algebraMap_injective B B').mpr h_algebra_map_injective
  let meet_step_map : span_power B y n →ₗ[B] span_power B' y n :=
    { toFun := fun x => ⟨x, adjoin_finite_inclusion y n x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hloc : IsLocalizedModule S meet_step_map := by
    refine ⟨fun s => ?_, fun g' => ?_, fun {x₁ x₂} e => ⟨1, ?_⟩⟩
    · obtain ⟨u, hu⟩ := IsLocalization.map_units B' s
      have e : ⇑(algebraMap B (Module.End B (span_power B' y n)) s) = fun a => u • a := by
        ext a
        rw [Module.algebraMap_end_apply, Units.smul_def, hu, algebraMap_smul]
      rw [Module.End.isUnit_iff, e]
      exact MulAction.bijective u
    · obtain ⟨s, hs, hsg⟩ := element_clearing_denominator S y n g'.2
      exact ⟨(⟨_, hsg⟩, ⟨s, hs⟩), rfl⟩
    · rw [one_smul, one_smul]
      exact Subtype.ext (congrArg (fun z : span_power B' y n => (z : K)) e)
  have hbc : IsBaseChange B' meet_step_map := IsLocalizedModule.isBaseChange S B' meet_step_map
  have h_frobenius_2 : Module.finrank B' (span_power B' y n) = r + 1 := by rw [hbc.finrank_eq, hr]
  have : Module.Flat B' (span_power B' y n) := Module.Flat.isBaseChange B B' (span_power B y n) _ hbc
  have : Module.Finite B' (span_power B' y n) := Module.Finite.iff_fg.mpr (graded_piece_finitely_generated y n)
  have term_xtwxty : Submodule.span B' (Set.range fun β : Fin n → ι =>
      (⟨finsupp_single_sum y β, finsupp_single_sum_in_chart_scheme_span B' y β⟩ : span_power B' y n)) = ⊤ := by
    apply Submodule.map_injective_of_injective (span_power B' y n).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨β, rfl⟩; exact finsupp_single_sum_in_chart_scheme_span _ y β))
      (submodule_le_span y n)
  have subfield_membership_2 : ∀ E i f, P'.field E i f = P.field E i f := by
    intro E i f
    simp [structure_data_graded_localization_algebra.field, structure_data_graded_localization_algebra.coefficient_def, hc, boolean_component_weight, hd]
  refine uniform_linear_independence_localization (B' := B') (fun β (j : (Fin g → ν) × Fin g × L) => l j.2.2
    ⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y β)⟩) r fun 𝔪 _ => ?_
  set k := 𝔪.ResidueField
  let val : (Fin n → ι) → (Fin g → ν) × Fin g × L → B := fun β j => l j.2.2
    ⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y β)⟩
  let row : (Fin n → ι) → (Fin g → ν) × Fin g × L → k := fun β j => algebraMap B' k (algebraMap B B' (val β j))
  suffices hex : ∃ β : Fin r → Fin n → ι, LinearIndependent k fun b => row (β b) by
    obtain ⟨β, hβ⟩ := hex
    exact ⟨β, lift_linear_independence_to_quotient 𝔪 (fun b j => algebraMap B B' (val (β b) j)) hβ⟩
  set T := Fintype.linearCombination k row with ht_def
  let mono : (Fin n → ι) → span_power B' y n := fun β => ⟨finsupp_single_sum y β, finsupp_single_sum_in_chart_scheme_span B' y β⟩
  set π := Fintype.linearCombination k fun β => (1 : k) ⊗ₜ[B'] mono β with pi_def_eq
  set e₀ : 𝔪.Fiber (span_power B' y n) := (1 : k) ⊗ₜ[B'] (⟨y c₀ ^ n, power_in_valuation_ring y c₀ n⟩ : span_power B' y n)
  set U := Submodule.span k {e₀}
  have hτ : ∀ g' : span_power B' y n, (1 : k) ⊗ₜ[B'] g' ∈ LinearMap.range π := by
    intro g'
    have hg' : g' ∈ Submodule.span B' (Set.range mono) := term_xtwxty ▸ Submodule.mem_top
    induction hg' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨β, rfl⟩ := hx
      exact ⟨Pi.single β 1, by simp [pi_def_eq]⟩
    | zero => simp
    | add x z _ _ hx hz =>
      rw [tmul_add]
      exact add_mem hx hz
    | smul a x _ hx =>
      rw [tmul_smul]
      exact (LinearMap.range π).smul_of_tower_mem a hx
  have hsurj : LinearMap.range π = ⊤ := by
    refine eq_top_iff.mpr fun q _ => ?_
    induction q using TensorProduct.inductionOn with
    | tmul a g' =>
      have e : a ⊗ₜ[B'] g' = a • ((1 : k) ⊗ₜ[B'] g') := by rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e]
      exact Submodule.smul_mem _ a (hτ g')
    | add x z hx hz => exact add_mem (hx trivial) (hz trivial)
  have existence_of_differentiable_determinant_function : LinearMap.ker T ≤ LinearMap.ker (U.mkQ ∘ₗ π) := by
    intro c hc
    rw [LinearMap.mem_ker] at hc
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    choose a ha using fun β => 𝔪.algebraMap_residueField_surjective (c β)
    obtain ⟨⟨d, hd⟩, hda⟩ := IsLocalization.exist_integer_multiples S Finset.univ a
    choose tower_function_growth_tower_construction h_place_height_2 using fun β => hda β (Finset.mem_univ β)
    set s' : K := ∑ β, tower_function_growth_tower_construction β • finsupp_single_sum y β
    have h_ab_applied : s' ∈ span_power B y n :=
      Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _ (finsupp_single_sum_in_chart_scheme_span B y β)
    have s_in_meet_step : s' ∈ span_power B' y n := adjoin_finite_inclusion y n h_ab_applied
    set prod_map_scalar_id := algebraMap B' k (algebraMap B B' d)
    have hdk : prod_map_scalar_id ≠ 0 := ((IsLocalization.map_units B' (⟨d, hd⟩ : S)).map (algebraMap B' k)).ne_zero
    have h_tower_map_eq : ∀ β, algebraMap B' k (algebraMap B B' (tower_function_growth_tower_construction β)) = prod_map_scalar_id * c β := by
      intro β
      rw [h_place_height_2 β, Algebra.smul_def, map_mul, ha β]
    have complex_sign_to_zmod2 : ∀ E i j, algebraMap B B' (l j ⟨_, P.field_preserves_ideal_up_to_power hy E i c₀ h_ab_applied⟩) ∈ 𝔪 := by
      intro E i j
      have h_linear_map_3 : l j ⟨_, P.field_preserves_ideal_up_to_power hy E i c₀ h_ab_applied⟩ = ∑ β, tower_function_growth_tower_construction β * val β (E, i, j) := by
        have e : (⟨_, P.field_preserves_ideal_up_to_power hy E i c₀ h_ab_applied⟩ : span_power B y (n + 2)) =
            ∑ β, tower_function_growth_tower_construction β • ⟨_, P.field_preserves_ideal_up_to_power hy E i c₀ (finsupp_single_sum_in_chart_scheme_span B y β)⟩ := by
          apply Subtype.ext
          simp [s', Finset.sum_div, smul_div_assoc, Finset.mul_sum]
        rw [e, map_sum]
        simp only [map_smul, smul_eq_mul]
        rfl
      have hT : ∑ β, c β * algebraMap B' k (algebraMap B B' (val β (E, i, j))) = 0 := by
        have := congrFun hc (E, i, j)
        rw [ht_def, Fintype.linearCombination_apply] at this
        simpa [Finset.sum_apply, row] using this
      refine (Ideal.algebraMap_residueField_eq_zero (I := 𝔪)).mp (?_ : algebraMap B' k _ = 0)
      rw [h_linear_map_3, map_sum, map_sum]
      simp only [map_mul, h_tower_map_eq]
      rw [← mul_zero prod_map_scalar_id, ← hT, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    obtain ⟨sp, homogeneous_submodule_as_span⟩ := hl
    have hmem : ∀ E i, y c₀ ^ (n + 2) * P.field E i (s' / y c₀ ^ n) ∈ 𝔪 • span_power B' y (n + 2) := by
      intro E i
      have e := congrArg (fun z : span_power B y (n + 2) => (z : K))
        (homogeneous_submodule_as_span ⟨_, P.field_preserves_ideal_up_to_power hy E i c₀ h_ab_applied⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at e
      rw [e]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← algebraMap_smul B' (l j _) ((sp j : K))]
      exact Submodule.smul_mem_smul (complex_sign_to_zmod2 E i j) (adjoin_finite_inclusion y (n + 2) (sp j).2)
    have h_subfield_gen_map : ∀ E i, P'.field E i (s' / y c₀ ^ n) ∈ 𝔪 • (adjoin_subalgebra B' y c₀).toSubmodule := by
      intro E i
      have := mem_smul_div_power_in_smul_submodule 𝔪 (hmem E i) c₀
      rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀)), ← subfield_membership_2] at this
    have hD := kaehler_differential_ideal_membership hy P' hf 𝔪 ⟨s' / y c₀ ^ n, graded_elem_div_pow_mem_localization s_in_meet_step c₀⟩ h_subfield_gen_map
    obtain ⟨sec, h_sec_exists⟩ := cone_witt_cond 𝔪
    obtain ⟨r₀, hr₀⟩ := approximation_by_scalar_multiple hy aeval_homogeneous_scaling_span_integrality_transcendence 𝔪 (fun k => hs (𝔪 ^ k)) (hi 𝔪) sec c₀ h_sec_exists s_in_meet_step hD
    have h₀ := tensor_vanishing_mod_prime 𝔪
      ((⟨s', s_in_meet_step⟩ : span_power B' y n) - r₀ • ⟨y c₀ ^ n, power_in_valuation_ring y c₀ n⟩) hr₀
    have h_fg_finset : (⟨s', s_in_meet_step⟩ : span_power B' y n) = ∑ β, algebraMap B B' (tower_function_growth_tower_construction β) • mono β := by
      apply Subtype.ext
      simp [s', mono, algebraMap_smul]
    have h₁ : ∑ β, algebraMap B B' (tower_function_growth_tower_construction β) • ((1 : k) ⊗ₜ[B'] mono β) = r₀ • e₀ := by
      rw [tmul_sub, tmul_smul, h_fg_finset, tmul_sum, sub_eq_zero] at h₀
      simpa only [tmul_smul] using h₀
    have hπ : prod_map_scalar_id • π c = algebraMap B' k r₀ • e₀ := by
      rw [algebraMap_smul k r₀ e₀, ← h₁, pi_def_eq, Fintype.linearCombination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← algebraMap_smul k (algebraMap B B' (tower_function_growth_tower_construction β)), h_tower_map_eq, smul_smul]
    rw [Submodule.mem_span_singleton]
    refine ⟨prod_map_scalar_id⁻¹ * algebraMap B' k r₀, ?_⟩
    rw [mul_smul, ← hπ, inv_smul_smul₀ hdk]
  have hQ : Module.finrank k (𝔪.Fiber (span_power B' y n)) = r + 1 :=
    (Ideal.finrank_fiber_eq_finrank (M := span_power B' y n) 𝔪).trans h_frobenius_2
  have hU : Module.finrank k U ≤ 1 := by
    simpa using finrank_span_le_card ({e₀} : Set (𝔪.Fiber (span_power B' y n)))
  have hrange : Module.finrank k (LinearMap.range (U.mkQ ∘ₗ π)) = Module.finrank k (_ ⧸ U) := by
    rw [LinearMap.range_comp, hsurj, Submodule.map_top, Submodule.range_mkQ, finrank_top]
  have hq := Submodule.finrank_quotient_add_finrank U
  have hT := LinearMap.finrank_range_add_finrank_ker T
  have hS := LinearMap.finrank_range_add_finrank_ker (U.mkQ ∘ₗ π)
  have hmono := Submodule.finrank_mono existence_of_differentiable_determinant_function
  rw [hrange] at hS
  have hrk : r ≤ Module.finrank k (LinearMap.range T) := by omega
  rw [ht_def, Fintype.range_linearCombination] at hrk
  obtain ⟨κ, a, ha, homogeneous_submodule_as_span, hli⟩ := exists_linearIndependent' k row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Module.finrank k (Submodule.span k (Set.range row)) = Fintype.card κ := by
    rw [← homogeneous_submodule_as_span, finrank_span_eq_card hli]
  let emb : Fin r ↪ κ := (Fin.castLEEmb (hcard ▸ hrk)).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨fun b => a (emb b), hli.comp emb emb.injective⟩

end bounded_height_framework.gaussian_theta_transformations
