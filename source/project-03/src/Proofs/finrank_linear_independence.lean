module
public import Proofs.subalgebra_instances
public import Proofs.flat_smooth_kernel_conditions
public import Proofs.kaehler_differential_witt

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial bounded_height_framework.graded_localization_algebra

variable {R K ι ν κ θ : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

theorem finrank_preserved_under_injective_map (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (y : ι → K) (m : ℕ) :
    Module.finrank (adjoin_inverse_eval K h) (span_power (adjoin_inverse_eval K h) y m) = Module.finrank R (span_power R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : IsLocalization.Away h (adjoin_inverse_eval K h) := away_is_localization hinj hh
  have hp : Submonoid.powers h ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hh
  rw [IsLocalization.finrank_eq (adjoin_inverse_eval K h) (Submonoid.powers h) hp]
  let f : span_power R y m →ₗ[R] span_power (adjoin_inverse_eval K h) y m :=
    { toFun := fun t => ⟨t, adjoin_finite_inclusion (B' := adjoin_inverse_eval K h) y m t.2⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  have hf : IsLocalizedModule (Submonoid.powers h) f :=
    { map_units := fun v => by
        obtain ⟨w, hw⟩ := (IsLocalization.map_units (adjoin_inverse_eval K h) v).exists_left_inv
        rw [Module.End.isUnit_iff]
        refine ⟨fun a b hab => ?_, fun b => ⟨w • b, ?_⟩⟩
        · have e := congrArg (w • ·) hab
          simp only [Module.algebraMap_end_apply, ← algebraMap_smul (adjoin_inverse_eval K h) (v : R), smul_smul, hw,
            one_smul] at e
          exact e
        · simp only [Module.algebraMap_end_apply, ← algebraMap_smul (adjoin_inverse_eval K h) (v : R), smul_smul,
            mul_comm _ w, hw, one_smul]
      surj := fun t => by
        obtain ⟨s, hs, hst⟩ := element_clearing_denominator (Submonoid.powers h) y m t.2
        exact ⟨(⟨_, hst⟩, ⟨s, hs⟩), Subtype.ext rfl⟩
      exists_of_eq := fun {a b} hab => ⟨1, by
        have e : (a : K) = b := congrArg (fun z : span_power (adjoin_inverse_eval K h) y m => (z : K)) hab
        rw [one_smul, one_smul]
        exact Subtype.ext e⟩ }
  exact IsLocalizedModule.finrank_eq (Submonoid.powers h) f hp

theorem finrank_positive_nonzero_element [Finite ι] (hinj : Function.Injective (algebraMap R K)) {y : ι → K} (c : ι) (hc : y c ≠ 0)
    (m : ℕ) : 0 < Module.finrank R (span_power R y m) := by
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) hinj
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : Module.Finite R (span_power R y m) := Module.Finite.iff_fg.2 (graded_piece_finitely_generated y m)
  rw [Module.finrank_pos_iff_exists_ne_zero]
  exact ⟨⟨y c ^ m, power_in_valuation_ring y c m⟩, fun h0 => pow_ne_zero m hc (congrArg Subtype.val h0)⟩

theorem ring_hom_extension_to_field {A : Type} [Field A] {y : ι → K} (hy : ∀ a, y a ≠ 0) (x : R →+* A)
    (s : Algebra.adjoin R (Set.range y) →ₐ[R] R) (c : ι) (hc : x (s ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩) ≠ 0) :
    ∃ e : adjoin_subalgebra R y c →+* A, ∀ b, e (algebraMap _ _ b) = x b := by
  classical
  let u : Algebra.adjoin R (Set.range y) := ⟨y c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
  have hθ : ∀ v : Submonoid.powers u, IsUnit ((Algebra.adjoin R (Set.range y)).val (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c]
  have hχ : ∀ v : Submonoid.powers u, IsUnit ((x.comp (s : Algebra.adjoin R (Set.range y) →+* R)) (v : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [RingHom.comp_apply, map_pow]
    exact (isUnit_iff_ne_zero.2 hc).pow n
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  let θ : Localization.Away u →ₐ[R] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →+* A := IsLocalization.lift hχ
  have h_adjoin_powers : ∀ (a : Algebra.adjoin R (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin R (Set.range y)) : K) := by
    intro a v
    have boolean_component_weight : ((v : Algebra.adjoin R (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff boolean_component_weight]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin R (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) z
    rw [h_adjoin_powers, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · have : a = 0 := Subtype.ext hz
      simp [this]
    · exact absurd hz (hθ v).ne_zero
  have hle : adjoin_subalgebra R y c ≤ θ.range := by
    rw [adjoin_subalgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨IsLocalization.mk' (Localization.Away u)
      (⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin R (Set.range y)) u₁, (h_adjoin_powers _ _ :)⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)).toRingHom, fun b => ?_⟩
  change χ ((e.symm.toAlgHom.comp (Subalgebra.inclusion hle)) (algebraMap R _ b)) = x b
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R (Algebra.adjoin R (Set.range y)) (Localization.Away u),
    IsLocalization.lift_eq]
  simp

theorem linear_independence_from_projective_module [CharZero K] {B : Type} [CommRing B] [Algebra B K] [FaithfulSMul B K]
    [IsNoetherianRing B] [Fintype ι] [LinearOrder ι] [Finite ν] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (P : structure_data_graded_localization_algebra B ν g y) (P' : structure_data_graded_localization_algebra (fraction_subalgebra_graded_localization_algebra B K) ν g y)
    (hd : ∀ j f, P'.deriv j f = P.deriv j f) (hc : P'.grading_map = P.grading_map) (boolean_component_weight : P'.volume = P.volume) (c₀ : ι)
    (hf : P'.kaehler_condition c₀) (aeval_homogeneous_scaling_span_integrality_transcendence : smooth_at_all_points (fraction_subalgebra_graded_localization_algebra B K) y) (hg : algebraically_independent_graded_localization_algebra (fraction_subalgebra_graded_localization_algebra B K) y)
    (cone_witt_cond : ∀ 𝔪 : Ideal (fraction_subalgebra_graded_localization_algebra B K), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (fraction_subalgebra_graded_localization_algebra B K) (Set.range y) →ₐ[fraction_subalgebra_graded_localization_algebra B K] fraction_subalgebra_graded_localization_algebra B K,
        s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    {n₀ n r : ℕ} (hn₀ : ∀ (B' : Type) [CommRing B'] [Algebra (fraction_subalgebra_graded_localization_algebra B K) B'] (q m : ℕ), n₀ ≤ m →
      hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := fraction_subalgebra_graded_localization_algebra B K) y)) (Unit →₀ B'))
        (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := fraction_subalgebra_graded_localization_algebra B K) y)) (Unit →₀ B')) q m)
    (hn : n₀ ≤ n) (hp : Module.Projective B (span_power B y n)) (hr : Module.finrank B (span_power B y n) = r + 1)
    {L : Type} [Fintype L] (l : L → span_power B y (n + 2) →ₗ[B] B)
    (hl : ∃ s : L → span_power B y (n + 2), ∀ t, t = ∑ j, l j t • s j) :
    ∃ N : ℕ, 0 < N ∧ ∀ (A : Type) [Field A] (x : B →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
      LinearIndependent A fun b (j : (Fin g → ν) × Fin g × L) => x (l j.2.2
        ⟨_, P.field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y (β b))⟩) := by
  have : IsNoetherianRing (fraction_subalgebra_graded_localization_algebra B K) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B (nonZeroDivisors ℤ)) _ inferInstance
  exact uniform_independence_smooth_algebra hy P P' hd hc boolean_component_weight c₀ hf aeval_homogeneous_scaling_span_integrality_transcendence
    (fun I => vanishing_degree_one_implies_trivial hy hg I (hn₀ _ 1 n hn))
    (fun I => vanishing_degree_zero_implies_trivial hy hg I (hn₀ _ 0 n hn))
    (fun 𝔪 _ => cone_witt_cond 𝔪 inferInstance) hp hr l hl

theorem linear_independence_family_with_sigma (hS : hahn_series_homogeneous.nakayama_uniform_bound_statement) [IsNoetherianRing R] [CharZero K] [Fintype ι]
    [LinearOrder ι] [Finite ν] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, y a ≠ 0) (h_y_exists : ∀ a, σ (y a) = y a) (c₀ : ι) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (h_deformation : ∀ i, Ideal.span (Set.range fun a => algebraMap R (adjoin_inverse_eval K (h i)) (t a)) = ⊤)
    (P : ∀ i, structure_data_graded_localization_algebra (adjoin_inverse_eval K (h i)) ν g y) (P' : ∀ i, structure_data_graded_localization_algebra (fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K) ν g y)
    (hd : ∀ i j f, (P' i).deriv j f = (P i).deriv j f) (hc : ∀ i, (P' i).grading_map = (P i).grading_map)
    (boolean_component_weight : ∀ i, (P' i).volume = (P i).volume) (hf : ∀ i, (P' i).kaehler_condition c₀)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i, smooth_at_all_points (adjoin_inverse_eval K (h i)) y) (h_smooth_frac : ∀ i, smooth_at_all_points (fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K) y)
    (hg : ∀ i, algebraically_independent_graded_localization_algebra (adjoin_inverse_eval K (h i)) y) (hg' : ∀ i, algebraically_independent_graded_localization_algebra (fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K) y)
    (cone_witt_cond : ∀ i (𝔪 : Ideal (fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K)), 𝔪.IsMaximal →
      ∃ s : Algebra.adjoin (fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K) (Set.range y) →ₐ[fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K]
        fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K, s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) :
    ∃ (n r L d N : ℕ) (v : Fin L → (Fin (n + 2) → ι) → R)
      (l : ∀ i, Fin L → span_power (adjoin_inverse_eval K (h i)) y (n + 2) →ₗ[adjoin_inverse_eval K (h i)] adjoin_inverse_eval K (h i)), 0 < N ∧
      (∀ i (B' : Type) [CommRing B'] [Algebra (adjoin_inverse_eval K (h i)) B'] (q m : ℕ), n ≤ m →
        hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := adjoin_inverse_eval K (h i)) y)) (Unit →₀ B'))
          (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := adjoin_inverse_eval K (h i)) y)) (Unit →₀ B')) q m) ∧
      (∀ i, Module.Projective (adjoin_inverse_eval K (h i)) (span_power (adjoin_inverse_eval K (h i)) y n)) ∧
      (∀ i, Module.finrank (adjoin_inverse_eval K (h i)) (span_power (adjoin_inverse_eval K (h i)) y n) = r + 1) ∧
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨finsupp_single_sum y γ, finsupp_single_sum_in_chart_scheme_span _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      (∀ i, ∃ s : Fin L → span_power (adjoin_inverse_eval K (h i)) y (n + 2), ∀ u, u = ∑ j, l i j u • s j) ∧
      ∀ i (A : Type) [Field A] (x : adjoin_inverse_eval K (h i) →+* A), (N : A) ≠ 0 → ∃ β : Fin r → Fin n → ι,
        LinearIndependent A fun b (j : (Fin g → ν) × Fin g × Fin L) => x (l i j.2.2
          ⟨_, (P i).field_preserves_ideal_up_to_power hy j.1 j.2.1 c₀ (finsupp_single_sum_in_chart_scheme_span _ y (β b))⟩) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  have h_noetherian_adjoin : ∀ i, IsNoetherianRing (adjoin_inverse_eval K (h i)) := fun i => by
    have := away_is_localization hinj (hh i)
    exact IsLocalization.isNoetherianRing (Submonoid.powers (h i)) _ inferInstance
  have h_noetherian_fraction : ∀ i, IsNoetherianRing (fraction_subalgebra_graded_localization_algebra (adjoin_inverse_eval K (h i)) K) := fun i => by
    have := h_noetherian_adjoin i
    exact IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid (adjoin_inverse_eval K (h i)) (nonZeroDivisors ℤ)) _
      inferInstance
  choose n₁ hn₁ using fun i => by
    have := h_noetherian_adjoin i
    exact uniform_bound_on_fiber_powers hS hy (hg i) (aeval_homogeneous_scaling_span_integrality_transcendence i)
  choose n₂ hn₂ using fun i => by
    have := h_noetherian_fraction i
    exact uniform_bound_on_fiber_powers hS hy (hg' i) (h_smooth_frac i)
  set n := ∑ i, (n₁ i + n₂ i) with hn
  have hle : ∀ i, n₁ i + n₂ i ≤ n := fun i =>
    Finset.single_le_sum (f := fun i => n₁ i + n₂ i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_homogeneous_in_set : ∀ i (B' : Type) [CommRing B'] [Algebra (adjoin_inverse_eval K (h i)) B'] (q m : ℕ), n ≤ m →
      hahn_series_homogeneous.nakayama_inductive_step (hahn_series_homogeneous.mult_by_variable_endomorphism (RingHom.ker (aeval (R := adjoin_inverse_eval K (h i)) y)) (Unit →₀ B'))
        (hahn_series_homogeneous.homogeneous_component_submodule_tensor (RingHom.ker (aeval (R := adjoin_inverse_eval K (h i)) y)) (Unit →₀ B')) q m :=
    fun i B' _ _ q m hm => hn₁ i B' q m (by have := hle i; omega)
  have h_vf_bound : ∀ i m, n ≤ m → Module.Projective (adjoin_inverse_eval K (h i)) (span_power (adjoin_inverse_eval K (h i)) y m) := fun i m hm => by
    have := h_noetherian_adjoin i
    exact projective_from_smooth_ker_condition hy (hg i) (aeval_homogeneous_scaling_span_integrality_transcendence i) fun B' _ _ => h_homogeneous_in_set i B' 0 m hm
  obtain ⟨L, d, v, l, h_val_lt_one_10, hlv, hls⟩ :=
    projective_module_uniform_bound hinj σ hR y h_y_exists h hh t ht h_deformation (n + 2) fun i => h_vf_bound i _ (by omega)
  have hpos := finrank_positive_nonzero_element hinj c₀ (hy c₀) n
  have hr : ∀ i, Module.finrank (adjoin_inverse_eval K (h i)) (span_power (adjoin_inverse_eval K (h i)) y n) =
      Module.finrank R (span_power R y n) - 1 + 1 := fun i => by
    rw [finrank_preserved_under_injective_map hinj (hh i)]
    omega
  choose N valuation_bound_submodule_2 hN using fun i => by
    have := h_noetherian_adjoin i
    exact linear_independence_from_projective_module hy (P i) (P' i) (hd i) (hc i) (boolean_component_weight i) c₀ (hf i) (h_smooth_frac i) (hg' i)
      (cone_witt_cond i) (hn₂ i) (by have := hle i; omega) (h_vf_bound i n le_rfl) (hr i) (l i) (hls i)
  refine ⟨n, _, L, d, ∏ i, N i, v, l, Finset.prod_pos fun i _ => valuation_bound_submodule_2 i, h_homogeneous_in_set, fun i => h_vf_bound i n le_rfl, hr, h_val_lt_one_10,
    hlv, hls, fun i A _ x hx => hN i A x fun h0 => hx ?_⟩
  rw [Nat.cast_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) h0

end bounded_height_framework.gaussian_theta_transformations
