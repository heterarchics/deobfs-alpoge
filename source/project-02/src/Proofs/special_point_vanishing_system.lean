import Proofs.symmetric_square_map
import Proofs.analytic_system_height_bound
import Proofs.cone_polynomial_vanishing
import Proofs.lattice_reduction_bounds_2

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

def special_point_set (g M : ℕ) : Set (derivation_rank_kernel_structure g M → ℂ) :=
  {p | ∃ τ, height_bound_siegel_lemma τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • theta_series_zero_linear_term M τ}

noncomputable def mv_power_series_from_congruence {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K)
    (b : derivation_rank_kernel_structure g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def characterization_of_special_points : Prop :=
  ∀ g M : ℕ, def_factorial_power_bound g ≤ M → 4 ∣ M → ∀ p : derivation_rank_kernel_structure g M → ℂ, p ∈ special_point_set g M ↔
  (∃ χ, covering_condition_matrix_quadratic_forms_3 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ,
    G.IsHomogeneous (complexity_bound_B (bound_expression_g_M g M)) →
    (∀ q ∈ special_point_set g M, eval q G = 0) → eval p G = 0

def homogeneous_vanishing_coefficient_characterization : Prop :=
  ∀ g M : ℕ, def_factorial_power_bound g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (derivation_rank_kernel_structure g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ special_point_set g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ,
    d.degree ≤ bound_expression_g_M g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (mv_power_series_from_congruence M (complex_exponential_factor (2 / M ^ 2))) G) = 0)

def _root_.multivariable_power_series_bounds.System.system_nonvanishing_compact_condition {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) →
    ξ ∈ K

end matrix_quadratic_forms

end

section

namespace multivariable_power_series_bounds

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ →
    ι}

private def system_eval_scaled (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem ideal_element_has_nonvanishing_rep {p : ι → ℂ} (hp : p ∈ X.span_set) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ system_eval_scaled X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', index_map_2, neg_varpi_le_xi, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', index_map_2), mul_ne_zero hc hc', neg_varpi_le_xi, by rw [system_eval_scaled, h, smul_smul]⟩

private theorem system_value_analytic_at (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) :
    AnalyticAt ℂ (system_eval_scaled X s) x :=
  analyticAt_fst.smul ((X.system_value_analytic s _ hx).comp analyticAt_snd)

private theorem system_value_eventually_in {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, system_eval_scaled X s z ∈ X.span_set := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2,
      z.1, h1, rfl⟩

private theorem ideal_element_has_regular_function_rep (hX : X.injectivity_condition id) (hχ : X.system_nonvanishing_compact_condition χ) :
    ∀ p ∈ X.span_set, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.span_set) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := ideal_element_has_nonvanishing_rep hp
  have hd := X.h_reduced_subset hξ
  refine ⟨system_eval_scaled X s, (c, ξ), system_value_analytic_at s hd, rfl, system_value_eventually_in hc hd, ?_⟩
  rintro ⟨a, w⟩ frame_derivative_formula
  have hg := (X.system_value_analytic s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (system_eval_scaled X s) (c, ξ) = _ from hφ.fderiv] at frame_derivative_formula
    simpa using frame_derivative_formula
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem cone_closed_set [Finite γ] [Nonempty γ] (hχ : X.system_nonvanishing_compact_condition χ) :
    ∀ p ∈ closure X.span_set, (∀ c, p (χ c) ≠ 0) → p ∈ X.span_set := by
  intro p hp h0
  obtain ⟨δ, hδ, h_delta_in_p⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp
      fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm minpoly_nat_degree_ne_zero using fun s =>
    (hK s).exists_forall_le' ((X.system_value_analytic s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, system_eval_scaled X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (system_value_analytic_at s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 h_delta_in_p,
    lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := ideal_element_has_nonvanishing_rep hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 integral_valued_implies_bounded_denominator c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (minpoly_nat_degree_ne_zero s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt norm_inv_two_rat_le_one))

private theorem polynomial_vanishing_on (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.span_set, (∀ᶠ q in 𝓝[X.span_set] p, eval q G = 0) → ∀ q ∈ X.span_set, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := ideal_element_has_nonvanishing_rep hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.h_reduced_subset hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (system_eval_scaled X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (system_value_analytic_at s hx.2)
  rw [h, smul_smul]
  change eval (system_eval_scaled X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(system_value_analytic_at s hd).continuousAt, system_value_eventually_in hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.span_source_in_set {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (hX : X.injectivity_condition id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.system_nonvanishing_compact_condition χ) {p : ι →
      ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (complexity_bound_B B) →
      (∀ q ∈ X.span_set, eval q G = 0) → eval p G = 0) : p ∈ X.span_set := by
  have ne (c : γ) : ∃ q ∈ X.span_set, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : complexity_bound_B B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ complexity_bound_B B) (isHomogeneous_X_pow _ _) fun q hq => by
      simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := linear_map_from_dependence (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := complexity_bound_B B) (T := X.span_set) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (ideal_element_has_regular_function_rep hX hχ) ne (cone_closed_set hχ) polynomial_vanishing_on
      (homogeneous_system_vanishing_polynomial σ ι S B X)
  exact cone_closed_set hχ p
    (closure_membership_via_homogeneous hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end multivariable_power_series_bounds

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {g M : ℕ}

private theorem has_sum_reindexing_by_finite_partition {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D →
    Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) :
      HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v frame_derivative_formula => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v frame_derivative_formula) f]
  refine hasSum_sum_of_ne_finset_zero fun v frame_derivative_formula => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem root_of_unity_power_identity_matrix_quadratic_forms_3 (hM : M ≠ 0) (N : ℤ) :
    complex_exponential_factor (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = complex_exponential_factor (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [complex_exponential_factor, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _),
    ← complex_exp_even_integer (N / (M : ℤ) ^ 2), complex_exponential_factor, complex_exponential_factor,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem vector_component_bounded_by_degree (v : Fin g → ℤ) (i : Fin g) :
    |v i| ≤ (sym2_nat_abs_sq v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (sym2_nat_abs_sq v).degree := Finsupp.le_degree s(i, i) (sym2_nat_abs_sq v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem theta_function_transformation_law_matrix_quadratic_forms_4 (hM : M ≠ 0) (b : derivation_rank_kernel_structure g M) :
    mv_power_series_has_sum_on_set {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)}
    (mv_power_series_from_congruence M (complex_exponential_factor (2 / M ^ 2)) b) fun ξ => theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun x => complex_exponential_factor (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * multivariable_exponential_character (sym2_nat_abs_sq x) ξ else 0
  have frame_derivative_formula : ∀ l i, (M : ℂ) * shifted_polynomial_map (scale_lattice_point b) l i = v l i := fun l i => by
    simp only [shifted_polynomial_map, scale_lattice_point, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have log_height_bound : ∀ l, phase_root_of_unity b * term (scaled_symmetric_matrix M ξ) (scale_lattice_point b) l = F (v l) :=
    fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [root_of_unity_power_identity_matrix_quadratic_forms_3 hM, term, bilinear_form_expansion_matrix_quadratic_forms (frame_derivative_formula l), is_additive_to_multiplicative, mul_left_comm, mul_comm,
      phase_root_of_unity,
      ← is_additive_to_multiplicative]
    congr 2
    simp only [dotProduct, embed_real_to_complex_gaussian_sum_identities, scale_lattice_point, v, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ) b) := by
    have h := (summable_single_term_times_term hξ.2 (scale_lattice_point b) none).of_norm.hasSum.mul_left
      (phase_root_of_unity b)
    rw [auxiliary_function_symm hξ.1, ← theta_none_identity hξ.1]
    simpa only [Option.elim_none, one_mul, series_expansion_identity, Function.comp_def, ← log_height_bound] using h
  have h2 : HasSum F (theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ) b) :=
    (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have exp_nilpotent_intertiner : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ},
    (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      sym2_nat_abs_sq x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := has_sum_reindexing_by_finite_partition h2 sym2_nat_abs_sq (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => exp_nilpotent_intertiner (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_Icc.2 (abs_le.1 (vector_component_bounded_by_degree x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, mv_power_series_from_congruence, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, exp_nilpotent_intertiner he]

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {g M : ℕ}

private theorem finite_subtypes_card_bound (hM : M ≠ 0) (p : symmetry_data_matrix_quadratic_forms_4 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → pair_of_fin_functions (Fin g) M → pair_of_fin_functions (Fin g) M × Polynomial.nthRootsFinset
    (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.root_of_unity_inner_product b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| symmetry_data_matrix_quadratic_forms_4.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b =>
      congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (pair_of_fin_functions (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem phase_times_map_has_unit_norm (hM : M ≠ 0) (s : symmetry_data_matrix_quadratic_forms_4 g M) (b : pair_of_fin_functions (Fin g) M) :
    ‖s.phase b * phase_root_of_unity (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (phase_is_root_of_unity _) (by positivity), one_mul]

private theorem null_norm_equals_matrix_norm (hM : M ≠ 0) (s : symmetry_data_matrix_quadratic_forms_4 g M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : valid_kahler_potential Ω)
    (b : pair_of_fin_functions (Fin g) M) : ‖s.null Ω b‖ = ‖gauss_sum_shifted Ω (scale_lattice_point (s.map b))‖ := by
  rw [symmetry_data_matrix_quadratic_forms_4.null, auxiliary_function_symm h.1, ← mul_assoc, norm_mul, phase_times_map_has_unit_norm hM,
    one_mul]

private theorem null_norm_lower_bound_half (hM : M ≠ 0) (hL : def_factorial_power_bound g ≤ M) (s : symmetry_data_matrix_quadratic_forms_4 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : hermite_reduction_conditions Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.existence_large_norm_shift hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (null_norm_equals_matrix_norm hM _ h.symmetric_implies a).symm).trans (norm_le_pi_norm _ a)

private theorem top_form_generator_spans {s t : symmetry_data_matrix_quadratic_forms_4 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hs : s.perm_preserves_agreement_sets Ω W)
    (ht : t.perm_preserves_agreement_sets Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem system_existence_construction (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (derivation_rank_kernel_structure g M) S (bound_expression_g_M g M)) (o : S),
      X.domain = {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)} ∧
      X.domain.Nonempty ∧ X.span_set = special_point_set g M ∧ X.injectivity_condition id ∧ (∀ χ, covering_condition_matrix_quadratic_forms_3 χ →
        X.system_nonvanishing_compact_condition χ) ∧
      (∀ ξ, X.value o ξ = theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : derivation_rank_kernel_structure g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := finite_subtypes_card_bound (g := g) hM symmetry_data_matrix_quadratic_forms_4.bidirectional_relation
  let := Fintype.ofFinite {s : symmetry_data_matrix_quadratic_forms_4 g M // s.bidirectional_relation}
  have pair_relation_def : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (derivation_rank_kernel_structure g M) {s : symmetry_data_matrix_quadratic_forms_4 g M // s.bidirectional_relation}
    (bound_expression_g_M g M) :=
    { domain := {ξ | valid_kahler_potential (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | hermite_reduction_conditions (scaled_symmetric_matrix M ξ)}
      value := fun s ξ => s.1.null (scaled_symmetric_matrix M ξ)
      pos := by unfold bound_expression_g_M; positivity
      sym2_card_le_succ_sq := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      finite_cardinality_bound_twist_data_group_structure := by
        rw [← Nat.card_eq_fintype_card, bound_expression_g_M]
        omega
      isOpen := is_open_positive_definite_set
      isPreconnected := is_preconnected_positive_definite_set
      h_reduced_subset := fun ξ hξ => hermite_reduction_conditions.symmetric_implies hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positivity_preserved_under_imaginary_shift hξ ht
      weakly_holomorphic_modular_forms := fun s b => by
        refine ((((theta_modular_invariance_main g M (s.1.map b) none).scaled_filtration_mul (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, phase_is_root_of_unity (s.1.map b)⟩)).scaled_filtration_mul (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.root_of_unity_inner_product b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by
              nlinarith))
        rw [symmetry_data_matrix_quadratic_forms_4.null, auxiliary_function_symm hξ.1, theta_none_identity hξ.1,
          Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨index_map_2, rfl⟩ := surjectivity_of_matrix_map hM k₁.1
        exact ⟨index_map_2, k₁, top_form_generator_spans h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := image_decomposition_System h₁
        obtain ⟨t, k₃, k₄⟩ := even_M_section_existence hM h₂ h₁ k₂
        obtain ⟨index_map_2, rfl⟩ := surjectivity_of_matrix_map hM k₁.symm
        exact ⟨⟨t, k₃⟩, index_map_2, k₁, top_form_generator_spans h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((lattice_set_is_countable g).imaginary_part_bound _ hξ).shift (by
          simpa using pair_relation_def) (B := bound_expression_g_M g M)
          (by rw [bound_expression_g_M]; omega) ht
        have k := imaginary_part_coercivity.sign_of_bool (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [null_norm_equals_matrix_norm hM _ k, ← kernel_none_symm k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ bound_expression_g_M g M :=
          Nat.cast_le.2 (by rw [bound_expression_g_M]; omega)
        push_cast at e
        refine (kernel_norm_bound_matrix_quadratic_forms pair_relation_def im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (null_norm_lower_bound_half hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := symmetry_data_matrix_quadratic_forms_4.exists_special_relation (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : valid_kahler_potential (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
      ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := surjectivity_of_matrix_map hM h.1
    exact ⟨ξ, show valid_kahler_potential (scaled_symmetric_matrix M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := surjectivity_of_matrix_map hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine sym2_to_matrix_injective hM (hermite_reduction_conditions.symmetric_matrix_is_zero hξ hL (operator_symmetry v)
      (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * phase_root_of_unity (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, phase_times_map_has_unit_norm hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * phase_root_of_unity (s.1.map a))⁻¹
    simp only [X, id, symmetry_data_matrix_quadratic_forms_4.null, auxiliary_function_symm (operator_symmetry _),
      ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [matrix_map_linearity] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, is_compact_preimage_under_map hM (set_property_bounded_compact g (C / (δ * (1 / 2)) / ρ)),
      fun ξ hξ => hξ.1.symmetric_implies,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (null_norm_lower_bound_half hM hL s.1 hξ.1)),
        fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.symmetric_approximation_existence χ hχ (local_contribution_at_prime 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (null_norm_lower_bound_half hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((null_norm_equals_matrix_norm hM _ (hermite_reduction_conditions.symmetric_implies hξ) _).trans_le (hermite_reduction_conditions.hermite_lattice_point_norm_bound hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by
      positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * trace_imaginary (scaled_symmetric_matrix M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e =>
      ?_) _).symm⟩
    simpa [e] using phase_times_map_has_unit_norm hM s.1 j

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

private theorem bound_implies_nonzero {g M : ℕ} (h : def_factorial_power_bound g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) h).ne'

theorem characterization_of_special_points_main : characterization_of_special_points := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ :=
      exists_injective_map_nonvanishing theta_function_multiplicative_recurrence theta_series_nonvanishing_entry (bound_implies_nonzero hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [auxiliary_function_symm hτ.1]
    exact mul_ne_zero (complex_exp_never_zero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, derivative_injectivity, proper, -⟩ := system_existence_construction hL h₄
    rw [← cone] at h ⊢
    exact X.span_source_in_set derivative_injectivity (proper χ hχ) h₀ h

theorem vanishing_coefficient_criterion_matrix_quadratic_forms_3 : homogeneous_vanishing_coefficient_characterization := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := system_existence_construction hL h₄
  rw [← cone]
  refine X.polynomial_vanishing_coefficient_characterization ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact theta_function_transformation_law_matrix_quadratic_forms_4 (bound_implies_nonzero hL) b

end matrix_quadratic_forms

end
