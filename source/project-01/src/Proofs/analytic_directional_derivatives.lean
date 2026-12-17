import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

section Deriv

variable {r p N : ℕ}

def directional_derivative_iterated_derivatives_and_monomial_identities (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) :
    (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ :=
  fun y => fderiv ℂ h y v

theorem directional_derivative_analytic {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) : AnalyticAt ℂ (directional_derivative_iterated_derivatives_and_monomial_identities v h) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hh.fderiv

theorem iterated_directional_derivative_analytic_iterated_derivatives_and_monomial_identities {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ}
    {x : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)} (hh : AnalyticAt ℂ h x)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    AnalyticAt ℂ ((directional_derivative_iterated_derivatives_and_monomial_identities v)^[i] h) x := by
  induction i with
  | zero => simpa using hh
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact directional_derivative_analytic ih v

def coordinate_truncation_linear_map (j : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := truncate_below j
  map_add' := by
    intro a b; funext i; simp only [truncate_below, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro c a; funext i; simp only [truncate_below, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

def conjugated_coordinate_update (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ) :
    ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) →L[ℂ] ((Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :=
  (ContinuousLinearMap.fst ℂ _ _).prod
    ((ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _).prod
      (LinearMap.toContinuousLinearMap (A.symm.toLinearMap ∘ₗ coordinate_truncation_linear_map j ∘ₗ A.toLinearMap) ∘L
        ContinuousLinearMap.snd ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _))

theorem conjugated_coordinate_update_eval (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (j : ℕ)
    (w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    conjugated_coordinate_update A j w = (w.1, w.2.1, A.symm (truncate_below j (A w.2.2))) := rfl

theorem invariant_under_directional_derivative {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : depends_on_finitely_many_coords A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (ratio_le_sum_cross : conjugated_coordinate_update A j v = v) : depends_on_finitely_many_coords A j (directional_derivative_iterated_derivatives_and_monomial_identities v h) := by
  have e : h =ᶠ[𝓝 0] h ∘ conjugated_coordinate_update A j := hd
  have e' := e.fderiv (𝕜 := ℂ)
  have hc : Tendsto (conjugated_coordinate_update (r := r) (p := p) A j) (𝓝 0) (𝓝 0) := by
    simpa using (conjugated_coordinate_update (r := r) (p := p) A j).continuous.tendsto 0
  have ha : ∀ᶠ y in 𝓝 0, AnalyticAt ℂ h (conjugated_coordinate_update A j y) := hc.eventually hh.eventually_analyticAt
  unfold depends_on_finitely_many_coords
  filter_upwards [e', ha] with y hy hay
  simp only [directional_derivative_iterated_derivatives_and_monomial_identities]
  rw [hy, fderiv_comp y hay.differentiableAt (conjugated_coordinate_update A j).differentiableAt, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, ratio_le_sum_cross]
  rfl

theorem iterated_derivative_invariant {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {j : ℕ}
    {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0) (hd : depends_on_finitely_many_coords A j h)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (ratio_le_sum_cross : conjugated_coordinate_update A j v = v) (i : ℕ) :
    depends_on_finitely_many_coords A j ((directional_derivative_iterated_derivatives_and_monomial_identities v)^[i] h) := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact invariant_under_directional_derivative (iterated_directional_derivative_analytic_iterated_derivatives_and_monomial_identities hh v i) ih v ratio_le_sum_cross

theorem deriv_line_equals_fderiv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    ∀ᶠ u in 𝓝 (0 : ℂ), deriv (fun u : ℂ => h (u • v)) u = directional_derivative_iterated_derivatives_and_monomial_identities v h (u • v) := by
  have hc : Tendsto (fun u : ℂ => u • v) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun u : ℂ => u • v := continuous_id.smul continuous_const
    have := hcont.tendsto 0
    rwa [zero_smul] at this
  filter_upwards [hc.eventually hh.eventually_analyticAt] with u hu
  have h1 : HasDerivAt (fun u : ℂ => u • v) ((1 : ℂ) • v) u := (hasDerivAt_id u).smul_const v
  have h2 := hu.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rw [one_smul] at h2
  exact h2.deriv

def gl_integral_lift (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ) (i : ℕ) : ℂ → ℂ :=
  fun u => (directional_derivative_iterated_derivatives_and_monomial_identities v)^[i] h (u • v)

theorem deriv_of_iterated_restriction {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    deriv (gl_integral_lift v h i) =ᶠ[𝓝 0] gl_integral_lift v h (i + 1) := by
  filter_upwards [deriv_line_equals_fderiv (iterated_directional_derivative_analytic_iterated_derivatives_and_monomial_identities hh v i) v] with u hu
  show deriv (fun u => (directional_derivative_iterated_derivatives_and_monomial_identities v)^[i] h (u • v)) u = (directional_derivative_iterated_derivatives_and_monomial_identities v)^[i + 1] h (u • v)
  rw [hu, Function.iterate_succ_apply']

theorem iterated_restriction_equals_iterated_deriv {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ) :
    gl_integral_lift v h i =ᶠ[𝓝 0] iteratedDeriv i (gl_integral_lift v h 0) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    exact (deriv_of_iterated_restriction hh v i).symm.trans ih.deriv

theorem vanishing_propagates_forward {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) (i : ℕ)
    (h0 : gl_integral_lift v h i =ᶠ[𝓝 0] fun _ => (0 : ℂ)) (k : ℕ) :
    gl_integral_lift v h (i + k) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have := ih.deriv
    rw [deriv_const'] at this
    exact (deriv_of_iterated_restriction hh v (i + k)).symm.trans this

theorem nonvanishing_some_derivative {h : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) → ℂ} (hh : AnalyticAt ℂ h 0)
    (v : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ))
    (kernel_nonzero : ¬ gl_integral_lift v h 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ)) : ∃ d, gl_integral_lift v h d 0 ≠ 0 := by
  by_contra hcon
  simp only [not_exists, ne_eq, not_not] at hcon
  apply kernel_nonzero
  have hg : AnalyticAt ℂ (gl_integral_lift v h 0) 0 := by
    have hl : AnalyticAt ℂ (fun u : ℂ => u • v) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp_of_eq hh hl (by simp)
  obtain ⟨R, hR, h_main_apply⟩ := hg.exists_ball_analyticOnNhd
  have hd : ∀ n, iteratedDeriv n (gl_integral_lift v h 0) 0 = 0 := fun n =>
    ((iterated_restriction_equals_iterated_deriv hh v n).eq_of_nhds).symm.trans (hcon n)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR] with z hz
  rw [← Complex.taylorSeries_eq_on_ball' hz h_main_apply.differentiableOn]
  simp [hd]

end Deriv

section valuation_pullback_relations

variable {N : ℕ}

theorem standard_basis_matrix_is_identity (j : ℕ) (i : Fin N) : moment_generating_function N j i = if (i : ℕ) = j then 1 else 0 := rfl

theorem shear_map (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (s : ℕ) (hs : s < N) (w : Fin N → ℂ)
    (hw0 : A w ⟨s, hs⟩ ≠ 0) (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0) :
    ∃ A' : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ), A'.symm (moment_generating_function N s) = w ∧
      (∀ j : ℕ, j < s → A'.symm (moment_generating_function N j) = A.symm (moment_generating_function N j)) ∧
      ∀ j : ℕ, j ≤ s → ∀ t, A'.symm (truncate_below j (A' t)) = A.symm (truncate_below j (A t)) := by
  set c0 := A w ⟨s, hs⟩ with hc0
  set v : Fin N → ℂ := A w - moment_generating_function N s with ratio_le_sum_cross
  have hvs : v ⟨s, hs⟩ = c0 - 1 := by simp [ratio_le_sum_cross, standard_basis_matrix_is_identity, hc0]
  have valuation_lt_one_iff_2 : ∀ i : Fin N, (i : ℕ) < s → v i = 0 := by
    intro i hi
    have : (i : ℕ) ≠ s := by omega
    simp [ratio_le_sum_cross, standard_basis_matrix_is_identity, hw1 i hi, this]
  let M : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u + u ⟨s, hs⟩ • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let Mi : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun u => u - (u ⟨s, hs⟩ / c0) • v
      map_add' := by intro a b; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      map_smul' := by
        intro c a; funext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hM : ∀ u, M u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have he_applied : ∀ u, Mi u = u - (u ⟨s, hs⟩ / c0) • v := fun u => rfl
  have h1 : M.comp Mi = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, he_applied, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  have h2 : Mi.comp M = LinearMap.id := by
    apply LinearMap.ext; intro u; funext i
    simp only [LinearMap.comp_apply, hM, he_applied, LinearMap.id_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hvs]
    field_simp
    ring
  let linear_equiv_of_map : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofLinearMap M Mi h1 h2
  have norm_sum_eq_m : ∀ u, linear_equiv_of_map u = u + u ⟨s, hs⟩ • v := fun u => rfl
  have hcomm : ∀ j : ℕ, j ≤ s → ∀ u, linear_equiv_of_map (truncate_below j u) = truncate_below j (linear_equiv_of_map u) := by
    intro j hj u; funext i
    simp only [norm_sum_eq_m, truncate_below, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsj : ¬ ((⟨s, hs⟩ : Fin N) : ℕ) < j := by simp; omega
    rw [if_neg hsj]
    split_ifs with hi
    · rw [valuation_lt_one_iff_2 i (by omega)]; ring
    · rfl
  refine ⟨A.trans linear_equiv_of_map.symm, ?_, ?_, ?_⟩
  · rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, norm_sum_eq_m]
    have : moment_generating_function N s ⟨s, hs⟩ = 1 := by simp [standard_basis_matrix_is_identity]
    rw [this, one_smul, ratio_le_sum_cross, add_sub_cancel, LinearEquiv.symm_apply_apply]
  · intro j hj
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, norm_sum_eq_m]
    have : moment_generating_function N j ⟨s, hs⟩ = 0 := by simp [standard_basis_matrix_is_identity]; omega
    rw [this, zero_smul, add_zero]
  · intro j hj t
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, LinearEquiv.trans_apply, hcomm j hj,
      LinearEquiv.apply_symm_apply]

end valuation_pullback_relations

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem finish (h_transfer_property_3 : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) (finite_cover_decomp : finite_cover_decomposition_property) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop)
    {S : ultrafilter_limit_homomorphism N ℓ} {π : sieve_parameter_conditions ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : growth_param_conditions T S) (h_exists_base : Base T S) (h_extra_param : admissible_frame_data T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : depends_on_finitely_many_coords A s Φ) (hz : is_pull_family S (fun m x => Φ (π.arg m x) = 0))
    (hs : s < N) (w : Fin N → ℂ) (hw0 : A w ⟨s, hs⟩ ≠ 0)
    (hw1 : ∀ i : Fin N, (i : ℕ) < s → A w i = 0)
    (kernel_nonzero : ¬ (fun u : ℂ => Φ (0, 0, u • w)) =ᶠ[𝓝 0] fun _ => (0 : ℂ)) :
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧ bounded_computable_fn T S' (s + 1) := by
  classical
  set v0 : π.W N := (0, 0, w) with cons_le_sum_pairs
  have has_deriv_at_smul_single : ∀ u : ℂ, u • v0 = ((0 : Fin π.r → ℂ), (0 : Fin π.p → ℂ), u • w) := by
    intro u; simp [cons_le_sum_pairs, Prod.smul_mk]
  have hgl : ∀ k : ℕ, gl_integral_lift v0 Φ k = fun u => (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[k] Φ (0, 0, u • w) := by
    intro k; funext u; simp only [gl_integral_lift, has_deriv_at_smul_single]
  have hne' : ¬ gl_integral_lift v0 Φ 0 =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    rw [hgl 0]; simpa using kernel_nonzero
  have h_truncate_below_eq : truncate_below s (A w) = A w := by
    funext i; simp only [truncate_below]; split_ifs with h
    · exact (hw1 i h).symm
    · rfl
  have h_group : conjugated_coordinate_update (r := π.r) (p := π.p) A s v0 = v0 := by
    rw [conjugated_coordinate_update_eval]; simp [cons_le_sum_pairs, h_truncate_below_eq]
  obtain ⟨d, hd⟩ := nonvanishing_some_derivative hΦ v0 hne'
  have moller_character_formula : (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[d] Φ 0 ≠ 0 := by simpa [gl_integral_lift] using hd
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ y in 𝓝 (0 : π.W N), (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[d] Φ y ≠ 0 :=
    (iterated_directional_derivative_analytic_iterated_derivatives_and_monomial_identities hΦ v0 d).continuousAt.eventually_ne moller_character_formula
  have h_main_implication_7 := h_transfer_property_3 N ℓ T hT S π _ h_exists_base h_extra_param.2.1 aeval_homogeneous_scaling_independence_valuation
  let F : Fin d → ultrafilter_limit_homomorphism N ℓ := fun i m => (S m).filter (fun x =>
    (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧ (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0)
  have hcov : ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∃ i, x ∈ F i m := by
    filter_upwards [hz, h_main_implication_7] with m hm1 exponential_inverse_for_level_two x hx
    have h1 := hm1 x hx
    have h2 := (exponential_inverse_for_level_two x hx).self_of_nhds
    have hex : ∃ k, (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[k] Φ (π.arg m x) ≠ 0 := ⟨d, h2⟩
    have transition_matrix_existence : Nat.find hex ≠ 0 := by
      intro h0
      have := Nat.find_spec hex
      rw [h0, Function.iterate_zero, id] at this
      exact this h1
    have factorial_divisibility_preservation : Nat.find hex ≤ d := Nat.find_min' hex h2
    refine ⟨⟨Nat.find hex - 1, by omega⟩, ?_⟩
    simp only [F, Finset.mem_filter]
    refine ⟨hx, ?_, ?_⟩
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simpa using this
    · have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      simp only [e]; exact Nat.find_spec hex
  obtain ⟨i, S', hsub, h_cover_bound_2, h_smooth_function_exists⟩ := finite_cover_decomp (X N ℓ) T hT S (Fin d) F hB hcov
  obtain ⟨A', h_a'_prop, unipotent_component, h_upper_unipotent⟩ := shear_map A s hs w hw0 hw1
  have is_pull_family_4 : is_pull_family S' (fun m x => (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[(i : ℕ)] Φ (π.arg m x) = 0 ∧
      (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[(i : ℕ) + 1] Φ (π.arg m x) ≠ 0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_smooth_function_exists m hx)).2
  have h_dep_equiv : ∀ j : ℕ, j ≤ s → ∀ f : π.W N → ℂ, depends_on_finitely_many_coords A' j f ↔ depends_on_finitely_many_coords A j f := by
    intro j hj f; unfold depends_on_finitely_many_coords; simp only [h_upper_unipotent j hj]
  refine ⟨S', hsub, h_cover_bound_2, π, A', fun j => if h : (j : ℕ) < s then P ⟨j, h⟩ else
    (directional_derivative_iterated_derivatives_and_monomial_identities v0)^[(i : ℕ)] Φ, ?_⟩
  refine ⟨by omega, fun C => holds_respects_refinement (h_extra_param.2.1 C) hsub, fun j => ?_⟩
  by_cases hj : (j : ℕ) < s
  · dsimp only
    rw [dif_pos hj]
    obtain ⟨h1, h2, h3, h4⟩ := h_extra_param.2.2 ⟨j, hj⟩
    refine ⟨h1, (h_dep_equiv j hj.le _).2 h2, ?_, ?_⟩
    · rw [unipotent_component j hj]; exact h3
    · rw [unipotent_component j hj]; exact holds_respects_refinement h4 hsub
  · have hjs : (j : ℕ) = s := by omega
    dsimp only
    rw [dif_neg hj]
    refine ⟨iterated_directional_derivative_analytic_iterated_derivatives_and_monomial_identities hΦ v0         i, ?_, ?_, ?_⟩
    · rw [hjs, h_dep_equiv s le_rfl]
      exact iterated_derivative_invariant hΦ hD v0 h_group i
    · rw [hjs, h_a'_prop]
      intro h0
      have k_nonneg_2 : gl_integral_lift v0 Φ i =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by rw [hgl]; exact h0
      have := (vanishing_propagates_forward hΦ v0      i k_nonneg_2 (d - i)).self_of_nhds
      have fiber_product_construction : (i : ℕ) + (d - i) = d := by omega
      rw [fiber_product_construction] at this
      exact hd this
    · rw [hjs, h_a'_prop]
      refine is_pull_family_4.mono fun m hm x hx => ⟨(hm x hx).1, ?_⟩
      have := (hm x hx).2
      rw [Function.iterate_succ_apply'] at this
      exact this

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem add_mul_single_index_vector_analyticity (a b : ℂ) : e_anticommutation (a + b) = e_anticommutation a * e_anticommutation b := by
  unfold e_anticommutation; rw [← Complex.exp_add]; ring_nf

theorem exponential_nonzero_iterated_derivatives_and_monomial_identities (a : ℂ) : e_anticommutation a ≠ 0 := Complex.exp_ne_zero _

theorem exponential_subtraction_quotient (a b : ℂ) : e_anticommutation (a - b) = e_anticommutation a / e_anticommutation b := by
  rw [eq_div_iff (exponential_nonzero_iterated_derivatives_and_monomial_identities b), ← add_mul_single_index_vector_analyticity, sub_add_cancel]

theorem q_param_norm_formula (a : ℂ) : ‖e_anticommutation a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold e_anticommutation; rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

theorem exponential_nat_mul (n : ℕ) (a : ℂ) : e_anticommutation ((n : ℂ) * a) = e_anticommutation a ^ n := by
  unfold e_anticommutation; rw [← Complex.exp_nat_mul]; ring_nf

theorem exponential_finset_sum_product {ι : Type} (s : Finset ι) (f : ι → ℂ) : e_anticommutation (∑ i ∈ s, f i) = ∏ i ∈ s, e_anticommutation (f i) := by
  unfold e_anticommutation; rw [Finset.mul_sum, Complex.exp_sum]

theorem mono_eq_product_powers {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) : mono v α = ∏ i, v i ^ α i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem mono_additive_in_exponents {ι : Type} (v : ι → ℂ) (a b : ι →₀ ℕ) : mono v (a + b) = mono v a * mono v b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mono_nonzero_of_nonzero_values {ι : Type} [Fintype ι] {v : ι → ℂ} (ratio_le_sum_cross : ∀ i, v i ≠ 0) (α : ι →₀ ℕ) :
    mono v α ≠ 0 := by
  rw [mono_eq_product_powers]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ratio_le_sum_cross i)

theorem mono_norm_formula {ι : Type} [Fintype ι] (v : ι → ℂ) (α : ι →₀ ℕ) :
    ‖mono v α‖ = ∏ i, ‖v i‖ ^ α i := by
  rw [mono_eq_product_powers, norm_prod]; simp [norm_pow]

theorem mono_multiplication_law {ι : Type} [Fintype ι] (v w : ι → ℂ) (α : ι →₀ ℕ) :
    mono (fun i => v i * w i) α = mono v α * mono w α := by
  rw [mono_eq_product_powers, mono_eq_product_powers, mono_eq_product_powers, ← Finset.prod_mul_distrib]; simp [mul_pow]

def degree_2 {ι : Type} (α : ι →₀ ℕ) : ℕ := α.sum fun _ n => n

theorem finsupp_degree_eq_sum_monomial_lemmas {ι : Type} [Fintype ι] (α : ι →₀ ℕ) : degree_2 α = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

theorem mono_scalar_mul_degree {ι : Type} [Fintype ι] (u : ℂ) (v : ι → ℂ) (α : ι →₀ ℕ) :
    mono (u • v) α = u ^ degree_2 α * mono v α := by
  rw [mono_eq_product_powers, mono_eq_product_powers, finsupp_degree_eq_sum_monomial_lemmas, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem mono_decomposition {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β : Fin π.p →₀ ℕ) :
    mono (π.nonunit_iff_has_zero m E) β = mono (π.c m) β * e_anticommutation (∑ i, ((sum_lo_sq_times π.κ β i : ℚ) : ℂ) * E i) := by
  have h1 : π.nonunit_iff_has_zero m E = fun j => π.c m j * e_anticommutation (∑ i, ((π.κ j i : ℚ) : ℂ) * E i) := rfl
  rw [h1, mono_multiplication_law]
  congr 1
  rw [mono_eq_product_powers]
  simp only [← exponential_nat_mul, ← exponential_finset_sum_product]
  congr 1
  unfold sum_lo_sq_times
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
    Rat.cast_natCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem abs_tendsto_infinity_implies_sign {f : ℕ → ℝ} (h : Tendsto (fun m => |f m|) graded_data_structure atTop) :
    Tendsto f graded_data_structure atTop ∨ Tendsto (fun m => -f m) graded_data_structure atTop := by
  have h0 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), 0 ≤ f m ∨ f m < 0 :=
    Filter.Eventually.of_forall fun m => le_or_gt 0 (f m)
  rcases (Ultrafilter.eventually_or).mp h0 with h1 | h1
  · left
    exact h.congr' (h1.mono fun m hm => abs_of_nonneg hm)
  · right
    exact h.congr' (h1.mono fun m hm => abs_of_neg hm)

theorem eventually_nonempty_stratum {α : Type} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop) {S : finite_set_sequence α}
    (hB : growth_param_conditions T S) : ∀ᶠ m in graded_data_structure, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  filter_upwards [h, hT.eventually_ge_atTop 1] with m hm h1
  have : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith) η
  have : 0 < (S m).card := by exact_mod_cast this.trans_le hm
  exact Finset.card_pos.mp this

theorem no_vanishing_continuous_function (h_transfer_property_3 : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop) {S : ultrafilter_limit_homomorphism N ℓ}
    {π : sieve_parameter_conditions ℓ} (hB : growth_param_conditions T S) (h_exists_base : Base T S) (hA : good_sequence_properties T π S) {Φ : π.W N → ℂ}
    (hΦ : ContinuousAt Φ 0) (h0 : Φ 0 ≠ 0) (hz : is_pull_family S (fun m x => Φ (π.arg m x) = 0)) : False := by
  have aeval_homogeneous_scaling_independence_valuation : ∀ᶠ y in 𝓝 (0 : π.W N), Φ y ≠ 0 := hΦ.eventually_ne h0
  have h_main_implication_7 := h_transfer_property_3 N ℓ T hT S π _ h_exists_base hA aeval_homogeneous_scaling_independence_valuation
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((h_main_implication_7.and hz).and (eventually_nonempty_stratum hT hB)).exists
  obtain ⟨x, hx⟩ := h3
  exact (h1 x hx).self_of_nhds (h2 x hx)

theorem append_tendsto_zero {a b : ℕ} (f : ℕ → Fin a → ℂ) (g : ℕ → Fin b → ℂ)
    (hf : Tendsto f graded_data_structure (𝓝 0)) (hg : Tendsto g graded_data_structure (𝓝 0)) :
    Tendsto (fun m => Fin.append (f m) (g m)) graded_data_structure (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]; exact tendsto_pi_nhds.mp hf i
  · simp only [Fin.append_right, Pi.zero_apply]; exact tendsto_pi_nhds.mp hg i

def partition_extend_lam {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ graded_data_structure (𝓝 0)) : sieve_parameter_conditions ℓ where
  r := π.r + k
  p := π.p
  lam := fun m => Fin.append (π.lam m) (μ m)
  c := π.c
  κ := π.κ
  parameter_c_is_nonzero := π.parameter_c_is_nonzero
  lam_tendsto_at_top_sieve_tower_construction := append_tendsto_zero _ _ π.lam_tendsto_at_top_sieve_tower_construction hμ

theorem extend_lam_preserves_monomial {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (k : ℕ) (μ : ℕ → Fin k → ℂ) (hμ : Tendsto μ graded_data_structure (𝓝 0)) :
    (partition_extend_lam π k μ hμ).nonunit_iff_has_zero = π.nonunit_iff_has_zero := rfl

theorem extend_lam_preserves_approximation {N ℓ : ℕ} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism N ℓ} {π : sieve_parameter_conditions ℓ} (k : ℕ) (μ : ℕ → Fin k → ℂ)
    (hμ : Tendsto μ graded_data_structure (𝓝 0)) (h : good_sequence_properties T π S) : good_sequence_properties T (partition_extend_lam π k μ hμ) S := h

def partition_extend_constants {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) : sieve_parameter_conditions ℓ where
  r := π.r
  p := π.p + k
  lam := π.lam
  c := fun m => Fin.append (π.c m) (c' m)
  κ := Fin.append π.κ κ'
  parameter_c_is_nonzero := by
    intro m j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.append_left]; exact π.parameter_c_is_nonzero m i
    · simp only [Fin.append_right]; exact hc m i
  lam_tendsto_at_top_sieve_tower_construction := π.lam_tendsto_at_top_sieve_tower_construction

theorem extend_constants_monomial_formula {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (k : ℕ) (c' : ℕ → Fin k → ℂ) (κ' : Fin k → Fin ℓ → ℚ)
    (hc : ∀ m i, c' m i ≠ 0) (m : ℕ) (E : Fin ℓ → ℂ) :
    (partition_extend_constants π k c' κ' hc).nonunit_iff_has_zero m E =
      Fin.append (π.nonunit_iff_has_zero m E) (fun i => c' m i * e_anticommutation (∑ l, ((κ' i l : ℚ) : ℂ) * E l)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [sieve_parameter_conditions.nonunit_iff_has_zero, partition_extend_constants, Fin.append_left]
  · simp [sieve_parameter_conditions.nonunit_iff_has_zero, partition_extend_constants, Fin.append_right]

theorem extend_constants_preserves_approximation {N ℓ : ℕ} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism N ℓ} {π : sieve_parameter_conditions ℓ} (k : ℕ) (c' : ℕ → Fin k → ℂ)
    (κ' : Fin k → Fin ℓ → ℚ) (hc : ∀ m i, c' m i ≠ 0) (h : good_sequence_properties T π S)
    (hn : ∀ C : ℝ, is_pull_family S (fun m x => ∀ i,
      ‖c' m i * e_anticommutation (∑ l, ((κ' i l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C))) :
    good_sequence_properties T (partition_extend_constants π k c' κ' hc) S := by
  intro C
  filter_upwards [h C, hn C] with m h1 h2 x hx
  rw [extend_constants_monomial_formula]
  have h0 : 0 ≤ T m ^ (-C) := (norm_nonneg _).trans (h1 x hx)
  refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact (norm_le_pi_norm _ i).trans (h1 x hx)
  · rw [Fin.append_right]; exact h2 x hx i

def drop_prefix_x (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : Fin (N - s) → ℂ := fun k => u ⟨s + k, by omega⟩

def pad_prefix (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : Fin N → ℂ :=
  fun i => if h : s ≤ (i : ℕ) then c ⟨i - s, by omega⟩ else 0

theorem drop_pad_roundtrip (s : ℕ) {N : ℕ} (c : Fin (N - s) → ℂ) : drop_prefix_x s (pad_prefix s c) = c := by
  funext k; simp [drop_prefix_x, pad_prefix]

theorem pad_drop_equals_truncate_below (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : pad_prefix s (drop_prefix_x s u) = truncate_below s u := by
  funext i; simp only [pad_prefix, drop_prefix_x, truncate_below]
  by_cases h : s ≤ (i : ℕ)
  · rw [dif_pos h, if_neg (by omega)]; congr 1; ext; simp; omega
  · rw [dif_neg h, if_pos (by omega)]

theorem drop_pad_shift_idempotent (s : ℕ) {N : ℕ} (u : Fin N → ℂ) : drop_prefix_x s (truncate_below s u) = drop_prefix_x s u := by
  funext k; simp [drop_prefix_x, truncate_below]

theorem truncation_smul_iterated_derivatives_and_monomial_identities (s : ℕ) {N : ℕ} (a : ℂ) (u : Fin N → ℂ) : drop_prefix_x s (a • u) = a • drop_prefix_x s u := rfl

theorem truncation_zero_iterated_derivatives_and_monomial_identities (s : ℕ) {N : ℕ} : drop_prefix_x s (0 : Fin N → ℂ) = 0 := rfl

def truncation_linear_map_iterated_derivatives_and_monomial_identities (s : ℕ) {N : ℕ} : (Fin N → ℂ) →ₗ[ℂ] (Fin (N - s) → ℂ) where
  toFun := drop_prefix_x s
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def pad_linear_map (s : ℕ) {N : ℕ} : (Fin (N - s) → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun := pad_prefix s
  map_add' := by intro a b; funext i; simp only [pad_prefix, Pi.add_apply]; split_ifs <;> simp
  map_smul' := by
    intro a b; funext i; simp only [pad_prefix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem linear_map_is_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : E →ₗ[ℂ] F) (x : E) : AnalyticAt ℂ L x := by
  have := (LinearMap.toContinuousLinearMap L).analyticAt x
  rwa [LinearMap.coe_toContinuousLinearMap'] at this

theorem monomial_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (hf : ∀ i, AnalyticAt ℂ (fun y => f y i) x) (α : ι →₀ ℕ) :
    AnalyticAt ℂ (fun y => mono (f y) α) x := by
  simp only [mono_eq_product_powers]
  exact Finset.analyticAt_fun_prod _ fun i _ => (hf i).pow _

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem pi_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type} [Fintype ι]
    {f : E → ι → ℂ} {x : E} (h : ∀ i, AnalyticAt ℂ (fun y => f y i) x) : AnalyticAt ℂ f x :=
  analyticAt_pi_iff.mpr h

def val_parametric {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (β : Fin p →₀ ℕ) : ℝ := ∑ j, (β j : ℝ) * u m j

def growth_rate_ordering {p : ℕ} (u : ℕ → Fin p → ℝ) (β β' : Fin p →₀ ℕ) : Prop :=
  Tendsto (fun m => val_parametric u m β' - val_parametric u m β) graded_data_structure atTop

theorem weighted_exponent_sum_additive {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) (a b : Fin p →₀ ℕ) :
    val_parametric u m (a + b) = val_parametric u m a + val_parametric u m b := by
  simp [val_parametric, add_mul, Finset.sum_add_distrib]

theorem weighted_exponent_sum_zero {p : ℕ} (u : ℕ → Fin p → ℝ) (m : ℕ) : val_parametric u m 0 = 0 := by simp [val_parametric]

theorem growth_order_is_strict_total_order {p : ℕ} {u : ℕ → Fin p → ℝ}
    (hu : ∀ γ : Fin p → ℤ, γ ≠ 0 → Tendsto (fun m => |∑ j, (γ j : ℝ) * u m j|) graded_data_structure atTop) :
    IsStrictTotalOrder (Fin p →₀ ℕ) (growth_rate_ordering u) where
  trichotomous a b hab hba := by
    by_contra kernel_nonzero
    let γ : Fin p → ℤ := fun j => (b j : ℤ) - a j
    have hγ : γ ≠ 0 := by
      intro h; apply kernel_nonzero; ext j
      have := congrFun h j
      simp only [γ, Pi.zero_apply, sub_eq_zero] at this
      exact_mod_cast this.symm
    have key : (fun m => ∑ j, (γ j : ℝ) * u m j) = fun m => val_parametric u m b - val_parametric u m a := by
      funext m; simp [γ, val_parametric, sub_mul, Finset.sum_sub_distrib]
    rcases abs_tendsto_infinity_implies_sign (hu γ hγ) with h | h
    · rw [key] at h; exact hab h
    · apply hba
      unfold growth_rate_ordering
      refine h.congr fun m => ?_
      have := congrFun key m
      rw [this]; ring
  irrefl a h := by
    unfold growth_rate_ordering at h
    simp only [sub_self] at h
    exact not_tendsto_const_atTop (0 : ℝ) graded_data_structure h
  trans a b c h1 h2 := by
    unfold growth_rate_ordering at *
    rw [tendsto_atTop] at *
    intro x
    filter_upwards [h1 (x / 2), h2 (x / 2)] with m hm1 exponential_inverse_for_level_two
    linarith

theorem growth_order_add_right_cancel {p : ℕ} {u : ℕ → Fin p → ℝ} {a b : Fin p →₀ ℕ} (c : Fin p →₀ ℕ)
    (h : growth_rate_ordering u a b) : growth_rate_ordering u (a + c) (b + c) := by
  unfold growth_rate_ordering at *
  refine h.congr fun m => ?_
  rw [weighted_exponent_sum_additive, weighted_exponent_sum_additive]; ring

theorem log_bound_implies_growth_order {p : ℕ} {u : ℕ → Fin p → ℝ} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop)
    (nonvanishing_log_representation : ∀ᶠ m in graded_data_structure, ∀ j, Real.log (T m) ≤ u m j) {b : Fin p →₀ ℕ} (hb : b ≠ 0) :
    growth_rate_ordering u 0 b := by
  unfold growth_rate_ordering
  obtain ⟨ring_int_embedding, hj0⟩ : ∃ j, b j ≠ 0 := by
    by_contra h; push Not at h; exact hb (Finsupp.ext h)
  refine tendsto_atTop_mono' graded_data_structure ?_ (Real.tendsto_log_atTop.comp hT)
  filter_upwards [nonvanishing_log_representation, hT.eventually_ge_atTop 1] with m hm analytic_approx_2
  have h_last_bound_2 : 0 ≤ Real.log (T m) := Real.log_nonneg analytic_approx_2
  rw [weighted_exponent_sum_zero, sub_zero, Function.comp_apply]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (b j : ℝ) * u m j := fun j _ =>
    mul_nonneg (Nat.cast_nonneg _) (h_last_bound_2.trans (hm j))
  have h1 : (b ring_int_embedding : ℝ) * u m ring_int_embedding ≤ val_parametric u m b :=
    Finset.single_le_sum hnn (Finset.mem_univ ring_int_embedding)
  have h2 : (1 : ℝ) ≤ b ring_int_embedding := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj0
  have h3 : u m ring_int_embedding ≤ (b ring_int_embedding : ℝ) * u m ring_int_embedding := by nlinarith [hm ring_int_embedding]
  linarith [hm ring_int_embedding]

theorem nonzero_iterated_derivatives_and_monomial_identities {ℓ : ℕ} (ρ : sieve_parameter_conditions ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (j : Fin ρ.p) : ρ.nonunit_iff_has_zero m E j ≠ 0 :=
  mul_ne_zero (ρ.parameter_c_is_nonzero m j) (exponential_nonzero_iterated_derivatives_and_monomial_identities _)

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem normalized_component_norm_ratio {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (is_homogeneous_5 : Tendsto (fun m => Fin.append (π.lam m) (b m)) graded_data_structure (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) : ‖(π.append_vanishing_coefficients b hb is_homogeneous_5).nonunit_iff_has_zero m E j‖ = ‖π.nonunit_iff_has_zero m E j‖ / ‖b m j‖ := by
  simp only [sieve_parameter_conditions.nonunit_iff_has_zero, sieve_parameter_conditions.append_vanishing_coefficients, norm_mul, norm_div]; ring

theorem extended_lam_natAdd_component {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (is_homogeneous_5 : Tendsto (fun m => Fin.append (π.lam m) (b m)) graded_data_structure (𝓝 0)) (m : ℕ) (E : Fin ℓ → ℂ)
    (j : Fin π.p) :
    (π.append_vanishing_coefficients b hb is_homogeneous_5).lam m (Fin.natAdd π.r j) * (π.append_vanishing_coefficients b hb is_homogeneous_5).nonunit_iff_has_zero m E j = π.nonunit_iff_has_zero m E j := by
  simp only [sieve_parameter_conditions.nonunit_iff_has_zero, sieve_parameter_conditions.append_vanishing_coefficients, Fin.append_right]
  field_simp [hb m j]

theorem lam_component_of_extension {ℓ : ℕ} (π : sieve_parameter_conditions ℓ) (b : ℕ → Fin π.p → ℂ) (hb : ∀ m j, b m j ≠ 0)
    (is_homogeneous_5 : Tendsto (fun m => Fin.append (π.lam m) (b m)) graded_data_structure (𝓝 0)) (m : ℕ) (i : Fin π.r) :
    (π.append_vanishing_coefficients b hb is_homogeneous_5).lam m (Fin.castAdd π.p i) = π.lam m i := by
  simp only [sieve_parameter_conditions.append_vanishing_coefficients, Fin.append_left]

theorem sum_elim_scaled (zmod_two_2 : zmod_two) (h_bounded_inverse : bounded_inverse_append_property) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T graded_data_structure atTop) {S : ultrafilter_limit_homomorphism N ℓ} {π : sieve_parameter_conditions ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {Φ : π.W N → ℂ} (hB : growth_param_conditions T S) (hA : good_sequence_properties T π S) (hΦ : AnalyticAt ℂ Φ 0) (hD : depends_on_finitely_many_coords A s Φ) :
    ∃ (ρ : sieve_parameter_conditions ℓ) (f_power_series : ρ.W N → ℂ) (x0 : ℕ → X N ℓ), main_data_structure_sieve_bilinear_intersection_axioms_2 ρ π ∧ good_sequence_properties T ρ S ∧
      AnalyticAt ℂ f_power_series 0 ∧ depends_on_finitely_many_coords A s f_power_series ∧ (∀ m y, f_power_series (ρ.arg m y) = Φ (π.arg m y)) ∧
      (∀ᶠ m in graded_data_structure, x0 m ∈ S m) ∧
      ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
        Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖|) graded_data_structure atTop := by
  classical
  have kernel_nonzero := eventually_nonempty_stratum hT hB
  let x0 : ℕ → X N ℓ := fun m => if h : (S m).Nonempty then h.choose else 0
  have hx0 : ∀ᶠ m in graded_data_structure, x0 m ∈ S m := kernel_nonzero.mono fun m hm => by
    simp only [x0, dif_pos hm]; exact hm.choose_spec
  let v : ℕ → Fin π.p → ℝ := fun m j => -Real.log ‖π.nonunit_iff_has_zero m (x0 m).2 j‖
  obtain ⟨sh, h_shift_bound_4, h_shift, h_shift_bound_3⟩ := zmod_two_2 T hT π.p v
  let b : ℕ → Fin π.p → ℂ := fun m j => ((Real.exp (-sh m j) : ℝ) : ℂ)
  have hb : ∀ m j, b m j ≠ 0 := fun m j => by
    simp only [b, ne_eq, Complex.ofReal_eq_zero]; exact Real.exp_ne_zero _
  have hnb : ∀ m j, ‖b m j‖ = Real.exp (-sh m j) := fun m j => by
    simp only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hbt : Tendsto b graded_data_structure (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro j
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_shift_bound_4 j)
    have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa [b, Function.comp_def] using h2
  have h_valuation_subring_5 : ∀ᶠ m in graded_data_structure, ∀ j, ‖(b m j)⁻¹‖ ≤ T m := by
    filter_upwards [h_shift, hT.eventually_gt_atTop 0] with m hm hTm j
    rw [norm_inv, hnb, ← Real.exp_neg, neg_neg]
    calc Real.exp (sh m j) ≤ Real.exp (Real.log (T m)) := Real.exp_le_exp.mpr (hm j)
      _ = T m := Real.exp_log hTm
  obtain ⟨is_homogeneous_5, w_sieve_result, h_main_construction⟩ := h_bounded_inverse N ℓ T hT S π b hb hbt h_valuation_subring_5
  have hu : ∀ m (j : Fin π.p),
      -Real.log ‖(π.append_vanishing_coefficients b hb is_homogeneous_5).nonunit_iff_has_zero m (x0 m).2 j‖ = v m j - sh m j := by
    intro m j
    rw [normalized_component_norm_ratio, hnb, Real.log_div (norm_ne_zero_iff.mpr (nonzero_iterated_derivatives_and_monomial_identities π m _ j))
      (Real.exp_pos _).ne', Real.log_exp]
    simp only [v]; ring
  have h_val_bound_12 : ((fun i => (0 : (π.append_vanishing_coefficients b hb is_homogeneous_5).W N).1 (Fin.castAdd π.p i),
      fun j => (0 : (π.append_vanishing_coefficients b hb is_homogeneous_5).W N).1 (Fin.natAdd π.r j) *
        (0 : (π.append_vanishing_coefficients b hb is_homogeneous_5).W N).2.1 j, (0 : (π.append_vanishing_coefficients b hb is_homogeneous_5).W N).2.2) : π.W N) = 0 := by
    refine Prod.ext (funext fun i => rfl) (Prod.ext (funext fun j => ?_) rfl)
    show (0 : ℂ) * 0 = 0
    exact mul_zero 0
  refine ⟨π.append_vanishing_coefficients b hb is_homogeneous_5, fun w => Φ (fun i => w.1 (Fin.castAdd π.p i),
    fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2), x0, w_sieve_result, h_main_construction hA, ?_, ?_, ?_, hx0, ?_⟩
  · let Z := (π.append_vanishing_coefficients b hb is_homogeneous_5).W N
    refine AnalyticAt.comp_of_eq hΦ ?_ ?_
    · refine AnalyticAt.prod (pi_analytic fun i => ?_) (AnalyticAt.prod (pi_analytic fun j => ?_) ?_)
      · exact linear_map_is_analytic (E := Z) (LinearMap.proj (Fin.castAdd π.p i) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact (linear_map_is_analytic (E := Z) (LinearMap.proj (Fin.natAdd π.r j) ∘ₗ LinearMap.fst ℂ _ _) 0).mul
          (linear_map_is_analytic (E := Z) (LinearMap.proj j ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0)
      · exact linear_map_is_analytic (E := Z) (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact h_val_bound_12
  ·
    have hc : Tendsto (fun w : (π.append_vanishing_coefficients b hb is_homogeneous_5).W N => ((fun i => w.1 (Fin.castAdd π.p i),
        fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun w : (π.append_vanishing_coefficients b hb is_homogeneous_5).W N => ((fun i => w.1 (Fin.castAdd π.p i),
          fun j => w.1 (Fin.natAdd π.r j) * w.2.1 j, w.2.2) : π.W N)) := by
        refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
          (continuous_pi fun j => ?_) ?_)
        · exact (continuous_apply _).comp continuous_fst
        · exact ((continuous_apply _).comp continuous_fst).mul
            ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
        · exact continuous_snd.comp continuous_snd
      have := hcont.tendsto 0
      rwa [h_val_bound_12] at this
    have := hc.eventually hD
    unfold depends_on_finitely_many_coords
    filter_upwards [this] with w hw
    exact hw
  · intro m y
    simp only [sieve_parameter_conditions.arg]
    congr 1
    refine Prod.ext (funext fun i => lam_component_of_extension π b hb is_homogeneous_5 m i) (Prod.ext (funext fun j => ?_) rfl)
    exact extended_lam_natAdd_component π b hb is_homogeneous_5 m y.2 j
  · intro γ hγ
    show Tendsto (fun m => |∑ j : Fin π.p, (γ j : ℝ) *
      -Real.log ‖(π.append_vanishing_coefficients b hb is_homogeneous_5).nonunit_iff_has_zero m (x0 m).2 j‖|) graded_data_structure atTop
    simp only [hu]
    exact h_shift_bound_3 γ hγ

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem index_type_constructor (h_transfer_property_3 : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) (analytic_division_monomial_2 : analytic_division_monomial) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop)
    {S : ultrafilter_limit_homomorphism N ℓ} {ρ : sieve_parameter_conditions ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {f_power_series : ρ.W N → ℂ}
    (h_exists_base : Base T S) (hA : good_sequence_properties T ρ S) (hΦ : AnalyticAt ℂ f_power_series 0) (hD : depends_on_finitely_many_coords A s f_power_series)
    (x0 : ℕ → X N ℓ) (hx0 : ∀ᶠ m in graded_data_structure, x0 m ∈ S m)
    (hγ : ∀ γ : Fin ρ.p → ℤ, γ ≠ 0 →
      Tendsto (fun m => |∑ j, (γ j : ℝ) * -Real.log ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖|) graded_data_structure atTop) :
    ∃ (r' : ℕ) (lp : ℕ → Fin r' → ℂ), Tendsto lp graded_data_structure (𝓝 0) ∧
      ∃ (Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))
        (a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ)
        (U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
          (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ),
        Set.InjOn (sum_lo_sq_times ρ.κ) (Prod.snd '' (Af : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)))) ∧
        (∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1) ∧
        is_pull_family S (fun m x => ∀ᶠ y in 𝓝 x, f_power_series (ρ.arg m y) =
          ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (drop_prefix_x s (A y.1)) q.1 * mono (ρ.nonunit_iff_has_zero m y.2) q.2 *
            U q (ρ.lam m, lp m, drop_prefix_x s (A y.1), ρ.nonunit_iff_has_zero m y.2)) := by
  classical
  let u : ℕ → Fin ρ.p → ℝ := fun m j => -Real.log ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖
  have hlt : IsStrictTotalOrder (Fin ρ.p →₀ ℕ) (growth_rate_ordering u) := growth_order_is_strict_total_order (u := u) hγ
  have log_u_bound_2 : ∀ᶠ m in graded_data_structure, ∀ j, Real.log (T m) ≤ u m j := by
    filter_upwards [hA 1, hx0, hT.eventually_gt_atTop 0] with m h1 h2 hTm j
    have h3 : ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖ ≤ (T m)⁻¹ := by
      have := (norm_le_pi_norm _ j).trans (h1 _ h2); rwa [Real.rpow_neg_one] at this
    have h4 : 0 < ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖ := norm_pos_iff.mpr (nonzero_iterated_derivatives_and_monomial_identities ρ m _ j)
    have := Real.log_le_log h4 h3
    rw [Real.log_inv] at this
    simp only [u]; linarith
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ β : Fin ρ.p →₀ ℕ, β ≠ 0 → growth_rate_ordering u 0 β := fun β hβ => log_bound_implies_growth_order hT log_u_bound_2 hβ
  have height_sum_bound_root_of_unity_height : ∀ a b c : Fin ρ.p →₀ ℕ, growth_rate_ordering u a b → growth_rate_ordering u (a + c) (b + c) :=
    fun a b c h => growth_order_add_right_cancel c h
  obtain ⟨r', β, β', h_r_prime, hrep⟩ :=
    analytic_division_monomial_2 (Fin ρ.r) (Fin (N - s)) (Fin ρ.p) ℓ (growth_rate_ordering u) hlt height_sum_bound_root_of_unity_height house_zero_eq_zero_house_function_and_theta_polynomials ρ.κ
  let lp : ℕ → Fin r' → ℂ := fun m i =>
    mono (ρ.nonunit_iff_has_zero m (x0 m).2) (β i) / mono (ρ.nonunit_iff_has_zero m (x0 m).2) (β' i)
  have hnorm : ∀ m (γ : Fin ρ.p →₀ ℕ), ‖mono (ρ.nonunit_iff_has_zero m (x0 m).2) γ‖ = Real.exp (-val_parametric u m γ) := by
    intro m γ
    rw [mono_norm_formula, val_parametric, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h4 : 0 < ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖ := norm_pos_iff.mpr (nonzero_iterated_derivatives_and_monomial_identities ρ m _ j)
    rw [show -((γ j : ℝ) * u m j) = ((γ j : ℕ) : ℝ) * Real.log ‖ρ.nonunit_iff_has_zero m (x0 m).2 j‖ by
      simp only [u]; ring]
    rw [← Real.log_pow, Real.exp_log (pow_pos h4 _)]
  have ring_equiv_mul_div_identity : Tendsto lp graded_data_structure (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have : (fun m => ‖lp m i‖) = fun m => Real.exp (-(val_parametric u m (β i) - val_parametric u m (β' i))) := by
      funext m; simp only [lp, norm_div, hnorm]; rw [← Real.exp_sub]; congr 1; ring
    rw [this]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (h_r_prime i).1
  have hrel : ∀ m E i, mono (ρ.nonunit_iff_has_zero m E) (β i) = lp m i * mono (ρ.nonunit_iff_has_zero m E) (β' i) := by
    intro m E i
    simp only [lp]
    simp only [mono_decomposition]
    rw [(h_r_prime i).2]
    have h1 := mono_nonzero_of_nonzero_values (ρ.parameter_c_is_nonzero m) (β' i)
    have h2 := exponential_nonzero_iterated_derivatives_and_monomial_identities (∑ l, ((sum_lo_sq_times ρ.κ (β' i) l : ℚ) : ℂ) * (x0 m).2 l)
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero h1 h2)]
    ring
  let Z := (Fin ρ.r → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ)
  let Ψ : Z → ℂ := fun z => f_power_series (z.1, z.2.2, A.symm (pad_prefix s z.2.1))
  have hp0 : pad_prefix s (0 : Fin (N - s) → ℂ) = 0 := (pad_linear_map s).map_zero
  have hΨ : AnalyticAt ℂ Ψ 0 := by
    refine AnalyticAt.comp_of_eq hΦ (linear_map_is_analytic (E := Z) (LinearMap.prod (LinearMap.fst ℂ _ _)
      (LinearMap.prod (LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)
        (A.symm.toLinearMap ∘ₗ pad_linear_map s ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _))) 0) ?_
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show A.symm (pad_prefix s (0 : Fin (N - s) → ℂ)) = 0
    rw [hp0, map_zero]
  obtain ⟨Af, a, U, hinj, hU, aeval_homogeneous_scaling_independence_valuation⟩ := hrep Ψ hΨ
  let h_pi_prop := partition_extend_lam ρ r' lp ring_equiv_mul_div_identity
  have hA2 : good_sequence_properties T h_pi_prop S := hA
  let flattening_exists := h_pi_prop.W N
  let power_series_to_laurent : flattening_exists → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun i => w.1 (Fin.castAdd r' i), fun i => w.1 (Fin.natAdd ρ.r i),
      drop_prefix_x s (A w.2.2), w.2.1)
  have ps_eq_z : Tendsto power_series_to_laurent (𝓝 0) (𝓝 0) := by
    have hcont : Continuous power_series_to_laurent := by
      refine Continuous.prodMk (continuous_pi fun i => ?_) (Continuous.prodMk
        (continuous_pi fun i => ?_) (Continuous.prodMk ?_ ?_))
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_apply _).comp continuous_fst
      · exact (continuous_pi fun k => continuous_apply _).comp
          (A.toLinearMap.continuous_of_finiteDimensional.comp (continuous_snd.comp continuous_snd))
      · exact continuous_fst.comp continuous_snd
    have h0 : power_series_to_laurent 0 = 0 := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      show drop_prefix_x s (A 0) = 0
      rw [map_zero]; rfl
    have := hcont.tendsto 0
    rwa [h0] at this
  have h_q_plus_one_bound := h_transfer_property_3 N ℓ T hT S ρ _ h_exists_base hA hD
  have card_lower_bound_3 := h_transfer_property_3 N ℓ T hT S h_pi_prop _ h_exists_base hA2 (ps_eq_z.eventually aeval_homogeneous_scaling_independence_valuation)
  refine ⟨r', lp, ring_equiv_mul_div_identity, Af, a, U, hinj, fun q hq => (hU q hq).2, ?_⟩
  filter_upwards [h_q_plus_one_bound, card_lower_bound_3] with m h1 h2 x hx
  filter_upwards [h1 x hx, h2 x hx] with y hy1 hy2
  have hL : power_series_to_laurent (h_pi_prop.arg m y) = (ρ.lam m, lp m, drop_prefix_x s (A y.1), ρ.nonunit_iff_has_zero m y.2) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
    · exact Fin.append_left (ρ.lam m) (lp m) i
    · exact Fin.append_right (ρ.lam m) (lp m) i
  rw [hL] at hy2
  have h_recursion_snd := hy2 (hrel m y.2)
  rw [hy1]
  change f_power_series (ρ.lam m, ρ.nonunit_iff_has_zero m y.2, A.symm (truncate_below s (A y.1))) = _
  rw [← pad_drop_equals_truncate_below]
  exact h_recursion_snd

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem bounded_seq_has_convergent_subsequence (f : ℕ → ℂ) (h : ∀ᶠ m in graded_data_structure, ‖f m‖ ≤ 1) : ∃ c, Tendsto f graded_data_structure (𝓝 c) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hle : ((Ultrafilter.map f (Filter.hyperfilter ℕ) : Ultrafilter ℂ) : Filter ℂ) ≤
      𝓟 (Metric.closedBall (0 : ℂ) 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h.mono fun m hm => by simpa using hm
  obtain ⟨c, -, hc⟩ := hK.ultrafilter_le_nhds _ hle
  exact ⟨c, by rwa [Ultrafilter.coe_map] at hc⟩

theorem exp_decay_dominates_polynomial {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop) (C : ℝ) :
    ∀ᶠ m in graded_data_structure, Real.exp (-delta_integrality_condition T m) ≤ T m ^ (-C) := by
  filter_upwards [hT.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop (max C 0)] with m hTm hl
  simp only [Function.comp_apply] at hl
  rw [Real.rpow_def_of_pos hTm, Real.exp_le_exp, delta_integrality_condition]
  have h1 : C ≤ Real.log (T m) := le_trans (le_max_left _ _) hl
  have h2 : 0 ≤ Real.log (T m) := le_trans (le_max_right _ _) hl
  nlinarith

theorem finset_sum_equiv_fin_iterated_derivatives_and_monomial_identities {β : Type} (Af : Finset β) (f : β → ℂ) :
    ∑ i : Fin Af.card, f ((Af.equivFin.symm i).1) = ∑ q ∈ Af, f q := by
  rw [← Finset.sum_coe_sort Af f]
  exact Equiv.sum_comp Af.equivFin.symm (fun x => f x.1)

theorem rational_linear_combination_distributes {ℓ : ℕ} (h_kappa_witness witness_b : Fin ℓ → ℚ) (E : Fin ℓ → ℂ) :
    ∑ l, (((h_kappa_witness - witness_b) l : ℚ) : ℂ) * E l = ∑ l, ((h_kappa_witness l : ℚ) : ℂ) * E l - ∑ l, ((witness_b l : ℚ) : ℂ) * E l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Rat.cast_sub]; ring

theorem mono_ratio_identity {ℓ : ℕ} (ρ : sieve_parameter_conditions ℓ) (m : ℕ) (E : Fin ℓ → ℂ) (β h_beta_4 : Fin ρ.p →₀ ℕ) (a a0 : ℂ)
    (ha0 : a0 ≠ 0) :
    (a / a0) * (mono (ρ.c m) β / mono (ρ.c m) h_beta_4) *
        e_anticommutation (∑ l, (((sum_lo_sq_times ρ.κ β - sum_lo_sq_times ρ.κ h_beta_4) l : ℚ) : ℂ) * E l) =
      a * mono (ρ.nonunit_iff_has_zero m E) β / (a0 * mono (ρ.nonunit_iff_has_zero m E) h_beta_4) := by
  rw [rational_linear_combination_distributes, exponential_subtraction_quotient, mono_decomposition, mono_decomposition]
  have h1 := mono_nonzero_of_nonzero_values (ρ.parameter_c_is_nonzero m) h_beta_4
  have h2 := exponential_nonzero_iterated_derivatives_and_monomial_identities (∑ i, ((sum_lo_sq_times ρ.κ h_beta_4 i : ℚ) : ℂ) * E i)
  field_simp

theorem monomial_dominance_implies_condition {N ℓ : ℕ} {T : ℕ → ℝ} {S : ultrafilter_limit_homomorphism N ℓ} (ρ : sieve_parameter_conditions ℓ) (α α0 : ℕ → ℂ)
    (β h_beta_4 : Fin ρ.p →₀ ℕ) (hk : sum_lo_sq_times ρ.κ β ≠ sum_lo_sq_times ρ.κ h_beta_4) (hα : ∀ᶠ m in graded_data_structure, α m ≠ 0)
    (hα0 : ∀ᶠ m in graded_data_structure, α0 m ≠ 0)
    (h1 : is_pull_family S (fun m x => ‖α m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) β‖ ≤ ‖α0 m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) h_beta_4‖))
    (h2 : is_pull_family S (fun m x => Real.exp (-delta_integrality_condition T m) * (‖α0 m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) h_beta_4‖) ≤
      ‖α m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) β‖)) : rational_linear_form_bounded T S := by
  refine ⟨sum_lo_sq_times ρ.κ β - sum_lo_sq_times ρ.κ h_beta_4, sub_ne_zero.mpr hk, ?_⟩
  filter_upwards [hα, hα0, h1, h2] with m ha ha0 hm1 exponential_inverse_for_level_two
  set K1 := ‖α m‖ * ‖mono (ρ.c m) β‖ with hK1
  set K0 := ‖α0 m‖ * ‖mono (ρ.c m) h_beta_4‖ with hK0
  have k1_pos : 0 < K1 := mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr (mono_nonzero_of_nonzero_values (ρ.parameter_c_is_nonzero m) β))
  have k0_pos : 0 < K0 := mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_nonzero_of_nonzero_values (ρ.parameter_c_is_nonzero m) h_beta_4))
  refine ⟨(Real.log K1 - Real.log K0) / (2 * Real.pi), fun x hx => ?_⟩
  have e1 : ‖α m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) β‖ =
      K1 * Real.exp (-(2 * Real.pi * (∑ i, ((sum_lo_sq_times ρ.κ β i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [mono_decomposition, norm_mul, q_param_norm_formula, hK1]; ring
  have e0 : ‖α0 m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) h_beta_4‖ =
      K0 * Real.exp (-(2 * Real.pi * (∑ i, ((sum_lo_sq_times ρ.κ h_beta_4 i : ℚ) : ℂ) * x.2 i).im)) := by
    rw [mono_decomposition, norm_mul, q_param_norm_formula, hK0]; ring
  have h_m1_applied := hm1 x hx
  have h_exp_inverse := exponential_inverse_for_level_two x hx
  rw [e1, e0] at h_m1_applied h_exp_inverse
  set D1 := (∑ i, ((sum_lo_sq_times ρ.κ β i : ℚ) : ℂ) * x.2 i).im
  set norm_quotient_bound := (∑ i, ((sum_lo_sq_times ρ.κ h_beta_4 i : ℚ) : ℂ) * x.2 i).im
  have hD : (∑ i, (((sum_lo_sq_times ρ.κ β - sum_lo_sq_times ρ.κ h_beta_4) i : ℚ) : ℂ) * x.2 i).im = D1 - norm_quotient_bound := by
    rw [rational_linear_combination_distributes, Complex.sub_im]
  rw [hD]
  have l1 := Real.log_le_log (mul_pos k1_pos (Real.exp_pos _)) h_m1_applied
  have sum_type_cardinality_bound := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos k0_pos (Real.exp_pos _))) h_exp_inverse
  rw [Real.log_mul k1_pos.ne' (Real.exp_pos _).ne', Real.log_mul k0_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos k0_pos (Real.exp_pos _)).ne',
    Real.log_mul k0_pos.ne' (Real.exp_pos _).ne', Real.log_mul k1_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_exp] at sum_type_cardinality_bound
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have pi_pos_2 : 0 < 2 * Real.pi := by linarith
  have h_indicator_sum : 0 ≤ delta_integrality_condition T m := by unfold delta_integrality_condition; positivity
  have hc : (Real.log K1 - Real.log K0) / (2 * Real.pi) * (2 * Real.pi) =
      Real.log K1 - Real.log K0 := div_mul_cancel₀ _ pi_pos_2.ne'
  set c := (Real.log K1 - Real.log K0) / (2 * Real.pi)
  have h3 : 0 ≤ D1 - norm_quotient_bound - c := by nlinarith
  have h4 : (D1 - norm_quotient_bound - c) * (2 * Real.pi) ≤ delta_integrality_condition T m := by nlinarith
  rw [abs_le]
  constructor
  · linarith
  · nlinarith

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem rank_increase_via_analytic_vanishing (h_transfer_property_3 : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) (finite_cover_decomp : finite_cover_decomposition_property) {N ℓ s : ℕ} {T : ℕ → ℝ} (hT : Tendsto T graded_data_structure atTop)
    {S : ultrafilter_limit_homomorphism N ℓ} {π : sieve_parameter_conditions ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)} {P : Fin s → π.W N → ℂ}
    {Φ : π.W N → ℂ} (hB : growth_param_conditions T S) (h_exists_base : Base T S) (h_extra_param : admissible_frame_data T S s π A P)
    (hΦ : AnalyticAt ℂ Φ 0) (hD : depends_on_finitely_many_coords A s Φ) (hz : is_pull_family S (fun m x => Φ (π.arg m x) = 0))
    {Y : Type} (ackermann_13 : Finset ((Fin (N - s) →₀ ℕ) × Y)) (st : (Fin (N - s) →₀ ℕ) × Y → ℂ)
    (V : (Fin (N - s) →₀ ℕ) × Y → (Fin (N - s) → ℂ) → ℂ)
    (hV : ∀ q ∈ ackermann_13, ContinuousAt (V q) 0 ∧ V q 0 = 1)
    (hinj : Set.InjOn Prod.fst (ackermann_13 : Set ((Fin (N - s) →₀ ℕ) × Y)))
    (hst : ∃ q ∈ ackermann_13, st q ≠ 0)
    (has_deriv_at_smul_single : ∀ (c : Fin (N - s) → ℂ) (u : ℂ),
      Φ (0, 0, u • A.symm (pad_prefix s c)) = ∑ q ∈ ackermann_13, st q * mono (u • c) q.1 * V q (u • c)) :
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧ bounded_computable_fn T S' (s + 1) := by
  classical
  let nonzero_filter := ackermann_13.filter (fun q => st q ≠ 0)
  have hAst : nonzero_filter.Nonempty := by
    obtain ⟨q, hq, h⟩ := hst; exact ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let d := nonzero_filter.inf' hAst (fun q => degree_2 q.1)
  have h_moller_cond : ∀ q ∈ ackermann_13, st q ≠ 0 → d ≤ degree_2 q.1 := fun q hq h =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hq, h⟩)
  obtain ⟨qs, h_inf_mem, qs_2⟩ := Finset.exists_mem_eq_inf' hAst (fun q => degree_2 q.1)
  have h_qs_in_set : qs ∈ ackermann_13 := (Finset.mem_filter.mp h_inf_mem).1
  have h_st_nonzero : st qs ≠ 0 := (Finset.mem_filter.mp h_inf_mem).2
  let irreducible_bounded_degree := ackermann_13.filter (fun q => degree_2 q.1 = d)
  have h_qs_mem : qs ∈ irreducible_bounded_degree := Finset.mem_filter.mpr ⟨h_qs_in_set, qs_2.symm⟩
  let H : MvPolynomial (Fin (N - s)) ℂ := ∑ q ∈ irreducible_bounded_degree, MvPolynomial.monomial q.1 (st q)
  have hH : H ≠ 0 := by
    intro h
    have h1 := congrArg (fun q => q.coeff qs.1) h
    rw [MvPolynomial.coeff_zero] at h1
    simp only [H, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at h1
    rw [Finset.sum_eq_single_of_mem qs h_qs_mem] at h1
    · rw [if_pos rfl] at h1; exact h_st_nonzero h1
    · intro q hq kernel_nonzero
      rw [if_neg]
      intro he
      exact kernel_nonzero (hinj (Finset.mem_filter.mp hq).1 h_qs_in_set he)
  have heval : ∀ c, MvPolynomial.eval c H = ∑ q ∈ irreducible_bounded_degree, st q * mono c q.1 := by
    intro c
    simp only [H, map_sum, MvPolynomial.eval_monomial]
    rfl
  let h : (Fin (N - s) → ℂ) → ℂ → ℂ := fun c u =>
    ∑ q ∈ ackermann_13, st q * u ^ (degree_2 q.1 - d) * mono c q.1 * V q (u • c)
  have hgh : ∀ c u, Φ (0, 0, u • A.symm (pad_prefix s c)) = u ^ d * h c u := by
    intro c u
    rw [has_deriv_at_smul_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mono_scalar_mul_degree]
    by_cases hs0 : st q = 0
    · simp [hs0]
    · have hle := h_moller_cond q hq hs0
      have : u ^ degree_2 q.1 = u ^ d * u ^ (degree_2 q.1 - d) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [this]; ring
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ c, h c 0 = MvPolynomial.eval c H := by
    intro c
    rw [heval]
    simp only [h, zero_smul]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(hV q hq).2, mul_one]
    by_cases integral_valued_implies_bounded_denominator : degree_2 q.1 = d
    · rw [if_pos integral_valued_implies_bounded_denominator, integral_valued_implies_bounded_denominator, Nat.sub_self, pow_zero, mul_one]
    · rw [if_neg integral_valued_implies_bounded_denominator]
      by_cases hlt : degree_2 q.1 < d
      · have : st q = 0 := by
          by_contra kernel_nonzero; exact absurd (h_moller_cond q hq kernel_nonzero) (by omega)
        simp [this]
      · have : degree_2 q.1 - d ≠ 0 := by omega
        simp [zero_pow this]
  have hcont : ∀ c, ContinuousAt (h c) 0 := by
    intro c
    have : ∀ q ∈ ackermann_13, ContinuousAt (fun u : ℂ => st q * u ^ (degree_2 q.1 - d) * mono c q.1 *
        V q (u • c)) 0 := by
      intro q hq
      have eval_homogeneous_scaling_integral_nullstellensatz : ContinuousAt (fun u : ℂ => u • c) 0 :=
        (continuous_id.smul continuous_const).continuousAt
      have hVc : ContinuousAt (fun u : ℂ => V q (u • c)) 0 :=
        ContinuousAt.comp_of_eq (hV q hq).1 eval_homogeneous_scaling_integral_nullstellensatz (by simp)
      exact ((continuous_const.mul (continuous_pow _)).mul continuous_const).continuousAt.mul hVc
    exact tendsto_finsetSum ackermann_13 this
  have hnz : ∀ c, MvPolynomial.eval c H ≠ 0 →
      ¬ (fun u : ℂ => Φ (0, 0, u • A.symm (pad_prefix s c))) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    intro c hc aeval_homogeneous_scaling_independence_valuation
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), h c u ≠ 0 := (hcont c).eventually_ne (by rw [height_bound_with_discriminant_height_and_lattice_definitions]; exact hc)
    have h2 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), (Φ (0, 0, u • A.symm (pad_prefix s c)) = 0 ∧ h c u ≠ 0) ∧
        u ∈ ({0}ᶜ : Set ℂ) :=
      ((aeval_homogeneous_scaling_independence_valuation.and h1).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := h2.exists
    rw [hgh] at hu1
    rcases mul_eq_zero.mp hu1 with h3 | h3
    · have h4 := h3
      simp only [pow_eq_zero_iff', ne_eq] at h4
      exact (Set.mem_compl_singleton_iff.mp hu3) h4.1
    · exact hu2 h3
  have h_extra_49 : ∀ G : MvPolynomial (Fin (N - s)) ℂ, G ≠ 0 → ∃ c, MvPolynomial.eval c G ≠ 0 := by
    intro G hG
    by_contra hcon
    push Not at hcon
    exact hG (MvPolynomial.funext fun x => by rw [hcon x, map_zero])
  rcases Nat.eq_zero_or_pos d with moller_character_formula | finrank_pos_5
  · exfalso
    obtain ⟨c, hc⟩ := h_extra_49 H hH
    have h0 : Φ 0 ≠ 0 := by
      have e : (0 : π.W N) = (0, 0, (0 : ℂ) • A.symm (pad_prefix s c)) := by rw [zero_smul]; rfl
      rw [e, hgh, height_bound_with_discriminant_height_and_lattice_definitions, moller_character_formula, pow_zero, one_mul]; exact hc
    exact no_vanishing_continuous_function h_transfer_property_3 hT hB h_exists_base h_extra_param.2.1 hΦ.continuousAt h0 hz
  · have integral_valued_implies_bounded_denominator : qs.1 ≠ 0 := by
      intro he
      have : degree_2 qs.1 = 0 := by rw [he]; simp [degree_2]
      omega
    obtain ⟨k, -⟩ := Finsupp.ne_iff.mp integral_valued_implies_bounded_denominator
    have hs : s < N := by have := k.isLt; omega
    let i0 : Fin (N - s) := ⟨0, by omega⟩
    have x_times_h_ne_zero : MvPolynomial.X i0 * H ≠ 0 := mul_ne_zero (MvPolynomial.X_ne_zero i0) hH
    obtain ⟨c, hc⟩ := h_extra_49 _ x_times_h_ne_zero
    rw [map_mul, MvPolynomial.eval_X] at hc
    have hc0 : c i0 ≠ 0 := left_ne_zero_of_mul hc
    have h_card_mul_le : MvPolynomial.eval c H ≠ 0 := right_ne_zero_of_mul hc
    have hw0 : A (A.symm (pad_prefix s c)) ⟨s, hs⟩ ≠ 0 := by
      rw [LinearEquiv.apply_symm_apply]
      simp only [pad_prefix, le_refl, dif_pos]
      convert hc0 using 2
      ext; simp [i0]
    have hw1 : ∀ i : Fin N, (i : ℕ) < s → A (A.symm (pad_prefix s c)) i = 0 := by
      intro i hi
      rw [LinearEquiv.apply_symm_apply]
      simp only [pad_prefix]
      rw [dif_neg (by omega)]
    exact finish h_transfer_property_3 finite_cover_decomp hT hB h_exists_base h_extra_param hΦ hD hz hs _ hw0 hw1 (hnz c h_card_mul_le)

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem root_manifold_existence (h_transfer_property_3 : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) (finite_cover_decomp : finite_cover_decomposition_property) (h_transfer_5 : polynomial_transfer_across_refinement_property_analytic_properties_cover_refinement) {N ℓ s : ℕ} {T : ℕ → ℝ}
    (hT : Tendsto T graded_data_structure atTop) {S : ultrafilter_limit_homomorphism N ℓ} {π : sieve_parameter_conditions ℓ} {A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)}
    {P : Fin s → π.W N → ℂ} {Φ : π.W N → ℂ} (hB : growth_param_conditions T S) (h_exists_base : Base T S)
    (h_extra_param : admissible_frame_data T S s π A P) (hz : is_pull_family S (fun m x => Φ (π.arg m x) = 0))
    {ρ : sieve_parameter_conditions ℓ} (h_sigma_8 : main_data_structure_sieve_bilinear_intersection_axioms_2 ρ π) (hA : good_sequence_properties T ρ S) {r' : ℕ} {lp : ℕ → Fin r' → ℂ}
    (ring_equiv_mul_div_identity : Tendsto lp graded_data_structure (𝓝 0)) {Af : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))}
    {a : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → (Fin ρ.r → ℂ) × (Fin r' → ℂ) → ℂ}
    {U : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) →
      (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) → ℂ}
    (hU : ∀ q ∈ Af, AnalyticAt ℂ (U q) 0 ∧ U q 0 = 1)
    (hID : is_pull_family S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (drop_prefix_x s (A y.1)) q.1 * mono (ρ.nonunit_iff_has_zero m y.2) q.2 *
        U q (ρ.lam m, lp m, drop_prefix_x s (A y.1), ρ.nonunit_iff_has_zero m y.2)))
    (ring_hom_approx : Finset ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) (ring_hom_subset_af : ring_hom_approx ⊆ Af)
    (q0 : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ)) (zero_character_bounded_denominator : q0 ∈ ring_hom_approx)
    (lt_max_right : ∀ᶠ m in graded_data_structure, ∀ q ∈ ring_hom_approx, a q (ρ.lam m, lp m) ≠ 0)
    (hAn : ∀ᶠ m in graded_data_structure, ∀ q ∈ Af, q ∉ ring_hom_approx → a q (ρ.lam m, lp m) = 0)
    (hmax : is_pull_family S (fun m x => ∀ q ∈ ring_hom_approx, ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) q.2‖ ≤
      ‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) q0.2‖))
    (h_j_bound_4 : is_pull_family S (fun m x => ∀ q ∈ ring_hom_approx, q.2 ≠ q0.2 →
      ‖a q (ρ.lam m, lp m)‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) q.2‖ <
        Real.exp (-delta_integrality_condition T m) * (‖a q0 (ρ.lam m, lp m)‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) q0.2‖))) :
    ∃ S' : ultrafilter_limit_homomorphism N ℓ, subset_sequence S' S ∧ growth_param_conditions T S' ∧ bounded_computable_fn T S' (s + 1) := by
  classical
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let filtered_hom_2 := ring_hom_approx.filter (fun q => q.2 = q0.2)
  let filtered_hom := ring_hom_approx.filter (fun q => q.2 ≠ q0.2)
  have kernel_nonzero := eventually_nonempty_stratum hT hB
  let μ : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m =>
    if q ∈ filtered_hom_2 then α q m / α q0 m else 0
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ q, ∀ᶠ m in graded_data_structure, ‖μ q m‖ ≤ 1 := by
    intro q
    by_cases hq : q ∈ filtered_hom_2
    · filter_upwards [hmax, kernel_nonzero, lt_max_right] with m hm exponential_inverse_for_level_two m_ge_three
      obtain ⟨x, hx⟩ := exponential_inverse_for_level_two
      have h_coeff_bounded := (Finset.mem_filter.mp hq).1
      have norm_inv_two_rat_le_one := (Finset.mem_filter.mp hq).2
      have h1 := hm x hx q h_coeff_bounded
      rw [norm_inv_two_rat_le_one] at h1
      have hM : 0 < ‖mono (ρ.nonunit_iff_has_zero m x.2) q0.2‖ := norm_pos_iff.mpr (mono_nonzero_of_nonzero_values (nonzero_iterated_derivatives_and_monomial_identities ρ m _) _)
      have h2 : ‖α q m‖ ≤ ‖α q0 m‖ := le_of_mul_le_mul_right h1 hM
      simp only [μ, if_pos hq, norm_div]
      exact div_le_one_of_le₀ h2 (norm_nonneg _)
    · exact Filter.Eventually.of_forall fun m => by simp [μ, if_neg hq]
  let st : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun q => (bounded_seq_has_convergent_subsequence (μ q) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure q)).choose
  have hst : ∀ q, Tendsto (μ q) graded_data_structure (𝓝 (st q)) := fun q => (bounded_seq_has_convergent_subsequence (μ q) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure q)).choose_spec
  let K := Af.card
  let qq : Fin K → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) := fun i => (Af.equivFin.symm i).1
  have h_eq_q : ∀ i, qq i ∈ Af := fun i => (Af.equivFin.symm i).2
  let loc_additive : ℕ → Fin K → ℂ := fun m i => μ (qq i) m - st (qq i)
  have hll : Tendsto loc_additive graded_data_structure (𝓝 0) := by
    rw [tendsto_pi_nhds]; intro i
    have := (hst (qq i)).sub_const (st (qq i))
    rwa [sub_self] at this
  let main_construction_polynomial_degree_height_tower : ℕ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ := fun m q =>
    if q ∈ filtered_hom then (if α q m ≠ 0 ∧ α q0 m ≠ 0 then
      (α q m / α q0 m) * (mono (ρ.c m) q.2 / mono (ρ.c m) q0.2) else 1)
    else ((Real.exp (-delta_integrality_condition T m) : ℝ) : ℂ)
  let slash_automatic_continuation_factor : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → Fin ℓ → ℚ := fun q =>
    if q ∈ filtered_hom then sum_lo_sq_times ρ.κ q.2 - sum_lo_sq_times ρ.κ q0.2 else 0
  have hCf : ∀ m q, main_construction_polynomial_degree_height_tower m q ≠ 0 := by
    intro m q
    simp only [main_construction_polynomial_degree_height_tower]
    split_ifs with h1 h2
    · exact mul_ne_zero (div_ne_zero h2.1 h2.2)
        (div_ne_zero (mono_nonzero_of_nonzero_values (ρ.parameter_c_is_nonzero m) _) (mono_nonzero_of_nonzero_values (ρ.parameter_c_is_nonzero m) _))
    · exact one_ne_zero
    · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  let rho_eq_s_on_G2 := partition_extend_lam ρ r' lp ring_equiv_mul_div_identity
  let h_rho_properties := partition_extend_lam rho_eq_s_on_G2 K loc_additive hll
  let pi_base_change := partition_extend_constants h_rho_properties K (fun m i => main_construction_polynomial_degree_height_tower m (qq i)) (fun i => slash_automatic_continuation_factor (qq i)) (fun m i => hCf m (qq i))
  have eval_homogeneous_scaling_integral_nullstellensatz : ∀ C : ℝ, is_pull_family S (fun m x => ∀ i : Fin K,
      ‖main_construction_polynomial_degree_height_tower m (qq i) * e_anticommutation (∑ l, ((slash_automatic_continuation_factor (qq i) l : ℚ) : ℂ) * x.2 l)‖ ≤ T m ^ (-C)) := by
    intro C
    filter_upwards [h_j_bound_4, lt_max_right, exp_decay_dominates_polynomial hT C] with m hm exponential_inverse_for_level_two m_ge_three x hx i
    by_cases hi : qq i ∈ filtered_hom
    · have h_coeff_bounded := (Finset.mem_filter.mp hi).1
      have norm_inv_two_rat_le_one := (Finset.mem_filter.mp hi).2
      have ha := exponential_inverse_for_level_two _ h_coeff_bounded
      have ha0 := exponential_inverse_for_level_two _ zero_character_bounded_denominator
      have e : main_construction_polynomial_degree_height_tower m (qq i) * e_anticommutation (∑ l, ((slash_automatic_continuation_factor (qq i) l : ℚ) : ℂ) * x.2 l) =
          α (qq i) m * mono (ρ.nonunit_iff_has_zero m x.2) (qq i).2 / (α q0 m * mono (ρ.nonunit_iff_has_zero m x.2) q0.2) := by
        simp only [main_construction_polynomial_degree_height_tower, slash_automatic_continuation_factor, if_pos hi]
        rw [if_pos (And.intro ha ha0)]
        exact mono_ratio_identity ρ m x.2 _ _ _ _ ha0
      rw [e, norm_div, norm_mul, norm_mul]
      have hden : 0 < ‖α q0 m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) q0.2‖ :=
        mul_pos (norm_pos_iff.mpr ha0) (norm_pos_iff.mpr (mono_nonzero_of_nonzero_values (nonzero_iterated_derivatives_and_monomial_identities ρ m _) _))
      rw [div_le_iff₀ hden]
      exact (hm x hx _ h_coeff_bounded norm_inv_two_rat_le_one).le.trans (mul_le_mul_of_nonneg_right m_ge_three hden.le)
    · simp only [main_construction_polynomial_degree_height_tower, slash_automatic_continuation_factor, if_neg hi, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have : ‖e_anticommutation 0‖ = 1 := by simp [e_anticommutation]
      rw [this, mul_one]; exact m_ge_three
  have hAF : good_sequence_properties T pi_base_change S := extend_constants_preserves_approximation K _ _ _ (extend_lam_preserves_approximation K loc_additive hll (extend_lam_preserves_approximation r' lp ring_equiv_mul_div_identity hA)) eval_homogeneous_scaling_integral_nullstellensatz
  have nat_matrix_to_real : ∀ m (y : X N ℓ) (k : Fin ρ.r), (pi_base_change.arg m y).1 (Fin.castAdd K (Fin.castAdd r' k)) = ρ.lam m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (loc_additive m) (Fin.castAdd K (Fin.castAdd r' k)) = _
    rw [Fin.append_left, Fin.append_left]
  have supported_by_K_only : ∀ m (y : X N ℓ) (k : Fin r'), (pi_base_change.arg m y).1 (Fin.castAdd K (Fin.natAdd ρ.r k)) = lp m k := by
    intro m y k
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (loc_additive m) (Fin.castAdd K (Fin.natAdd ρ.r k)) = _
    rw [Fin.append_left, Fin.append_right]
  have integer_matrix_to_complex : ∀ m (y : X N ℓ) (i : Fin K), (pi_base_change.arg m y).1 (Fin.natAdd (ρ.r + r') i) = loc_additive m i := by
    intro m y i
    show Fin.append (Fin.append (ρ.lam m) (lp m)) (loc_additive m) (Fin.natAdd (ρ.r + r') i) = _
    rw [Fin.append_right]
  have cN : ∀ m (y : X N ℓ) (j : Fin ρ.p), (pi_base_change.arg m y).2.1 (Fin.castAdd K j) = ρ.nonunit_iff_has_zero m y.2 j := by
    intro m y j
    show (partition_extend_constants h_rho_properties K _ _ _).nonunit_iff_has_zero m y.2 (Fin.castAdd K j) = _
    rw [extend_constants_monomial_formula]; exact Fin.append_left (h_rho_properties.nonunit_iff_has_zero m y.2) _ j
  have pi_form_sum : ∀ m (y : X N ℓ) (i : Fin K), (pi_base_change.arg m y).2.1 (Fin.natAdd ρ.p i) =
      main_construction_polynomial_degree_height_tower m (qq i) * e_anticommutation (∑ l, ((slash_automatic_continuation_factor (qq i) l : ℚ) : ℂ) * y.2 l) := by
    intro m y i
    show (partition_extend_constants h_rho_properties K _ _ _).nonunit_iff_has_zero m y.2 (Fin.natAdd ρ.p i) = _
    rw [extend_constants_monomial_formula]; exact Fin.append_right (h_rho_properties.nonunit_iff_has_zero m y.2) _ i
  have main_implication_23 : main_data_structure_sieve_bilinear_intersection_axioms_2 pi_base_change ρ := by
    refine ⟨fun z => (fun k => z.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun j => z.2 (Fin.castAdd K j)), ?_, rfl, ?_⟩
    · refine AnalyticAt.prod (pi_analytic fun k => ?_) (pi_analytic fun j => ?_)
      · exact linear_map_is_analytic (E := (Fin pi_base_change.r → ℂ) × (Fin pi_base_change.p → ℂ))
          (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
      · exact linear_map_is_analytic (E := (Fin pi_base_change.r → ℂ) × (Fin pi_base_change.p → ℂ))
          (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.snd ℂ _ _) 0
    · refine Filter.Eventually.of_forall fun m E => ?_
      refine Prod.ext (funext fun k => (nat_matrix_to_real m (0, E) k).symm) (funext fun j => (cN m (0, E) j).symm)
  obtain ⟨P', refinement_prop, -⟩ := h_transfer_5 N ℓ T hT S s pi_base_change π A P h_extra_param (refinement_transitivity ℓ pi_base_change ρ π main_implication_23 h_sigma_8) hAF
  let pi_base_change_fn : Fin K → pi_base_change.W N → ℂ := fun i w =>
    if qq i ∈ filtered_hom_2 then st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i)
    else if qq i ∈ filtered_hom then w.2.1 (Fin.natAdd ρ.p i) else 0
  let cayley_transform_lie_construction : pi_base_change.W N → (Fin ρ.r → ℂ) × (Fin r' → ℂ) × (Fin (N - s) → ℂ) × (Fin ρ.p → ℂ) :=
    fun w => (fun k => w.1 (Fin.castAdd K (Fin.castAdd r' k)),
      fun k => w.1 (Fin.castAdd K (Fin.natAdd ρ.r k)), drop_prefix_x s (A w.2.2),
      fun j => w.2.1 (Fin.castAdd K j))
  let Φ' : pi_base_change.W N → ℂ := fun w =>
    ∑ i : Fin K, pi_base_change_fn i w * mono (drop_prefix_x s (A w.2.2)) (qq i).1 * U (qq i) (cayley_transform_lie_construction w)
  have h_forall_f_2 : ∀ f : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℂ,
      ∑ i : Fin K, f (qq i) = ∑ q ∈ Af, f q := fun f => finset_sum_equiv_fin_iterated_derivatives_and_monomial_identities Af f
  have h_linear_map : AnalyticAt ℂ cayley_transform_lie_construction 0 := by
    refine AnalyticAt.prod (pi_analytic fun k => ?_) (AnalyticAt.prod (pi_analytic fun k => ?_)
      (AnalyticAt.prod ?_ (pi_analytic fun j => ?_)))
    · exact linear_map_is_analytic (E := pi_base_change.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.castAdd r' k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact linear_map_is_analytic (E := pi_base_change.W N)
        (LinearMap.proj (Fin.castAdd K (Fin.natAdd ρ.r k)) ∘ₗ LinearMap.fst ℂ _ _) 0
    · exact linear_map_is_analytic (E := pi_base_change.W N)
        (truncation_linear_map_iterated_derivatives_and_monomial_identities s ∘ₗ A.toLinearMap ∘ₗ LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
    · exact linear_map_is_analytic (E := pi_base_change.W N)
        (LinearMap.proj (Fin.castAdd K j) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
  have cayley_transform_zero : cayley_transform_lie_construction 0 = 0 := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    show drop_prefix_x s (A 0) = 0
    rw [map_zero]; rfl
  have h_all_in_k0 : ∀ i : Fin K, AnalyticAt ℂ (fun w => U (qq i) (cayley_transform_lie_construction w)) 0 := fun i =>
    AnalyticAt.comp_of_eq (hU (qq i) (h_eq_q i)).1 h_linear_map cayley_transform_zero
  have hmono : ∀ α' : Fin (N - s) →₀ ℕ,
      AnalyticAt ℂ (fun w : pi_base_change.W N => mono (drop_prefix_x s (A w.2.2)) α') 0 := fun α' =>
    monomial_analytic (fun k => linear_map_is_analytic (E := pi_base_change.W N) (LinearMap.proj k ∘ₗ truncation_linear_map_iterated_derivatives_and_monomial_identities s ∘ₗ A.toLinearMap ∘ₗ
      LinearMap.snd ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0) α'
  have h_deg : ∀ i, AnalyticAt ℂ (pi_base_change_fn i) 0 := by
    intro i
    by_cases h1 : qq i ∈ filtered_hom_2
    · have : pi_base_change_fn i = fun w => st (qq i) + w.1 (Fin.natAdd (ρ.r + r') i) := by
        funext w; simp only [pi_base_change_fn, if_pos h1]
      rw [this]
      exact analyticAt_const.add (linear_map_is_analytic (E := pi_base_change.W N)
        (LinearMap.proj (Fin.natAdd (ρ.r + r') i) ∘ₗ LinearMap.fst ℂ _ _) 0)
    · by_cases h2 : qq i ∈ filtered_hom
      · have : pi_base_change_fn i = fun w => w.2.1 (Fin.natAdd ρ.p i) := by
          funext w; simp only [pi_base_change_fn, if_neg h1, if_pos h2]
        rw [this]
        exact linear_map_is_analytic (E := pi_base_change.W N)
          (LinearMap.proj (Fin.natAdd ρ.p i) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _) 0
      · have : pi_base_change_fn i = fun _ => 0 := by
          funext w; simp only [pi_base_change_fn, if_neg h1, if_neg h2]
        rw [this]; exact analyticAt_const
  have h_analytic_at_zero_6 : AnalyticAt ℂ Φ' 0 :=
    Finset.analyticAt_fun_sum _ fun i _ => ((h_deg i).mul (hmono _)).mul (h_all_in_k0 i)
  have h_depends_finite_coords : depends_on_finitely_many_coords A s Φ' := by
    refine Filter.Eventually.of_forall fun w => ?_
    show Φ' w = Φ' (w.1, w.2.1, A.symm (truncate_below s (A w.2.2)))
    simp only [Φ', cayley_transform_lie_construction, pi_base_change_fn, LinearEquiv.apply_symm_apply, drop_pad_shift_idempotent]
  have is_pull_family_6 : is_pull_family S (fun m x => ∀ᶠ y in 𝓝 x,
      Φ (π.arg m y) = α q0 m * mono (ρ.nonunit_iff_has_zero m y.2) q0.2 * Φ' (pi_base_change.arg m y)) := by
    filter_upwards [hID, lt_max_right, hAn] with m hm hm1 exponential_inverse_for_level_two x hx
    filter_upwards [hm x hx] with y hy
    rw [hy]
    have cayley_transform_eq : cayley_transform_lie_construction (pi_base_change.arg m y) = (ρ.lam m, lp m, drop_prefix_x s (A y.1), ρ.nonunit_iff_has_zero m y.2) :=
      Prod.ext (funext fun k => nat_matrix_to_real m y k) (Prod.ext (funext fun k => supported_by_K_only m y k)
        (Prod.ext rfl (funext fun j => cN m y j)))
    have h_arg_eq_if : ∀ i, pi_base_change_fn i (pi_base_change.arg m y) = (if qq i ∈ filtered_hom_2 then μ (qq i) m else
        if qq i ∈ filtered_hom then main_construction_polynomial_degree_height_tower m (qq i) * e_anticommutation (∑ l, ((slash_automatic_continuation_factor (qq i) l : ℚ) : ℂ) * y.2 l) else 0) := by
      intro i
      simp only [pi_base_change_fn, integer_matrix_to_complex, pi_form_sum, loc_additive]
      split_ifs <;> ring
    show _ = _ * ∑ i : Fin K, pi_base_change_fn i (pi_base_change.arg m y) * mono (drop_prefix_x s (A y.1)) (qq i).1 *
      U (qq i) (cayley_transform_lie_construction (pi_base_change.arg m y))
    simp only [h_arg_eq_if, cayley_transform_eq]
    rw [← h_forall_f_2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha0 := hm1 q0 zero_character_bounded_denominator
    have omega1_relation : mono (ρ.nonunit_iff_has_zero m y.2) q0.2 ≠ 0 := mono_nonzero_of_nonzero_values (nonzero_iterated_derivatives_and_monomial_identities ρ m _) _
    by_cases h1 : qq i ∈ filtered_hom_2
    · have norm_inv_two_rat_le_one := (Finset.mem_filter.mp h1).2
      simp only [μ, α, if_pos h1]
      rw [norm_inv_two_rat_le_one]
      field_simp
    · by_cases h2 : qq i ∈ filtered_hom
      · have h_coeff_bounded := (Finset.mem_filter.mp h2).1
        have ha := hm1 _ h_coeff_bounded
        simp only [if_neg h1, if_pos h2]
        have e : main_construction_polynomial_degree_height_tower m (qq i) * e_anticommutation (∑ l, ((slash_automatic_continuation_factor (qq i) l : ℚ) : ℂ) * y.2 l) =
            α (qq i) m * mono (ρ.nonunit_iff_has_zero m y.2) (qq i).2 / (α q0 m * mono (ρ.nonunit_iff_has_zero m y.2) q0.2) := by
          simp only [main_construction_polynomial_degree_height_tower, slash_automatic_continuation_factor, if_pos h2]
          rw [if_pos (And.intro ha ha0)]
          exact mono_ratio_identity ρ m y.2 _ _ _ _ ha0
        rw [e]
        simp only [α]
        field_simp
      · have hnA : qq i ∉ ring_hom_approx := by
          intro hA'
          by_cases h3 : (qq i).2 = q0.2
          · exact h1 (Finset.mem_filter.mpr ⟨hA', h3⟩)
          · exact h2 (Finset.mem_filter.mpr ⟨hA', h3⟩)
        have h0 := exponential_inverse_for_level_two _ (h_eq_q i) hnA
        simp only [if_neg h1, if_neg h2]
        show a (qq i) (ρ.lam m, lp m) * _ * _ * _ = _
        rw [h0]; ring
  have hzero' : is_pull_family S (fun m x => Φ' (pi_base_change.arg m x) = 0) := by
    filter_upwards [is_pull_family_6, hz, lt_max_right] with m h1 h2 h3 x hx
    have e := (h1 x hx).self_of_nhds
    rw [h2 x hx] at e
    have h_measure_bound : α q0 m * mono (ρ.nonunit_iff_has_zero m x.2) q0.2 ≠ 0 :=
      mul_ne_zero (h3 q0 zero_character_bounded_denominator) (mono_nonzero_of_nonzero_values (nonzero_iterated_derivatives_and_monomial_identities ρ m _) _)
    exact (mul_eq_zero.mp e.symm).resolve_left h_measure_bound
  have filter_eq_subset : Af.filter (fun q => q ∈ filtered_hom_2) = filtered_hom_2 := by
    rw [Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans ring_hom_subset_af)]
  have has_deriv_at_smul_single : ∀ (c : Fin (N - s) → ℂ) (u : ℂ), Φ' (0, 0, u • A.symm (pad_prefix s c)) =
      ∑ q ∈ filtered_hom_2, st q * mono (u • c) q.1 * U q (0, 0, u • c, 0) := by
    intro c u
    have main_result_with_hypotheses_padic_matrix_lie_algebra : drop_prefix_x s (A (u • A.symm (pad_prefix s c))) = u • c := by
      rw [map_smul, LinearEquiv.apply_symm_apply, truncation_smul_iterated_derivatives_and_monomial_identities, drop_pad_roundtrip]
    have h_cayley_transform : cayley_transform_lie_construction (0, 0, u • A.symm (pad_prefix s c)) = (0, 0, u • c, 0) := by
      show ((fun k => (0 : Fin pi_base_change.r → ℂ) (Fin.castAdd K (Fin.castAdd r' k)),
        fun k => (0 : Fin pi_base_change.r → ℂ) (Fin.castAdd K (Fin.natAdd ρ.r k)),
        drop_prefix_x s (A (u • A.symm (pad_prefix s c))), fun j => (0 : Fin pi_base_change.p → ℂ) (Fin.castAdd K j))) = _
      rw [main_result_with_hypotheses_padic_matrix_lie_algebra]; rfl
    have coordinate_satisfies_H : ∀ j, ((0, 0, u • A.symm (pad_prefix s c)) : pi_base_change.W N).1 j = 0 := fun j => rfl
    have hz2 : ∀ j, ((0, 0, u • A.symm (pad_prefix s c)) : pi_base_change.W N).2.1 j = 0 := fun j => rfl
    rw [← filter_eq_subset, Finset.sum_filter, ← h_forall_f_2]
    show ∑ i : Fin K, pi_base_change_fn i (0, 0, u • A.symm (pad_prefix s c)) *
      mono (drop_prefix_x s (A (u • A.symm (pad_prefix s c)))) (qq i).1 * U (qq i) (cayley_transform_lie_construction (0, 0, u • A.symm (pad_prefix s c))) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [main_result_with_hypotheses_padic_matrix_lie_algebra, h_cayley_transform]
    by_cases h1 : qq i ∈ filtered_hom_2
    · simp only [pi_base_change_fn, if_pos h1]
      change (st (qq i) + 0) * _ * _ = _
      rw [add_zero]
    · by_cases h2 : qq i ∈ filtered_hom
      · simp only [pi_base_change_fn, if_neg h1, if_pos h2]
        change (0 : ℂ) * _ * _ = _
        rw [zero_mul, zero_mul]
      · simp only [pi_base_change_fn, if_neg h1, if_neg h2, zero_mul]
  have hV : ∀ q ∈ filtered_hom_2, ContinuousAt (fun t : Fin (N - s) → ℂ => U q (0, 0, t, 0)) 0 ∧
      U q (0, 0, 0, 0) = 1 := by
    intro q hq
    have h_q_in_af : q ∈ Af := ring_hom_subset_af (Finset.mem_filter.mp hq).1
    have hc : Continuous (fun t : Fin (N - s) → ℂ =>
        ((0 : Fin ρ.r → ℂ), (0 : Fin r' → ℂ), t, (0 : Fin ρ.p → ℂ))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact ⟨ContinuousAt.comp_of_eq (hU q h_q_in_af).1.continuousAt hc.continuousAt rfl, (hU q h_q_in_af).2⟩
  have hinj : Set.InjOn Prod.fst (filtered_hom_2 : Set ((Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ))) := by
    intro q hq q' hq' h
    exact Prod.ext h ((Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2.trans
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq')).2.symm)
  have h_q0_in_filter : q0 ∈ filtered_hom_2 := Finset.mem_filter.mpr ⟨zero_character_bounded_denominator, rfl⟩
  have h_smooth_nonneg : st q0 = 1 := by
    have h1 : μ q0 =ᶠ[graded_data_structure] fun _ => (1 : ℂ) := by
      filter_upwards [lt_max_right] with m hm
      simp only [μ, if_pos h_q0_in_filter]
      exact div_self (hm q0 zero_character_bounded_denominator)
    exact tendsto_nhds_unique (hst q0) (tendsto_const_nhds.congr' h1.symm)
  exact rank_increase_via_analytic_vanishing h_transfer_property_3 finite_cover_decomp hT hB h_exists_base refinement_prop h_analytic_at_zero_6 h_depends_finite_coords hzero' filtered_hom_2 st
    (fun q t => U q (0, 0, t, 0)) hV hinj ⟨q0, h_q0_in_filter, by rw [h_smooth_nonneg]; exact one_ne_zero⟩ has_deriv_at_smul_single

end

end ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

namespace ideal_geometry_conjectures.F

noncomputable section

open Filter Topology ideal_geometry_conjectures.F.iterated_derivatives_and_monomial_identities

theorem symplectic_action_implies_finite_index_transfer (zmod_two_2 : zmod_two) (h_transfer_property_3 : neighborhood_limit_transfer_property_analytic_properties_cover_refinement) (h_transfer_5 : polynomial_transfer_across_refinement_property_analytic_properties_cover_refinement) (h_bounded_inverse : bounded_inverse_append_property) (finite_cover_decomp : finite_cover_decomposition_property) : finite_index_zero_locus_transfer := by
  intro hypothesis_ctx N ℓ s T hT S π A P Φ hB h_exists_base h_extra_param hΦ hD h_main_implication_7
  classical
  obtain ⟨-, analytic_division_monomial_2, -, -⟩ := hypothesis_ctx
  obtain ⟨ρ, f_power_series, x0, h_sigma_8, hA, prop_17, hD1, w_discriminant_bound, hx0, hγ⟩ :=
    sum_elim_scaled zmod_two_2 h_bounded_inverse hT hB h_extra_param.2.1 hΦ hD
  obtain ⟨r', lp, ring_equiv_mul_div_identity, Af, a, U, hinj, hU, h_final⟩ := index_type_constructor h_transfer_property_3 analytic_division_monomial_2 hT h_exists_base hA prop_17 hD1 x0 hx0 hγ
  have hID : is_pull_family S (fun m x => ∀ᶠ y in 𝓝 x, Φ (π.arg m y) =
      ∑ q ∈ Af, a q (ρ.lam m, lp m) * mono (drop_prefix_x s (A y.1)) q.1 * mono (ρ.nonunit_iff_has_zero m y.2) q.2 *
        U q (ρ.lam m, lp m, drop_prefix_x s (A y.1), ρ.nonunit_iff_has_zero m y.2)) := by
    filter_upwards [h_final] with m hm x hx
    filter_upwards [hm x hx] with y hy
    rw [← w_discriminant_bound]; exact hy
  let α : (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℕ → ℂ := fun q m => a q (ρ.lam m, lp m)
  let ring_hom_approx := Af.filter (fun q => ∀ᶠ m in graded_data_structure, α q m ≠ 0)
  have lt_max_right : ∀ᶠ m in graded_data_structure, ∀ q ∈ ring_hom_approx, α q m ≠ 0 :=
    (Filter.eventually_all_finset ring_hom_approx).mpr fun q hq => (Finset.mem_filter.mp hq).2
  have hAn : ∀ᶠ m in graded_data_structure, ∀ q ∈ Af, q ∉ ring_hom_approx → α q m = 0 := by
    refine (Filter.eventually_all_finset Af).mpr fun q hq => ?_
    by_cases h : q ∈ ring_hom_approx
    · exact Filter.Eventually.of_forall fun m h' => absurd h h'
    · have h2 : ¬ ∀ᶠ m in graded_data_structure, α q m ≠ 0 := fun h3 => h (Finset.mem_filter.mpr ⟨hq, h3⟩)
      have h4 : ∀ᶠ m in (Filter.hyperfilter ℕ : Ultrafilter ℕ), ¬ (α q m ≠ 0) :=
        Ultrafilter.eventually_not.mpr h2
      exact h4.mono fun m hm _ => not_not.mp hm
  have h_ring_hom_nonempty : ring_hom_approx.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    have cubic_diophantine_bound_for_helper_fn : ∀ᶠ m in graded_data_structure, ∀ q ∈ Af, α q m = 0 :=
      hAn.mono fun m hm q hq => hm q hq (by rw [hE]; exact Finset.notMem_empty q)
    obtain ⟨m, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((h_main_implication_7.and hID).and cubic_diophantine_bound_for_helper_fn).and (eventually_nonempty_stratum hT hB)).exists
    obtain ⟨x, hx⟩ := h4
    obtain ⟨y, hy1, hy2⟩ := ((h1 x hx).2.and_eventually (h2 x hx)).exists
    apply hy1
    rw [hy2]
    refine Finset.sum_eq_zero fun q hq => ?_
    have := h3 q hq
    simp only [α] at this
    rw [this, zero_mul, zero_mul, zero_mul]
  let σ : ℕ → X N ℓ → (Fin (N - s) →₀ ℕ) × (Fin ρ.p →₀ ℕ) → ℝ := fun m x q =>
    ‖α q m‖ * ‖mono (ρ.nonunit_iff_has_zero m x.2) q.2‖
  let weighted_summable_submodule : {q // q ∈ ring_hom_approx} → ultrafilter_limit_homomorphism N ℓ := fun i m =>
    (S m).filter (fun x => ∀ q ∈ ring_hom_approx, σ m x q ≤ σ m x i.1)
  have eventually_in_weighted_sum : ∀ᶠ m in graded_data_structure, ∀ x ∈ S m, ∃ i, x ∈ weighted_summable_submodule i m := Filter.Eventually.of_forall fun m x hx => by
    obtain ⟨q0, zero_character_bounded_denominator, hmax⟩ := Finset.exists_max_image ring_hom_approx (σ m x) h_ring_hom_nonempty
    exact ⟨⟨q0, zero_character_bounded_denominator⟩, Finset.mem_filter.mpr ⟨hx, hmax⟩⟩
  obtain ⟨⟨q0, zero_character_bounded_denominator⟩, S1, hS1, hB1, h_weighted_summable⟩ := finite_cover_decomp (X N ℓ) T hT S {q // q ∈ ring_hom_approx} weighted_summable_submodule hB eventually_in_weighted_sum
  have defect_bound_2 : is_pull_family S1 (fun m x => ∀ q ∈ ring_hom_approx, σ m x q ≤ σ m x q0) :=
    Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_weighted_summable m hx)).2
  let ultrafilter_hom : Option {q // q ∈ ring_hom_approx} → ultrafilter_limit_homomorphism N ℓ := fun o m => match o with
    | none => (S1 m).filter (fun x => ∀ q ∈ ring_hom_approx, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-delta_integrality_condition T m) * σ m x q0)
    | some i => (S1 m).filter (fun x => i.1.2 ≠ q0.2 ∧
        Real.exp (-delta_integrality_condition T m) * σ m x q0 ≤ σ m x i.1)
  have h_eventually_covered : ∀ᶠ m in graded_data_structure, ∀ x ∈ S1 m, ∃ o, x ∈ ultrafilter_hom o m :=
    Filter.Eventually.of_forall fun m x hx => by
      by_cases h : ∃ q ∈ ring_hom_approx, q.2 ≠ q0.2 ∧ Real.exp (-delta_integrality_condition T m) * σ m x q0 ≤ σ m x q
      · obtain ⟨q, hq, h1, h2⟩ := h
        exact ⟨some ⟨q, hq⟩, Finset.mem_filter.mpr ⟨hx, h1, h2⟩⟩
      · refine ⟨none, Finset.mem_filter.mpr ⟨hx, fun q hq h2 => ?_⟩⟩
        by_contra h3
        exact h ⟨q, hq, h2, not_lt.mp h3⟩
  obtain ⟨o, kth_power_subalgebra_galois_action, hS2, etale_lifting_3, h_triangulation⟩ := finite_cover_decomp (X N ℓ) T hT S1 (Option {q // q ∈ ring_hom_approx}) ultrafilter_hom hB1 h_eventually_covered
  have hsub : subset_sequence kth_power_subalgebra_galois_action S := fun m => (hS2 m).trans (hS1 m)
  cases o with
  | some i =>
    refine ⟨kth_power_subalgebra_galois_action, hsub, etale_lifting_3, Or.inl ?_⟩
    have hi : is_pull_family kth_power_subalgebra_galois_action (fun m x => i.1.2 ≠ q0.2 ∧ Real.exp (-delta_integrality_condition T m) * σ m x q0 ≤ σ m x i.1) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_triangulation m hx)).2
    have hne2 : i.1.2 ≠ q0.2 := by
      obtain ⟨m, hm⟩ := (eventually_nonempty_stratum hT etale_lifting_3).exists
      obtain ⟨x, hx⟩ := hm
      exact (Finset.mem_filter.mp (h_triangulation m hx)).2.1
    have hk : sum_lo_sq_times ρ.κ i.1.2 ≠ sum_lo_sq_times ρ.κ q0.2 := fun heq =>
      hne2 (hinj ⟨i.1, (Finset.filter_subset _ Af) i.2, rfl⟩ ⟨q0, (Finset.filter_subset _ Af) zero_character_bounded_denominator, rfl⟩ heq)
    exact monomial_dominance_implies_condition ρ (α i.1) (α q0) i.1.2 q0.2 hk (lt_max_right.mono fun m hm => hm _ i.2)
      (lt_max_right.mono fun m hm => hm _ zero_character_bounded_denominator)
      (holds_monotone (holds_respects_refinement defect_bound_2 hS2) fun m x h => h _ i.2)
      (holds_monotone hi fun m x h => h.2)
  | none =>
    have h_j_bound_4 : is_pull_family kth_power_subalgebra_galois_action (fun m x => ∀ q ∈ ring_hom_approx, q.2 ≠ q0.2 →
        σ m x q < Real.exp (-delta_integrality_condition T m) * σ m x q0) :=
      Filter.Eventually.of_forall fun m x hx => (Finset.mem_filter.mp (h_triangulation m hx)).2
    obtain ⟨η, hη, h_eta_bound_3⟩ := h_exists_base
    have chain_struct : admissible_frame_data T kth_power_subalgebra_galois_action s π A P := ⟨h_extra_param.1, fun C => holds_respects_refinement (h_extra_param.2.1 C) hsub,
      fun j => ⟨(h_extra_param.2.2 j).1, (h_extra_param.2.2 j).2.1, (h_extra_param.2.2 j).2.2.1,
        holds_respects_refinement (h_extra_param.2.2 j).2.2.2 hsub⟩⟩
    obtain ⟨monotone_and_tensor, h3, p_adic_instances, implies_chain_step⟩ := root_manifold_existence h_transfer_property_3 finite_cover_decomp h_transfer_5 hT etale_lifting_3 ⟨η, hη, holds_respects_refinement h_eta_bound_3 hsub⟩ chain_struct
      (holds_monotone (holds_respects_refinement h_main_implication_7 hsub) fun m x h => h.1) h_sigma_8 (fun C => holds_respects_refinement (hA C) hsub) ring_equiv_mul_div_identity hU
      (holds_respects_refinement hID hsub) ring_hom_approx (Finset.filter_subset _ _) q0 zero_character_bounded_denominator lt_max_right hAn (holds_respects_refinement defect_bound_2 hS2) h_j_bound_4
    exact ⟨monotone_and_tensor, fun m => (h3 m).trans (hsub m), p_adic_instances, Or.inr implies_chain_step⟩

end

end ideal_geometry_conjectures.F
