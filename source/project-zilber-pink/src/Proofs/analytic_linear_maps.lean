import Proofs.analytic_cover_properties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.F.analytic_linear_maps_and_ideals

noncomputable section

open Filter Topology

abbrev define_val_composition (r p N : ℕ) : Type := (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)

lemma linear_map_is_analytic {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) (x : E) :
    AnalyticAt ℂ f x := by
  have := (LinearMap.toContinuousLinearMap f).analyticAt x
  simpa using this

lemma linear_equiv_is_analytic {N : ℕ} (B : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (x : Fin N → ℂ) :
    AnalyticAt ℂ (fun t => B t) x := by
  simpa using linear_map_is_analytic B.toLinearMap x

lemma coordinate_projection_is_analytic {ι : Type} [Fintype ι] (o : ι) (x : ι → ℂ) :
    AnalyticAt ℂ (fun v : ι → ℂ => v o) x :=
  (analyticAt_pi_iff (f := fun (i : ι) (v : ι → ℂ) => v i) (e := x)).mp analyticAt_id o

lemma linear_equiv_component_analytic {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (i : Fin N) (x : define_val_composition r p N) :
    AnalyticAt ℂ (fun w : define_val_composition r p N => A w.2.2 i) x := by
  have h1 : AnalyticAt ℂ (fun w : define_val_composition r p N => w.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (coordinate_projection_is_analytic i _).comp ((linear_equiv_is_analytic A _).comp h1)

lemma shift_zero_is_identity_analytic_linear_maps_and_ideals {N : ℕ} (t : Fin N → ℂ) : truncate_below 0 t = t := by
  funext i
  simp [truncate_below]

abbrev mv_poly_fin5 (r p N k : ℕ) : Type := Fin r ⊕ Fin p ⊕ {i : Fin N // k < (i : ℕ)}

def extract_component {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) (w : define_val_composition r p N) :
    Option (mv_poly_fin5 r p N k) → ℂ :=
  fun o => o.elim (A w.2.2 ⟨k, hk⟩) (Sum.elim w.1 (Sum.elim w.2.1 (fun i => A w.2.2 i.1)))

def reconstruct_triple {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (v : Option (mv_poly_fin5 r p N k) → ℂ) :
    define_val_composition r p N :=
  (fun a => v (some (Sum.inl a)), fun b => v (some (Sum.inr (Sum.inl b))),
    A.symm (fun i => if (i : ℕ) = k then v none else
      if h : k < (i : ℕ) then v (some (Sum.inr (Sum.inr ⟨i, h⟩))) else 0))

lemma extract_none_gives_kth_entry {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : define_val_composition r p N) : extract_component A k hk w none = A w.2.2 ⟨k, hk⟩ := rfl

lemma reconstruct_after_extract {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (w : define_val_composition r p N) : reconstruct_triple A k (extract_component A k hk w) = (w.1, w.2.1, A.symm (truncate_below k (A w.2.2))) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = A.symm _
  congr 1
  funext i
  simp only [extract_component, truncate_below, Option.elim]
  by_cases h1 : (i : ℕ) = k
  · have hi : i = ⟨k, hk⟩ := Fin.ext h1
    subst hi
    simp
  · by_cases h3 : k < (i : ℕ)
    · simp [h1, h3, show ¬ (i : ℕ) < k by omega]
    · simp [h1, h3, show (i : ℕ) < k by omega]

lemma reconstruct_delta_function {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (u : ℂ) :
    reconstruct_triple (r := r) (p := p) A k (fun o => o.elim u fun _ => 0) =
      ((0 : Fin r → ℂ), (0 : Fin p → ℂ), u • A.symm (successor_index_selector N k)) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = u • A.symm (successor_index_selector N k)
  rw [← map_smul]
  congr 1
  funext i
  by_cases h1 : (i : ℕ) = k
  · simp [h1, successor_index_selector]
  · by_cases h3 : k < (i : ℕ) <;> simp [h1, h3, successor_index_selector]

lemma extract_zero_is_zero_analytic_linear_maps_and_ideals {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N) :
    extract_component A k hk (0 : define_val_composition r p N) = 0 := by
  funext o
  rcases o with _ | (a | b | i) <;> simp [extract_component]

lemma reconstruct_zero_is_zero {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) :
    reconstruct_triple (r := r) (p := p) A k 0 = 0 := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  show A.symm _ = 0
  convert map_zero A.symm using 2
  funext i
  simp

lemma extract_analytic {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (x : define_val_composition r p N) : AnalyticAt ℂ (extract_component A k hk) x := by
  show AnalyticAt ℂ (fun w => fun o => extract_component A k hk w o) x
  refine AnalyticAt.pi (f := fun o w => extract_component A k hk w o) fun o => ?_
  rcases o with _ | (a | b | i)
  · show AnalyticAt ℂ (fun w : define_val_composition r p N => A w.2.2 ⟨k, hk⟩) x
    exact linear_equiv_component_analytic A _ x
  · show AnalyticAt ℂ (fun w : define_val_composition r p N => w.1 a) x
    exact (coordinate_projection_is_analytic a _).comp analyticAt_fst
  · show AnalyticAt ℂ (fun w : define_val_composition r p N => w.2.1 b) x
    exact (coordinate_projection_is_analytic b _).comp (analyticAt_fst.comp analyticAt_snd)
  · show AnalyticAt ℂ (fun w : define_val_composition r p N => A w.2.2 i.1) x
    exact linear_equiv_component_analytic A _ x

lemma reconstruct_analytic {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ)
    (v0 : Option (mv_poly_fin5 r p N k) → ℂ) :
    AnalyticAt ℂ (fun v => reconstruct_triple (r := r) (p := p) A k v) v0 := by
  simp only [reconstruct_triple]
  refine AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)
  · exact AnalyticAt.pi fun a => coordinate_projection_is_analytic _ _
  · exact AnalyticAt.pi fun b => coordinate_projection_is_analytic _ _
  · refine (linear_equiv_is_analytic A.symm _).comp (AnalyticAt.pi fun i => ?_)
    by_cases h1 : (i : ℕ) = k
    · simp only [if_pos h1]
      exact coordinate_projection_is_analytic _ _
    · simp only [if_neg h1]
      by_cases h3 : k < (i : ℕ)
      · simp only [dif_pos h3]
        exact coordinate_projection_is_analytic _ _
      · simp only [dif_neg h3]
        exact analyticAt_const

lemma division_with_remainder_analytic_linear_maps_and_ideals (hW : weierstrass_preparation_analytic_properties_cover_refinement) {r p N : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ)) (k : ℕ) (hk : k < N)
    (P : define_val_composition r p N → ℂ) (hP : AnalyticAt ℂ P 0) (h_divides_2 : depends_on_finitely_many_coords A k P)
    (has_deriv_at_smul_single : ¬ ((fun u : ℂ => P (0, 0, u • A.symm (successor_index_selector N k))) =ᶠ[𝓝 0] fun _ => 0)) :
    ∃ μ : ℕ, ∀ g : define_val_composition r p N → ℂ, AnalyticAt ℂ g 0 → depends_on_finitely_many_coords A k g →
      ∃ (h : define_val_composition r p N → ℂ) (R : Fin μ → define_val_composition r p N → ℂ), AnalyticAt ℂ h 0 ∧
        (∀ i, AnalyticAt ℂ (R i) 0 ∧ depends_on_finitely_many_coords A (k + 1) (R i)) ∧
        g =ᶠ[𝓝 0] fun w => h w * P w + ∑ i, R i w * (A w.2.2 ⟨k, hk⟩) ^ (i : ℕ) := by
  have add_order_eq_n_2 : analyticOrderAt
      (fun u : ℂ => (P ∘ reconstruct_triple A k) (fun o : Option (mv_poly_fin5 r p N k) => o.elim u fun _ => 0)) 0 ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro h
    apply has_deriv_at_smul_single
    filter_upwards [h] with u hu
    simpa [reconstruct_delta_function] using hu
  obtain ⟨μ, hμ⟩ := ENat.ne_top_iff_exists.mp add_order_eq_n_2
  refine ⟨μ, fun g hg hgd => ?_⟩
  have h_analytic_at_zero_4 : AnalyticAt ℂ (P ∘ reconstruct_triple A k) 0 := hP.comp_of_eq (reconstruct_analytic A k 0) (reconstruct_zero_is_zero A k)
  have h_bound_in_sphere : AnalyticAt ℂ (g ∘ reconstruct_triple A k) 0 := hg.comp_of_eq (reconstruct_analytic A k 0) (reconstruct_zero_is_zero A k)
  obtain ⟨h, R, hh, hR, heq⟩ := hW (mv_poly_fin5 r p N k) (P ∘ reconstruct_triple A k) μ h_analytic_at_zero_4 hμ.symm (g ∘ reconstruct_triple A k) h_bound_in_sphere
  have analytic_approx_3 : Tendsto (extract_component A k hk) (𝓝 (0 : define_val_composition r p N)) (𝓝 0) := by
    have := (extract_analytic A k hk (0 : define_val_composition r p N)).continuousAt.tendsto
    rwa [extract_zero_is_zero_analytic_linear_maps_and_ideals] at this
  have heq1 := heq.comp_tendsto analytic_approx_3
  have hs : AnalyticAt ℂ (fun w : define_val_composition r p N => fun y => extract_component A k hk w (some y)) 0 :=
    AnalyticAt.pi fun y => (coordinate_projection_is_analytic (some y) _).comp (extract_analytic A k hk 0)
  refine ⟨h ∘ extract_component A k hk, fun i w => R i (fun y => extract_component A k hk w (some y)),
    hh.comp_of_eq (extract_analytic A k hk 0) (extract_zero_is_zero_analytic_linear_maps_and_ideals A k hk), fun i => ⟨?_, ?_⟩, ?_⟩
  · exact (hR i).comp_of_eq hs (by funext y; simp [extract_zero_is_zero_analytic_linear_maps_and_ideals])
  · refine Filter.Eventually.of_forall fun w => ?_
    show R i (fun y => extract_component A k hk w (some y)) =
      R i (fun y => extract_component A k hk (w.1, w.2.1, A.symm (truncate_below (k + 1) (A w.2.2))) (some y))
    congr 1
    funext y
    rcases y with a | b | ⟨j, hj⟩
    · rfl
    · rfl
    · show A w.2.2 j = A (A.symm (truncate_below (k + 1) (A w.2.2))) j
      rw [LinearEquiv.apply_symm_apply]
      simp only [truncate_below]
      rw [if_neg (by omega)]
  · filter_upwards [heq1, hgd, h_divides_2] with w h1 h2 h3
    simp only [Function.comp_apply, reconstruct_after_extract, extract_none_gives_kth_entry] at h1
    rw [h2, h1, ← h3]
    rfl

def coeff_in_filter_scaled {r p N s : ℕ} (P : Fin s → define_val_composition r p N → ℂ) (g : define_val_composition r p N → ℂ) : Prop :=
  ∃ H : Fin s → define_val_composition r p N → ℂ, (∀ j, AnalyticAt ℂ (H j) 0) ∧
    g =ᶠ[𝓝 0] fun w => ∑ j, H j w * P j w

lemma coeff_in_filter_scaled.congr {r p N s : ℕ} {P : Fin s → define_val_composition r p N → ℂ} {g g' : define_val_composition r p N → ℂ}
    (h : coeff_in_filter_scaled P g) (e : g =ᶠ[𝓝 0] g') : coeff_in_filter_scaled P g' := by
  obtain ⟨H, hH, hg⟩ := h
  exact ⟨H, hH, e.symm.trans hg⟩

lemma coeff_in_filter_scaled.integrable_zero_2 {r p N s : ℕ} {P : Fin s → define_val_composition r p N → ℂ} : coeff_in_filter_scaled P (fun _ => 0) :=
  ⟨fun _ _ => 0, fun _ => analyticAt_const, Filter.Eventually.of_forall fun w => by simp⟩

lemma coeff_in_filter_scaled.add {r p N s : ℕ} {P : Fin s → define_val_composition r p N → ℂ} {g1 g2 : define_val_composition r p N → ℂ}
    (h1 : coeff_in_filter_scaled P g1) (h2 : coeff_in_filter_scaled P g2) : coeff_in_filter_scaled P (fun w => g1 w + g2 w) := by
  obtain ⟨H1, one_le_h, e1⟩ := h1
  obtain ⟨H2, h_coeff_vanishes_3, e2⟩ := h2
  refine ⟨fun j w => H1 j w + H2 j w, fun j => (one_le_h j).fun_add (h_coeff_vanishes_3 j), ?_⟩
  filter_upwards [e1, e2] with w a b
  rw [a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma coeff_in_filter_scaled.le_mul_left_mono {r p N s : ℕ} {P : Fin s → define_val_composition r p N → ℂ} {a g : define_val_composition r p N → ℂ}
    (ha : AnalyticAt ℂ a 0) (h : coeff_in_filter_scaled P g) : coeff_in_filter_scaled P (fun w => a w * g w) := by
  obtain ⟨H, hH, e⟩ := h
  refine ⟨fun j w => a w * H j w, fun j => ha.fun_mul (hH j), ?_⟩
  filter_upwards [e] with w hw
  rw [hw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma coeff_in_filter_scaled.gen {r p N s : ℕ} (P : Fin s → define_val_composition r p N → ℂ) (ring_int_embedding : Fin s) : coeff_in_filter_scaled P (P ring_int_embedding) :=
  ⟨fun j _ => if j = ring_int_embedding then 1 else 0, fun _ => analyticAt_const,
    Filter.Eventually.of_forall fun w => by simp⟩

lemma coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 {r p N s : ℕ} {P : Fin s → define_val_composition r p N → ℂ} {ι : Type} [Fintype ι]
    (g : ι → define_val_composition r p N → ℂ) (h : ∀ i, coeff_in_filter_scaled P (g i)) : coeff_in_filter_scaled P (fun w => ∑ i, g i w) := by
  classical
  have key : ∀ t : Finset ι, coeff_in_filter_scaled P (fun w => ∑ i ∈ t, g i w) := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using (coeff_in_filter_scaled.integrable_zero_2 : coeff_in_filter_scaled P (fun _ => 0))
    · intro a t ha ih
      simpa [Finset.sum_insert ha] using (h a).add ih
  exact key Finset.univ

lemma approximation_by_analytic_basis (hW : weierstrass_preparation_analytic_properties_cover_refinement) {r p N s : ℕ} (A : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ))
    (P : Fin s → define_val_composition r p N → ℂ) (hT : admissible_polynomial_tuple A P) :
    ∀ k, k ≤ s → ∃ (ι : Type) (_ : Fintype ι) (M : ι → define_val_composition r p N → ℂ),
      (∀ γ, AnalyticAt ℂ (M γ) 0) ∧
      ∀ Φ : define_val_composition r p N → ℂ, AnalyticAt ℂ Φ 0 → ∃ φ : ι → define_val_composition r p N → ℂ,
        (∀ γ, AnalyticAt ℂ (φ γ) 0 ∧ depends_on_finitely_many_coords A k (φ γ)) ∧
        coeff_in_filter_scaled P (fun w => Φ w - ∑ γ, φ γ w * M γ w) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Unit, inferInstance, fun _ _ => 1, fun _ => analyticAt_const,
      fun Φ hΦ => ⟨fun _ => Φ, fun _ => ⟨hΦ, ?_⟩, ?_⟩⟩
    · exact Filter.Eventually.of_forall fun w => by simp [shift_zero_is_identity_analytic_linear_maps_and_ideals]
    · exact coeff_in_filter_scaled.integrable_zero_2.congr (Filter.Eventually.of_forall fun w => by simp)
  | succ k ih =>
    intro homomorphism_lift_via_surjection
    have k_lt_s : k < s := by omega
    have transition_bound : k < N := by have := hT.1; omega
    obtain ⟨ι, hι, M, hM, exists_integer_valued_element_sharing_kernel⟩ := ih (by omega)
    obtain ⟨μ, hμ⟩ := division_with_remainder_analytic_linear_maps_and_ideals hW A k transition_bound (P ⟨k, k_lt_s⟩) (hT.2 ⟨k, k_lt_s⟩).1
      (hT.2 ⟨k, k_lt_s⟩).2.1 (hT.2 ⟨k, k_lt_s⟩).2.2
    refine ⟨ι × Fin μ, inferInstance, fun q w => M q.1 w * (A w.2.2 ⟨k, transition_bound⟩) ^ (q.2 : ℕ),
      fun q => (hM q.1).fun_mul ((linear_equiv_component_analytic A _ 0).fun_pow _), fun Φ hΦ => ?_⟩
    obtain ⟨φ, hφ, hI⟩ := exists_integer_valued_element_sharing_kernel Φ hΦ
    choose hq R h_choose_bound hR heq using fun γ => hμ (φ γ) (hφ γ).1 (hφ γ).2
    refine ⟨fun q => R q.1 q.2, fun q => hR q.1 q.2, ?_⟩
    have hI2 : coeff_in_filter_scaled P (fun w => ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, transition_bound⟩) ^ (i : ℕ))) := by
      refine coeff_in_filter_scaled.height_sum_le_bounded_arithmetic_instances_3 _ fun γ => coeff_in_filter_scaled.le_mul_left_mono (hM γ) ?_
      refine (coeff_in_filter_scaled.le_mul_left_mono (h_choose_bound γ) (coeff_in_filter_scaled.gen P ⟨k, k_lt_s⟩)).congr ?_
      filter_upwards [heq γ] with w hw
      rw [hw]
      ring
    have key : ∀ w, (Φ w - ∑ γ, φ γ w * M γ w) + ∑ γ, M γ w *
        (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, transition_bound⟩) ^ (i : ℕ)) =
        Φ w - ∑ q : ι × Fin μ, R q.1 q.2 w * (M q.1 w * (A w.2.2 ⟨k, transition_bound⟩) ^ (q.2 : ℕ)) := by
      intro w
      rw [Fintype.sum_prod_type]
      have e : ∀ γ, M γ w * (φ γ w - ∑ i, R γ i w * (A w.2.2 ⟨k, transition_bound⟩) ^ (i : ℕ)) =
          φ γ w * M γ w - ∑ i, R γ i w * (M γ w * (A w.2.2 ⟨k, transition_bound⟩) ^ (i : ℕ)) := by
        intro γ
        rw [mul_sub, Finset.mul_sum]
        exact congrArg₂ (· - ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ => by ring)
      rw [Finset.sum_congr rfl fun γ _ => e γ, Finset.sum_sub_distrib]
      ring
    exact (hI.add hI2).congr (Filter.Eventually.of_forall fun w => key w)

theorem main_result_analytic_linear_maps_and_ideals (hW : weierstrass_preparation_analytic_properties_cover_refinement) : ideal_membership_decomposition_analytic_properties_cover_refinement := by
  intro r p N s A P hT
  obtain ⟨ι, hι, M, hM, exists_integer_valued_element_sharing_kernel⟩ := approximation_by_analytic_basis hW A P hT s le_rfl
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i => M (e.symm i), fun i => hM _, fun Φ hΦ => ?_⟩
  obtain ⟨φ, hφ, H, hH, hI⟩ := exists_integer_valued_element_sharing_kernel Φ hΦ
  refine ⟨fun i => φ (e.symm i), H, fun i => hφ _, hH, ?_⟩
  filter_upwards [hI] with w hw
  show Φ w = ∑ i, φ (e.symm i) w * M (e.symm i) w + ∑ j, H j w * P j w
  have hs : ∑ i, φ (e.symm i) w * M (e.symm i) w = ∑ γ, φ γ w * M γ w :=
    Equiv.sum_comp e.symm (fun γ => φ γ w * M γ w)
  rw [hs]
  linear_combination hw

lemma mv_polynomial_analytic_composition {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (q : MvPolynomial σ ℤ) (F : σ → E → ℂ) (x : E) (hF : ∀ i, AnalyticAt ℂ (F i) x) :
    AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w) q) x := by
  induction q using MvPolynomial.induction_on
  next a =>
    show AnalyticAt ℂ (fun w => MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => F i w)
      (MvPolynomial.C a)) x
    simp only [MvPolynomial.eval₂_C]
    exact analyticAt_const
  next a b ha hb =>
    simpa using ha.fun_add hb
  next a i ha =>
    simpa using ha.fun_mul (hF i)

lemma charpoly_coeff_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (F : Fin n → Fin n → E → ℂ) (x : E) (hF : ∀ a b, AnalyticAt ℂ (F a b) x) (i : ℕ) :
    AnalyticAt ℂ (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) x := by
  have key : ∀ w, (Matrix.of fun a b => F a b w).charpoly.coeff i =
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ad_orthogonality : Fin n × Fin n => F ad_orthogonality.1 ad_orthogonality.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := fun w =>
    (Matrix.charpoly.univ_coeff_eval₂Hom (Fin n) (Int.castRingHom ℂ)
      (fun ad_orthogonality : Fin n × Fin n => F ad_orthogonality.1 ad_orthogonality.2 w) i).symm
  have h_sum_elim_eq : (fun w => (Matrix.of fun a b => F a b w).charpoly.coeff i) = fun w =>
      MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ad_orthogonality : Fin n × Fin n => F ad_orthogonality.1 ad_orthogonality.2 w)
        ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) := funext key
  rw [h_sum_elim_eq]
  exact mv_polynomial_analytic_composition ((Matrix.charpoly.univ ℤ (Fin n)).coeff i) (fun ad_orthogonality w => F ad_orthogonality.1 ad_orthogonality.2 w) x
    (fun ad_orthogonality => hF ad_orthogonality.1 ad_orthogonality.2)

open Matrix in
theorem ideal_membership_implies_integral_dependence (h4 : ideal_membership_decomposition_analytic_properties_cover_refinement) : integral_dependence_analytic_properties_cover_refinement := by
  intro r p N s A P hT Φ hΦ
  obtain ⟨n, M, hM, exists_integer_valued_element_sharing_kernel⟩ := h4 r p N s A P hT
  obtain ⟨ψ, H0, -, -, h1⟩ := exists_integer_valued_element_sharing_kernel (fun _ => 1) analyticAt_const
  choose φ H hφ hH h_submodule_span using fun γ => exists_integer_valued_element_sharing_kernel (fun w => Φ w * M γ w) (hΦ.fun_mul (hM γ))
  refine ⟨n, fun i w => (Matrix.of fun a b => φ a b w).charpoly.coeff (i : ℕ),
    fun i => ⟨charpoly_coeff_analytic φ 0 (fun a b => (hφ a b).1) i, ?_⟩, ?_⟩
  · have cubic_diophantine_bound_for_helper_fn : ∀ᶠ w in 𝓝 (0 : define_val_composition r p N), ∀ a b,
        φ a b w = φ a b (w.1, w.2.1, A.symm (truncate_below s (A w.2.2))) :=
      Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hφ a b).2
    exact cubic_diophantine_bound_for_helper_fn.mono fun w hw => by simp only [hw]
  · filter_upwards [h1, Filter.eventually_all.mpr h_submodule_span] with w hw1 h_bound_result_3 hP
    set B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => φ a b w with hB
    have hK : (Matrix.scalar (Fin n) (Φ w) - B) *ᵥ (fun γ => M γ w) = 0 := by
      funext γ
      have e1 : (Matrix.scalar (Fin n) (Φ w) *ᵥ (fun γ => M γ w)) γ = Φ w * M γ w := by
        simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
      have e2 : (B *ᵥ fun γ => M γ w) γ = ∑ γ', φ γ γ' w * M γ' w := by
        simp [hB, Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, Pi.sub_apply, e1, e2, h_bound_result_3 γ]
      simp [hP]
    have differentiability_of_matrix_determinant : (Matrix.scalar (Fin n) (Φ w) - B).det = 0 := by
      by_contra hd
      have hz := Matrix.eq_zero_of_mulVec_eq_zero hd hK
      have hz' : ∀ γ, M γ w = 0 := fun γ => congrFun hz γ
      simp [hz', hP] at hw1
    have homogeneous_form_eval_diophantine_approximation_main_2 : B.charpoly.eval (Φ w) = 0 := by
      rw [Matrix.eval_charpoly]
      exact differentiability_of_matrix_determinant
    have hn : B.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hc1 : B.charpoly.coeff n = 1 := by
      have := (Matrix.charpoly_monic B).coeff_natDegree
      rwa [hn] at this
    rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ, hc1, one_mul] at homogeneous_form_eval_diophantine_approximation_main_2
    have hs : ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) =
        ∑ i ∈ Finset.range n, B.charpoly.coeff i * Φ w ^ i :=
      Fin.sum_univ_eq_sum_range (fun i => B.charpoly.coeff i * Φ w ^ i) n
    show Φ w ^ n + ∑ i : Fin n, B.charpoly.coeff (i : ℕ) * Φ w ^ (i : ℕ) = 0
    rw [hs, add_comm]
    exact homogeneous_form_eval_diophantine_approximation_main_2

theorem main_hypothesis_implies (hW : weierstrass_preparation_analytic_properties_cover_refinement) : integral_dependence_analytic_properties_cover_refinement := ideal_membership_implies_integral_dependence (main_result_analytic_linear_maps_and_ideals hW)

end

end ideal_geometry_conjectures.F.analytic_linear_maps_and_ideals
