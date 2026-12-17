import Proofs.hahn_series_algebra_map
import Proofs.laurent_pole_approximation

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

namespace covering_fiber_decomposition

section Ends
variable {X ι : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {β : ι → Option ℂ} {e : ι → ℕ}
  {σ : ι → ℂ → X} {r ρ : ℝ}

theorem singleton_funext (s : lifting_data_valuation_ring_axioms 1) : (fun _ => s 0) = s :=
  funext fun i => congrArg s (Subsingleton.elim 0 i)

theorem finite_common_roots {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    {z : ℂ | MvPolynomial.eval (fun _ => z) Q = 0}.Finite := by
  have h : ∀ (P : MvPolynomial (Fin 1) ℂ) (z : ℂ), MvPolynomial.eval (fun _ => z) P =
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) P).eval z := by
    intro P z
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Subsingleton.elim i default]
  simp only [h Q]
  exact Polynomial.finite_setOfPred_isRoot ((EmbeddingLike.map_ne_zero_iff).2 hQ)

theorem punctured_disk_monotone_in_radius (e : ℕ) {ρ r : ℝ} (h : ρ ≤ r) : punctured_disk e ρ ⊆ punctured_disk e r :=
  fun _ hs => ⟨hs.1, hs.2.trans_le h⟩

theorem opaque_function_differentiable_at_nonzero (β : Option ℂ) (e : ℕ) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (branch_map β e) s := by
  cases β with
  | none => exact (differentiableAt_id.pow e).inv (pow_ne_zero e hs)
  | some b => exact (differentiableAt_id.pow e).const_add b

theorem opaque_function_deriv_nonzero (β : Option ℂ) {e : ℕ} (he : 0 < e) {s : ℂ} (hs : s ≠ 0) :
    deriv (branch_map β e) s ≠ 0 := by
  have h : (e : ℂ) * s ^ (e - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs)
  cases β with
  | none =>
    have hd : HasDerivAt (branch_map none e) _ s := (hasDerivAt_pow e s).inv (pow_ne_zero e hs)
    rw [hd.deriv]
    exact div_ne_zero (neg_ne_zero.2 h) (pow_ne_zero _ (pow_ne_zero e hs))
  | some b =>
    have hd : HasDerivAt (branch_map (some b) e) _ s := (hasDerivAt_pow e s).const_add b
    rwa [hd.deriv]

theorem finprod_via_bijection {Y κ M : Type*} [Fintype κ] [CommMonoid M] {τ : κ → Y}
    {F : Set Y} (h : BijOn τ univ F) (g : Y → M) : ∏ᶠ x ∈ F, g x = ∏ i, g (τ i) := by
  rw [← finprod_mem_eq_of_bijOn (f := fun i => g (τ i)) τ h fun _ _ => rfl, finprod_mem_univ,
    finprod_eq_prod_of_fintype]

theorem local_bijection_near_nonzero_discriminant {n : ℕ} {U : structure_with_polynomial_data X n} (sh : covering_basic_properties) (hU : U.valid_branch_chart)
    {ξ : lifting_data_valuation_ring_axioms n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) :
    ∃ r > (0 : ℝ), ∃ σ : Fin U.degree_2 → lifting_data_valuation_ring_axioms n → X, (∀ ζ ∈ ball ξ r, MvPolynomial.eval ζ U.Δ ≠ 0) ∧
      (∀ i, U.local_section (ball ξ r) (σ i)) ∧
        ∀ ζ ∈ ball ξ r, BijOn (fun i => σ i ζ) univ (U.fiber_of_p ζ) := by
  have ho : IsOpen {ζ : lifting_data_valuation_ring_axioms n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.1 ho ξ hξ
  obtain ⟨σ, h1, h2⟩ := (sh n X U hU).2.2.1 (ball ξ r) isOpen_ball (convex_ball ξ r) hs
  exact ⟨r, hr, σ, hs, h1, h2⟩

theorem fiberwise_product_differentiable {n : ℕ} {U : structure_with_polynomial_data X n} (sh : covering_basic_properties) (hU : U.valid_branch_chart)
    {f : X → ℂ} (hf : U.monodromy_around_circle f) :
    DifferentiableOn ℂ (fun ξ => ∏ᶠ x ∈ U.fiber_of_p ξ, f x) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
  intro ξ hξ
  obtain ⟨r, hr, σ, -, h1, h2⟩ := local_bijection_near_nonzero_discriminant sh hU hξ
  have : DifferentiableAt ℂ (fun ζ => ∏ i, f (σ i ζ)) ξ :=
    (HasFDerivAt.finsetProd fun i _ =>
      ((hf _ _ (h1 i)).differentiableAt (ball_mem_nhds ξ hr)).hasFDerivAt).differentiableAt
  refine (this.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds ξ hr] with ζ hζ using finprod_via_bijection (h2 ζ hζ) f

def complement_of_roots_and_ball_union (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem parametrization_evaluation_identity (h : C.chart_parametrization_condition β e σ r) (i : ι) {s : ℂ} (hs : s ∈ punctured_disk (e i) r) :
    C.p (σ i s) = fun _ => branch_map (β i) (e i) s := by
  rw [← singleton_funext (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem disk_membership_disc_scaling (h : C.chart_parametrization_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι)
    {s : ℂ} (hs : s ∈ punctured_disk (e i) r) :
    branch_map (β i) (e i) s ∈ complement_of_roots_and_ball_union C.Δ ρ ↔ s ∈ punctured_disk (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖branch_map none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [branch_map]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (branch_map none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖branch_map (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [branch_map]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (branch_map (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases h_place_height_2 : b' = b
      · rwa [h_place_height_2, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' h_place_height_2
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (branch_map (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem bijection_on_fiber_product (h : C.chart_parametrization_condition β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ}
    (hz : z ∈ complement_of_roots_and_ball_union C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2)
      {w | w.2 ∈ punctured_disk (e w.1) ρ ∧ branch_map (β w.1) (e w.1) w.2 = z} (C.fiber_of_p fun _ => z) := by
  have hu : ∀ x ∈ C.fiber_of_p fun _ => z, ∃! w : ι × ℂ, w.2 ∈ punctured_disk (e w.1) r ∧ σ w.1 w.2 = x :=
    fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2)
      {w | w.2 ∈ punctured_disk (e w.1) ρ ∧ branch_map (β w.1) (e w.1) w.2 = z} (C.fiber_of_p fun _ => z) :=
    fun w hw => ⟨((h.2.2.1 w.1).2.2.2 _ (punctured_disk_monotone_in_radius _ hρr hw.1)).1, by
      rw [mem_preimage, parametrization_evaluation_identity h _ (punctured_disk_monotone_in_radius _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨punctured_disk_monotone_in_radius _ hρr hw.1, he⟩ ⟨punctured_disk_monotone_in_radius _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : branch_map (β w.1) (e w.1) w.2 = z := congrFun ((parametrization_evaluation_identity h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(disk_membership_disc_scaling h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end Ends

section Roots
variable {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}

theorem nth_roots_finset_card_punctured_disk_root_topology {e : ℕ} (he : 0 < e) {t : ℂ} (ht : t ≠ 0) :
    (Polynomial.nthRootsFinset e t).card = e := by
  have hζ := Complex.isPrimitiveRoot_exp e he.ne'
  rw [Polynomial.nthRootsFinset_def, Multiset.toFinset_card_of_nodup (hζ.nthRoots_nodup ht),
    hζ.card_nthRoots, ite_eq_left (IsAlgClosed.exists_pow_nat_eq t he)]

theorem root_separation (h : C.chart_parametrization_condition β e σ r) {b u v : ℂ}
    (hb : MvPolynomial.eval (fun _ => b) C.Δ = 0) (h_u0_le_u : u ≠ 0) (hu : ‖u‖ < r) (frame_derivative_formula : ‖v‖ < r) :
    u⁻¹ ≠ b + v := fun huv => by
  have h1 : r⁻¹ < ‖u⁻¹‖ := by
    rw [norm_inv]
    exact inv_strictAnti₀ (norm_pos_iff.2 h_u0_le_u) hu
  rw [huv] at h1
  linarith [(h.2.1 b hb).1, norm_add_le b v]

theorem root_uniqueness (h : C.chart_parametrization_condition β e σ r) {b c u v : ℂ}
    (hb : MvPolynomial.eval (fun _ => b) C.Δ = 0) (hc : MvPolynomial.eval (fun _ => c) C.Δ = 0)
    (hu : ‖u‖ < r) (frame_derivative_formula : ‖v‖ < r) (huv : b + u = c + v) : c = b := by
  by_contra kernel_nonzero
  have h1 := (h.2.1 b hb).2 c hc kernel_nonzero
  rw [show c - b = u - v by linear_combination -huv] at h1
  linarith [norm_sub_le u v]

theorem root_membership_iff (h : C.chart_parametrization_condition β e σ r) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) {t : ℂ}
    (ht : t ∈ punctured_disk 1 r) (i : Fin k) (s : ℂ) :
    s ∈ punctured_disk (e i) r ∧ branch_map (β i) (e i) s = branch_map b 1 t ↔ β i = b ∧ s ^ e i = t := by
  obtain ⟨he, hβ, -⟩ := h.2.2.1 i
  have ht' : ‖t‖ < r := by simpa using ht.2
  constructor
  · rintro ⟨⟨hs₀, hs⟩, hst⟩
    rw [← norm_pow] at hs
    rcases hi : β i with _ | c <;> rcases b with _ | b <;>
      simp only [hi, branch_map, Option.elim, pow_one] at hst
    · exact ⟨rfl, inv_injective hst⟩
    · exact absurd hst (root_separation h (hb b rfl) (pow_ne_zero _ hs₀) hs ht')
    · exact absurd hst.symm (root_separation h (hβ c hi) ht.1 ht' hs)
    · obtain rfl := root_uniqueness h (hβ c hi) (hb b rfl) hs ht' hst
      exact ⟨rfl, add_left_cancel hst⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨fun hs => ht.1 (by rw [hs, zero_pow he.ne']), by rwa [← norm_pow]⟩,
      by simp only [branch_map, pow_one]⟩

theorem finprod_over_fiber_equals_product_roots {M : Type} [CommMonoid M] (h : C.chart_parametrization_condition β e σ r) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) {t : ℂ}
    (ht : t ∈ punctured_disk 1 r) (F : X → M) :
    ∏ᶠ x ∈ C.fiber_of_p (fun _ => branch_map b 1 t), F x =
      ∏ i with β i = b, ∏ s ∈ Polynomial.nthRootsFinset (e i) t, F (σ i s) := by
  have ht' : ‖t‖ < r := by simpa using ht.2
  have hz : branch_map b 1 t ∈ complement_of_roots_and_ball_union C.Δ r := by
    rcases b with _ | b
    · refine Or.inl ?_
      simp only [branch_map, Option.elim, pow_one, norm_inv]
      exact inv_strictAnti₀ (norm_pos_iff.2 ht.1) ht'
    · exact Or.inr ⟨b, hb b rfl, by simpa [branch_map] using ht'⟩
  set A : Finset (Fin k × ℂ) := (Finset.univ.filter (β · = b)).biUnion fun i =>
    (Polynomial.nthRootsFinset (e i) t).image (Prod.mk i) with hA
  have hmem : ∀ w, w ∈ A ↔ w.1 ∈ Finset.univ.filter (β · = b) ∧
      w.2 ∈ Polynomial.nthRootsFinset (e w.1) t := by
    rintro ⟨i, s⟩
    simp only [hA, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    exact ⟨by rintro ⟨_, hi, _, hs, rfl, rfl⟩; exact ⟨hi, hs⟩,
      fun ⟨hi, hs⟩ => ⟨i, hi, s, hs, rfl, rfl⟩⟩
  have h_set_eq_singleton : {w : Fin k × ℂ | w.2 ∈ punctured_disk (e w.1) r ∧
      branch_map (β w.1) (e w.1) w.2 = branch_map b 1 t} = A := by
    ext w
    simp only [mem_ofPred_eq, root_membership_iff h hb ht, Finset.mem_coe, hmem, Finset.mem_filter,
      Finset.mem_univ, true_and, Polynomial.mem_nthRootsFinset (h.2.2.1 w.1).1]
  rw [← finprod_mem_eq_of_bijOn (f := fun w : Fin k × ℂ => F (σ w.1 w.2)) _
    (bijection_on_fiber_product h h.1 le_rfl hz) fun _ _ => rfl, h_set_eq_singleton, finprod_mem_coe_finset]
  exact Finset.prod_finset_product' A _ _ hmem (f := fun i s => F (σ i s))

end Roots

end covering_fiber_decomposition

namespace covering_fiber_decomposition

section holomorphic_polynomial_eval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E}
  {f' : E → E →L[ℝ] E} {h : E → ℝ≥0∞}

theorem change_of_variables_measurable_injective {S : Set E} (hS : MeasurableSet S)
    (hf : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x) (hi : InjOn f S)
    (hh : Measurable (S.domRestrict h)) :
    (Measurable fun y => ∑' x : ↥(S ∩ f ⁻¹' {y}), h x) ∧
      ∫⁻ y, ∑' x : ↥(S ∩ f ⁻¹' {y}), h x ∂μ =
        ∫⁻ x in S, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  have h1 : ∀ x ∈ S, ∑' x' : ↥(S ∩ f ⁻¹' {f x}), h x' = h x := fun x hx => by
    have : S ∩ f ⁻¹' {f x} = {x} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨hx, rfl⟩, fun x' hx' => hi hx'.1 hx hx'.2⟩
    rw [this, tsum_singleton x h]
  have h0 : ∀ y ∉ f '' S, ∑' x : ↥(S ∩ f ⁻¹' {y}), h x = 0 := fun y hy =>
    ENNReal.tsum_eq_zero.2 fun x => absurd ⟨x, x.2.1, x.2.2⟩ hy
  have he := measurableEmbedding_of_fderivWithin hS hf hi
  constructor
  · convert he.measurable_extend hh (measurable_const (a := 0)) with y
    by_cases hy : y ∈ f '' S
    · obtain ⟨x, hx, rfl⟩ := hy
      exact (h1 x hx).trans (he.injective.extend_apply (S.domRestrict h) _ ⟨x, hx⟩).symm
    · exact (h0 y hy).trans (Function.extend_apply' (f := S.domRestrict f) (S.domRestrict h)
        (fun _ => 0) _ fun ⟨x, hx⟩ => hy ⟨x.1, x.2, hx⟩).symm
  · rw [← setLIntegral_eq_of_support_subset (s := f '' S) fun y hy =>
      by_contra fun hy' => hy (h0 y hy'),
      lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hS hf hi]
    exact setLIntegral_congr_fun hS fun x hx => by rw [h1 x hx]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem measurable_inj_on_decomposition [SecondCountableTopology E] {O : Set E} (hO : MeasurableSet O)
    (hi : ∀ x ∈ O, ∃ V ∈ 𝓝 x, InjOn f V) : ∃ S : ℕ → Set E,
      (∀ m, MeasurableSet (S m) ∧ InjOn f (S m)) ∧ Pairwise (Function.onFun Disjoint S) ∧
        ⋃ m, S m = O := by
  obtain ⟨T, hT, hs, hu⟩ := TopologicalSpace.isOpen_sUnion_countable
    {W : Set E | IsOpen W ∧ InjOn f W} fun W hW => hW.1
  obtain ⟨W, hW⟩ := (hT.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hm : ∀ m, IsOpen (W m) ∧ InjOn f (W m) := fun m => by
    rcases (hW.symm ▸ mem_range_self m : W m ∈ insert ∅ T) with h | h
    · rw [h]
      exact ⟨isOpen_empty, injOn_empty f⟩
    · exact hs h
  refine ⟨fun m => O ∩ disjointed W m, fun m => ⟨hO.inter (.disjointed
    (fun m => (hm m).1.measurableSet) m), (hm m).2.mono (inter_subset_right.trans
    (disjointed_subset W m))⟩, fun i j hij =>
    (disjoint_disjointed W hij).mono inter_subset_right inter_subset_right, ?_⟩
  rw [← inter_iUnion, iUnion_disjointed, ← sUnion_range, ← hW, sUnion_insert, empty_union, hu]
  refine inter_eq_left.2 fun x hx => ?_
  obtain ⟨V, hV, hf⟩ := hi x hx
  exact ⟨interior V, ⟨isOpen_interior, hf.mono interior_subset⟩, mem_interior_iff_mem_nhds.2 hV⟩

theorem change_of_variables_locally_injective {O : Set E} (hO : MeasurableSet O)
    (hf : ∀ x ∈ O, HasFDerivAt f (f' x) x) (hi : ∀ x ∈ O, ∃ V ∈ 𝓝 x, InjOn f V)
    (hh : Measurable (O.domRestrict h)) :
    (Measurable fun y => ∑' x : ↥(O ∩ f ⁻¹' {y}), h x) ∧
      ∫⁻ y, ∑' x : ↥(O ∩ f ⁻¹' {y}), h x ∂μ = ∫⁻ x in O, ENNReal.ofReal |(f' x).det| * h x ∂μ := by
  obtain ⟨S, hS, hd, rfl⟩ := measurable_inj_on_decomposition hO hi
  have hp := fun m => change_of_variables_measurable_injective μ (f' := f') (h := h) (hS m).1
    (fun x hx => (hf x (mem_iUnion.2 ⟨m, hx⟩)).hasFDerivWithinAt) (hS m).2
    (hh.comp (measurable_inclusion (subset_iUnion S m)))
  have he : ∀ y, ∑' x : ↥((⋃ m, S m) ∩ f ⁻¹' {y}), h x =
      ∑' m, ∑' x : ↥(S m ∩ f ⁻¹' {y}), h x := fun y => by
    rw [iUnion_inter, ENNReal.tsum_biUnion fun i _ j _ hij =>
      (hd hij).mono inter_subset_left inter_subset_left]
  simp only [he]
  refine ⟨Measurable.tsum fun m => (hp m).1, ?_⟩
  rw [lintegral_tsum fun m => (hp m).1.aemeasurable, lintegral_iUnion (fun m => (hS m).1) hd]
  exact tsum_congr fun m => (hp m).2

end holomorphic_polynomial_eval

theorem det_smul_right_restrict (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ c := by
    ext
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq]

theorem change_of_variables_fiber_integral {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hf : DifferentiableOn ℂ f O) (hf' : ∀ s ∈ O, deriv f s ≠ 0) {h : ℂ → ℝ≥0∞}
    (hh : ContinuousOn h O) :
    ∫⁻ z, ∑' s : ↥(O ∩ f ⁻¹' {z}), h s = ∫⁻ s in O, h s * ‖deriv f s‖ₑ ^ 2 := by
  have hd : ∀ s ∈ O, HasStrictDerivAt f (deriv f s) s := fun s hs =>
    (hf.analyticAt (hO.mem_nhds hs)).hasStrictDerivAt
  have hi : ∀ s ∈ O, ∃ V ∈ 𝓝 s, InjOn f V := fun s hs =>
    ⟨_, (hd s hs).eventually_left_inverse (hf' s hs), fun a ha b hb e => by
      rw [← ha.out, ← hb.out, e]⟩
  obtain ⟨-, he⟩ := change_of_variables_locally_injective volume hO.measurableSet
    (fun s hs => (hd s hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ) hi hh.domRestrict.measurable
  refine he.trans (lintegral_congr fun s => ?_)
  rw [det_smul_right_restrict, abs_of_nonneg (by positivity),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]

theorem fiber_sum_integral_formula {X : Type} (C : structure_with_polynomial_data X 1) (g : X → ℝ≥0∞) :
    C.top_val g = ∫⁻ z : ℂ, ∑' x : C.fiber_of_p (fun _ => z), g x := by
  have h := (volume_preserving_funUnique (Fin 1) ℂ).symm _
  exact (h.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).symm.measurableEmbedding _).symm

theorem local_integral_bound_by_covering_integral {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r ρ : ℝ} (h : C.chart_parametrization_condition β e σ r)
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : Fin k) (g : X → ℝ≥0∞) {w : ℂ → ℝ≥0∞}
    (hw : ContinuousOn w (punctured_disk (e i) ρ)) (h_weight_eq : ∀ s ∈ punctured_disk (e i) ρ, w s ≤ g (σ i s)) :
    ∫⁻ s in punctured_disk (e i) ρ, w s * ‖deriv (branch_map (β i) (e i)) s‖ₑ ^ 2 ≤ C.top_val g := by
  have hO : IsOpen (punctured_disk (e i) ρ) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  rw [← change_of_variables_fiber_integral hO (fun s hs => (opaque_function_differentiable_at_nonzero _ _
    hs.1).differentiableWithinAt) (fun s hs => opaque_function_deriv_nonzero _ (h.2.2.1 i).1 hs.1) hw,
    fiber_sum_integral_formula]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ complement_of_roots_and_ball_union C.Δ ρ
  · have hb := bijection_on_fiber_product h hρ hρr hz
    let F : ↥(punctured_disk (e i) ρ ∩ branch_map (β i) (e i) ⁻¹' {z}) → C.fiber_of_p (fun _ => z) :=
      fun s => ⟨σ i s.1, hb.mapsTo (show ((i, s.1) : Fin k × ℂ) ∈ _ from ⟨s.2.1, s.2.2⟩)⟩
    have hF : Function.Injective F := by
      intro s s' hss
      have := hb.injOn (show ((i, s.1) : Fin k × ℂ) ∈ _ from ⟨s.2.1, s.2.2⟩)
        (show ((i, s'.1) : Fin k × ℂ) ∈ _ from ⟨s'.2.1, s'.2.2⟩) (congrArg Subtype.val hss)
      exact Subtype.ext (congrArg Prod.snd this)
    calc ∑' s : ↥(punctured_disk (e i) ρ ∩ branch_map (β i) (e i) ⁻¹' {z}), w s
        ≤ ∑' s : ↥(punctured_disk (e i) ρ ∩ branch_map (β i) (e i) ⁻¹' {z}), g (F s).1 :=
          ENNReal.tsum_le_tsum fun s => h_weight_eq s.1 s.2.1
      _ ≤ ∑' x : C.fiber_of_p (fun _ => z), g x :=
          ENNReal.tsum_comp_le_tsum_of_injective hF fun x => g x.1
  · refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun s => absurd ?_ hz) bot_le
    rw [← mem_singleton_iff.1 (mem_preimage.1 s.2.2)]
    exact (disk_membership_disc_scaling h hρ hρr i (punctured_disk_monotone_in_radius _ hρr s.2.1)).2 s.2.1

end covering_fiber_decomposition

namespace covering_fiber_decomposition

def punctured_ball (δ : ℝ) : Set ℂ := ball (0 : ℂ) δ \ {0}

theorem punctured_ball_mem_iff {δ : ℝ} {s : ℂ} : s ∈ punctured_ball δ ↔ s ≠ 0 ∧ ‖s‖ < δ := by
  simp [punctured_ball, and_comm]

theorem bounded_on_smaller_punctured_disk (l : entropy_admissibility) {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (punctured_ball δ))
    (hL : ∫⁻ s in punctured_ball δ, ‖G s‖ₑ ^ 2 < ⊤) : ∃ M δ' : ℝ, 0 < δ' ∧ ∀ s ∈ punctured_ball δ', ‖G s‖ ≤ M := by
  have hball : ∀ ξ : lifting_data_valuation_ring_axioms 1, ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ ↔ ‖ξ 0‖ < δ := by
    intro ξ
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ, Fin.forall_fin_one]
  have h_ball_nonzero_iff : ∀ ξ : lifting_data_valuation_ring_axioms 1, ξ ∈ {ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ | ξ 0 ≠ 0} ↔ ξ 0 ∈ punctured_ball δ := by
    intro ξ
    rw [punctured_ball_mem_iff, mem_ofPred_eq, hball, and_comm]
  have h_vf_bound : Differentiable ℂ (fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) := differentiable_apply 0
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ball (0 : lifting_data_valuation_ring_axioms 1) δ ⊆ closure {ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ | ξ 0 ≠ 0} := by
    have hd : Dense ((fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) ⁻¹' {0}ᶜ) :=
      (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
    exact hd.open_subset_closure_inter isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun ξ : lifting_data_valuation_ring_axioms 1 => G (ξ 0))
      {ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ | ξ 0 ≠ 0} :=
    hG.comp h_vf_bound.differentiableOn (fun ξ hξ => (h_ball_nonzero_iff ξ).1 hξ)
  have hint : ∀ ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ, ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ | ξ 0 ≠ 0}, ‖G (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    refine ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) ?_⟩
    have hE := volume_preserving_funUnique (Fin 1) ℂ
    have key := hE.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => ‖G z‖ₑ ^ 2) (punctured_ball δ)
    have h_set_eq_singleton : {ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ | ξ 0 ≠ 0} =
        (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' punctured_ball δ := by
      ext ξ
      exact h_ball_nonzero_iff ξ
    rw [h_set_eq_singleton]
    exact key.trans_lt hL
  obtain ⟨g, hg, h_estimate_2⟩ := l.covering_analytic_ext 1 (ball 0 δ) (fun ξ => ξ 0) (fun ξ => G (ξ 0)) isOpen_ball
    h_vf_bound.differentiableOn nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hdiff hint
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε, hε, inv_g_le_eps⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖g 0‖ + 1, min δ ε, lt_min hδ hε, fun s hs => ?_⟩
  rw [punctured_ball_mem_iff] at hs
  have hξ : (fun _ : Fin 1 => s) ∈ {ξ ∈ ball (0 : lifting_data_valuation_ring_axioms 1) δ | ξ 0 ≠ 0} := by
    rw [h_ball_nonzero_iff, punctured_ball_mem_iff]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hgs : g (fun _ => s) = G s := h_estimate_2 hξ
  have hd : dist (fun _ : Fin 1 => s) 0 < ε := by
    rw [dist_zero_right, pi_norm_const]
    exact hs.2.trans_le (min_le_right _ _)
  have h1 := inv_g_le_eps hd
  rw [hgs, dist_eq_norm] at h1
  calc ‖G s‖ = ‖(G s - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G s - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + 1 := by linarith

theorem rapid_decay_at_puncture (l : entropy_admissibility) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (N : ℤ)
    (hF : DifferentiableOn ℂ F (punctured_ball δ))
    (hL : ∫⁻ s in punctured_ball δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ)) < ⊤) :
    bounded_depth_valuation_condition.bounded_order_at_origin F N := by
  have hG : DifferentiableOn ℂ (fun s => F s * s ^ (-N)) (punctured_ball δ) :=
    hF.mul (differentiableOn_zpow (-N) _ (Or.inl fun h => (punctured_ball_mem_iff.1 h).1 rfl))
  have bound_result_2 : ∫⁻ s in punctured_ball δ, ‖F s * s ^ (-N)‖ₑ ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hL
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_zpow,
      Real.rpow_intCast, mul_pow, ← zpow_natCast (‖s‖ ^ (-N)), ← zpow_mul]
    congr 3
    push_cast
    ring
  obtain ⟨M, δ', h_delta_prime_bound, hM⟩ := bounded_on_smaller_punctured_disk l hδ hG bound_result_2
  refine ⟨M, eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨δ', h_delta_prime_bound, fun s hs hs0 => ?_⟩)⟩
  have h_derivation_7 : s ≠ 0 := hs0
  have h_morphism_respects_3 : s ∈ punctured_ball δ' := punctured_ball_mem_iff.2 ⟨h_derivation_7, by rwa [dist_zero_right] at hs⟩
  have h1 := hM s h_morphism_respects_3
  have h2 : F s = (F s * s ^ (-N)) * s ^ N := by
    rw [mul_assoc, zpow_neg_mul_zpow_self N h_derivation_7, mul_one]
  rw [h2, norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

theorem lower_bound_deriv_ratio (β : Option ℂ) {e : ℕ} (he : 0 < e) : ∃ κ > (0 : ℝ), ∀ s : ℂ, s ≠ 0 →
    ‖s‖ ≤ 1 → κ * ‖s‖ ^ (2 * (e - 1)) ≤
      ((1 + ‖branch_map β e s‖ ^ 2) ^ 2)⁻¹ * ‖deriv (branch_map β e) s‖ ^ 2 := by
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he
  cases β with
  | none =>
    refine ⟨1 / 4, by norm_num, fun s hs hs1 => ?_⟩
    have hd : HasDerivAt (branch_map none e) _ s := (hasDerivAt_pow e s).inv (pow_ne_zero e hs)
    rw [hd.deriv]
    have hu : 0 < ‖s‖ := norm_pos_iff.2 hs
    set v := ‖s‖ ^ (e - 1) with frame_derivative_formula
    have hA : ‖s‖ ^ e = v * ‖s‖ := by
      rw [frame_derivative_formula, ← pow_succ, Nat.sub_add_cancel he]
    have hvp : 0 < v := by positivity
    have hA1 : v * ‖s‖ ≤ 1 := hA ▸ pow_le_one₀ (norm_nonneg _) hs1
    have hep : ‖branch_map none e s‖ = (v * ‖s‖)⁻¹ := by
      simp [branch_map, norm_pow, hA]
    rw [hep, norm_div, norm_neg, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
      hA, ← frame_derivative_formula, show ‖s‖ ^ (2 * (e - 1)) = v ^ 2 by rw [frame_derivative_formula, ← pow_mul, mul_comm]]
    set A := v * ‖s‖ with normalized_cross_term
    have lt_max_right : 0 < A := by positivity
    have key : ((1 + A⁻¹ ^ 2) ^ 2)⁻¹ * ((e : ℝ) * v / A ^ 2) ^ 2 = (e : ℝ) ^ 2 * v ^ 2 /
        (A ^ 2 + 1) ^ 2 := by
      field_simp
    rw [key, le_div_iff₀ (by positivity)]
    have h1 : (A ^ 2 + 1) ^ 2 ≤ 4 := by
      have : A ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h2 : (1 : ℝ) ≤ (e : ℝ) ^ 2 := by nlinarith
    calc 1 / 4 * (v ^ 2) * (A ^ 2 + 1) ^ 2 ≤ 1 / 4 * v ^ 2 * 4 := by gcongr
      _ = 1 * v ^ 2 := by ring
      _ ≤ (e : ℝ) ^ 2 * v ^ 2 := by gcongr
  | some b =>
    refine ⟨((1 + (‖b‖ + 1) ^ 2) ^ 2)⁻¹, by positivity, fun s hs hs1 => ?_⟩
    have hd : HasDerivAt (branch_map (some b) e) _ s := (hasDerivAt_pow e s).const_add b
    rw [hd.deriv, norm_mul, Complex.norm_natCast, norm_pow, mul_pow, pow_mul]
    have hb : ‖branch_map (some b) e s‖ ≤ ‖b‖ + 1 := by
      simp only [branch_map, Option.elim]
      calc ‖b + s ^ e‖ ≤ ‖b‖ + ‖s ^ e‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by
          rw [norm_pow]
          linarith [pow_le_one₀ (norm_nonneg s) hs1 (n := e)]
    have h1 : ((1 + (‖b‖ + 1) ^ 2) ^ 2)⁻¹ ≤ ((1 + ‖branch_map (some b) e s‖ ^ 2) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [norm_nonneg (branch_map (some b) e s)]) 2)
    have h2 : (1 : ℝ) ≤ (e : ℝ) ^ 2 := by nlinarith
    calc ((1 + (‖b‖ + 1) ^ 2) ^ 2)⁻¹ * (‖s‖ ^ 2) ^ (e - 1)
        ≤ ((1 + ‖branch_map (some b) e s‖ ^ 2) ^ 2)⁻¹ * (1 * (‖s‖ ^ 2) ^ (e - 1)) := by
          rw [one_mul]; gcongr
      _ ≤ _ := by
          rw [← pow_mul, mul_comm 2 (e - 1), pow_mul]
          gcongr

end covering_fiber_decomposition

namespace covering_fiber_decomposition

theorem growth_bound_from_local_estimate (l : entropy_admissibility) {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} (hC : C.valid_branch_chart)
    (h : C.chart_parametrization_condition β e σ r) (i : Fin k) {ξ : X → ℂ} (hξ : C.monodromy_around_circle ξ) {G : X → ℝ} {a c : ℝ}
    (hc : 0 < c) (hG : ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a) ≤ G (σ i s)) (L : ℕ)
    (hm : C.top_val (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ L / (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ 2)) < ⊤) :
    bounded_depth_valuation_condition.bounded_order_at_origin (fun s => ξ (σ i s)) (⌊-(L * a)⌋ - e i + 1) := by
  have he := (h.2.2.1 i).1
  have he1 : 1 ≤ e i := he
  have hd : DifferentiableOn ℂ (fun s => ξ (σ i s)) (punctured_disk (e i) r) :=
    (l.one_dim_chart_analytic X C k β e σ r hC h).1 ξ i hξ
  obtain ⟨intermediate_field_witness, hδ1, h_eventually_3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hG)
  obtain ⟨κ, hκ, mul_le_scaled_5⟩ := lower_bound_deriv_ratio (β i) he
  set δ := min (min intermediate_field_witness 1) (r / 2) with h_det_eq_8
  have hδ : 0 < δ := lt_min (lt_min hδ1 one_pos) (half_pos h.1)
  have delta_le_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  set ρ := δ ^ e i with h_rho_def_3
  have hρ : 0 < ρ := pow_pos hδ _
  have hρr : ρ ≤ r := (pow_le_of_le_one hδ.le delta_le_one he.ne').trans
    ((min_le_right _ _).trans (by linarith [h.1]))
  have val_le_one_imp_mem : ∀ s ∈ punctured_disk (e i) ρ, s ≠ 0 ∧ ‖s‖ < δ := fun s hs =>
    ⟨hs.1, (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le he.ne').1 hs.2⟩
  have pred_implies_subset : punctured_ball δ ⊆ punctured_disk (e i) ρ := fun s hs => ⟨(punctured_ball_mem_iff.1 hs).1,
    pow_lt_pow_left₀ (punctured_ball_mem_iff.1 hs).2 (norm_nonneg _) he.ne'⟩
  have hOr : punctured_disk (e i) ρ ⊆ punctured_disk (e i) r := punctured_disk_monotone_in_radius _ hρr
  have h_transcendental_cond : MeasurableSet (punctured_disk (e i) ρ) :=
    (isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)).measurableSet
  set W : ℂ → ℝ := fun s => ‖ξ (σ i s)‖ ^ 2 * (c ^ L * ‖s‖ ^ (2 * a * L)) *
    ((1 + ‖branch_map (β i) (e i) s‖ ^ 2) ^ 2)⁻¹ with hW
  have w_continuous_on : ContinuousOn (fun s => ENNReal.ofReal (W s)) (punctured_disk (e i) ρ) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    have hep : ContinuousOn (branch_map (β i) (e i)) (punctured_disk (e i) ρ) := fun s hs =>
      (opaque_function_differentiable_at_nonzero _ _ hs.1).continuousAt.continuousWithinAt
    exact (((hd.mono hOr).continuousOn.norm.pow 2).mul (continuousOn_const.mul
      (continuous_norm.continuousOn.rpow_const fun s hs => Or.inl (norm_ne_zero_iff.2 hs.1)))).mul
      (((continuousOn_const.add (hep.norm.pow 2)).pow 2).inv₀ fun s _ => by
        show (1 + ‖branch_map (β i) (e i) s‖ ^ 2) ^ 2 ≠ 0
        positivity)
  have h_first_5 : ∀ s ∈ punctured_disk (e i) ρ, ENNReal.ofReal (W s) ≤
      ENNReal.ofReal (‖ξ (σ i s)‖ ^ 2 * G (σ i s) ^ L / (1 + squared_norm_sum_main_multivariable_approximation (C.p (σ i s))) ^ 2) := by
    intro s hs
    obtain ⟨hs0, hsδ⟩ := val_le_one_imp_mem s hs
    have h_q_2 : c * ‖s‖ ^ (2 * a) ≤ G (σ i s) :=
      h_eventually_3 (by rw [dist_zero_right]; exact hsδ.trans_le ((min_le_left _ _).trans
        (min_le_left _ _))) hs0
    have bound_result_2 : c ^ L * ‖s‖ ^ (2 * a * L) ≤ G (σ i s) ^ L := by
      calc c ^ L * ‖s‖ ^ (2 * a * L) = (c * ‖s‖ ^ (2 * a)) ^ L := by
            rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ (2 * a)), ← Real.rpow_mul (norm_nonneg _)]
        _ ≤ G (σ i s) ^ L := pow_le_pow_left₀ (by positivity) h_q_2 L
    have analytic_at_squared_norm : squared_norm_sum_main_multivariable_approximation (C.p (σ i s)) = ‖branch_map (β i) (e i) s‖ ^ 2 := by
      rw [parametrization_evaluation_identity h i (hOr hs)]; simp [squared_norm_sum_main_multivariable_approximation]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [analytic_at_squared_norm, hW, div_eq_mul_inv]
    dsimp only
    gcongr
  have hint : ∫⁻ s in punctured_disk (e i) ρ, ENNReal.ofReal (W s) *
      ‖deriv (branch_map (β i) (e i)) s‖ₑ ^ 2 < ⊤ :=
    (local_integral_bound_by_covering_integral h hρ hρr i _ w_continuous_on h_first_5).trans_lt hm
  refine rapid_decay_at_puncture l hδ _ (hd.mono (pred_implies_subset.trans hOr)) ?_
  have hK : 0 < c ^ L * κ := by positivity
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := (c ^ L * κ)⁻¹)) hint)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_set pred_implies_subset).trans (setLIntegral_mono' h_transcendental_cond fun s hs => ?_)
  obtain ⟨hs0, hsδ⟩ := val_le_one_imp_mem s hs
  have hu : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hu1 : ‖s‖ ≤ 1 := (hsδ.trans_le delta_le_one).le
  have hw := mul_le_scaled_5 s hs0 hu1
  have house_pow_le_pow_house : ‖s‖ ^ (((-2 * (⌊-(L * a)⌋ - e i + 1) : ℤ)) : ℝ) ≤
      ‖s‖ ^ (2 * a * L) * ‖s‖ ^ (2 * (e i - 1)) := by
    rw [← Real.rpow_natCast ‖s‖ (2 * (e i - 1)), ← Real.rpow_add hu]
    refine Real.rpow_le_rpow_of_exponent_ge hu hu1 ?_
    have hf := Int.floor_le (-(L * a))
    push_cast [Nat.cast_sub he1]
    linarith
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_inv_mul_iff₀ hK]
  calc c ^ L * κ * (‖ξ (σ i s)‖ ^ 2 * ‖s‖ ^ (((-2 * (⌊-(L * a)⌋ - e i + 1) : ℤ)) : ℝ))
      ≤ c ^ L * κ * (‖ξ (σ i s)‖ ^ 2 * (‖s‖ ^ (2 * a * L) * ‖s‖ ^ (2 * (e i - 1)))) := by
        gcongr
    _ = ‖ξ (σ i s)‖ ^ 2 * (c ^ L * ‖s‖ ^ (2 * a * L)) * (κ * ‖s‖ ^ (2 * (e i - 1))) := by ring
    _ ≤ ‖ξ (σ i s)‖ ^ 2 * (c ^ L * ‖s‖ ^ (2 * a * L)) *
        (((1 + ‖branch_map (β i) (e i) s‖ ^ 2) ^ 2)⁻¹ * ‖deriv (branch_map (β i) (e i)) s‖ ^ 2) := by
        gcongr
    _ = W s * ‖deriv (branch_map (β i) (e i)) s‖ ^ 2 := by rw [hW]; ring

theorem finite_product_bound {X : Type} [TopologicalSpace X] {C : structure_with_polynomial_data X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} (h : C.chart_parametrization_condition β e σ r)
    {ξ : X → ℂ} {N : Fin k → ℤ} {c : Fin k → ℝ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i s, s ≠ 0 → ‖s‖ < δ → ‖ξ (σ i s)‖ ≤ c i * ‖s‖ ^ N i) {b : Option ℂ}
    (hb : ∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) {t : ℂ} (height_of_finite_family_nonneg : t ≠ 0)
    (pred_trace : ‖t‖ < r) (h_delta_le_t_2 : ‖t‖ < δ ^ (∑ i, e i)) :
    ‖∏ᶠ x ∈ C.fiber_of_p (fun _ => branch_map b 1 t), ξ x‖ ≤
      ∏ i with β i = b, (c i ^ e i * ‖t‖ ^ N i) := by
  rw [finprod_over_fiber_equals_product_roots h hb ⟨height_of_finite_family_nonneg, by simpa using pred_trace⟩ ξ, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  have he := (h.2.2.1 i).1
  rw [norm_prod]
  have bounded_integral_power_and_root : ∀ s ∈ Polynomial.nthRootsFinset (e i) t, ‖s‖ = ‖t‖ ^ ((e i : ℝ)⁻¹) := by
    intro s hs
    rw [← (Polynomial.mem_nthRootsFinset he t).1 hs, norm_pow,
      Real.pow_rpow_inv_natCast (norm_nonneg _) he.ne']
  have hlt : ∀ s ∈ Polynomial.nthRootsFinset (e i) t, s ≠ 0 ∧ ‖s‖ < δ := by
    intro s hs
    have hst := (Polynomial.mem_nthRootsFinset he t).1 hs
    refine ⟨fun h0 => height_of_finite_family_nonneg (by rw [← hst, h0, zero_pow he.ne']), ?_⟩
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hδ.le he.ne').1 ?_
    rw [← norm_pow, hst]
    exact h_delta_le_t_2.trans_le (pow_le_pow_of_le_one hδ.le hδ1
      (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)))
  calc ∏ s ∈ Polynomial.nthRootsFinset (e i) t, ‖ξ (σ i s)‖
      ≤ ∏ s ∈ Polynomial.nthRootsFinset (e i) t, (c i * (‖t‖ ^ ((e i : ℝ)⁻¹)) ^ N i) :=
        Finset.prod_le_prod₀ (fun s _ => norm_nonneg _) fun s hs => by
          rw [← bounded_integral_power_and_root s hs]; exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure i s (hlt s hs).1 (hlt s hs).2
    _ = c i ^ e i * ‖t‖ ^ N i := by
        rw [Finset.prod_const, nth_roots_finset_card_punctured_disk_root_topology he height_of_finite_family_nonneg, mul_pow,
          ← zpow_natCast ((‖t‖ ^ ((e i : ℝ)⁻¹)) ^ N i), ← zpow_mul, mul_comm (N i), zpow_mul,
          zpow_natCast, Real.rpow_inv_natCast_pow (norm_nonneg _) he.ne']

end covering_fiber_decomposition

namespace covering_fiber_decomposition

theorem power_inequality_in_range {x a : ℝ} (ha : 0 < a) (h1 : a / 2 ≤ x) (h2 : x ≤ 2 * a) (m : ℤ) :
    x ^ m ≤ 2 ^ m.natAbs * a ^ m := by
  have hx : 0 < x := by linarith
  have integral_valued_implies_bounded_denominator : 2⁻¹ ≤ x / a := by rw [le_div_iff₀ ha]; linarith
  have norm_inv_two_rat_le_one : x / a ≤ 2 := by rw [div_le_iff₀ ha]; linarith
  have hqp : 0 < x / a := div_pos hx ha
  have key : (x / a) ^ m ≤ 2 ^ m.natAbs := by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [zpow_natCast, Int.natAbs_natCast]
      exact pow_le_pow_left₀ hqp.le norm_inv_two_rat_le_one n
    · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hqp.le) ((inv_le_comm₀ hqp two_pos).2 integral_valued_implies_bounded_denominator) n
  calc x ^ m = a ^ m * (x / a) ^ m := by rw [← mul_zpow, mul_div_cancel₀ _ ha.ne']
    _ ≤ a ^ m * 2 ^ m.natAbs := by gcongr
    _ = 2 ^ m.natAbs * a ^ m := mul_comm _ _

theorem prod_pow_eq_pow_sum_covering_fiber_decomposition {ι : Type*} {a : ℝ} (ha : a ≠ 0) (Z : Finset ι) (m : ι → ℤ) :
    ∏ c ∈ Z, a ^ m c = a ^ (∑ c ∈ Z, m c) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert c Z hc ih => rw [Finset.prod_insert hc, Finset.sum_insert hc, ih, zpow_add₀ ha]

theorem order_sum_bound (l : entropy_admissibility) {Z : Finset ℂ} {Nf : ℂ → ℂ} {M : ℂ → ℤ} {Mi : ℤ}
    (hd : DifferentiableOn ℂ Nf {T | T ∉ Z})
    (morphism_evaluation_at_points : ∀ c ∈ Z, ∃ K ε : ℝ, 0 < ε ∧ ∀ T, T ≠ c → ‖T - c‖ < ε → ‖Nf T‖ ≤ K * ‖T - c‖ ^ M c)
    (hinf : ∃ K pair_relation_def : ℝ, ∀ T, pair_relation_def < ‖T‖ → ‖Nf T‖ ≤ K * ‖T‖ ^ (-Mi))
    {t0 : ℂ} (height_of_finite_family_nonneg : t0 ∉ Z) (valuation_bound_submodule_2 : Nf t0 ≠ 0) : ∑ c ∈ Z, M c + Mi ≤ 0 := by
  classical
  by_contra hS
  push Not at hS
  set R : ℂ → ℂ := fun T => Nf T * ∏ c ∈ Z, (T - c) ^ (-M c) with hR
  have hO : IsOpen {T : ℂ | T ∉ Z} := (Z.isClosed).isOpen_compl
  have h_has_fderiv : DifferentiableOn ℂ R {T | T ∉ Z} := hd.mul (DifferentiableOn.fun_finsetProd
    fun c hc => (differentiableOn_id.sub_const c).zpow (Or.inl fun T (hT : T ∉ Z) => by
      simp only [id, ne_eq, sub_eq_zero]; rintro rfl; exact hT hc))
  have hloc : ∀ valuation_subring_integral : ℂ, ∃ ε > (0 : ℝ), ∃ B : ℝ, ∀ T, T ∉ Z → ‖T - valuation_subring_integral‖ < ε → ‖R T‖ ≤ B := by
    intro valuation_subring_integral
    by_cases valuation_subring_integral_2 : valuation_subring_integral ∈ Z
    · obtain ⟨K, ε, hε, hK⟩ := morphism_evaluation_at_points valuation_subring_integral valuation_subring_integral_2
      set Q : ℂ → ℂ := fun T => ∏ c ∈ Z.erase valuation_subring_integral, (T - c) ^ (-M c) with hQ
      have ideal_le_lies_over : IsOpen {T : ℂ | T ∉ Z.erase valuation_subring_integral} := ((Z.erase valuation_subring_integral).isClosed).isOpen_compl
      have hq_exists : DifferentiableOn ℂ Q {T | T ∉ Z.erase valuation_subring_integral} := DifferentiableOn.fun_finsetProd
        fun c hc => (differentiableOn_id.sub_const c).zpow (Or.inl fun T (hT : T ∉ Z.erase valuation_subring_integral) => by
          simp only [id, ne_eq, sub_eq_zero]; rintro rfl; exact hT hc)
      have one_minus_eps_commutes_with_ad : ContinuousAt Q valuation_subring_integral := (hq_exists.differentiableAt (ideal_le_lies_over.mem_nhds
        (by simp))).continuousAt
      obtain ⟨h_eps_prop_2, hε2, card_lower_bound_3⟩ := Metric.continuousAt_iff.1 one_minus_eps_commutes_with_ad 1 one_pos
      refine ⟨min ε h_eps_prop_2, lt_min hε hε2, |K| * (‖Q valuation_subring_integral‖ + 1), fun T hT h_indep_family => ?_⟩
      have h_continuous_4 : T ≠ valuation_subring_integral := fun h => hT (h ▸ valuation_subring_integral_2)
      have hsub : T - valuation_subring_integral ≠ 0 := sub_ne_zero.2 h_continuous_4
      have h1 := hK T h_continuous_4 (h_indep_family.trans_le (min_le_left _ _))
      have h2 : ‖Q T‖ ≤ ‖Q valuation_subring_integral‖ + 1 := by
        have modular_difference_expression_derivative : dist T valuation_subring_integral < h_eps_prop_2 := by
          rw [dist_eq_norm]; exact h_indep_family.trans_le (min_le_right _ _)
        have := card_lower_bound_3 modular_difference_expression_derivative
        rw [dist_eq_norm] at this
        linarith [norm_sub_norm_le (Q T) (Q valuation_subring_integral)]
      have hRT : R T = Nf T * ((T - valuation_subring_integral) ^ (-M valuation_subring_integral) * Q T) := by
        rw [hR, hQ]; dsimp only; rw [Finset.mul_prod_erase Z (fun c => (T - c) ^ (-M c)) valuation_subring_integral_2]
      rw [hRT, norm_mul, norm_mul, norm_zpow, zpow_neg]
      have hp : 0 < ‖T - valuation_subring_integral‖ ^ M valuation_subring_integral := zpow_pos (norm_pos_iff.2 hsub) _
      calc ‖Nf T‖ * ((‖T - valuation_subring_integral‖ ^ M valuation_subring_integral)⁻¹ * ‖Q T‖)
          ≤ (|K| * ‖T - valuation_subring_integral‖ ^ M valuation_subring_integral) * ((‖T - valuation_subring_integral‖ ^ M valuation_subring_integral)⁻¹ * (‖Q valuation_subring_integral‖ + 1)) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hp.le)
        _ = |K| * (‖Q valuation_subring_integral‖ + 1) := by field_simp
    · obtain ⟨h_radius_5, epsilon_minus_one_mem, hball⟩ := Metric.isOpen_iff.1 hO valuation_subring_integral valuation_subring_integral_2
      have h_transform_set_2 : ContinuousAt R valuation_subring_integral := (h_has_fderiv.differentiableAt (hO.mem_nhds valuation_subring_integral_2)).continuousAt
      obtain ⟨h_eps_prop_2, hε2, valuation_compat⟩ := Metric.continuousAt_iff.1 h_transform_set_2 1 one_pos
      refine ⟨h_eps_prop_2, hε2, ‖R valuation_subring_integral‖ + 1, fun T _ h_indep_family => ?_⟩
      have := valuation_compat (show dist T valuation_subring_integral < h_eps_prop_2 by rwa [dist_eq_norm])
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le (R T) (R valuation_subring_integral)]
  obtain ⟨K, pair_relation_def, hK⟩ := hinf
  set A : ℝ := ∑ c ∈ Z, ‖c‖ with hA
  have h_poly_coeff_nonneg : 0 ≤ A := Finset.sum_nonneg fun c _ => norm_nonneg c
  have hermitian_matrix_eq : ∀ c ∈ Z, ‖c‖ ≤ A := fun c hc =>
    Finset.single_le_sum (fun c _ => norm_nonneg c) hc
  set obtain_divisibility : ℝ := max (max pair_relation_def 1) (2 * A + 1) with hRb
  set K' : ℝ := |K| * ∏ c ∈ Z, (2 : ℝ) ^ (-M c).natAbs with hK'
  have k_prime_nonneg : 0 ≤ K' := by positivity
  have h_integrable_9 : ∀ T : ℂ, obtain_divisibility < ‖T‖ → T ∉ Z ∧ ‖R T‖ ≤ K' * ‖T‖⁻¹ := by
    intro T hT
    have analytic_approx : 1 < ‖T‖ := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hT)
    have h_mem_4 : 2 * A + 1 < ‖T‖ := (le_max_right _ _).trans_lt hT
    have h_cd_positive : 0 < ‖T‖ := one_pos.trans analytic_approx
    have box_extension_bound : ∀ c ∈ Z, ‖T‖ / 2 ≤ ‖T - c‖ ∧ ‖T - c‖ ≤ 2 * ‖T‖ := fun c hc => by
      have := hermitian_matrix_eq c hc
      constructor
      · linarith [norm_sub_norm_le T c]
      · linarith [norm_sub_le T c]
    refine ⟨fun h_torus => by linarith [hermitian_matrix_eq T h_torus], ?_⟩
    rw [hR]; dsimp only
    rw [norm_mul, norm_prod]
    simp only [norm_zpow]
    have H_product_rule : ∏ c ∈ Z, ‖T - c‖ ^ (-M c) ≤
        (∏ c ∈ Z, (2 : ℝ) ^ (-M c).natAbs) * ‖T‖ ^ (-∑ c ∈ Z, M c) := by
      rw [← Finset.sum_neg_distrib, ← prod_pow_eq_pow_sum_covering_fiber_decomposition h_cd_positive.ne', ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun c _ => zpow_nonneg (norm_nonneg _) _) fun c hc =>
        power_inequality_in_range h_cd_positive (box_extension_bound c hc).1 (box_extension_bound c hc).2 _
    have exp_nilpotent_intertiner : ‖T‖ ^ (-Mi) * ‖T‖ ^ (-∑ c ∈ Z, M c) ≤ ‖T‖⁻¹ := by
      rw [← zpow_add₀ h_cd_positive.ne', ← zpow_neg_one]
      exact zpow_le_zpow_right₀ analytic_approx.le (by linarith)
    calc ‖Nf T‖ * ∏ c ∈ Z, ‖T - c‖ ^ (-M c)
        ≤ (|K| * ‖T‖ ^ (-Mi)) * ((∏ c ∈ Z, (2 : ℝ) ^ (-M c).natAbs) *
          ‖T‖ ^ (-∑ c ∈ Z, M c)) := by
          gcongr
          exact (hK T ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hT))).trans
            (mul_le_mul_of_nonneg_right (le_abs_self K) (zpow_nonneg (norm_nonneg _) _))
      _ = K' * (‖T‖ ^ (-Mi) * ‖T‖ ^ (-∑ c ∈ Z, M c)) := by rw [hK']; ring
      _ ≤ K' * ‖T‖⁻¹ := by gcongr
  set h : lifting_data_valuation_ring_axioms 1 → ℂ := fun ξ => ∏ c ∈ Z, (ξ 0 - c) with hh
  have h_nonvanishing_16 : ∀ ξ : lifting_data_valuation_ring_axioms 1, h ξ ≠ 0 ↔ ξ 0 ∉ Z := by
    intro ξ
    rw [hh]; dsimp only
    rw [Finset.prod_ne_zero_iff]
    exact ⟨fun H hm => H _ hm (sub_self _), fun H c hc e => H (sub_eq_zero.1 e ▸ hc)⟩
  have h_vf_bound : Differentiable ℂ (fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) := differentiable_apply 0
  have h_div_case : DifferentiableOn ℂ h univ := by
    have hP : Differentiable ℂ (fun T : ℂ => ∏ c ∈ Z, (T - c)) :=
      Differentiable.fun_finsetProd (f := fun c (T : ℂ) => T - c) fun c _ =>
        differentiable_id.sub_const c
    exact (hP.comp h_vf_bound).differentiableOn
  have h_set_eq_singleton : {ξ ∈ (univ : Set (lifting_data_valuation_ring_axioms 1)) | h ξ ≠ 0} =
      (fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) ⁻¹' (univ \ ↑Z) := by
    ext ξ
    simp [h_nonvanishing_16]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (univ : Set (lifting_data_valuation_ring_axioms 1)) ⊆ closure {ξ ∈ univ | h ξ ≠ 0} := by
    have hdn : Dense ((fun ξ : lifting_data_valuation_ring_axioms 1 => ξ 0) ⁻¹' (univ \ ↑Z)) :=
      (dense_univ.sdiff_finite Z.finite_toSet).preimage (isOpenMap_eval 0)
    rw [h_set_eq_singleton, hdn.closure_eq]
  have hfd : DifferentiableOn ℂ (fun ξ : lifting_data_valuation_ring_axioms 1 => R (ξ 0)) {ξ ∈ univ | h ξ ≠ 0} :=
    h_has_fderiv.comp h_vf_bound.differentiableOn fun ξ hξ => (h_nonvanishing_16 ξ).1 hξ.2
  have hint : ∀ ξ ∈ (univ : Set (lifting_data_valuation_ring_axioms 1)), ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ univ | h ξ ≠ 0}, ‖R (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    obtain ⟨ε, hε, B, hB⟩ := hloc (ξ 0)
    refine ⟨ε, hε, ?_⟩
    have hm : MeasurableSet (ball ξ ε ∩ {ξ ∈ (univ : Set (lifting_data_valuation_ring_axioms 1)) | h ξ ≠ 0}) := by
      rw [h_set_eq_singleton]
      exact measurableSet_ball.inter ((measurable_pi_apply 0)
        (MeasurableSet.univ.diff Z.finite_toSet.measurableSet))
    calc ∫⁻ z in ball ξ ε ∩ {ξ ∈ univ | h ξ ≠ 0}, ‖R (z 0)‖ₑ ^ 2
        ≤ ∫⁻ _ in ball ξ ε ∩ {ξ ∈ univ | h ξ ≠ 0}, ENNReal.ofReal B ^ 2 := by
          refine setLIntegral_mono' hm fun z hz => ?_
          have norm_nonneg_z : z 0 ∉ Z := (h_nonvanishing_16 z).1 hz.2.2
          have h_extra_76 : ‖z 0 - ξ 0‖ < ε := (norm_le_pi_norm (z - ξ) 0).trans_lt
            (by rw [← dist_eq_norm]; exact hz.1)
          rw [← ofReal_norm]
          exact pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal (hB _ norm_nonneg_z h_extra_76)) 2
      _ = ENNReal.ofReal B ^ 2 * volume (ball ξ ε ∩ {ξ ∈ univ | h ξ ≠ 0}) :=
          setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
          ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top)
  obtain ⟨g, hg, h_estimate_2⟩ := l.covering_analytic_ext 1 univ h (fun ξ => R (ξ 0)) isOpen_univ h_div_case nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hfd hint
  have hgd : Differentiable ℂ g := differentiableOn_univ.1 hg
  have exp_norm_squared_eq_one : ∀ ξ : lifting_data_valuation_ring_axioms 1, ‖ξ‖ = ‖ξ 0‖ := fun ξ => by
    conv_lhs => rw [← singleton_funext ξ]
    exact pi_norm_const _
  have h_g_le_n_2 : ∀ ξ : lifting_data_valuation_ring_axioms 1, ξ 0 ∉ Z → g ξ = R (ξ 0) := fun ξ hξ =>
    h_estimate_2 ⟨mem_univ _, (h_nonvanishing_16 ξ).2 hξ⟩
  obtain ⟨sl2_triple_module_conversion, hB1⟩ := (isCompact_closedBall (0 : lifting_data_valuation_ring_axioms 1) obtain_divisibility).exists_bound_of_continuousOn
    hgd.continuous.continuousOn
  have hbdd : Bornology.IsBounded (range g) := by
    refine isBounded_iff_forall_norm_le.2 ⟨max sl2_triple_module_conversion K', ?_⟩
    rintro _ ⟨ξ, rfl⟩
    by_cases hξ : ‖ξ‖ ≤ obtain_divisibility
    · exact (hB1 ξ (mem_closedBall_zero_iff.2 hξ)).trans (le_max_left _ _)
    · push Not at hξ
      rw [exp_norm_squared_eq_one] at hξ
      obtain ⟨hZ', hb⟩ := h_integrable_9 _ hξ
      rw [h_g_le_n_2 ξ hZ']
      refine hb.trans ((mul_le_of_le_one_right k_prime_nonneg ?_).trans (le_max_right _ _))
      exact inv_le_one_of_one_le₀ ((le_max_right _ _).trans ((le_max_left _ _).trans hξ.le))
  have hconst := hgd.apply_eq_apply_of_bounded hbdd
  have h_r_t0_ne_zero : R t0 ≠ 0 := by
    rw [hR]; dsimp only
    refine mul_ne_zero valuation_bound_submodule_2 (Finset.prod_ne_zero_iff.2 fun c hc => zpow_ne_zero _
      (sub_ne_zero.2 fun h => height_of_finite_family_nonneg (h ▸ hc)))
  have quadratic_form_real_part_nonnegativity : 0 < ‖R t0‖ := norm_pos_iff.2 h_r_t0_ne_zero
  set u : ℝ := max obtain_divisibility (K' / ‖R t0‖) + 1 with hu
  have hu0 : 0 < u := by
    have : 1 ≤ obtain_divisibility := (le_max_right _ _).trans (le_max_left _ _)
    have := le_max_left obtain_divisibility (K' / ‖R t0‖)
    linarith
  have h_mem_filter : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]
  have weight_lower_bound := h_integrable_9 (u : ℂ) (by rw [h_mem_filter, hu]; linarith [le_max_left obtain_divisibility (K' / ‖R t0‖)])
  have e1 : g (fun _ => (u : ℂ)) = R (u : ℂ) := h_g_le_n_2 _ weight_lower_bound.1
  have e2 : g (fun _ => t0) = R t0 := h_g_le_n_2 _ height_of_finite_family_nonneg
  have eval_one_neg_three_sum_twelve := hconst (fun _ => (u : ℂ)) (fun _ => t0)
  rw [e1, e2] at eval_one_neg_three_sum_twelve
  have hb := weight_lower_bound.2
  rw [eval_one_neg_three_sum_twelve, h_mem_filter] at hb
  have h4 : K' / ‖R t0‖ < u := by rw [hu]; linarith [le_max_right obtain_divisibility (K' / ‖R t0‖)]
  rw [div_lt_iff₀ quadratic_form_real_part_nonnegativity] at h4
  have h5 : K' * u⁻¹ < ‖R t0‖ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hu0]; linarith
  linarith

end covering_fiber_decomposition

theorem covering_fiber_decomposition : box_twist_len_to_exponent_nonnegativity_implication := by
  classical
  intro l B _ C k β e σ r G a hC hE hG cone_witt_cond
  by_contra hneg
  push Not at hneg
  obtain ⟨L, hL⟩ := exists_nat_gt ((∑ i, (e i : ℝ)) / (-(∑ i, a i)))
  have hfin := covering_fiber_decomposition.finite_common_roots hC.1
  obtain ⟨t0, height_of_finite_family_nonneg⟩ : ∃ t0 : ℂ, MvPolynomial.eval (fun _ => t0) C.Δ ≠ 0 := by
    by_contra h
    push Not at h
    exact Set.infinite_univ (α := ℂ) (hfin.subset fun z _ => h z)
  obtain ⟨ξ, hξ, h_val_bound_8, hm⟩ := cone_witt_cond L (fun _ => t0)
  choose c hc h_continuous_on_4 using hG
  set N : Fin k → ℤ := fun i => ⌊-(L * a i)⌋ - e i + 1 with card_def_2
  have hN : ∀ i, bounded_depth_valuation_condition.bounded_order_at_origin (fun s => ξ (σ i s)) (N i) := fun i =>
    covering_fiber_decomposition.growth_bound_from_local_estimate l hC hE i hξ (hc i) (h_continuous_on_4 i) L hm
  choose cc hcc using hN
  obtain ⟨δ0, h_delta_nonneg, h_eventually_6⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (Filter.eventually_all.2 hcc))
  set δ := min δ0 1 with h_det_eq_8
  have hδ : 0 < δ := lt_min h_delta_nonneg one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i s, s ≠ 0 → ‖s‖ < δ → ‖ξ (σ i s)‖ ≤ cc i * ‖s‖ ^ N i := fun i s hs hsδ =>
    h_eventually_6 (by rw [dist_zero_right]; exact hsδ.trans_le (min_le_left _ _)) hs i
  set Z : Finset ℂ := hfin.toFinset with z_def_3
  have h_span_membership : ∀ z : ℂ, z ∈ Z ↔ MvPolynomial.eval (fun _ => z) C.Δ = 0 := fun z => by
    rw [z_def_3, Set.Finite.mem_toFinset, mem_ofPred_eq]
  set Nf : ℂ → ℂ := fun T => ∏ᶠ x ∈ C.fiber_of_p (fun _ => T), ξ x with nf_exists
  set M : ℂ → ℤ := fun b => ∑ i with β i = some b, N i with hM
  set Mi : ℤ := ∑ i with β i = none, N i with he_applied
  set D : ℕ := ∑ i, e i with hD
  have h_dist_bound_4 : 0 < δ ^ D := pow_pos hδ _
  have box_extension_bound : ∀ (b : Option ℂ), (∀ c, b = some c → MvPolynomial.eval (fun _ => c) C.Δ = 0) →
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < r → ‖t‖ < δ ^ D →
        ‖Nf (branch_map b 1 t)‖ ≤ (∏ i with β i = b, cc i ^ e i) *
          ‖t‖ ^ (∑ i with β i = b, N i) := by
    intro b hb t t_ne_zero_3 pred_trace h_delta_le_t_2
    have := covering_fiber_decomposition.finite_product_bound hE hδ hδ1 homogeneous_poly_eval_bound_galois_valuation_analytic_structure hb t_ne_zero_3 pred_trace h_delta_le_t_2
    rw [Finset.prod_mul_distrib, covering_fiber_decomposition.prod_pow_eq_pow_sum_covering_fiber_decomposition (norm_ne_zero_iff.2 t_ne_zero_3)] at this
    exact this
  have key := covering_fiber_decomposition.order_sum_bound l (Z := Z) (Nf := Nf) (M := M) (Mi := Mi) ?_ ?_ ?_
    (t0 := t0) (by rwa [h_span_membership]) ?_
  rotate_left
  · have h1 := covering_fiber_decomposition.fiberwise_product_differentiable l.lintegral_tsum_ite_eq_change_of_vars hC hξ
    have h2 : Differentiable ℂ (fun T : ℂ => (fun _ : Fin 1 => T)) :=
      differentiable_pi.2 fun _ => differentiable_id
    exact h1.comp h2.differentiableOn fun T hT => by
      simpa [h_span_membership] using hT
  · intro b hb
    refine ⟨∏ i with β i = some b, cc i ^ e i, min r (δ ^ D), lt_min hE.1 h_dist_bound_4, fun T hT h_t_upper => ?_⟩
    have hT' : branch_map (some b) 1 (T - b) = T := by simp [branch_map]
    have := box_extension_bound (some b) (fun c' hc' => by
      rw [← Option.some_injective _ hc']; exact (h_span_membership b).1 hb) (T - b)
      (sub_ne_zero.2 hT) (h_t_upper.trans_le (min_le_left _ _)) (h_t_upper.trans_le (min_le_right _ _))
    rwa [hT'] at this
  · refine ⟨∏ i with β i = none, cc i ^ e i, max r⁻¹ (δ ^ D)⁻¹, fun T hT => ?_⟩
    have h_cd_positive : 0 < ‖T‖ := (lt_max_of_lt_left (inv_pos.2 hE.1)).trans_le (le_refl _) |>.trans hT
      |> fun h => h
    have valuation_subring_integral_2 : T ≠ 0 := norm_pos_iff.1 h_cd_positive
    have hT' : branch_map none 1 T⁻¹ = T := by simp [branch_map]
    have h1 : ‖T⁻¹‖ < r := by
      rw [norm_inv]
      exact (inv_lt_comm₀ h_cd_positive hE.1).2 ((le_max_left _ _).trans_lt hT)
    have h2 : ‖T⁻¹‖ < δ ^ D := by
      rw [norm_inv]
      exact (inv_lt_comm₀ h_cd_positive h_dist_bound_4).2 ((le_max_right _ _).trans_lt hT)
    have := box_extension_bound none (fun c h => absurd h (by simp)) T⁻¹ (inv_ne_zero valuation_subring_integral_2) h1 h2
    rwa [hT', norm_inv, inv_zpow'] at this
  · show ∏ᶠ x ∈ C.fiber_of_p (fun _ => t0), ξ x ≠ 0
    rw [finprod_mem_of_eqOn_one fun x hx => h_val_bound_8 x hx]
    exact one_ne_zero
  have hsum : ∑ c ∈ Z, M c + Mi = ∑ i, N i := by
    have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)), β i ∈ insert none (Z.image some) := by
      intro i _
      rcases main_hypothesis_chain_two_unconditional : β i with _ | b
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          ((h_span_membership b).2 ((hE.2.2.1 i).2.1 b main_hypothesis_chain_two_unconditional)))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_insert (by simp),
      Finset.sum_image (fun x _ y _ h => Option.some_injective _ h), add_comm]
  rw [hsum] at key
  have h_norm_bound_9 : ∀ i, -(L * a i) - e i ≤ (N i : ℝ) := fun i => by
    rw [card_def_2]
    push_cast
    linarith [Int.sub_one_lt_floor (-(L * a i))]
  have h_sum_eq_11 : ((∑ i, N i : ℤ) : ℝ) ≤ 0 := by exact_mod_cast key
  push_cast at h_sum_eq_11
  have h3 : ∑ i, (-(L * a i) - (e i : ℝ)) ≤ ∑ i, (N i : ℝ) := Finset.sum_le_sum fun i _ => h_norm_bound_9 i
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at h3
  have hpos : 0 < -(∑ i, a i) := by linarith
  rw [div_lt_iff₀ hpos] at hL
  linarith

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
