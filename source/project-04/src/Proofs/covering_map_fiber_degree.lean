import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (complex_vector_main_multivariable_approximation)

private theorem nonzero_univariate_poly_finite_roots {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval s Δ = 0}.Finite := by
  have key : ∀ (Q : MvPolynomial (Fin 1) ℂ) (s : complex_vector_main_multivariable_approximation 1),
      MvPolynomial.eval s Q = (MvPolynomial.aeval (fun _ => Polynomial.X) Q).eval (s 0) := by
    intro Q s
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, Fin.fin_one_eq_zero i]
  set P : Polynomial ℂ := MvPolynomial.aeval (fun _ => Polynomial.X) Δ
  have hP : P ≠ 0 := by
    intro h0
    apply hΔ
    apply MvPolynomial.funext
    intro s
    simp [key, P, h0]
  refine ((P.roots.toFinset.finite_toSet).image fun t : ℂ => fun _ : Fin 1 => t).subset ?_
  intro s hs
  refine ⟨s 0, ?_, ?_⟩
  · rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, ← key]
    exact hs
  · funext i
    rw [Fin.fin_one_eq_zero i]

private theorem nonzero_set_of_polynomial_is_connected {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    IsConnected {s : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval s Δ ≠ 0} := by
  have hrank : 1 < Module.rank ℝ (complex_vector_main_multivariable_approximation 1) := by
    rw [← Module.finrank_eq_rank]
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  exact (nonzero_univariate_poly_finite_roots hΔ).countable.isConnected_compl_of_one_lt_rank hrank

private theorem nonzero_set_of_polynomial_is_infinite {Δ : MvPolynomial (Fin 1) ℂ} (hΔ : Δ ≠ 0) :
    {s : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval s Δ ≠ 0}.Infinite := by
  have : Infinite (complex_vector_main_multivariable_approximation 1) :=
    Infinite.of_injective (fun t : ℂ => fun _ : Fin 1 => t) fun a b h => congrFun h 0
  exact (nonzero_univariate_poly_finite_roots hΔ).infinite_compl

private theorem covering_map_image_covers_preconnected_set {T B : Type} [TopologicalSpace T] [TopologicalSpace B] {Ω : Set T}
    {p : T → B} {O : Set B} (hc : IsCoveringMapOn (Ω.domRestrict p) O) (hmaps : ∀ x ∈ Ω, p x ∈ O)
    (hO : IsPreconnected O) (kernel_nonzero : Ω.Nonempty) : O ⊆ p '' Ω := by
  set f := Ω.domRestrict p
  have hrange : range f = p '' Ω := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨e.1, e.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ∀ x ∈ O, x ∈ interior (range f) ∨ x ∈ interior (range f)ᶜ := by
    intro x hx
    obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hc x hx
    by_cases hx' : x ∈ range f
    · obtain ⟨e₀, he₀⟩ := hx'
      refine Or.inl (mem_interior.2 ⟨W, fun y hy => ?_, hW, hxW⟩)
      refine ⟨(H.symm (⟨y, hy⟩, ⟨e₀, he₀⟩)).1, ?_⟩
      rw [← hH, H.apply_symm_apply]
    · refine Or.inr (mem_interior.2 ⟨W, ?_, hW, hxW⟩)
      rintro y hy ⟨e, rfl⟩
      exact hx' ⟨(H ⟨e, hy⟩).2.1, (H ⟨e, hy⟩).2.2⟩
  rw [← hrange]
  by_contra hsub
  obtain ⟨x₁, h_second_component_13, hx₁⟩ := not_subset.1 hsub
  obtain ⟨ω, hω⟩ := kernel_nonzero
  have h_omega_ge_half : p ω ∈ range f := ⟨⟨ω, hω⟩, rfl⟩
  have hu : (O ∩ interior (range f)).Nonempty := by
    refine ⟨p ω, hmaps ω hω, ?_⟩
    rcases hcover (p ω) (hmaps ω hω) with h | h
    · exact h
    · exact absurd h_omega_ge_half (interior_subset h)
  have fatou_component : (O ∩ interior (range f)ᶜ).Nonempty := by
    refine ⟨x₁, h_second_component_13, ?_⟩
    rcases hcover x₁ h_second_component_13 with h | h
    · exact absurd (interior_subset h) hx₁
    · exact h
  obtain ⟨y, -, h_y_le_u_sq, hyv⟩ := hO _ _ isOpen_interior isOpen_interior (fun x hx => hcover x hx) hu fatou_component
  exact interior_subset hyv (interior_subset h_y_le_u_sq)

private theorem fiber_component_coincidence (hS : covering_basic_properties) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : structure_with_polynomial_data T n) (hV : V.valid_branch_chart) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0}) {s₀ : complex_vector_main_multivariable_approximation n}
    (hs₀ : MvPolynomial.eval s₀ V.Δ ≠ 0) {z : T} (hz : z ∈ V.Ω) :
    ∃ w ∈ V.fiber_of_p s₀, connectedComponentIn V.Ω z = connectedComponentIn V.Ω w := by
  obtain ⟨-, -, -, -, -, -, -, hcomp⟩ := hS n T V hV
  have hK := hcomp z hz
  obtain ⟨w, hw, h_submodule_pow_le⟩ :=
    covering_map_image_covers_preconnected_set hK.1.2.2.1 hK.1.2.1 hO hK.2.nonempty (show s₀ ∈ _ from hs₀)
  exact ⟨w, ⟨connectedComponentIn_subset _ _ hw, h_submodule_pow_le⟩, connectedComponentIn_eq hw⟩

private theorem fiber_encard_equals_degree (hS : covering_basic_properties) {T : Type} [TopologicalSpace T] {n : ℕ}
    (V : structure_with_polynomial_data T n) (hV : V.valid_branch_chart) {t : complex_vector_main_multivariable_approximation n} (ht : MvPolynomial.eval t V.Δ ≠ 0) :
    (V.Ω.domRestrict V.p ⁻¹' {t}).encard = V.max_fiber_cardinality := by
  obtain ⟨-, total_coeff_degree, -⟩ := hS n T V hV
  have himage : Subtype.val '' (V.Ω.domRestrict V.p ⁻¹' {t}) = V.fiber_of_p t := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e.2, he⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨⟨x, hx⟩, hpx, rfl⟩
  rw [← Subtype.val_injective.encard_image, himage, ← (hV.2.2.2 t).cast_ncard_eq, total_coeff_degree t ht]

private theorem fiber_ncard_bounded_by_degree (hS : covering_basic_properties) {T : Type} [TopologicalSpace T] {n : ℕ} (V : structure_with_polynomial_data T n)
    (hV : V.valid_branch_chart) (ξ : complex_vector_main_multivariable_approximation n) : (V.fiber_of_p ξ).ncard ≤ V.max_fiber_cardinality := by
  by_cases hξ : MvPolynomial.eval ξ V.Δ = 0
  · have hempty : V.fiber_of_p ξ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hV.2.1 x hx.1 ?_
      rw [show V.p x = ξ from hx.2]
      exact hξ
    rw [hempty, ncard_empty]
    exact Nat.zero_le _
  · exact ((hS n T V hV).2.1 ξ hξ).le

private theorem restriction_preserves_wronskian_property {T : Type} [TopologicalSpace T] {n : ℕ} {V : structure_with_polynomial_data T n} {Ω' : Set T}
    (h_is_symm : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.holomorphic_on_chart f) : (⟨Ω', V.p, V.Δ⟩ : structure_with_polynomial_data T n).holomorphic_on_chart f :=
  fun O σ h => hf O σ ⟨h.1, h.2.1, fun ξ hξ => ⟨h_is_symm (h.2.2 ξ hξ).1, (h.2.2 ξ hξ).2⟩⟩

private theorem restrict_domain_preserves_property {T : Type} [TopologicalSpace T] {n : ℕ} {V : structure_with_polynomial_data T n} {Ω' : Set T}
    (h_is_symm : Ω' ⊆ V.Ω) {f : T → ℂ} (hf : V.polynomial_growth_holomorphic f) : (⟨Ω', V.p, V.Δ⟩ : structure_with_polynomial_data T n).polynomial_growth_holomorphic f := by
  obtain ⟨non_splitting_chain, a, C, hC⟩ := hf
  exact ⟨restriction_preserves_wronskian_property h_is_symm non_splitting_chain, a, C, fun x hx => hC x (h_is_symm hx)⟩

private theorem fiber_cardinality_bound_analytic_approximation_and_vanishing {Y X L : Type} {n N r : ℕ} (C : structure_with_polynomial_data Y 1) (U : structure_with_polynomial_data X n) (pj : L → X)
    (γ : Y → complex_vector_main_multivariable_approximation n) (g : Fin r → L → ℂ) (dim_bound_result : ∀ ξ, (C.fiber_of_p ξ).Finite) (h_homomorphism_result : ∀ ξ, (C.fiber_of_p ξ).ncard ≤ C.max_fiber_cardinality)
    (h_finite_union_2 : ∀ ξ, ((U.pull pj).fiber_of_p ξ).Finite)
    (hN : ∀ ξ, {z ∈ (U.pull pj).fiber_of_p ξ | ∀ i, g i z = 0}.ncard ≤ N)
    (K : structure_with_polynomial_data {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × L // w.1.1.2.1 = pj w.2} 1)
    (h_eta : ∀ w, K.p w = C.p w.1.1.1.1) (tsupport_subset_x : ∀ w ∈ K.Ω, w.1.1.1.1 ∈ C.Ω ∧ ∀ i, g i w.1.2 = 0) :
    K.max_fiber_cardinality ≤ N * C.max_fiber_cardinality := by
  classical
  show ⨆ ξ, (K.fiber_of_p ξ).ncard ≤ N * C.max_fiber_cardinality
  refine ciSup_le' fun ξ => ?_
  have h_second_7 : ∀ η, {z ∈ (U.pull pj).fiber_of_p η | ∀ i, g i z = 0}.Finite := fun η =>
    (h_finite_union_2 η).subset fun z hz => hz.1
  let S : Finset (Y × L) := (dim_bound_result ξ).toFinset.biUnion fun y => ({y} : Finset Y) ×ˢ (h_second_7 (γ y)).toFinset
  have hS : S.card ≤ N * C.max_fiber_cardinality := by
    calc S.card ≤ ∑ y ∈ (dim_bound_result ξ).toFinset, (({y} : Finset Y) ×ˢ (h_second_7 (γ y)).toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ (dim_bound_result ξ).toFinset, N := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_eq_toFinset_card _ (h_second_7 (γ y))]
          exact hN (γ y)
      _ = (dim_bound_result ξ).toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ N * C.max_fiber_cardinality := by
          rw [mul_comm]
          refine Nat.mul_le_mul_left N ?_
          rw [← Set.ncard_eq_toFinset_card _ (dim_bound_result ξ)]
          exact h_homomorphism_result ξ
  refine le_trans ?_ hS
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun w => (w.1.1.1.1, w.1.2)) ?_ ?_ (Finset.finite_toSet S)
  · intro w hw
    obtain ⟨hf_witness_2, hwp⟩ := hw
    obtain ⟨hy, hg⟩ := tsupport_subset_x w hf_witness_2
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨w.1.1.1.1, (Set.Finite.mem_toFinset _).2 ⟨hy, ?_⟩, ?_⟩
    · show C.p w.1.1.1.1 ∈ ({ξ} : Set (complex_vector_main_multivariable_approximation 1))
      rw [← h_eta]
      exact hwp
    · rw [Finset.mem_product, Finset.mem_singleton, Set.Finite.mem_toFinset]
      refine ⟨rfl, ⟨?_, ?_⟩, hg⟩
      · show pj w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2
      · show U.p (pj w.1.2) ∈ ({γ w.1.1.1.1} : Set (complex_vector_main_multivariable_approximation n))
        rw [← w.2, Set.mem_singleton_iff]
        exact w.1.1.2.symm
  · rintro ⟨⟨⟨⟨y, x⟩, hx⟩, l⟩, hw⟩ - ⟨⟨⟨⟨y', x'⟩, hx'⟩, l'⟩, hw'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hxx : x = x' := Subtype.ext (hw.trans hw'.symm)
    subst hxx
    rfl

private theorem common_zero_set_measure_zero (hS : covering_basic_properties) {T : Type} [TopologicalSpace T] {n r : ℕ}
    (V : structure_with_polynomial_data T n) (hV : V.valid_branch_chart) (hO : IsPreconnected {ξ | MvPolynomial.eval ξ V.Δ ≠ 0})
    (hs : ∃ s₀, MvPolynomial.eval s₀ V.Δ ≠ 0) (G : Fin r → T → ℂ) (hG : ∀ i, V.holomorphic_on_chart (G i))
    (kernel_nonzero : ∀ w ∈ V.Ω, ∃ i, ∃ x ∈ connectedComponentIn V.Ω w, G i x ≠ 0) :
    volume (V.p '' {x ∈ V.Ω | ∀ i, G i x = 0}) = 0 := by
  obtain ⟨s₀, hs₀⟩ := hs
  choose i y hy h_g_exists_2 using kernel_nonzero
  have : Countable (V.fiber_of_p s₀) := (hV.2.2.2 s₀).countable.to_subtype
  have h_ideal_membership_3 : ∀ w : V.fiber_of_p s₀,
      volume (V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0}) = 0 := by
    rintro ⟨w, hw⟩
    have h_homogeneous_2 : structure_with_polynomial_data.connected_branch_chart (⟨connectedComponentIn V.Ω w, V.p, V.Δ⟩ : structure_with_polynomial_data T n) :=
      (hS n T V hV).2.2.2.2.2.2.2 w hw.1
    exact ((hS n T _ h_homogeneous_2.1).2.2.2.2.2.2.1 isPreconnected_connectedComponentIn (G (i w hw.1))
      (restriction_preserves_wronskian_property (connectedComponentIn_subset _ _) (hG _)) ⟨y w hw.1, hy w hw.1, h_g_exists_2 w hw.1⟩).2
  have hsub : V.p '' {x ∈ V.Ω | ∀ i, G i x = 0} ⊆
      ⋃ w : V.fiber_of_p s₀, V.p '' {x ∈ connectedComponentIn V.Ω w | G (i w w.2.1) x = 0} := by
    rintro _ ⟨x, ⟨hx, scaled_denominator_result⟩, rfl⟩
    obtain ⟨w, hw, hxw⟩ := fiber_component_coincidence hS V hV hO hs₀ hx
    refine mem_iUnion.2 ⟨⟨w, hw⟩, x, ⟨?_, scaled_denominator_result _⟩, rfl⟩
    rw [← hxw]
    exact mem_connectedComponentIn hx
  exact measure_mono_null hsub (measure_iUnion_null h_ideal_membership_3)

theorem core_six_hypotheses_conclusion : core_six_hypotheses_to_conclusion := by
  intro hL frobenius_twist_evaluation h_min_bound_2 intro_5 h_fiber_count h_frobenius_limit_2 n N X _ A U I hU h_contradiction_2 limit_of_frobenius_twists
  obtain ⟨Y, _, C, γ, i₀, h_proportionality, h_continuous_3, h_card_sum_2, hγ⟩ := intro_5 n I U.Δ limit_of_frobenius_twists
  have hC : C.valid_branch_chart := h_proportionality.1
  have hbase : IsConnected {s : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval s C.Δ ≠ 0} := nonzero_set_of_polynomial_is_connected hC.1
  obtain ⟨s₀, hs₀⟩ := hbase.nonempty
  have hπ₁ : C.degree_d_covering (subtype_fst_proj γ (U.Ω.domRestrict U.p)) U.max_fiber_cardinality :=
    (h_fiber_count 1 U.max_fiber_cardinality Y U.Ω (complex_vector_main_multivariable_approximation n) C γ (U.Ω.domRestrict U.p) {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} h_continuous_3
      (fun y _ => (hγ y).2.1) hU.2.2.1).2 fun t ht => fiber_encard_equals_degree hL.lintegral_tsum_ite_eq_change_of_vars U hU ht
  have h_cover_17 := hL.cover 1 Y _ C _ _ hC hπ₁
  set C₁ := C.pull (subtype_fst_proj γ (U.Ω.domRestrict U.p)) with c_one_def
  have hC₁ : C₁.valid_branch_chart := h_cover_17.1
  let ι₁ : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} → X := fun z => z.1.2.1
  have hι₁ : Continuous ι₁ := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have h_p_image : ∀ z, U.p (ι₁ z) = γ z.1.1 := fun z => z.2.symm
  have h_poly_growth_3 : ∀ l, C₁.polynomial_growth_holomorphic fun z => U.p (ι₁ z) l := fun l => by
    have := h_cover_17.2.2.2.1 _ (h_card_sum_2 l)
    convert this using 2 with z
    exact congrFun (h_p_image z) l
  have aeval_height_bound_height_valuation_bounds : ∀ᶠ j in atTop, ∀ w₁ ∈ C₁.fiber_of_p s₀,
      ∀ z ∈ ((C₁.comp w₁).pull (subtype_fst_proj ι₁ (A.proj j))).Ω,
        N * C.max_fiber_cardinality < (((C₁.comp w₁).pull (subtype_fst_proj ι₁ (A.proj j))).comp z).max_fiber_cardinality := by
    refine (Filter.eventually_all_finite (hC₁.2.2.2 s₀)).2 fun w₁ hw₁ => ?_
    have hK : (C₁.comp w₁).connected_branch_chart := (hL.lintegral_tsum_ite_eq_change_of_vars 1 _ C₁ hC₁).2.2.2.2.2.2.2 w₁ hw₁.1
    refine h_frobenius_limit_2 n (N * C.max_fiber_cardinality) X _ A U (C₁.comp w₁) ι₁ h_contradiction_2 hK hι₁ (fun z _ => z.1.2.2)
      (fun l => restrict_domain_preserves_property (connectedComponentIn_subset _ _) (h_poly_growth_3 l)) ?_
    rintro ⟨ξ, hξ⟩
    have hsurj := covering_map_image_covers_preconnected_set hK.1.2.2.1 hK.1.2.1 hbase.isPreconnected hK.2.nonempty
    obtain ⟨a, ha, b, hb, hab⟩ := (nonzero_set_of_polynomial_is_infinite hC.1).nontrivial
    obtain ⟨complex_norm_bound, hza, rfl⟩ := hsurj ha
    obtain ⟨map_to_V, hzb, rfl⟩ := hsurj hb
    apply hab
    funext k
    fin_cases k
    have e₁ := (hγ complex_norm_bound.1.1).1
    have e₂ := (hγ map_to_V.1.1).1
    rw [← h_p_image, hξ complex_norm_bound hza] at e₁
    rw [← h_p_image, hξ map_to_V hzb] at e₂
    exact e₁.symm.trans e₂
  filter_upwards [aeval_height_bound_height_valuation_bounds] with j hj
  intro r g hg hN
  by_contra hcon
  push Not at hcon
  have h_frobenius_eval := (frobenius_twist_evaluation X A j).2.1 n U
  have hπ₂ : C₁.degree_d_covering (subtype_fst_proj ι₁ (A.proj j)) (A.N j).index :=
    (h_fiber_count 1 _ _ (A.orbit_quotient_type j) X C₁ ι₁ (A.proj j) U.Ω hι₁ (fun z _ => z.1.2.2) h_frobenius_eval.1).2 h_frobenius_eval.2
  have h_cover_2 := hL.cover 1 _ _ C₁ _ _ hC₁ hπ₂
  set C₂ := C₁.pull (subtype_fst_proj ι₁ (A.proj j)) with h_c2_def
  have hC₂ : C₂.valid_branch_chart := h_cover_2.1
  have h_obtained_4 : (U.pull (A.proj j)).valid_branch_chart := (hL.cover n X _ U _ _ hU h_frobenius_eval).1
  let G : Fin r → {w : {z : Y × U.Ω // γ z.1 = U.Ω.domRestrict U.p z.2} × A.orbit_quotient_type j // ι₁ w.1 = A.proj j w.2} → ℂ :=
    fun i w => g i w.1.2
  have measurable_g : ∀ i, C₂.polynomial_growth_holomorphic (G i) := by
    intro i
    have h_intro_b := (h_min_bound_2 n (A.orbit_quotient_type j) (U.pull (A.proj j)) h_obtained_4).2 1 _ C₂ (fun w => w.1.2) hC₂
      (continuous_snd.comp continuous_subtype_val).continuousOn
      (fun w _ => by
        show A.proj j w.1.2 ∈ U.Ω
        rw [← w.2]
        exact w.1.1.1.2.2)
      (fun l => by
        have := h_cover_2.2.2.2.1 _ (h_poly_growth_3 l)
        convert this using 2 with w
        show U.p (A.proj j w.1.2) l = U.p (ι₁ w.1.1) l
        rw [w.2])
    exact h_intro_b.2.1 (g i) (hg i)
  by_cases cubic_diophantine_bound_for_helper_fn : ∃ w ∈ C₂.Ω, ∀ i, ∀ x ∈ connectedComponentIn C₂.Ω w, G i x = 0
  · obtain ⟨w, hw, hw0⟩ := cubic_diophantine_bound_for_helper_fn
    obtain ⟨w₁, hw₁, hcomp⟩ :=
      fiber_component_coincidence hL.lintegral_tsum_ite_eq_change_of_vars C₁ hC₁ hbase.isPreconnected hs₀ hw
    have hwK : w ∈ ((C₁.comp w₁).pull (subtype_fst_proj ι₁ (A.proj j))).Ω := by
      show subtype_fst_proj ι₁ (A.proj j) w ∈ connectedComponentIn C₁.Ω w₁
      rw [← hcomp]
      exact mem_connectedComponentIn hw
    have hlt := hj w₁ hw₁ w hwK
    refine absurd (fiber_cardinality_bound_analytic_approximation_and_vanishing C U (A.proj j) γ g hC.2.2.2 (fiber_ncard_bounded_by_degree hL.lintegral_tsum_ite_eq_change_of_vars C hC)
      h_obtained_4.2.2.2 hN _ (fun _ => rfl) fun x hx => ?_) (not_le.2 hlt)
    have hx' : x ∈ connectedComponentIn C₂.Ω w :=
      connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _)) hx
    exact ⟨connectedComponentIn_subset C₂.Ω w hx', fun i => hw0 i x hx'⟩
  · push Not at cubic_diophantine_bound_for_helper_fn
    have h_ideal_membership_3 := common_zero_set_measure_zero hL.lintegral_tsum_ite_eq_change_of_vars C₂ hC₂ hbase.isPreconnected ⟨s₀, hs₀⟩ G
      (fun i => (measurable_g i).1) cubic_diophantine_bound_for_helper_fn
    have hsub : {s : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval s C.Δ ≠ 0} ⊆ C₂.p '' {x ∈ C₂.Ω | ∀ i, G i x = 0} := by
      intro s hs
      obtain ⟨y, hy, rfl⟩ :=
        covering_map_image_covers_preconnected_set hC.2.2.1 hC.2.1 hbase.isPreconnected h_proportionality.2.nonempty hs
      obtain ⟨z, hz, norm_nonneg_z⟩ := hcon (γ y) (hγ y).2.1 (hγ y).2.2
      have h_mem_u : A.proj j z ∈ U.Ω := hz.1
      have h_z_pow_eq : γ y = U.Ω.domRestrict U.p ⟨A.proj j z, h_mem_u⟩ := (hz.2 : U.p (A.proj j z) = γ y).symm
      exact ⟨⟨(⟨(y, ⟨A.proj j z, h_mem_u⟩), h_z_pow_eq⟩, z), rfl⟩, ⟨hy, norm_nonneg_z⟩, rfl⟩
    have hpos : 0 < volume {s : complex_vector_main_multivariable_approximation 1 | MvPolynomial.eval s C.Δ ≠ 0} :=
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measure_pos volume hbase.nonempty
    exact absurd (measure_mono_null hsub h_ideal_membership_3) hpos.ne'

end bounded_height_framework.height_bound_conjectures_2.Core
