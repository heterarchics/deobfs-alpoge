module
public import Proofs.arithmetic_equidistribution_2
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section

namespace bounded_height_framework.distance_completeness.top_forms_and_divisors
open AlgebraicGeometry Module bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.distance_completeness.proper_integral_group_object_etale_derivations_galois_spectrum

variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k}

private theorem top_form_is_scalar_multiple_of_wedge (power_ineq_hy1 : exterior_power_kahler_relation) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, formally_rational_at_point x (z i))
    (hgen : ∀ f, formally_rational_at_point x f → ∃ c : Fin V.dim → V.K, (∀ l, formally_rational_at_point x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : has_exterior_form x ω) :
    ∃ s, formally_rational_at_point x s ∧ ω = s • max_minors_matrix z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := power_ineq_hy1 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' coroot_commutes_with_other_e using he
    exact ⟨e', by simp only [coroot_commutes_with_other_e, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem independent_wedge_nonzero_and_spans_top_form (hK : module_rank_equals_dimension) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    max_minors_matrix z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • max_minors_matrix z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : max_minors_matrix z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (max_minors_matrix z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • max_minors_matrix z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (max_minors_matrix z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • max_minors_matrix z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have fiber_product_construction : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (max_minors_matrix z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) fiber_product_construction

private theorem regularity_locus_is_open_local {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, formally_rational_at_point x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, formally_rational_at_point y (c i) := by
  choose W hxW hW using fun i => definedness_locally_persistent (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem scheme_point_affine_cover (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem nonzero_form_has_nontrivial_divisor (hCE : affine_open_ring_hom) (hCB : kaehler_differential_span_on_affine_open)
    (hK : module_rank_equals_dimension) (power_ineq_hy1 : exterior_power_kahler_relation) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.divisor_data, D.good_kahler_form ω := by
  choose U hxU using fun x : V.X => scheme_point_affine_cover x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, formally_rational_at_point y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have homogeneous_submodule_as_span := fun x => independent_wedge_nonzero_and_spans_top_form hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (homogeneous_submodule_as_span x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have box_extension_bound : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, formally_rational_at_point y f →
      ∃ c : Fin V.dim → V.K, (∀ l, formally_rational_at_point y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := regularity_locus_is_open_local (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, left_kernel_of_one_minus_eps⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := left_kernel_of_one_minus_eps f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (stalk_image_subring y).sum_mem fun m _ => (stalk_image_subring y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using box_extension_bound
  have h_extra_32 : ∀ x y, y ∈ W x → ∀ ω', has_exterior_form y ω' →
      ∃ a, formally_rational_at_point y a ∧ ω' = a • max_minors_matrix (t x ∘ I x) := fun x y hy _ h =>
    top_form_is_scalar_multiple_of_wedge power_ineq_hy1 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → has_exterior_form y (max_minors_matrix (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (stalk_image_subring y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have h_ratio_in_oval : ∀ x y, y ∈ W x → formally_rational_at_point y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_extra_32 x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (homogeneous_submodule_as_span x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have h_ratio_in_o : ∀ x y, y ∈ W x → formally_rational_at_point y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_extra_32 y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (homogeneous_submodule_as_span y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), h_ratio_in_oval x y hy,
    by rw [inv_div]; exact h_ratio_in_o x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := h_extra_32 x x (hxW x) _ h
    have bilinear_form_add_left_pointwise_product_bilinear_shift : f * g x = a := smul_left_injective V.K (homogeneous_submodule_as_span x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact bilinear_form_add_left_pointwise_product_bilinear_shift ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end bounded_height_framework.distance_completeness.top_forms_and_divisors

namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry bounded_height_framework.distance_completeness.top_forms_and_divisors

theorem module_main_implication_chain_three : top_forms_and_divisors := by
  intro hCE _ hCB hK power_ineq_hy1 k _ V
  refine ⟨fun ω hω => nonzero_form_has_nontrivial_divisor hCE hCB hK power_ineq_hy1 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := scheme_point_affine_cover (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := nonzero_form_has_nontrivial_divisor hCE hCB hK power_ineq_hy1 _
    (independent_wedge_nonzero_and_spans_top_form hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end bounded_height_framework.distance_completeness
