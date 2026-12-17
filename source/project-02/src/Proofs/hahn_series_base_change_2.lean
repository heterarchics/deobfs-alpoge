import Proofs.base_change_admissible
import Proofs.valuation_integral_basis
import Proofs.smooth_base_change
import Proofs.laurent_series_order_2

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
open adelic_structure integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle

private theorem algebra_map_laurent_compat {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def hahn_series_algebra_map_hahn_series_finite_place_transfer (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [hahn_algebra_map_single_zero, algebra_map_laurent_compat]
    by_cases h : n = 0 <;> simp [h]


private theorem element_in_completion_span (ring_span_char : ring_span_characterization) {R : Type} [CommRing R] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g}
    (hC : C.good_hypotheses) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    ∃ s : Finset ℕ, (∀ l ∈ s, l ∉ C.cardinality_delta_norm_bounds) ∧ y = ∑ l ∈ s, y.coeff (-(l : ℤ)) • C.f l := by
  have hfin := ((ring_span_char R g C hC).1 y).1 hy
  refine ⟨(Finset.range ((-y.order).toNat + 1)).filter (· ∉ C.cardinality_delta_norm_bounds), fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
  refine hfin.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro l hl
  rw [Function.mem_support] at hl
  rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
  refine ⟨?_, fun hg => hl (by rw [hC.zero l hg, smul_zero])⟩
  by_contra h
  apply hl
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]

private theorem hahn_map_preserves_order_and_leading_coeff {F L : Type} [Field F] [Field L] [Algebra F L] (f : F⸨X⸩) :
    (hahn_series_algebra_map_hahn_series_finite_place_transfer F L f).order = f.order ∧ (hahn_series_algebra_map_hahn_series_finite_place_transfer F L f).leadingCoeff = algebraMap F L f.leadingCoeff := by
  have hc : ∀ n, (hahn_series_algebra_map_hahn_series_finite_place_transfer F L f).coeff n = algebraMap F L (f.coeff n) := fun n => rfl
  by_cases hf : f = 0
  · subst hf
    simp
  have kernel_nonzero : (hahn_series_algebra_map_hahn_series_finite_place_transfer F L f).coeff f.order ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 (fun h => hf (HahnSeries.coeff_order_eq_zero.1 h))
  have add_order_eq_n : (hahn_series_algebra_map_hahn_series_finite_place_transfer F L f).order = f.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero) ?_
    by_contra h
    have hm : hahn_series_algebra_map_hahn_series_finite_place_transfer F L f ≠ 0 := fun h0 => kernel_nonzero (by rw [h0, HahnSeries.coeff_zero])
    exact hm (HahnSeries.coeff_order_eq_zero.1
      (by rw [hc, HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge h), map_zero]))
  refine ⟨add_order_eq_n, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, add_order_eq_n, hc]

private theorem coeff_of_finite_sum_in_completion {R : Type} [CommRing R] {g : ℕ} {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {G : Finset ℕ}
    (hG : C.cardinality_delta_norm_bounds = G) (s : Finset {l : ℕ // l ∉ G}) (c : {l : ℕ // l ∉ G} → R) {i : {l : ℕ // l ∉ G}}
    (hi : i ∈ s) : (∑ l ∈ s, c l • C.f l.1).coeff (-(i.1 : ℤ)) = c i := by
  have hg : ∀ l : {l : ℕ // l ∉ G}, l.1 ∉ C.cardinality_delta_norm_bounds := fun l h => l.2 (hG ▸ h)
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · rw [HahnSeries.coeff_smul, hC.valuation_subring_span_decomposition i.1 (hg i) i.1 (hg i)]
    simp
  · intro l _ hl
    rw [HahnSeries.coeff_smul, hC.valuation_subring_span_decomposition l.1 (hg l) i.1 (hg i),
      ite_eq_right_iff.2 (fun h => absurd (Subtype.ext h.symm) hl)]
    simp
  · intro h
    exact absurd hi h

theorem valuation_subring_admissible_base_change : implies_admissible_base_change := by
  intro cells tensor_add_subgroup_closure ext F L _ _ _ _ _ g A A' j w v ι μ O B hg hj hA frame_derivative_formula hB
  obtain ⟨E, h_eval_eq_15, h_taylor_eq, monic_power_data⟩ := integral_basis_valuation.subalgebra_integral_basis_existence cells hg hA hB
  obtain ⟨⟨hμ, h_mu_property, hdisc⟩, hO, hBi, h_deformation, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hB
  have hvw : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1 := fun x => ((tensor_add_subgroup_closure.2.2.1 F L).2.2 w v frame_derivative_formula x).1
  obtain ⟨C, h_proportionality, hCe, hCA⟩ := (cells.height_with_iff.h_order_valuation F g A).1 hA.2.1 hA.2.2
  obtain ⟨-, hlift⟩ := (ext F L A).2 A' j hj
  have hφc : ∀ c : F, ((hahn_series_algebra_map_hahn_series_finite_place_transfer F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) (algebraMap F A c) =
      algebraMap L L⸨X⸩ (algebraMap F L c) := by
    intro c
    change hahn_series_algebra_map_hahn_series_finite_place_transfer F L (ι (algebraMap F A c)) = _
    rw [AlgHom.commutes, AlgHom.commutes, algebra_map_laurent_compat, algebra_map_laurent_compat]
    rfl
  obtain ⟨ι', hι'⟩ := hlift L⸨X⸩ ((hahn_series_algebra_map_hahn_series_finite_place_transfer F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) hφc
  have h_hahn_series_map : ∀ f, ι' (j f) = hahn_series_algebra_map_hahn_series_finite_place_transfer F L (ι f) := hι'
  replace hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L) := hι'
  have order_leading_coeff_base := laurent_order_leading_coeff.order_leading_coefficient_base_change h_proportionality hCe hCA cells.height_with_iff.ring_span_char hj h_mu_property hι'
  have iota_injective_2 : Function.Injective ι' := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (order_leading_coeff_base f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ ((map_ne_zero _).2 hμ))
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_injective_11 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (h_mu_property f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_module_map : ∀ (c : L) (x : A'), ι' (c • x) = c • ι' x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, smul_eq_algebraMap_mul]
  have iota_sum_eq_j_pow : ∀ (c : F) (x : A), ι (c • x) = c • ι x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, smul_eq_algebraMap_mul]
  have hms : ∀ (c : F) (y : F⸨X⸩), hahn_series_algebra_map_hahn_series_finite_place_transfer F L (c • y) = algebraMap F L c • hahn_series_algebra_map_hahn_series_finite_place_transfer F L y := by
    intro c y
    ext n
    change algebraMap F L ((c • y).coeff n) = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have he_exists : ∀ l, E.f l ∈ ι.range := fun l => h_taylor_eq ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  choose b hb using fun l => (AlgHom.mem_range ι).1 (he_exists l)
  have h_bounded_height_3n : ∀ l, b l ∈ B := fun l => (hBi _).2 (fun n => by rw [hb l]; exact monic_power_data l n)
  have eval_sum_endo_result := ((cells.height_with_iff.ring_span_char F g E h_eval_eq_15).2.2.2.2.2.1 L (algebraMap F L)).1
  have h_map_eq_2 : ∀ l, (E.map (algebraMap F L)).f l = ι' (j (b l)) := fun l => by rw [hι', hb l]; rfl
  have hrange : ∀ y : A', ι' y ∈ (E.map (algebraMap F L)).ring := by
    intro y
    have hy : y ∈ Submodule.span L (Set.range j) := hj.2 ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : ι a ∈ E.ring := h_taylor_eq ▸ AlgHom.mem_range_self ι a
      obtain ⟨s, -, hs⟩ := element_in_completion_span cells.height_with_iff.ring_span_char h_eval_eq_15 ha
      rw [h_hahn_series_map, hs, map_sum]
      refine Subalgebra.sum_mem _ fun l _ => ?_
      rw [hms]
      exact subalgebra_closed_under_smul_from_base _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [h_module_map]; exact subalgebra_closed_under_smul_from_base _ c hx
  have h_coeff_bound_14 : ∀ x ∈ B, ∀ n, v ((ι' (j x)).coeff n) ≤ 1 := fun x hx n => by
    rw [hι']
    exact (hvw _).2 ((hBi x).1 hx n)
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  let O' : Subring L :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, map_mul]; exact hm1 _ _ ha (AbsoluteValue.nonneg _ b) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (NumberField.FinitePlace.add_le v a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have h_smooth_frac : ∀ (c : O') (x : A'), c • x = (c : L) • x := fun c x => rfl
  let existence_of_special_jets : Submodule O' A' := Submodule.span O' (j '' B)
  have house_one_le_one_house_function_and_theta_polynomials : (1 : A') ∈ existence_of_special_jets := Submodule.subset_span ⟨1, B.one_mem, map_one j⟩
  have hmul : ∀ x y : A', x ∈ existence_of_special_jets → y ∈ existence_of_special_jets → x * y ∈ existence_of_special_jets := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * c, B.mul_mem ha hc, map_mul j a c⟩
  let B' : Subalgebra O' A' := existence_of_special_jets.toSubalgebra house_one_le_one_house_function_and_theta_polynomials hmul
  have hiff : ∀ f : A', f ∈ existence_of_special_jets ↔ ∀ n, v ((ι' f).coeff n) ≤ 1 := by
    intro f
    constructor
    · intro hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact h_coeff_bound_14 a ha
      | zero => intro n; simp
      | add x y _ _ hx hy =>
        intro n
        rw [map_add, HahnSeries.coeff_add]
        exact (NumberField.FinitePlace.add_le v _ _).trans (max_le (hx n) (hy n))
      | smul c x _ hx =>
        intro n
        rw [h_smooth_frac, h_module_map, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
        exact hm1 _ _ c.2 (AbsoluteValue.nonneg _ _) (hx n)
    · intro hf
      obtain ⟨s, -, hs⟩ := element_in_completion_span cells.height_with_iff.ring_span_char eval_sum_endo_result (hrange f)
      have hmem : ∑ l ∈ s, (⟨(ι' f).coeff (-(l : ℤ)), hf _⟩ : O') • j (b l) ∈ existence_of_special_jets :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b l, h_bounded_height_3n l, rfl⟩)
      convert hmem using 1
      apply iota_injective_2
      refine hs.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_smooth_frac, h_module_map, ← h_map_eq_2]
  refine ⟨ι', O', B', ⟨⟨(map_ne_zero _).2 hμ, order_leading_coeff_base, ?_⟩, fun a => Iff.rfl, hiff, ?_, ?_⟩, rfl⟩
  · intro k hk
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hdisc k hk
    refine ⟨hahn_series_algebra_map_hahn_series_finite_place_transfer F L f, ?_, (hahn_map_preserves_order_and_leading_coeff f).1.trans hfo, ?_, fun n => (hvw _).2 (hfw n)⟩
    · clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨j a, h_hahn_series_map a⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [hms]; exact Submodule.smul_mem _ _ hx
    · rw [(hahn_map_preserves_order_and_leading_coeff f).2, hfl, map_one]
  · rw [eq_top_iff, ← hj.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span F (B : Set A) := h_deformation ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (show j x ∈ existence_of_special_jets from Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have he : j (c • x) = algebraMap F L c • j x := by
        apply iota_injective_2
        rw [h_hahn_series_map, iota_sum_eq_j_pow, hms, h_module_map, h_hahn_series_map]
      rw [he]
      exact Submodule.smul_mem _ _ hx
  ·
    let ρ : O →+* O' :=
      { toFun := fun x => ⟨algebraMap F L x, (hvw x).2 ((hO x).1 x.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    let _ : Algebra O O' := ρ.toAlgebra
    let _ : Algebra O B' := ((algebraMap O' B').comp ρ).toAlgebra
    have : IsScalarTower O O' B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hjc : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
      intro c
      apply iota_injective_2
      rw [h_hahn_series_map, ι'.commutes]
      exact hφc c
    let bv : {l : ℕ // l ∉ E.cardinality_delta_norm_bounds} → B := fun l => ⟨b l.1, h_bounded_height_3n l.1⟩
    have h_finset_sum_bound : ∀ (s : Finset {l : ℕ // l ∉ E.cardinality_delta_norm_bounds}) (c : {l : ℕ // l ∉ E.cardinality_delta_norm_bounds} → O),
        ι ((∑ l ∈ s, c l • bv l : B) : A) = ∑ l ∈ s, (c l : F) • E.f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← iota_sum_eq_j_pow]
      rfl
    have main_hypothesis_chain_two_unconditional : LinearIndependent O bv := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B => (ι (x : A)).coeff (-(i.1 : ℤ))) hc
      simp only [h_finset_sum_bound] at h
      rw [coeff_of_finite_sum_in_completion h_eval_eq_15 rfl s _ hi] at h
      exact Subtype.ext (by simpa using h)
    have hbs : ⊤ ≤ Submodule.span O (Set.range bv) := by
      rintro x -
      have hx : ι x.1 ∈ E.ring := h_taylor_eq ▸ AlgHom.mem_range_self ι x.1
      obtain ⟨s, hsg, hs⟩ := element_in_completion_span cells.height_with_iff.ring_span_char h_eval_eq_15 hx
      have hmem : ∑ l ∈ s.attach, (⟨(ι x.1).coeff (-(l.1 : ℤ)), (hO _).2 ((hBi x.1).1 x.2 _)⟩ : O) •
          bv ⟨l.1, hsg l.1 l.2⟩ ∈ Submodule.span O (Set.range bv) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      convert hmem using 1
      apply Subtype.ext
      apply h_injective_11
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      conv_lhs => rw [hs]
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← iota_sum_eq_j_pow]
      rfl
    let φ : B →ₐ[O] B' :=
      { toFun := fun x => ⟨j x, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun x y => Subtype.ext (map_mul j _ _)
        map_zero' := Subtype.ext (map_zero j)
        map_add' := fun x y => Subtype.ext (map_add j _ _)
        commutes' := fun r => by
          apply Subtype.ext
          change j (algebraMap O A r) = algebraMap L A' (algebraMap F L r)
          rw [IsScalarTower.algebraMap_apply O F A]
          exact hjc r }
    have h_sum_bound_18 : ∀ (s : Finset {l : ℕ // l ∉ E.cardinality_delta_norm_bounds}) (c : {l : ℕ // l ∉ E.cardinality_delta_norm_bounds} → O'),
        ι' ((∑ l ∈ s, c l • φ (bv l) : B') : A') = ∑ l ∈ s, (c l : L) • (E.map (algebraMap F L)).f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [h_map_eq_2, ← h_module_map]
      rfl
    have hli : LinearIndependent O' (φ ∘ Basis.mk main_hypothesis_chain_two_unconditional hbs) := by
      rw [Basis.coe_mk, linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B' => (ι' (x : A')).coeff (-(i.1 : ℤ))) hc
      simp only [Function.comp_apply, h_sum_bound_18] at h
      erw [coeff_of_finite_sum_in_completion eval_sum_endo_result rfl s (fun l => (c l : L)) hi] at h
      exact Subtype.ext (by simpa using h)
    have homogeneous_submodule_as_span : Submodule.span O' (Set.range (φ ∘ Basis.mk main_hypothesis_chain_two_unconditional hbs)) = ⊤ := by
      rw [Basis.coe_mk, eq_top_iff]
      rintro y -
      have hy : (y : A') ∈ existence_of_special_jets := y.2
      have hle : existence_of_special_jets ≤ (Submodule.span O' (Set.range (φ ∘ bv))).map (B'.val.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have phi_comp_i_eq_s : ∀ z ∈ Submodule.span O (Set.range bv), φ z ∈ Submodule.span O (Set.range (φ ∘ bv)) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨i, rfl⟩ := hz
            exact Submodule.subset_span ⟨i, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add z z' _ _ hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
          | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
        exact ⟨φ ⟨x, hx⟩, Submodule.span_subset_span O O' _ (phi_comp_i_eq_s _ (hbs Submodule.mem_top)), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle hy
      rw [show y = z from Subtype.ext hzy.symm]
      exact hz
    exact smooth_base_change_2.smooth_base_change_smooth_base_change_2 (Basis.mk main_hypothesis_chain_two_unconditional hbs) φ hli homogeneous_submodule_as_span

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_data
