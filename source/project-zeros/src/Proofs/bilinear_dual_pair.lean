module

public import Proofs.eventually_fixed_dual_module

@[expose] public section

open Filter
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
section integral_data
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V}
  {B : V → V → X} (symm : ∀ u v, B u v = B v u)
  (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (rel_update : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale rel_update
theorem bilinear_form_scale_invariance {u v : V} (hu : u ∈ P) (boolean_component_weight : v ∈ P) (h : LinearIndependent k ![u, v])
    {a : k} (ha : a ≠ 0) (b : k) : B (a • u + b • v) v = B u v := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero, scale a u v ha]
  calc B (a • u + b • v) v = B (a • u + b • v) (b • v) := by
        rw [symm _ (b • v), scale b v _ hb, symm]
    _ = B (a • u) (b • v) := rel_update _ (P.smul_mem a hu) _ (P.smul_mem b boolean_component_weight)
        ((LinearIndependent.pair_smul_smul_iff ha.isUnit (Ne.isUnit hb)).2 h)
    _ = B u v := by rw [scale a u _ ha, symm u (b • v), scale b v u hb, symm]
theorem bilinear_form_general_invariance {u v : V} (hu : u ∈ P) (boolean_component_weight : v ∈ P) (h : LinearIndependent k ![u, v])
    {a b c d : k} (ha : a ≠ 0) (det : a * d ≠ b * c) :
    B (a • u + b • v) (c • u + d • v) = B u v := by
  have hvx : LinearIndependent k ![v, a • u + b • v] := by
    simpa using (LinearIndependent.pair_add_smul_add_smul_iff (0 : k) 1 a b).2
      ⟨h, by simpa using ha.symm⟩
  have e : a • (c • u + d • v) = (a * d - b * c) • v + c • (a • u + b • v) := by module
  calc B (a • u + b • v) (c • u + d • v)
      = B ((a * d - b * c) • v + c • (a • u + b • v)) (a • u + b • v) := by
        rw [← e, scale a _ _ ha, symm]
    _ = B (a • u + b • v) v := by
        rw [bilinear_form_scale_invariance symm scale rel_update boolean_component_weight (P.add_mem (P.smul_mem a hu) (P.smul_mem b boolean_component_weight)) hvx
          (sub_ne_zero.mpr det) c, symm]
    _ = B u v := bilinear_form_scale_invariance symm scale rel_update hu boolean_component_weight h ha b
theorem span_join_identity {u v u' v' : V} (hu : u ∈ P) (boolean_component_weight : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  have m : ∀ {x y z w : V}, Submodule.span k {x, y} = Submodule.span k {z, w} →
      ∃ a b c d : k, a • x + b • y = z ∧ c • x + d • y = w := fun {x y z w} hs => by
    have m := fun {q} (hq : q ∈ ({z, w} : Set V)) => Submodule.mem_span_pair.1
      (hs.ge (Submodule.subset_span hq) : q ∈ Submodule.span k {x, y})
    obtain ⟨⟨a, b, h₁⟩, c, d, h₂⟩ := And.intro (m (q := z) (by simp)) (m (q := w) (by simp))
    exact ⟨a, b, c, d, h₁, h₂⟩
  obtain ⟨a, b, c, d, rfl, rfl⟩ := m hs
  obtain ⟨α, β, γ, δ, hα, hγ⟩ := m hs.symm
  have det := ((LinearIndependent.pair_add_smul_add_smul_iff a b c d).1
    ((LinearIndependent.pair_add_smul_add_smul_iff α β γ δ).1 (by rwa [hα, hγ])).1).2
  by_cases ha : a = 0
  · have hbc : b * c ≠ 0 := by simpa [ha] using det.symm
    rw [ha, zero_smul, zero_add, scale b v _ (left_ne_zero_of_mul hbc), symm v,
      bilinear_form_scale_invariance symm scale rel_update hu boolean_component_weight h (right_ne_zero_of_mul hbc) d]
  · exact (bilinear_form_general_invariance symm scale rel_update hu boolean_component_weight h ha det).symm
end integral_data
variable {p : ℕ} [Fact p.Prime] {u v : finsupp_zmod_p p} {φ ψ : witt_vector_height_bounds p}
structure dual_pair_condition_orthogonal_partial_sums_bilinear_forms (u v : finsupp_zmod_p p) (φ ψ : witt_vector_height_bounds p) : Prop where
  vanishing_eventually : is_nonzero_vanishing_eventually p φ
  h_nonzero_vanishing : is_nonzero_vanishing_eventually p ψ
  nonzero_condition : φ u ≠ 0
  h_psi_ne_zero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0
theorem dual_pair_condition_orthogonal_partial_sums_bilinear_forms.symm (h : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) : dual_pair_condition_orthogonal_partial_sums_bilinear_forms v u ψ φ :=
  ⟨h.h_nonzero_vanishing, h.vanishing_eventually, h.h_psi_ne_zero, h.nonzero_condition, h.eq₂, h.eq₁⟩
theorem standard_basis_dual_pair {i j : ℕ} (h : i ≠ j) : dual_pair_condition_orthogonal_partial_sums_bilinear_forms (e p i) (e p j) (dual_eval_map p i) (dual_eval_map p j) :=
  ⟨basis_vector_is_finite_support i, basis_vector_is_finite_support j, by simp, by simp, by simp [h], by simp [Ne.symm h]⟩
theorem projective_line_dual_pair {s t : OnePoint (ZMod p)} (h : s ≠ t) :
    dual_pair_condition_orthogonal_partial_sums_bilinear_forms (one_point_to_finsupp s) (one_point_to_finsupp t) (one_point_embedding t) (one_point_embedding s) :=
  ⟨one_point_pairing_finite_support t, one_point_pairing_finite_support s, fun h' => h (bilinear_form_vanishes_iff_eq_public.mp h').symm,
    fun h' => h (bilinear_form_vanishes_iff_eq_public.mp h'), bilinear_form_vanishes_iff_eq_public.mpr rfl, bilinear_form_vanishes_iff_eq_public.mpr rfl⟩
theorem span_add_smul_eq {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]
theorem span_e_equiv_projective (c : ZMod p) : Submodule.span (ZMod p) {e p 0, e p 1} =
    Submodule.span (ZMod p) {one_point_to_finsupp c, one_point_to_finsupp OnePoint.infty} :=
  span_add_smul_eq (e p 0) (e p 1) c
theorem span_dual_equiv_projective (c : ZMod p) : Submodule.span (ZMod p) {dual_eval_map p 0, dual_eval_map p 1} =
    Submodule.span (ZMod p) {one_point_embedding OnePoint.infty, one_point_embedding c} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 0, by simp [one_point_embedding]⟩, ⟨c, -1, by simp [one_point_embedding]⟩, ⟨1, 0, by simp [one_point_embedding]⟩,
    ⟨c, -1, by simp [one_point_embedding, sub_eq_add_neg]⟩]
theorem dual_pair_condition_orthogonal_partial_sums_bilinear_forms.dual_pair_extends_to_equiv (h : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : eventually_basis_fixing_subgroup p,
    g.1 (e p 0) = u ∧ g.1 (e p 1) = v ∧ twist_by_subgroup_element g (dual_eval_map p 0) = φ ∧ twist_by_subgroup_element g (dual_eval_map p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.exists_extension_mod_p_pow (n := 2) ![u, v] ![φ, ψ]
    (fun i => by fin_cases i; exacts [h.vanishing_eventually, h.h_nonzero_vanishing])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂, h.eq₁, h.eq₂])
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1, hg.1.2, hg.2.2⟩
theorem indep_implies_normalized_dual_pair (h : LinearIndependent (ZMod p) ![u, v]) :
    ∃ φ ψ, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, hfin, hφ⟩ := dual_basis_exists_for_independent (n := 2) ![u, v] h
  simp [Fin.forall_fin_two] at hφ
  exact ⟨φ 0, φ 1, ⟨hfin 0, hfin 1, by simp [hφ], by simp [hφ], hφ.1.2, hφ.2.1⟩, hφ.1.1, hφ.2.2⟩
theorem dual_indep_implies_normalized_dual_pair (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ)
    (h : LinearIndependent (ZMod p) ![φ, ψ]) : ∃ u v, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨w, hw⟩ := linear_independent_functionals_implies_dual_vectors (n := 2) ![φ, ψ] h
  simp [Fin.forall_fin_two] at hw
  exact ⟨w 0, w 1, ⟨hφ, hψ, by simp [hw], by simp [hw], hw.1.2, hw.2.1⟩, hw.1.1, hw.2.2⟩
theorem linindep_of_nonvanishing_functional {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  obtain rfl : s = 0 := by simpa [h, hx] using congrArg l hst
  simpa [hy] using hst
theorem dual_pair_condition_orthogonal_partial_sums_bilinear_forms.indep_2 (h : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  linindep_of_nonvanishing_functional φ h.nonzero_condition (fun boolean_component_weight => h.h_psi_ne_zero (by rw [boolean_component_weight, map_zero])) h.eq₁
theorem dual_pair_condition_orthogonal_partial_sums_bilinear_forms.indep' (h : dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  linindep_of_nonvanishing_functional (Module.Dual.eval (ZMod p) (finsupp_zmod_p p) u) h.nonzero_condition h.h_nonzero_vanishing.1 h.eq₂
theorem exists_dual_functional_from_vector_pair (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) (boolean_component_weight : v ≠ 0) (h : φ v = 0) :
    ∃ ψ, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ := by
  obtain ⟨_, ψ, hfr, _, _⟩ := indep_implies_normalized_dual_pair (linindep_of_nonvanishing_functional φ hu boolean_component_weight h)
  exact ⟨ψ, hφ, hfr.h_nonzero_vanishing, hu, hfr.h_psi_ne_zero, h, hfr.eq₂⟩
theorem exists_dual_vector_from_functional_pair (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ u = 0) :
    ∃ v, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ := by
  obtain ⟨_, v, hfr, _, _⟩ :=
    dual_indep_implies_normalized_dual_pair hφ hψ (linindep_of_nonvanishing_functional (Module.Dual.eval (ZMod p) (finsupp_zmod_p p) u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, hfr.h_psi_ne_zero, hfr.eq₁, h⟩
theorem exists_decomposition_from_nonzero_eval (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) : ∃ v ψ, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_dual_functional_from_vector_pair hφ hu (basis_ne_zero_x n) hn⟩
theorem exists_nonzero_eval (hφ : is_nonzero_vanishing_eventually p φ) : ∃ u, φ u ≠ 0 := by
  by_contra! hc
  exact hφ.1 (LinearMap.ext hc)
theorem exists_decomposition_from_nonzero_u (hu : u ≠ 0) : ∃ v φ ψ, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ := by
  obtain ⟨n, hn⟩ := Finsupp.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_decomposition_from_nonzero_eval (basis_vector_is_finite_support n) (u := u) hn
  exact ⟨v, _, ψ, h⟩
theorem exists_decomposition_from_predicate (hφ : is_nonzero_vanishing_eventually p φ) : ∃ u v ψ, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_nonzero_eval hφ
  exact ⟨u, exists_decomposition_from_nonzero_eval hφ hu⟩
theorem exists_decomposition_v_nonzero_phi_vanishes (hφ : is_nonzero_vanishing_eventually p φ) (boolean_component_weight : v ≠ 0) (h : φ v = 0) : ∃ u ψ, dual_pair_condition_orthogonal_partial_sums_bilinear_forms u v φ ψ := by
  obtain ⟨u, hu⟩ := exists_nonzero_eval hφ
  exact ⟨u, exists_dual_functional_from_vector_pair hφ hu boolean_component_weight h⟩
def eventually_vanishing_submodule_orthogonal_partial_sums_bilinear_forms_3 (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (witt_vector_height_bounds p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]
theorem exists_new_index_pair {χ : witt_vector_height_bounds p} (hχ : χ = 0 ∨ is_nonzero_vanishing_eventually p χ) (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', is_nonzero_vanishing_eventually p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  obtain ⟨M, hM⟩ := v.support.bddAbove
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hχ.elim (fun h => .of_forall fun n => by simp [h]) (·.2)).and (hψ.2.and
      ((eventually_gt_atTop M).mono fun n hn =>
      Finsupp.notMem_support_iff.1 fun h => (hM h).not_gt hn)))
  refine ⟨N, fun n hn => ⟨(hN n hn).1, ψ + dual_eval_map p n, ?_⟩⟩
  have h₁ : (ψ + dual_eval_map p n) v ≠ 0 := by simpa [dual_eval_map, (hN n hn).2.2]
  refine ⟨⟨fun h₀ => h₁ (by rw [h₀, LinearMap.zero_apply]), ?_⟩, h₁, by simp [(hN n hn).2.1]⟩
  filter_upwards [hψ.2, eventually_gt_atTop n] with m hm hmn
  simp [hm, hmn.ne]
end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
