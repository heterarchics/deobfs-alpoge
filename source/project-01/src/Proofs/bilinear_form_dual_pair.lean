module

public import Proofs.dual_module_eventually_fixing

@[expose] public section

open Filter
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms

section integral_data
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (shear_map : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale shear_map

theorem bilinear_form_invariance_single_scalar {u v : V} (hu : u ∈ P) (ratio_le_sum_cross : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := shear_map _ (P.smul_mem a hu) _ (P.smul_mem b ratio_le_sum_cross) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem bilinear_form_invariance_two_vectors {u v : V} (hu : u ∈ P) (ratio_le_sum_cross : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← bilinear_form_invariance_single_scalar symm scale shear_map hu ratio_le_sum_cross h ha b, symm _ v, symm, e]
  exact bilinear_form_invariance_single_scalar symm scale shear_map ratio_le_sum_cross (P.add_mem (P.smul_mem a hu) (P.smul_mem b ratio_le_sum_cross)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem span_join_sum_eq_span_join {u v u' v' : V} (hu : u ∈ P) (ratio_le_sum_cross : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      bilinear_form_invariance_two_vectors symm scale shear_map ratio_le_sum_cross hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [bilinear_form_invariance_two_vectors symm scale shear_map hu ratio_le_sum_cross h ha det]
end integral_data

variable {p : ℕ} [Fact p.Prime] {u v : finsupp_zmod_p p} {φ ψ : complex_structure_matrix p}

structure dual_basis_structure_galois_valuation_descent (u v : finsupp_zmod_p p) (φ ψ : complex_structure_matrix p) : Prop where
  vanishing_eventually : is_nonzero_vanishing_eventually p φ
  h_nonzero_vanishing : is_nonzero_vanishing_eventually p ψ
  nonzero_condition : φ u ≠ 0
  h_psi_ne_zero : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem dual_basis_structure_galois_valuation_descent.symm (h : dual_basis_structure_galois_valuation_descent u v φ ψ) : dual_basis_structure_galois_valuation_descent v u ψ φ := ⟨h.h_nonzero_vanishing, h.vanishing_eventually, h.h_psi_ne_zero, h.nonzero_condition, h.eq₂, h.eq₁⟩

theorem coordinate_dual_pair_exists {i j : ℕ} (h : i ≠ j) : dual_basis_structure_galois_valuation_descent (e p i) (e p j) (dual_eval_map p i) (dual_eval_map p j) :=
  ⟨dual_basis_finite_support i, dual_basis_finite_support j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem cross_ratio_distinct_ne {s t : OnePoint (ZMod p)} (h : s ≠ t) : dual_basis_structure_galois_valuation_descent (one_point_to_finsupp s) (one_point_to_finsupp t) (one_point_to_dual t) (one_point_to_dual s) :=
  ⟨bilinear_form_is_unit t, bilinear_form_is_unit s, mt bilinear_form_vanishes_iff_eq_public.1 h.symm, mt bilinear_form_vanishes_iff_eq_public.1 h, bilinear_form_vanishes_iff_eq_public.2 rfl,
    bilinear_form_vanishes_iff_eq_public.2 rfl⟩

theorem span_swap_scalar_multiple {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem span_basis_equiv_embedding (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {one_point_to_finsupp c, one_point_to_finsupp OnePoint.infty} :=
  span_swap_scalar_multiple _ _ c

theorem span_dual_basis_equiv_embedding (c : ZMod p) :
    Submodule.span (ZMod p) {dual_eval_map p 0, dual_eval_map p 1} = Submodule.span (ZMod p) {one_point_to_dual OnePoint.infty, one_point_to_dual c} := by
  have e : one_point_to_dual c = -(dual_eval_map p 1 + -c • dual_eval_map p 0) := by
    change c • dual_eval_map p 0 - dual_eval_map p 1 = _
    module
  rw [Set.pair_comm, span_swap_scalar_multiple _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem dual_basis_structure_galois_valuation_descent.extends_to_linear_map (h : dual_basis_structure_galois_valuation_descent u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : eventually_basis_fixing_subgroup p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ finite_support_shift g (dual_eval_map p 0) = φ ∧ finite_support_shift g (dual_eval_map p 1) = ψ := by
  obtain ⟨g, hg⟩ := eventually_basis_fixing_subgroup.chain_factorization ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.vanishing_eventually, h.h_nonzero_vanishing⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem indep_implies_cross_ratio (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, dual_basis_structure_galois_valuation_descent u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := linear_independent_implies_dual_functionals _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem dual_indep_implies_cross_ratio (hφ : is_nonzero_vanishing_eventually p φ) (hψ : is_nonzero_vanishing_eventually p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, dual_basis_structure_galois_valuation_descent u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := linear_independent_functionals_implies_dual_vectors _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem lin_indep_from_kernel_split {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem dual_basis_structure_galois_valuation_descent.indep_pair_indep (h : dual_basis_structure_galois_valuation_descent u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  lin_indep_from_kernel_split φ h.nonzero_condition (fun e => h.h_psi_ne_zero (by simp [e])) h.eq₁

theorem dual_basis_structure_galois_valuation_descent.indep' (h : dual_basis_structure_galois_valuation_descent u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  lin_indep_from_kernel_split (LinearMap.applyₗ u) h.nonzero_condition h.h_nonzero_vanishing.1 h.eq₂

theorem exists_dual_for_vanishing_vector (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) (ratio_le_sum_cross : v ≠ 0) (h : φ v = 0) : ∃ ψ, dual_basis_structure_galois_valuation_descent u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := indep_implies_cross_ratio (lin_indep_from_kernel_split φ hu ratio_le_sum_cross h)
  exact ⟨ψ, hφ, fr.h_nonzero_vanishing, hu, fr.h_psi_ne_zero, h, fr.eq₂⟩

theorem exists_vector_for_vanishing_functional (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ u = 0) :
    ∃ v, dual_basis_structure_galois_valuation_descent u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := dual_indep_implies_cross_ratio hφ hψ (lin_indep_from_kernel_split (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.h_psi_ne_zero, fr.eq₁, h⟩

theorem exists_dual_and_vector (hφ : is_nonzero_vanishing_eventually p φ) (hu : φ u ≠ 0) : ∃ v ψ, dual_basis_structure_galois_valuation_descent u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_dual_for_vanishing_vector hφ hu (basis_ne_zero_x n) hn⟩

theorem nonzero_functional_nonvanishing_point (hφ : is_nonzero_vanishing_eventually p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem nonzero_vector_extends_to_cross_ratio (hu : u ≠ 0) : ∃ v φ ψ, dual_basis_structure_galois_valuation_descent u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_dual_and_vector (u := u) (dual_basis_finite_support n) hn
  exact ⟨v, _, ψ, h⟩

theorem nonzero_functional_extends_to_cross_ratio (hφ : is_nonzero_vanishing_eventually p φ) : ∃ u v ψ, dual_basis_structure_galois_valuation_descent u v φ ψ :=
  (nonzero_functional_nonvanishing_point hφ).imp fun _ hu => exists_dual_and_vector hφ hu

theorem exists_nonvanishing_extension (hφ : is_nonzero_vanishing_eventually p φ) (ratio_le_sum_cross : v ≠ 0) (h : φ v = 0) : ∃ u ψ, dual_basis_structure_galois_valuation_descent u v φ ψ :=
  (nonzero_functional_nonvanishing_point hφ).imp fun _ hu => exists_dual_for_vanishing_vector hφ hu ratio_le_sum_cross h

def eventually_vanishing_submodule_orthogonal_partial_sums_bilinear_forms_2 (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (complex_structure_matrix p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem exists_new_index_pair {χ : complex_structure_matrix p} (hχ : χ = 0 ∨ is_nonzero_vanishing_eventually p χ) (hψ : is_nonzero_vanishing_eventually p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', is_nonzero_vanishing_eventually p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn ratio_le_sum_cross h_combined_map_isometry
  have ne : (ψ + dual_eval_map p n) v ≠ 0 := by rwa [LinearMap.add_apply, dual_eval_map, Finsupp.lapply_apply, ratio_le_sum_cross, add_zero]
  exact ⟨hn, ψ + dual_eval_map p n, ⟨fun e => ne (by simp [e]), (eventually_vanishing_submodule_orthogonal_partial_sums_bilinear_forms_2 p).add_mem hψ.2 (dual_basis_finite_support n).2⟩, ne,
    by simp [h_combined_map_isometry]⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds.orthogonal_partial_sums_bilinear_forms
