import Proofs.hahn_series_algebra
import Proofs.good_parametrization_discriminant
import Proofs.discriminant_fiber_algebra_3

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : integral_data k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


private theorem mem_rootSet_iff_isRoot {p : ℂ[X]} (hp : p.Monic) {Y : ℂ} : Y ∈ p.rootSet ℂ ↔ p.IsRoot Y := by
  rw [mem_rootSet, coe_aeval_eq_eval]
  exact and_iff_right hp.ne_zero

theorem eval_single_variable_mvpoly (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ) (ξ : Fin 1 → ℂ) :
    (convex_hull_of_map u Δ).fiber_of_p ξ = u.def_X {ξ 0} := by
  ext z
  simp only [structure_with_polynomial_data.fiber_of_p, convex_hull_of_map, integral_data.def_X, mem_inter_iff, mem_ofPred_eq, mem_univ, true_and, mem_preimage,
    mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  exact and_comm

theorem interpolation_property_with_conditions (hF : discriminant_and_separability) {γ : ℕ} (hB : order_gap_property B γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1)
    (hf : leading_term_at_k (k + 1) f.1) (he : denominator_2 u.1 φ f = 0) (hb : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b)
    (hx : ∀ z ∈ u.def_X univ, x z φ = z.1 ∧ x z f = z.2) : good_parametrization_structure φ f b u x := by
  obtain ⟨-, -, hfin, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨h_product_bound_3, hT⟩ := hu d u he
  exact ⟨hk, hb, hfin, h_product_bound_3, fun T => (hT T).1, fun T => (hT T).2.1, fun T => (hT T).2.2, hx⟩

theorem exists_interpolation_data (hF : discriminant_and_separability) {γ : ℕ} (hB : order_gap_property B γ) (hk : 0 < k) (hφ : leading_term_at_k k φ.1)
    (hf : leading_term_at_k (k + 1) f.1) (he : denominator_2 u.1 φ f = 0) :
    ∃ (b : Fin k → B) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), good_parametrization_structure φ f b u x := by
  classical
  obtain ⟨⟨b, hb⟩, -, -, hu⟩ := hF B γ k φ f hB hk hφ hf
  obtain ⟨h_product_bound_3, hT⟩ := hu d u he
  have hw : ∀ z ∈ u.def_X univ, ∃ w : B →ₐ[ℂ] ℂ, w φ = z.1 ∧ w f = z.2 := fun z hz =>
    ((hT z.1).2.2 hz.2.1).surjOn ((mem_rootSet_iff_isRoot (hT z.1).1).2 hz.2.2)
  obtain ⟨T, hs⟩ := h_product_bound_3.exists
  obtain ⟨Y, hY⟩ := IsAlgClosed.exists_root (u.F T) (natDegree_pos_iff_degree_pos.1 ((hT T).2.1.symm ▸ hk)).ne'
  obtain ⟨w₀, -⟩ := hw (T, Y) ⟨mem_univ _, hs, hY⟩
  refine ⟨b, fun z => if h : z ∈ u.def_X univ then (hw z h).choose else w₀,
    interpolation_property_with_conditions hF hB hk hφ hf he hb fun z hz => ?_⟩
  rw [dite_eq_left hz]
  exact (hw z hz).choose_spec

theorem good_parametrization_structure.branch_cardinality_equality (H : good_parametrization_structure φ f b u x) {T : ℂ} (hT : (u.F T).Separable) : (adjoin_element_of_sequence φ T).ncard = k := by
  refine (H.bijOn T hT).ncard_eq.trans (Eq.trans ?_ (H.natDegree T))
  rw [← card_rootSet_eq_natDegree (K := ℂ) hT (IsAlgClosed.splits _), ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

theorem good_parametrization_structure.algebraic_map_in_universe (H : good_parametrization_structure φ f b u x) {w : B →ₐ[ℂ] ℂ} (hw : (u.F (w φ)).Separable) :
    (w φ, w f) ∈ u.def_X univ ∧ x (w φ, w f) = w := by
  have hb := H.bijOn _ hw
  have hz : (w φ, w f) ∈ u.def_X univ :=
    ⟨mem_univ _, hw, (mem_rootSet_iff_isRoot (H.monic _)).1 (hb.mapsTo (x := w) rfl)⟩
  exact ⟨hz, hb.injOn (H.point _ hz).1 rfl (H.point _ hz).2⟩

theorem good_parametrization_structure.bijection_on_separable_fiber (H : good_parametrization_structure φ f b u x) {T : ℂ} (hT : (u.F T).Separable) :
    BijOn x (u.def_X {T}) (adjoin_element_of_sequence φ T) := by
  have hp : ∀ z ∈ u.def_X {T}, x z φ = z.1 ∧ x z f = z.2 := fun z hz => H.point z ⟨mem_univ _, hz.2⟩
  refine ⟨fun z hz => (hp z hz).1.trans hz.1, fun z hz z' hz' e => Prod.ext ?_ ?_, fun w hw => ?_⟩
  · rw [← (hp z hz).1, e, (hp z' hz').1]
  · rw [← (hp z hz).2, e, (hp z' hz').2]
  · obtain rfl : w φ = T := hw
    obtain ⟨hz, e⟩ := H.algebraic_map_in_universe hT
    exact ⟨(w φ, w f), ⟨rfl, hz.2⟩, e⟩

theorem good_parametrization_structure.maps_to_zero (H : good_parametrization_structure φ f b u x) {y : B} (h : ∀ z ∈ u.def_X univ, x z y = 0) : y = 0 := by
  obtain ⟨q, hq, -⟩ := H.basis y
  have h₀ : ∀ᶠ T in Filter.cofinite, ∀ a, (q a).IsRoot T := H.cofinite.mono fun T hT a => by
    refine congrFun (H.basis.basis_vandermonde_independence (c := fun a => (q a).eval T) H.pos (H.branch_cardinality_equality hT) fun w hw => ?_) a
    obtain ⟨z, hz, rfl⟩ := (H.bijection_on_separable_fiber hT).surjOn hw
    rw [← eval_aeval_sum_identity hw, ← hq]
    exact h z ⟨mem_univ _, hz.2⟩
  have h₁ : ∀ a, q a = 0 := fun a =>
    eq_zero_of_infinite_isRoot _ (infinite_of_finite_compl (h₀.mono fun _ hT => hT a))
  simp [hq, h₁]

theorem good_parametrization_structure.division_elimination_bound (H : good_parametrization_structure φ f b u x) : ∃ N : ℂ[X], (∀ T, (u.F T).Separable → N.eval T ≠ 0) ∧
    ∀ y, ∃ P : Fin k → ℂ[X], ∀ z ∈ u.def_X univ, N.eval z.1 * x z y = ∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ) := by
  obtain ⟨N, hN⟩ := H.basis.equiv_between_generators fun i => f ^ (i : ℕ)
  refine ⟨N.det, fun T hT e => ?_, fun y => ?_⟩
  · obtain ⟨w, hw, hr⟩ := embeddings_existence H.pos (H.branch_cardinality_equality hT)
    have hm : ∀ i, w i ∈ adjoin_element_of_sequence φ T := fun i => hr ▸ mem_range_self i
    have hd := determinant_factorization_discriminant_fiber_algebra hm hN
    rw [e, zero_mul] at hd
    refine Matrix.det_vandermonde_ne_zero_iff.2
      (fun i j hij => hw ((H.bijOn T hT).injOn (hm i) (hm j) hij) : Function.Injective fun i => w i f) ?_
    rw [← hd]
    congr 1
    ext i a
    simp [Matrix.vandermonde_apply]
  · obtain ⟨q, hq, -⟩ := H.basis y
    refine ⟨fun i => (N.updateRow i q).det, fun z hz => ?_⟩
    obtain ⟨h₁, h₂⟩ := H.point z hz
    have e := congrArg (x z) (aeval_det_row_expansion hN hq)
    rw [eval_aeval_sum_identity h₁, map_mul, alg_hom_aeval_eval_discriminant_fiber_algebra, h₁] at e
    simpa only [map_pow, h₂] using e

theorem good_parametrization_structure.fiber_map_continuous (H : good_parametrization_structure φ f b u x) (y : B) : ContinuousOn (fun z => x z y) (u.def_X univ) := by
  obtain ⟨N, hN, hP⟩ := H.division_elimination_bound
  obtain ⟨P, hP⟩ := hP y
  have hc : ContinuousOn (fun z : ℂ × ℂ => (∑ i, (P i).eval z.1 * z.2 ^ (i : ℕ)) / N.eval z.1) (u.def_X univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hN _ hz.2.1
  exact hc.congr fun z hz => (eq_div_iff (hN _ hz.2.1)).2 ((mul_comm _ _).trans (hP z hz))

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
