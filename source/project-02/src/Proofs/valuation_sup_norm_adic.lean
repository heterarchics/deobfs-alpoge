import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation main_theorems_and_valuation_conditions
open scoped NNReal Matrix

namespace place_log_inequality

variable {Ω : Type} [Field Ω] {r s : ℕ}

theorem pi_basis_fun_sum_eq_self (a : Fin s → Ω) : ∑ i, a i • Pi.basisFun Ω (Fin s) i = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem valuation_sup_is_adic (b : Valuation Ω ℝ≥0) :
    orthogonal_basis b (fun w : Fin s → Ω => Finset.univ.sup fun a => b (w a)) (Pi.basisFun Ω (Fin s)) := by
  intro a
  simp only [pi_basis_fun_sum_eq_self]

theorem det_bounded_by_valuation (b : Valuation Ω ℝ≥0) (M : Matrix (Fin r) (Fin r) Ω) (hM : ∀ i j, b (M i j) ≤ 1) :
    b M.det ≤ 1 := by
  let M' : Matrix (Fin r) (Fin r) b.integer := fun i j => ⟨M i j, hM i j⟩
  have hM' : M = b.integer.subtype.mapMatrix M' := by
    ext i j
    rfl
  rw [hM', ← RingHom.map_det]
  exact M'.det.2

section uniform_derivation_witness

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem sup_norm_is_adic : admissible_norm (fun (b : ring_hom_data L t) (w : Fin s → Ω) => Finset.univ.sup fun a => b.1 (w a)) ⊤ := by
  refine ⟨fun b => ⟨s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, valuation_sup_is_adic b.1⟩,
    finite_intermediate_fields.app_bot, s, Pi.basisFun Ω (Fin s), (Pi.basisFun Ω (Fin s)).span_eq, ?_,
    1, one_ne_zero, fun b _ => valuation_sup_is_adic b.1⟩
  intro γ b b' alg_hom_result a
  simp only [pi_basis_fun_sum_eq_self]
  exact Finset.sup_congr rfl fun i _ => alg_hom_result (a i)

theorem matrix_mul_sup_norm_adic (k : combined_axioms_bundle) (h : transcendental_extension_setup L t) {ν : ring_hom_data L t → (Fin r → Ω) → ℝ≥0}
    (hν : admissible_norm ν ⊤) (Ξ : Matrix (Fin s) (Fin r) Ω) :
    admissible_norm (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) ⊤ := by
  let g : (Fin r → Ω) →ₗ[Ω] (Fin r → Ω) × (Fin s → Ω) := LinearMap.prod LinearMap.id Ξ.mulVecLin
  have hP := ((k.degree L Ω t h (Fin r → Ω) (Fin s → Ω) (Fin r → Ω)).prod ν _ ⊤ ⊤ hν sup_norm_is_adic).1
  have hG := (k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).sub _ _
    (LinearMap.range g) hP (by rw [Submodule.prod_top]; exact le_top)
  have hQ := ((k.degree L Ω t h ((Fin r → Ω) × (Fin s → Ω)) (Fin r → Ω) (Fin r → Ω)).derivation_quotient_well_defined_derivation_quotient_extension _
    (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) _ hG).1
  have is_unit_preserved_under_ring_map : (LinearMap.range g).map (LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω)) = ⊤ := by
    rw [← LinearMap.range_comp]
    simp [g]
  rw [is_unit_preserved_under_ring_map] at hQ
  refine hQ.congr fun b v _ => ?_
  unfold derivation_quotient_rule_derivation_quotient_extension
  have h_set_eq_singleton : {x | ∃ w ∈ LinearMap.range g, LinearMap.fst Ω (Fin r → Ω) (Fin s → Ω) w = v ∧
      (ν b w.1 ⊔ Finset.univ.sup fun a => b.1 (w.2 a)) = x} =
      {ν b v ⊔ Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)} := by
    ext x
    constructor
    · rintro ⟨w, ⟨z, rfl⟩, hz, rfl⟩
      simp only [g, LinearMap.fst_apply, LinearMap.prod_apply] at hz
      subst hz
      rfl
    · rintro rfl
      exact ⟨g v, ⟨v, rfl⟩, rfl, rfl⟩
  rw [h_set_eq_singleton, csInf_singleton]
  rfl

end uniform_derivation_witness

theorem root_bound_with_factor_two (b : Valuation Ω ℝ≥0) (hN : valuation_lattice_structure Ω (Fin r → Ω) (Fin r → Ω) b)
    {n n' : (Fin r → Ω) → ℝ≥0} (hl : has_orthogonal_basis b n ⊤) (hl' : has_orthogonal_basis b n' ⊤) {m m' : Matrix (Fin r) (Fin r) Ω}
    (hm : ∀ v, n v ≤ 1 → v ∈ Submodule.span b.integer (Set.range m)) (hm' : ∀ j, n' (m' j) ≤ 1)
    (det_bound_divisibility : m'.det ≠ 0) : drop n n' (⊤ : Submodule Ω (Fin r → Ω)) ≤ neg_log (b m'.det) - neg_log (b m.det) := by
  obtain ⟨r', e, c, hs, he, hce, h_annulus_bound⟩ := hN.common n n' ⊤ hl hl'
  have hr : r' = r := by
    have := has_orthogonal_basis.finrank_eq_span_dim he hs
    rw [finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  subst hr
  rw [h_annulus_bound]
  have hc : ∀ k, c k ≠ 0 := by
    intro k hk
    have h1 : n' (c k • e k) = 1 := hce.apply k
    rw [hk, zero_smul, hce.witt_map_zero] at h1
    exact zero_ne_one h1
  have hx : ∀ j, ∃ x : Fin r' → Ω, ∑ k, x k • e k = m' j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs ▸ Submodule.mem_top)
  choose X hX using hx
  have hy : ∀ k, ∃ y : Fin r' → b.integer, ∑ l, y l • m l = e k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun _).1 (hm _ (he.apply k).le)
  choose Y hY using hy
  let G : Matrix (Fin r') (Fin r') Ω := fun j k => X j k / c k
  let H : Matrix (Fin r') (Fin r') Ω := fun k l => (Y k l : Ω)
  have hG : ∀ j k, b (G j k) ≤ 1 := by
    intro j k
    have h1 := hce fun i => X j i / c i
    have h2 : ∑ i, (X j i / c i) • (c i • e i) = m' j := by
      rw [← hX j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, div_mul_cancel₀ _ (hc i)]
    rw [h2] at h1
    exact (Finset.le_sup (f := fun i => b (X j i / c i)) (Finset.mem_univ k)).trans (h1 ▸ hm' j)
  have hX' : Matrix.of X = G * Matrix.diagonal c := by
    ext j k
    rw [Matrix.of_apply, Matrix.mul_diagonal]
    exact (div_mul_cancel₀ _ (hc k)).symm
  have coroot_commutes_with_other_e : Matrix.of e = H * m := by
    ext k l
    rw [Matrix.of_apply, ← hY k]
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    rfl
  have h_m_eq_product : m' = Matrix.of X * Matrix.of e := by
    ext j l
    rw [← hX j]
    simp [Matrix.mul_apply]
  have H_product_rule : m'.det = G.det * (∏ k, c k) * H.det * m.det := by
    rw [h_m_eq_product, Matrix.det_mul, hX', coroot_commutes_with_other_e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    ring
  have h_det_ne_zero_15 : m.det ≠ 0 := fun h0 => det_bound_divisibility (by rw [H_product_rule, h0, mul_zero])
  have hle : b m'.det ≤ (∏ k, b (c k)) * b m.det := by
    rw [H_product_rule, map_mul, map_mul, map_mul, map_prod]
    have h1 := det_bounded_by_valuation b G hG
    have h2 := det_bounded_by_valuation b H fun k l => (Y k l).2
    calc b G.det * (∏ k, b (c k)) * b H.det * b m.det
        ≤ 1 * (∏ k, b (c k)) * 1 * b m.det := by gcongr
      _ = (∏ k, b (c k)) * b m.det := by ring
  have hpos : 0 < b m'.det := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff b).2 det_bound_divisibility
  have h_tensor_nonzero : ∀ k ∈ Finset.univ, b (c k) ≠ 0 := fun k _ => (Valuation.ne_zero_iff b).2 (hc k)
  have h_eq_bound : b m.det ≠ 0 := (Valuation.ne_zero_iff b).2 h_det_ne_zero_15
  have h3 := valuation_antitone_reduced_basis_valuation_2 hpos hle
  rw [log_mul_nonneg (Finset.prod_ne_zero_iff.2 h_tensor_nonzero) h_eq_bound, valuation_finset_prod_reduced_basis_valuation _ _ h_tensor_nonzero] at h3
  linarith

end place_log_inequality

theorem implication_a_to_b_extended_scheme_cofinal_bounds : axioms_imply_matrix_determinant_norm_bound := by
  intro k L Ω _ _ _ t h r ν hν s Ξ
  have hA := place_log_inequality.matrix_mul_sup_norm_adic k.combined_axioms h hν Ξ
  refine ⟨hA, ((k.combined_axioms.degree L Ω t h (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)).drop_eq _ _ _ hν hA).1, ?_⟩
  intro b m m' hm hm' det_bound_divisibility
  exact place_log_inequality.root_bound_with_factor_two b.1 (k.combined_axioms.norm Ω (Fin r → Ω) (Fin r → Ω) b.1) (hν.1 b) (hA.1 b) hm
    (fun j => sup_le (hm' j).1 (Finset.sup_le fun a _ => (hm' j).2 a)) det_bound_divisibility

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
