import Proofs.closed_set_polynomial_char

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MvPolynomial valuation_height_bounds_4.derivation_height_main homogeneous_eval_and_closed_set_polynomials

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m r : ℕ}

namespace power_annihilation

theorem exists_power_annihilates (c : A.chart_data_matrix_quadratic_forms m) {k : Fin m} {g p : MvPolynomial (Fin m) K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (hpg : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin m → R), x k = 1 → aeval x p = aeval x g)
    (hg : c.eval_chart_hom k g = 0) (j : Fin m) : ∃ N, c.eval_chart_hom j (X k ^ N * p) = 0 := by
  let f := c.ratio j k
  let φ := algebraMap Γ(A.X.left, c.domain j) (Localization.Away f)
  obtain ⟨P, hP, boolean_component_weight⟩ := c.chart_hom_existence (e := φ.comp (c.const j)) φ rfl
  have hk : ⊤ ≤ P.left ⁻¹ᵁ c.domain k := by
    rw [c.domain_containment_iff_unit_ratio hP k, boolean_component_weight]
    exact IsLocalization.Away.algebraMap_isUnit f
  let y : Fin m → Localization.Away f := fun i => gen_element_of_index_schanuel_main_existence P.left _ (c.ratio k i)
  have hy : (fun i => gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i)) = fun i => gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j k) * y i :=
    funext fun i => c.ratio_mul _ P.left k j i hk hP
  have h0 : φ (c.eval_chart_hom j p) = 0 := by
    letI := (φ.comp (c.const j)).toAlgebra
    have hyk : y k = 1 := c.ratio_diagonal_is_unit hk
    have hg0 : eval₂ (φ.comp (c.const j)) y g = 0 := by
      rw [← c.eval_chart_hom_factorization P hk, hg, sections_eq_ring_hom hk, map_zero]
    rw [← boolean_component_weight, c.eval_chart_hom_factorization P hP, hy, eval2_homogeneous_scaling_kahler_differential_scheme_theory _ hp]
    change _ * aeval y p = 0
    rw [hpg _ y hyk, aeval_def]
    exact mul_eq_zero_of_right _ hg0
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h0
  refine ⟨N, ?_⟩
  rw [map_mul, map_pow]
  simpa [proper_integral_group_scheme.chart_data_matrix_quadratic_forms.eval_chart_hom, f] using hN

theorem uniform_power_annihilates_all (c : A.chart_data_matrix_quadratic_forms m) {k : Fin m} {g p : MvPolynomial (Fin m) K} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (hpg : ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin m → R), x k = 1 → aeval x p = aeval x g)
    (hg : c.eval_chart_hom k g = 0) : ∃ N, ∀ j, c.eval_chart_hom j (X k ^ N * p) = 0 := by
  choose N hN using exists_power_annihilates c hp hpg hg
  refine ⟨Finset.univ.sup N, fun j => ?_⟩
  rw [← pow_sub_mul_pow _ (Finset.le_sup (Finset.mem_univ j)), _root_.mul_assoc, map_mul, hN j, mul_zero]

end power_annihilation

open power_annihilation

theorem dual_basis_of_independent (c : A.chart_data_matrix_quadratic_forms (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K), aeval_scaling_coefficients ρ ∧ (∀ i k, c.eval_chart_hom k (ρ i) = 0) ∧
      ∀ k q, c.eval_chart_hom k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0 := by
  classical
  choose s hs using fun k => IsNoetherian.noetherian (RingHom.ker (c.eval_chart_hom k))
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma s
  have existence_of_differentiable_determinant_function : ∀ a ∈ S, c.eval_chart_hom a.1 a.2 = 0 := fun a ha => by
    rw [← RingHom.mem_ker, ← hs a.1]
    exact Submodule.subset_span (Finset.mem_sigma.1 ha).2
  choose hom hhom using fun a : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) =>
    exists_homogeneous_component_matching_at_coordinate a.2 a.1 a.2.totalDegree le_rfl
  have hN : ∀ a : S, ∃ N, ∀ j, c.eval_chart_hom j (X a.1.1 ^ N * hom a.1) = 0 := fun a =>
    uniform_power_annihilates_all c (hhom a.1).1 (hhom a.1).2 (existence_of_differentiable_determinant_function a.1 a.2)
  choose N hN using hN
  let e := S.equivFin
  refine ⟨S.card, fun i => X (e.symm i).1.1 ^ N (e.symm i) * hom (e.symm i).1,
    fun i => ⟨_, ((isHomogeneous_X K _).pow _).mul (hhom _).1⟩, fun i k => hN _ k, ?_⟩
  intro k q hq R _ _ x hx hρ
  have hq' : q ∈ Submodule.span (MvPolynomial (Fin (r + 1)) K) (s k : Set (MvPolynomial (Fin (r + 1)) K)) := by
    rw [hs k]
    exact hq
  refine Submodule.span_induction (fun g hg => ?_) (map_zero _) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun a _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hq'
  have hmem : (⟨k, g⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, hg⟩
  have := hρ (e ⟨_, hmem⟩)
  simp only [Equiv.symm_apply_apply, map_mul, map_pow, aeval_X, hx, one_pow, one_mul] at this
  rwa [(hhom _).2 R x hx] at this

end abelian_variety_computability
