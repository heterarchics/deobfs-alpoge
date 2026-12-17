import Proofs.irreducibility_framework
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems
namespace homogeneous_vanishing_2

theorem successor_via {E R : Type} [CommRing E] [CommRing R] (φ : E →+* R) {N d : ℕ} {f : MvPolynomial (Fin N) E}
    (h : f.IsHomogeneous d) (c : R) (x : Fin N → R) : eval₂ φ (c • x) f = c ^ d * eval₂ φ x f := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α a => ?_
  have e : (Finsupp.weight fun _ => 1) α = d := h (mem_support_iff.1 a)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at e
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem on {N d : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] {G : J → exponential_map_posdef N E} {x : Fin N → R}
    (hG : ∀ j, (G j).IsHomogeneous d) (h : good_hypothesis G x) : is_pull_family (gen G) (algebraMap E R) x := by
  refine ⟨h.1, fun f hf => ?_⟩
  have le : gen G ≤ RingHom.ker (eval₂Hom (algebraMap E R) x) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    have m : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
    refine (h.2 (G j) d (hG j)).1 ?_
    first
      | exact ⟨0, fun _ => Ideal.mul_mem_left _ _ m⟩
      | exact fun _ => ⟨0, Ideal.mul_mem_left _ _ m⟩)
  exact le hf

end homogeneous_vanishing_2

open homogeneous_vanishing_2 in
theorem main_implication_ideal_saturation_main_theorems_4 : auxiliary_data_spectral_sl2_analytic → irreducibility_data → derivation_duality_property → local_ring_unit_property → bounded_degree_growth_ideal_saturation_main_theorems := by
  intro _ _ cc nonunit_shift_preserves_nonunit N n d E R J _ _ _ _ _ G l S x D hG hp a b e γ can
  have o := on hG hp.build_monic_poly
  obtain ⟨h_adjoin_result, -, non_degeneracy_transfer_matrix_transcendence⟩ := cc N n a b e d E E R J (algebraMap E R) G γ l S x D hG can o hp.one
    (fun i c => (D i).map_algebraMap c) hp.frame.dual
  have key : ∀ (k : ℕ) (f : exponential_map_posdef N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
      derivation_approximation_framework.tale_point_data D O (a * k) (aeval x f / aeval x (norm_tuple γ l S) ^ k) 1 := by
    intro k f O hf fiber_over_set
    have : Nonempty (Fin N) := ⟨l⟩
    obtain ⟨l', hl⟩ := Finite.exists_max fun j => O.valuation (x j)
    have p : 0 < O.valuation (x l') := by
      have h1 := hl l
      rw [hp.one, map_one] at h1
      exact zero_lt_one.trans_le h1
    have x0 : x l' ≠ 0 := (map_ne_zero _).1 p.ne'
    have m : ∀ j, x j / x l' ∈ O := fun j => by
      rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ p]
      exact hl j
    let φ : E →+* O := (algebraMap E R).codRestrict O.toSubring fiber_over_set
    let x' : Fin N → O := fun j => ⟨x j / x l', m j⟩
    have ev : ∀ g : exponential_map_posdef N E, ((eval₂ φ x' g : O) : R) = eval₂ (algebraMap E R) ((x l')⁻¹ • x) g := fun g => by
      refine (eval₂_comp_left O.subtype φ x' g).trans ?_
      congr 1
      funext j
      exact div_eq_inv_mul _ _
    obtain ⟨S', -, -, hu, -⟩ := nonunit_shift_preserves_nonunit N n a b e d E O J φ G γ l' x' hG can (Subtype.ext (div_self x0)) fun j =>
      Subtype.ext (by
        rw [ev, successor_via _ (hG j), o.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
        rfl)
    have u1 : O.valuation (eval₂ (algebraMap E R) ((x l')⁻¹ • x) (norm_tuple γ l' S')) = 1 := by
      rw [← ev]
      exact (O.valuation_eq_one_iff _).1 hu
    have f1 : O.valuation (eval₂ (algebraMap E R) ((x l')⁻¹ • x) f) ≤ 1 := by
      rw [← ev]
      exact O.valuation_le_one _
    have c1 := non_degeneracy_transfer_matrix_transcendence l' S' x0
    refine ⟨fun j => x (S' j) / x l', fun j => m _, ?_⟩
    have aeval_ring_hom_transcendence_composite_result : transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D (fun j => x (S' j) / x l') = (Matrix.of fun i j => D i (x (S' j) / x l')).det := rfl
    rw [aeval_ring_hom_transcendence_composite_result, aeval_def, aeval_def]
    generalize (Matrix.of fun i j => D i (x (S' j) / x l')).det = Δ at c1 ⊢
    have h_eval_ne_zero_13 : eval₂ (algebraMap E R) ((x l')⁻¹ • x) (norm_tuple γ l' S') ≠ 0 := fun z => by
      rw [z, map_zero] at u1
      exact zero_ne_one u1
    have s1 := successor_via (algebraMap E R) hf (x l')⁻¹ x
    generalize eval₂ (algebraMap E R) ((x l')⁻¹ • x) (norm_tuple γ l' S') = Γ' at u1 c1 h_eval_ne_zero_13
    generalize eval₂ (algebraMap E R) ((x l')⁻¹ • x) f = y' at f1 s1
    generalize eval₂ (algebraMap E R) x (norm_tuple γ l S) = Γ at h_adjoin_result c1 ⊢
    generalize eval₂ (algebraMap E R) x f = y at s1 ⊢
    have e1 : Δ ^ a = Γ' * x l' ^ b / Γ := by rw [c1]; field_simp
    have e2 : y / Γ ^ k = y' * Δ ^ (a * k) / Γ' ^ k := by
      rw [pow_mul, e1, s1, pow_mul, inv_pow, inv_pow, div_pow, mul_pow]
      field_simp
    rw [e2, map_div₀, map_mul, map_pow, map_pow, u1, one_pow, div_one]
    exact mul_le_mul_left f1 _
  refine ⟨key, fun a0 index_three => ⟨hp.frame.fg, n, x ∘ S, D, a * 1, (aeval x (norm_tuple γ l S) ^ 1)⁻¹, hp.frame.tb, ?_, by omega,
    inv_ne_zero (pow_ne_zero _ h_adjoin_result), ?_⟩⟩
  · ext i j
    rw [Matrix.of_apply, hp.frame.dual, Matrix.one_apply]
  have reg : ∀ j, GT.analytic_extension_into_cone D (a * 1) ((aeval x (norm_tuple γ l S) ^ 1)⁻¹ * x j) := fun j O _ fiber_over_set => by
    obtain ⟨u, hu, h⟩ := key 1 (X l ^ (b - 1) * X j) O (by
      have h1 := ((isHomogeneous_X E l).pow (b - 1)).mul (isHomogeneous_X E j)
      rwa [show 1 * (b - 1) + 1 = b * 1 by omega] at h1) fiber_over_set
    rw [one_mul, ← map_pow O.valuation, O.valuation_le_iff] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, fun i => ⟨u i, hu i⟩, Eq.trans ?_ hc.symm⟩
    rw [map_mul, map_pow, aeval_X, aeval_X, hp.one, one_pow, one_mul, div_eq_inv_mul]
  refine ⟨?_, fun i => reg (S i)⟩
  have h1 := reg l
  rwa [hp.one, mul_one (M := R)] at h1

end ideal_saturation_main_theorems
