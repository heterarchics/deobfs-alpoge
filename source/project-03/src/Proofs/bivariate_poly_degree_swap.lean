module
public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

open Polynomial valuation_height_bounds_3.heights_valuations_kahler

variable {K : Type} [Field K]

private lemma swap_natDegree_mul_add {a b : K[X][X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natDegree + (Bivariate.swap (a * b)).natDegree =
      (a.natDegree + (Bivariate.swap a).natDegree) +
        (b.natDegree + (Bivariate.swap b).natDegree) := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  rw [map_mul, natDegree_mul ha hb, natDegree_mul ha' hb']
  ring

private lemma irreducible_swap_degree_ge_one {Q : K[X][X]} (hQ : Irreducible Q) :
    1 ≤ Q.natDegree + (Bivariate.swap Q).natDegree := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ : Q.natDegree = 0 ∧ (Bivariate.swap Q).natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h₁, Bivariate.swap_C,
    natDegree_map_eq_of_injective C_injective] at h₂
  rw [eq_C_of_natDegree_eq_zero h₁, eq_C_of_natDegree_eq_zero h₂] at hQ
  have kernel_nonzero : (Q.coeff 0).coeff 0 ≠ 0 := by
    rintro h0
    simp [h0] at hQ
  exact hQ.not_isUnit (isUnit_C.2 (isUnit_C.2 kernel_nonzero.isUnit))

private lemma factor_degree_distributes (hswap : bivariate_swap_properties) {a b : K[X][X]} {n : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (h : bounded_bivariate_polynomial (a * b) n) : bounded_bivariate_polynomial a n ∧ bounded_bivariate_polynomial b n := by
  have ha' : Bivariate.swap a ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 ha
  have hb' : Bivariate.swap b ≠ 0 := (map_ne_zero_iff _ (Bivariate.swap).injective).2 hb
  simp only [(hswap K _).1, map_mul, natDegree_mul ha hb, natDegree_mul ha' hb'] at h ⊢
  omega

private lemma zero_set_encard_bound (hswap : bivariate_swap_properties) (Z : Set (K × K)) (n N : ℕ)
    (hQ : ∀ Q : K[X][X], Irreducible Q → bounded_bivariate_polynomial Q n →
      {p ∈ Z | Q.evalEval p.1 p.2 = 0}.encard ≤ N)
    (G : K[X][X]) (hG : G ≠ 0) (h_gap_strict : bounded_bivariate_polynomial G n) :
    {p ∈ Z | G.evalEval p.1 p.2 = 0}.encard ≤
      ((G.natDegree + (Bivariate.swap G).natDegree) * N : ℕ) := by
  induction G using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hG
  | unit u hu =>
    have hempty : {p ∈ Z | u.evalEval p.1 p.2 = 0} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      exact (hu.map (evalEvalRingHom p.1 p.2)).ne_zero hp.2
    simp [hempty]
  | mul a i ha hi ih =>
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi := hi.ne_zero
    obtain ⟨opaque_X_property_from_group_data, han⟩ := factor_degree_distributes hswap kernel_preservation_bounded_height_polynomials_and_eigenform_exi ha h_gap_strict
    have hsub : {p ∈ Z | (i * a).evalEval p.1 p.2 = 0} ⊆
        {p ∈ Z | i.evalEval p.1 p.2 = 0} ∪ {p ∈ Z | a.evalEval p.1 p.2 = 0} := by
      rintro p ⟨prime_int_p, hp⟩
      rw [evalEval_mul, mul_eq_zero] at hp
      exact hp.imp (fun h ↦ ⟨prime_int_p, h⟩) fun h ↦ ⟨prime_int_p, h⟩
    have hμ := irreducible_swap_degree_ge_one hi
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := Set.encard_union_le _ _
      _ ≤ (N : ℕ∞) + ((a.natDegree + (Bivariate.swap a).natDegree) * N : ℕ) :=
        add_le_add (hQ i hi opaque_X_property_from_group_data) (ih ha han)
      _ ≤ _ := by
        rw [swap_natDegree_mul_add kernel_preservation_bounded_height_polynomials_and_eigenform_exi ha]
        norm_cast
        nlinarith

theorem main_implication_holds_quadratic_field_height_bounds : main_implication_prop_quadratic_field_height_bounds := by
  intro hswap K _ Z n N hQ G hG h_gap_strict
  refine (zero_set_encard_bound hswap Z n N hQ G hG h_gap_strict).trans ?_
  have h := ((hswap K G).1 n).1 h_gap_strict
  norm_cast
  exact Nat.mul_le_mul_right N (by omega)

end valuation_height_bounds_3.quadratic_field_height_bounds
