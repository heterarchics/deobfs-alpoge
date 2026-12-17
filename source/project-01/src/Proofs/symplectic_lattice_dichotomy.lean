import Proofs.complex_rotation_symmetric_forms
import Proofs.eval_pairing_quadratic_forms

namespace matrix_quadratic_forms_2.height_approximation_main.symplectic_form_nondegeneracy

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem sym_bilinear_non_degenerate {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem vanishes_on_support_implies_zero (he : spectral_projection_structure Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  sym_bilinear_non_degenerate fun y => by rw [← he.adjoint]; exact h y

theorem exists_rational_scaling_outside_lattice {v : pair_of_rational_vectors (Fin g)} (ratio_le_sum_cross : v ≠ 0) : ∃ s : ℚ, s • v ∉ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  by_contra! h
  apply ratio_le_sum_cross
  have pair_of_fin2 : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact pair_of_fin2 _ fun s => (h s).1 i trivial
  · exact pair_of_fin2 _ fun s => (h s).2 i trivial

theorem rational_linear_lift (he : spectral_projection_structure Ω e) {U : Submodule ℚ (pair_of_rational_vectors (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (replace_form '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (lattice_span l) = lattice_span l') ∧ ∃ u : pair_of_rational_vectors (Fin g), u ∉ growth_condition_transcendence_degree_bounds_6 (Fin g) ∧ e (replace_form u) = 0 := by
  classical
  have replace_form_fixed : ∀ u ∈ U, e (replace_form u) = replace_form u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have greedy_orthogonal_outside : ∀ x, (∀ u ∈ U, sym (replace_form u) x = 0) → ∀ w ∈ Submodule.span ℝ (replace_form '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [approximation_hypotheses_valuation_definitions.sym_add_left_theta_exponential_symmetry, ha, hb, add_zero]
    | smul t a _ ha => rw [approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (replace_form u) x = 0) → e x = 0 := fun x hx =>
    vanishes_on_support_implies_zero he fun y => greedy_orthogonal_outside x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (pair_of_rational_vectors (Fin g)) := LinearMap.mk₂ ℚ cross_term_matrix pairing_add_left_matrix_quadratic_forms
    (fun c a b => by rw [pairing_smul_left_rat, smul_eq_mul]) pairing_add_right_matrix_quadratic_forms (fun c a b => by rw [pairing_smul_right_rat, smul_eq_mul])
  have hB : ∀ a b, B a b = cross_term_matrix a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [pairing_antisymm_matrix_quadratic_forms_2, hab, neg_zero]
  have zero : ∀ v : pair_of_rational_vectors (Fin g), (∀ u ∈ U, cross_term_matrix u v = 0) → e (replace_form v) = 0 := fun v ratio_le_sum_cross =>
    kill _ fun u hu => by rw [sym_via_eval, ratio_le_sum_cross u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (is_injective_matrix_quadratic_forms (by
        show replace_form (x : pair_of_rational_vectors (Fin g)) = replace_form 0
        rw [eval_zero_element, ← replace_form_fixed _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : cross_term_matrix u x = 0))))
  have dec : ∀ a, ∃ b, e (replace_form a) = replace_form b := fun a => by
    obtain ⟨u, hu, v, ratio_le_sum_cross, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [eval_additive_on_positive_definite_manifold, map_add, replace_form_fixed u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 ratio_le_sum_cross) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, ratio_le_sum_cross, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := exists_rational_scaling_outside_lattice v₀
  refine ⟨?_, s • v, hs, by rw [eval_smul_rat, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 ratio_le_sum_cross) w hw, smul_zero]⟩
  have reindex_valuation : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (lattice_span l) = lattice_span l' := fun l => by
    obtain ⟨b, hb⟩ := dec (pair_to_element_conversion l)
    obtain ⟨n, n₀, hn⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_2 b
    obtain ⟨l', hl'⟩ := mem_lattice_iff_exists_pair.1 hn
    exact ⟨n, n₀, l', by rw [← eval_pair_to_element, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← eval_smul_nat, hl', eval_pair_to_element]⟩
  choose n hn m hm using reindex_valuation
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, approximation_hypotheses_valuation_definitions.embed_int_smul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [approximation_hypotheses_valuation_definitions.zero_eq_zero_theta_exponential_symmetry]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [approximation_hypotheses_valuation_definitions.isogeny_addition_formula, approximation_hypotheses_valuation_definitions.isogeny_addition_formula, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [approximation_hypotheses_valuation_definitions.embed_int_smul, approximation_hypotheses_valuation_definitions.embed_int_smul, map_smul, smul_comm, hk]⟩

end matrix_quadratic_forms_2.height_approximation_main.symplectic_form_nondegeneracy
