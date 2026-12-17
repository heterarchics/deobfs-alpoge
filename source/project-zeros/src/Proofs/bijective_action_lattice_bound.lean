module

public import Proofs.multicomplex_approximation
public import Proofs.free_lattice_independence
public import Proofs.scaling_dist_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

namespace matrix_word_data

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace bijective_action_fiber_cardinality_distribution

theorem bijective_action_implies_surj {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    uniform_fiber_cardinality fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem indep_group_action {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : product_finite_type → Γ}
    {X : product_finite_type → Δ} (h_mul_le_16 : uniform_random_variable fun o => (A o, X o)) : uniform_random_variable fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact composition_preserves_property_predicate_height_bounds (equiv_is_valid (Equiv.ofBijective _ hbij)) _ h_mul_le_16

end bijective_action_fiber_cardinality_distribution

theorem lattice_distance_bound_predicate_height_bounds {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (existence_special_eigenvector : good_point_condition_predicate_height_bounds ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → approximation_data_field_sieve_construction w Γ} {y : Fin k → approximation_data_field_sieve_construction w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, approximable_by_ball (ξ v) (R / t) o) (hy : ∀ v, approximable_by_ball (y v) (R' / t) o) :
    Le act (to_multilinear_map hν pt t R ξ) (to_multilinear_map hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X h_mul_le_16
  have hb := (h ⟨0, hk⟩).1
  have bilinear_form_add_left_pointwise_product_bilinear_shift := bijective_action_fiber_cardinality_distribution.bijective_action_implies_surj hb
  have h_indep_action_2 := bijective_action_fiber_cardinality_distribution.indep_group_action hb h_mul_le_16
  have hA : uniform_random_variable A := composition_preserves_property_predicate_height_bounds prod_fst_is_valid _ h_mul_le_16
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set node_field_element : Fin k → approximation_data_field_sieve_construction w (Γ × Δ) := fun v =>
    add (preimage_2 Prod.fst prod_fst_is_valid (ξ v)) (preimage_2 Prod.snd prod_snd_is_valid (y v)) with hzs
  set zs' : Fin k → approximation_data_field_sieve_construction w (Γ × Δ) := fun v =>
    add (preimage_2 (fun p : Γ × Δ => act p.1 p.2) bilinear_form_add_left_pointwise_product_bilinear_shift (ξ v)) (preimage_2 Prod.snd prod_snd_is_valid (y v)) with bilinear_add
  have hN : ∀ v, corner_distance_structure (node_field_element v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := corner_distance_structure.to_multilinear_map hν existence_special_eigenvector hk ht (R + R') hN (shifted_pair A X) h_mul_le_16
  have heq : (to_multilinear_map hν pt t (R + R') zs').Y (shifted_pair A X) =
      (to_multilinear_map hν pt t (R + R') node_field_element).Y (shifted_pair (fun o => act (A o) (X o)) X) := rfl
  have h1 := distance_combined_bound.dist_combined_bound hν existence_special_eigenvector hk ht hξ hy (B := A) (X := X) h_mul_le_16
  have h2 := distance_combined_bound.dist_combined_bound hν existence_special_eigenvector hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) h_indep_action_2
  rw [heq] at hC
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((to_multilinear_map hν pt t R ξ).Y A ⊞₂ (to_multilinear_map hν pt t R' y).Y X)
          ((to_multilinear_map hν pt t (R + R') node_field_element).Y (shifted_pair A X)) +
        dist ((to_multilinear_map hν pt t (R + R') node_field_element).Y (shifted_pair A X))
          ((to_multilinear_map hν pt t (R + R') node_field_element).Y (shifted_pair (fun o => act (A o) (X o)) X)) +
        dist ((to_multilinear_map hν pt t (R + R') node_field_element).Y (shifted_pair (fun o => act (A o) (X o)) X))
          ((to_multilinear_map hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (to_multilinear_map hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have eval_rename_sum_inr_eq_aeval_map : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
        nlinarith

end matrix_word_data

end spectral_character_approximation
