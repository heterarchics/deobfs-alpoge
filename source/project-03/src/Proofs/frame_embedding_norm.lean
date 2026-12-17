module
public import Proofs.frame_embedding_factorization
public import Proofs.liouville_transcendence

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def morphism_group : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.lead_from_matrix v.embedding (pair_index_to_nat j)

variable (η v B) in
def matrix_max_abs_entry (u : K) : ℝ := ⨆ φ : η.morphism_group v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem frame_embedding_characterization {φ : K →+* ℂ} (hφ : φ ∈ η.morphism_group v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = pair_index_to_nat j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem frame_embedding_norm_on_F {φ : K →+* ℂ} (hφ : φ ∈ η.morphism_group v B) (c : F) : ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (frame_embedding_characterization hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem frame_subset_by_index {j : ℕ} (hj : j ≤ B) : η.lead_from_matrix v.embedding (pair_index_to_nat j) ⊆ η.morphism_group v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem frame_eval_polynomial {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem frame_coeff_norm (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem frame_set_finite : (η.morphism_group v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := frame_factorization_theorem η v.embedding (liouville_fractional_sequence_transcendental j)
  exact hφ ▸ Set.finite_range φ

theorem frame_set_nonempty : (η.morphism_group v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := frame_factorization_theorem η v.embedding (liouville_fractional_sequence_transcendental 0)
  have : Nonempty (Fin η.intermediate_bound) := ⟨⟨0, η.degree_positive_Frame⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (frame_subset_by_index (Nat.zero_le B))

theorem frame_sup_norm_bound {φ : K →+* ℂ} (hφ : φ ∈ η.morphism_group v B) (u : K) : ‖φ u‖ ≤ η.matrix_max_abs_entry v B u := by
  have := (frame_set_finite (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.morphism_group v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem frame_sup_norm_attained (u : K) : ∃ φ ∈ η.morphism_group v B, η.matrix_max_abs_entry v B u = ‖φ u‖ := by
  have := (frame_set_finite (η := η) (v := v) (B := B)).to_subtype
  have := (frame_set_nonempty (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.morphism_group v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem frame_sup_norm_nonneg (u : K) : 0 ≤ η.matrix_max_abs_entry v B u := by
  obtain ⟨φ, -, h⟩ := η.frame_sup_norm_attained (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem frame_sup_norm_triangle (u w : K) : η.matrix_max_abs_entry v B (u + w) ≤ η.matrix_max_abs_entry v B u + η.matrix_max_abs_entry v B w := by
  obtain ⟨φ, hφ, h⟩ := η.frame_sup_norm_attained (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (frame_sup_norm_bound hφ u) (frame_sup_norm_bound hφ w))

omit [NumberField F] in
theorem frame_sup_norm_scalar (c : F) (u : K) : η.matrix_max_abs_entry v B (c • u) = v c * η.matrix_max_abs_entry v B u := by
  have h : ∀ φ : η.morphism_group v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, frame_embedding_norm_on_F φ.2]
  simp only [matrix_max_abs_entry, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem valuation_submultiplicative_Frame (u w : K) : η.matrix_max_abs_entry v B (u * w) ≤ η.matrix_max_abs_entry v B u * η.matrix_max_abs_entry v B w := by
  obtain ⟨φ, hφ, h⟩ := η.frame_sup_norm_attained (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (frame_sup_norm_bound hφ u) (frame_sup_norm_bound hφ w) (norm_nonneg _) (frame_sup_norm_nonneg u)

theorem valuation_submultiplicative_finset_prod {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.matrix_max_abs_entry v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.matrix_max_abs_entry v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.frame_sup_norm_attained (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (valuation_submultiplicative_Frame _ _).trans (mul_le_mul_of_nonneg_left ih (frame_sup_norm_nonneg _))

theorem valuation_pow_eq_pow_Frame (u : K) (j : ℕ) : η.matrix_max_abs_entry v B (u ^ j) = η.matrix_max_abs_entry v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.frame_sup_norm_attained (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (frame_sup_norm_bound hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.frame_sup_norm_attained (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact frame_sup_norm_bound hφ _

theorem valuation_polynomial_eval_bound_Frame {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.matrix_max_abs_entry v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.frame_sup_norm_attained (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := frame_embedding_characterization hφ
  rw [he, frame_eval_polynomial hσ hT]
  exact eval_bound_via_coeff_bound ((natDegree_map_le).trans hQ) (fun i ↦ (frame_coeff_norm Q i).trans_le (h i)) j

theorem frame_condition_D.coeff_bound_single_level {u : K} (hu : η.frame_condition_D B u) (i : ℕ) :
    v ((η.trace_polynomial u).coeff i) ≤ lagrange_coeff_norm_sum B * η.intermediate_bound * η.matrix_max_abs_entry v B u := by
  rw [mul_assoc, ← frame_coeff_norm]
  refine coeff_bound_via_eval_bound ((natDegree_map_le).trans hu.poly_degree_bound_Frame) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := frame_factorization_theorem η v.embedding (liouville_fractional_sequence_transcendental j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.intermediate_bound, η.matrix_max_abs_entry v B u :=
        Finset.sum_le_sum fun a _ ↦ frame_sup_norm_bound (frame_subset_by_index hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.intermediate_bound * η.matrix_max_abs_entry v B u := by simp

theorem frame_condition_D.coeff_bound_two_level {D : ℕ} {u : K} (hu : η.frame_condition_D D u) (hD : η.intermediate_bound * D ≤ B) (i j : ℕ) :
    v (((η.charpoly_monomial_sum u).coeff j).coeff i) ≤
      lagrange_coeff_norm_sum B * 2 ^ η.intermediate_bound * max 1 (η.matrix_max_abs_entry v B u) ^ η.intermediate_bound := by
  rw [mul_assoc, ← frame_coeff_norm]
  have total_coeff_degree : (((η.charpoly_monomial_sum u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.char_poly_coeff_degree_bound j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine coeff_bound_via_eval_bound total_coeff_degree (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := frame_factorization_theorem η v.embedding (liouville_fractional_sequence_transcendental k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.matrix_max_abs_entry v B u) := fun a ↦
    (frame_sup_norm_bound (frame_subset_by_index hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (polynomial_coeff_bound _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
