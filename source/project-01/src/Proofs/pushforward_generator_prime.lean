import Proofs.diophantine_implication_chains

noncomputable section
open MvPolynomial
namespace ideal_saturation_main_theorems.K.matrix_determinant_diophantine_approximation
variable {N n d : ℕ} {A B J K : Type} [CommRing A] [CommRing B] [Field K]

theorem block_map (ψ : A →+* B) (G : J → exponential_map_posdef N A) : gen (span_2 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]; rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem support_le_map_algebra_map [Algebra A K] [IsFractionRing A K] (I : Ideal (exponential_map_posdef N A)) : saturation_2 (I.map (map (algebraMap A K))) ≤ (saturation_2 I).map (map (algebraMap A K)) := by
  intro f h
  obtain ⟨⟨g, a⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) f
  choose r hr using h
  choose b box_power box_scalar_multiple using fun l => (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (exponential_map_posdef N K) I (X l ^ r l * g)).1 (by
    rw [map_mul, ← e, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by simpa using hr l))
  refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (exponential_map_posdef N K) a)).1 (e ▸ (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (exponential_map_posdef N K) _ g).2 ⟨∏ l, b l, prod_mem fun l _ => box_power l, fun l => ⟨r l, ?_⟩⟩)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_left_comm, mul_assoc]
  exact I.mul_mem_left _ (box_scalar_multiple l)

variable [Fintype J] (pointwise_subset_of_family_eq : saturation_axioms) (gb : graded_system_axioms) {G : J → exponential_map_posdef N A} (sum_is_type_fn : good_ideal_structure_2.good_ideal_structure n (saturation_2 (gen G)))
include pointwise_subset_of_family_eq sum_is_type_fn
theorem implication_chain_3 (ψ : A →+* B) : ∃ γ, exists_good_kahler_form n 0 0 0 (gen (span_2 ψ G)) γ :=
  ⟨_, block_map ψ G ▸ ((pointwise_subset_of_family_eq N A _).2.2.2.2.2.2 B ψ).2.2.1 n 0 0 0 (fun _ _ => 1) (((pointwise_subset_of_family_eq N A _).2.2.2.2.2.1 _ _ _ _ _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A,
    fun k _ φ x a b => let ⟨w, q⟩ := sum_is_type_fn.smooth k φ x a b; ⟨w, 1, q.1, q.2, one_ne_zero, by simp⟩⟩)⟩

theorem from_2 (ψ : A →+* K) (e : saturation_2 (gen (span_2 ψ G)) = (saturation_2 (gen G)).map (map ψ)) : (saturation_2 (gen (span_2 ψ G))).IsPrime ∧ ∀ l, X l ∉ saturation_2 (gen (span_2 ψ G)) := by
  obtain ⟨P, p, q, r⟩ := sum_is_type_fn.integral K ψ
  rw [← e] at q
  obtain rfl : P = _ := (Ideal.ext q : P = saturation_2 _).trans (pointwise_subset_of_family_eq N K _).2.1
  exact ⟨p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X K l))⟩

include gb
theorem rank_in_subset (ψ : A →+* B) (k : Type) [Field k] (φ : B →+* k) (x) (o : is_pull_family (gen (span_2 ψ G)) φ x) : (∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
    eval₂ φ x (det_update_col_def (span_2 ψ G) ι κ) ≠ 0) ∧ ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (det_update_col_def (span_2 ψ G) ι κ) = 0 :=
  let ⟨_, c⟩ := implication_chain_3 pointwise_subset_of_family_eq sum_is_type_fn ψ
  let ⟨w, _, q⟩ := c.2 k φ x o.1 o.2
  ((((gb N B J _).1 k φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2

theorem fg_implies_finite_span [CharZero K] (ge : is_denominator) (ψ : A →+* K) (e : saturation_2 (gen (span_2 ψ G)) = (saturation_2 (gen G)).map (map ψ)) (h : ∀ j, (G j).IsHomogeneous d) :
    homogeneous_effective_property n d 0 0 (span_2 ψ G) := by
  refine ⟨fun j => (h j).map _, ge N _ K J _ (fun L _ φ x o => (rank_in_subset pointwise_subset_of_family_eq gb sum_is_type_fn ψ L φ x o).1) fun ι κ l => ?_, 0, implication_chain_3 pointwise_subset_of_family_eq sum_is_type_fn ψ⟩
  obtain ⟨p, r⟩ := from_2 pointwise_subset_of_family_eq sum_is_type_fn ψ e
  obtain ⟨j, z⟩ := (pointwise_subset_of_family_eq N K _).2.2.2.2.1 _ (fun L _ φ x o => (rank_in_subset pointwise_subset_of_family_eq gb sum_is_type_fn ψ L φ x o).2 ι κ) l
  exact (p.mem_or_mem (p.mem_of_pow_mem j ((pointwise_subset_of_family_eq N K _).1 z))).resolve_left (r l) l

omit pointwise_subset_of_family_eq gb sum_is_type_fn in
theorem coeff_invert_map [IsNoetherianRing A] {I : Ideal (exponential_map_posdef N A)} (h : ∀ f, f ∈ I ↔ truncation_cone_approximation (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) :
    ∃ s : Finset (exponential_map_posdef N A), (∀ j : s, j.1.IsHomogeneous d) ∧ saturation_2 (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨s, fun j => (u j.2).2, ?_⟩
  rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (exponential_map_posdef N A)) from v]
  exact Ideal.ext fun f => (h f).symm

end ideal_saturation_main_theorems.K.matrix_determinant_diophantine_approximation
