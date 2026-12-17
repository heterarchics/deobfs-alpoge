import Proofs.lattice_height_reduction

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open MvPolynomial diophantine_approximation_height_bounds Height bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data tangent_direction_condition conductor_sum)
variable {F : Type} [Field F]

private theorem height_rename_height_degree_bounds_2 {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem aeval_rename_inr_eq_aeval {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    bounded_height_framework_2.V.ring_hom_from_pq c x (rename Sum.inr f) = aeval x f := by
  rw [bounded_height_framework_2.V.ring_hom_from_pq, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem subst_empty_rename_eq_map {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem aeval_jacobian_determinant_identity {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (det_ratio_def fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [det_ratio_def, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, subst_empty_rename_eq_map, pderiv_map,
    aeval_map_algebraMap]

private theorem rename_pderiv {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    bounded_height_framework_2.V.ring_hom_from_pq c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, aeval_rename_inr_eq_aeval]

private def make_generic_data (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : system_data σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem embedding_covers_univ {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (make_generic_data σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem existence_of_lattice_and_matrix_instance : initial_lattice_construction := by
  intro F _ _ σ _ _ r g ρ x v hρ hx ratio_le_sum_cross
  obtain ⟨house_zero_eq_zero_house_function_and_theta_polynomials, det_ratio_eq, h_matrix_identity_2, htan⟩ := ratio_le_sum_cross
  have : IsEmpty (make_generic_data σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, tangent_direction_condition (make_generic_data σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (rename_pderiv _ x l (ρ i))
  refine ⟨make_generic_data σ ρ, Empty.elim, Matrix.of fun k => v ((make_generic_data σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => coeff_bound_zero_coefficient_bound_shift g, fun i => height_rename_height_degree_bounds_2 Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (aeval_rename_inr_eq_aeval _ x (ρ i)).trans (house_zero_eq_zero_house_function_and_theta_polynomials i), ?_, ?_, h_matrix_identity_2, tangent, ?_, ?_⟩,
    rfl, by simp only [conductor_sum, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (aeval_jacobian_determinant_identity _ ρ x).trans_ne det_ratio_eq
  · refine ⟨fun i hi => absurd (embedding_covers_univ ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact embedding_covers_univ ρ l
  · intro i j
    simp only [Matrix.of_apply, h_matrix_identity_2, (make_generic_data σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (embedding_covers_univ ρ i) hi⟩

end bounded_height_framework_2.additive_point_functor
