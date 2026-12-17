module
public import Proofs.bounded_height_representations
public import Proofs.linear_system_size_bound
public import Proofs.integral_span_reduced_basis

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {α : Type} [Fintype α]
  {e : α → K} {m : ℕ} {G : ℕ → ℕ} {i b : ℕ}

private theorem linear_independent_coefficient_uniqueness {L V : Type} [Field L] [AddCommGroup V] [Module L V] {M : ℕ} {β : Fin M → V}
    (hβ : LinearIndependent L β) {y z : Fin M → L}
    (h : ∑ j, y j • β j = ∑ j, z j • β j) : y = z := by
  have := Fintype.linearIndependent_iff.mp hβ (y - z) (by simp [sub_smul, Finset.sum_sub_distrib, h])
  exact funext fun j => sub_eq_zero.mp (this j)

private theorem bounded_representation_via_basis (hG : good_function_structure_probabilistic_independence_bounds G) (hα : Nat.card α ≤ G^[i] b) (hm : m ≤ G^[i] b) {M : ℕ}
    {β : Fin M → K} {T : (Fin m → α) → Fin M → F} (hT : ∀ τ j, ht (T τ j) ≤ J)
    (h_one_le_t_pow : ∀ τ, ∏ l, e (τ l) = ∑ j, T τ j • β j) {w : K} (hw : bounded_height_representations F J e m (G^[i] b) w) :
    ∃ y : Fin M → F, (∀ j, (make_size_from_height_scaled F J).size (y j) ≤ G^[i + 3] b) ∧ w = ∑ j, y j • β j := by
  obtain ⟨c, hc, rfl⟩ := hw
  refine ⟨fun j => ∑ τ, c τ * T τ j, fun j => ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (Fin m → α)).card ≤ G^[i + 2] b :=
      hG.up (hG.fintype_card_le_iterated_growth (hG.pi_finite_card_le_iterated_growth (hG.fin_card_le_iterated_growth hm) hα)) (by omega)
    refine (make_size_from_height_scaled F J).norm_finset_sum_le_padic_norm_bounds_and_embeddings hG hcard fun τ _ => (make_size_from_height_scaled F J).dual_scalar_mul_le hG (hG.up (hc τ) (by omega)) ?_
    have analytic_approx : (make_size_from_height_scaled F J).size (T τ j) ≤ 1 :=
      size_from_height_scaled_le_iff.mpr (by rw [Nat.cast_one, one_mul]; exact (hT τ j).trans (le_max_right 1 J))
    exact analytic_approx.trans hG.lam_ge_1
  · simp only [h_one_le_t_pow, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm

theorem bounded_generation_property.bounded_span_coefficients (hG : good_function_structure_probabilistic_independence_bounds G) (he : bounded_generation_property F m e J) (hα : Nat.card α ≤ G^[i] b)
    (hm : m ≤ G^[i] b) {ι : Type*} [Fintype ι] (hι : Nat.card ι ≤ G^[i] b) {u : ι → K} {w : K}
    (hu : ∀ a, bounded_height_representations F J e m (G^[i] b) (u a)) (hw : bounded_height_representations F J e m (G^[i] b) w)
    (h : w ∈ Submodule.span F (Set.range u)) :
    ∃ c : ι → F, (∀ a, (make_size_from_height_scaled F J).size (c a) ≤ G^[i + 10] b) ∧ w = ∑ a, c a • u a := by
  classical
  obtain ⟨M, β, hβ, hT⟩ := he
  choose T h_t_upper_bound h_one_le_t_pow using hT
  choose y hy second_component_2 using fun a => bounded_representation_via_basis hG hα hm h_t_upper_bound h_one_le_t_pow (hu a)
  obtain ⟨z, hz, hzeq⟩ := bounded_representation_via_basis hG hα hm h_t_upper_bound h_one_le_t_pow hw
  set A : Matrix (Fin M) ι F := Matrix.of fun j a => y a j
  have lex_value_group : ∀ d : ι → F, ∑ a, d a • u a = ∑ j, (A.mulVec d) j • β j := by
    intro d
    simp only [second_component_2, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul, A, Matrix.of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have h_mul_vec_exists : ∃ c, A.mulVec c = z := ⟨d, linear_independent_coefficient_uniqueness hβ (by rw [← lex_value_group d, hd, hzeq])⟩
  obtain ⟨c, hc, hermitian_matrix_eq⟩ := linear_system_existence_of_bounded_solution hG (i := i + 3) (A := A)
    (hG.up hι (by omega)) (fun k l => hy l k) hz h_mul_vec_exists
  refine ⟨c, fun a => hG.up (hc a) (by omega), ?_⟩
  rw [lex_value_group, hermitian_matrix_eq, ← hzeq]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
