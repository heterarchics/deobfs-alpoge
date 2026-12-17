import Proofs.height_bound_conjectures
import Proofs.homogenize_height_bounds

noncomputable section
namespace bounded_height_framework_2.additive_point_functor.polynomial_height_and_nat_abs_sum
open diophantine_approximation_height_bounds NumberField Height MvPolynomial bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.V.bounded_height_number_field_conditions (homogenize_mvpolynomial homogenize_is_homogeneous_height_bounds_valuations homogenize_eval_recovers_original
  mul_height_bound_by_coeff_sum)
open Fintype (card)

section section_main_3

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem coeff_sum_subtriangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum (P - Q) (support_sub σ P Q),
    nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum P Finset.subset_union_left, nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem nat_abs_coeff_sum_le_add {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum (P + Q) support_add,
    nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum P Finset.subset_union_left, nat_abs_sum_over_support_subset_polynomial_height_and_nat_abs_sum Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem mv_poly_finset_sum_coeff_bound {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_coeff_sum_le_add _ _).trans (Nat.add_le_add_left ih _)

theorem nat_abs_sum_mul_X_eq {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem height_rename_height_degree_bounds_2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem height_mul_X_sub {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions g P)
    (hQ : bounded_height_number_field_conditions g Q) (i : σ) : bounded_height_number_field_conditions (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (coeff_sum_subtriangle _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [nat_abs_sum_mul_X_eq, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem coeff_sum_bound_2_pow_height {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : bounded_height_number_field_conditions g P) :
    ∑ s ∈ (homogenize_mvpolynomial g P).support, |((homogenize_mvpolynomial g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have log_height_bound_2 : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have logHeight_nat_bound : ∑ s ∈ (homogenize_mvpolynomial g P).support, ((homogenize_mvpolynomial g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (mv_poly_finset_sum_coeff_bound _ _).trans ?_
    simp only [log_height_bound_2]
    exact hP.2
  calc ∑ s ∈ (homogenize_mvpolynomial g P).support, |((homogenize_mvpolynomial g P).coeff s : ℝ)|
      = ((∑ s ∈ (homogenize_mvpolynomial g P).support, ((homogenize_mvpolynomial g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast logHeight_nat_bound

end section_main_3

section Quotients

variable {σ ν κ F : Type} [Field F]

def sum_map_id_inl : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem sum_map_id_inl_injective : Function.Injective (sum_map_id_inl : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def embedding_difference_extension {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem sum_elim_extend_comp_retract {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    embedding_difference_extension x u ∘ sum_map_id_inl = x :=
  funext fun l => by cases l <;> rfl

theorem aeval_rename_sum_elim (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (embedding_difference_extension x u) (rename sum_map_id_inl P) = aeval x P := by
  rw [aeval_rename, sum_elim_extend_comp_retract]

theorem pderiv_aeval_rename_sum_elim (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (embedding_difference_extension x u) (pderiv (sum_map_id_inl l) (rename sum_map_id_inl P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename sum_map_id_inl_injective, aeval_rename_sum_elim]

theorem pderiv_inr_inr_rename_zero (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (sum_map_id_inl : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [sum_map_id_inl] at hl

theorem derivative_sum_under_rename [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, embedding_difference_extension v v' l * aeval (embedding_difference_extension x u) (pderiv l (rename sum_map_id_inl P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, pderiv_inr_inr_rename_zero, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (pderiv_aeval_rename_sum_elim x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (pderiv_aeval_rename_sum_elim x u (.inr j) P))

def eliminate_kappa_vars (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename sum_map_id_inl (ρ i))
    fun k => rename sum_map_id_inl (q k) * X (.inr (.inr k)) - rename sum_map_id_inl (p k)

theorem elimination_preserves_jacobian_condition [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : trivial_square_zero_spec ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    trivial_square_zero_spec (eliminate_kappa_vars ρ p q) (embedding_difference_extension x u) fun s => embedding_difference_extension (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (aeval_rename_sum_elim x u _).trans (hT.1 i)
    · simp only [eliminate_kappa_vars, Sum.elim_inr, map_sub, map_mul, aeval_rename_sum_elim, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (embedding_difference_extension x u) (pderiv (.inr j) (eliminate_kappa_vars ρ p q i))
    have hd_one_one : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact pderiv_aeval_rename_sum_elim x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, eliminate_kappa_vars, pderiv_inr_inr_rename_zero]
    have blocks_eq : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, eliminate_kappa_vars, pderiv_inr_inr_rename_zero, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [aeval_rename_sum_elim]
    rw [← Matrix.fromBlocks_toBlocks M, hd_one_one, h12, blocks_eq, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (derivative_sum_under_rename x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (embedding_difference_extension x u) (pderiv l (eliminate_kappa_vars ρ p q (.inr k))) =
          aeval (embedding_difference_extension x u) (pderiv l (rename sum_map_id_inl (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (embedding_difference_extension x u) (pderiv l (rename sum_map_id_inl (p k))) := by
        intro l
        simp only [eliminate_kappa_vars, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (embedding_difference_extension x u)), map_zero,
          mul_ite, mul_one, mul_zero, aeval_rename_sum_elim, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [embedding_difference_extension, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        derivative_sum_under_rename]
      simp only [embedding_difference_extension, Sum.elim_inr]
      linear_combination h

end Quotients

end bounded_height_framework_2.additive_point_functor.polynomial_height_and_nat_abs_sum
