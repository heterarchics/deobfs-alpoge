import Proofs.nonvanishing_index_types
import Proofs.polynomial_l1_norm_height

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3

theorem rename_invariant_lifted_polynomial_coefficient_bounds {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mv_polynomial_coefficient_sum_abs (rename f P) = mv_polynomial_coefficient_sum_abs P := by
  classical
  unfold mv_polynomial_coefficient_sum_abs
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem sub_triangular {σ : Type} (P Q : MvPolynomial σ ℤ) : mv_polynomial_coefficient_sum_abs (P - Q) ≤ mv_polynomial_coefficient_sum_abs P + mv_polynomial_coefficient_sum_abs Q := by
  rw [sub_eq_add_neg]
  exact (mv_polynomial_l1_norm_add_le _ _).trans (by rw [mv_polynomial_l1_norm_neg])

theorem X_s {σ : Type} (n : σ) : choice_admissibility 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, mv_polynomial_l1_norm_monomial]
  norm_num

theorem coeff_bound_var_minus_const {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : choice_admissibility 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (sub_triangular _ _).trans ?_⟩
  rw [X, C_apply, mv_polynomial_l1_norm_monomial, mv_polynomial_l1_norm_monomial]
  norm_num
  omega

theorem height_aeval {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, choice_admissibility 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_conditions b P) :
    (aeval Φ P).totalDegree ≤ b ∧ mv_polynomial_coefficient_sum_abs (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aeval_monomial_degree_and_norm_bound Φ hΦ m _).1.trans (hm m hm'))
  · refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, mv_polynomial_coefficient_sum_abs (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aeval_monomial_degree_and_norm_bound Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : system_data (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem chart_map_coeff_bound (l : Fin d) : choice_admissibility 2 1 (coeff_in_W_of_sum_mem 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [substitution_poly_at_embedding]
    exact X_s _
  · rw [substitution_poly_non_image 𝓛 a ξ ⟨l, h⟩, new_var_X]
    exact coeff_bound_var_minus_const _ (shift_natAbs_le_one_lifted_polynomial_coefficient_bounds a l)

theorem sum_elim_coeff_bound (m : 𝓛.γ ⊕ Fin d) :
    choice_admissibility 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coeff_in_W_of_sum_mem 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ represents 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact X_s _
  · have h := chart_map_coeff_bound 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, rename_invariant_lifted_polynomial_coefficient_bounds Sum.inr_injective]; exact h.2⟩

theorem lift_degree_and_coeff_bound_lifted_polynomial_coefficient_bounds {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : bounded_height_number_field_conditions b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ mv_polynomial_coefficient_sum_abs (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  height_aeval _ (sum_elim_coeff_bound 𝓛 a ξ) hP

theorem height_rename_height_degree_bounds_2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : bounded_height_number_field_conditions b P) : bounded_height_number_field_conditions b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (rename_invariant_lifted_polynomial_coefficient_bounds hf P).trans_le hP.2⟩

theorem lift_relations_satisfy {g e : ℕ} (hg : 𝓛.size_bound_class g) (h_surjective_family : e ≤ g) (hξ : ∀ i, bounded_height_number_field_conditions e (ξ i)) (δ : diophantine_approximation_bounds 𝓛 a ξ) :
    bounded_height_number_field_conditions (2 * g + 1) (rho_def 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := lift_degree_and_coeff_bound_lifted_polynomial_coefficient_bounds 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [rho_def, new_var_X, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (sub_triangular _ _).trans ?_⟩
    rw [X, mv_polynomial_l1_norm_monomial, max_coeff_one_polynomial_l1_norm_height]
    omega
  · have h := lift_degree_and_coeff_bound_lifted_polynomial_coefficient_bounds 𝓛 a ξ (height_rename_height_degree_bounds_2 Sum.inr_injective (hξ z.1))
    rw [rho_def, new_var_X, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (sub_triangular _ _).trans ?_⟩
    rw [X, mv_polynomial_l1_norm_monomial]
    have := (h.2.trans (h2 e h_surjective_family))
    simp only [Int.natAbs_one]
    omega

theorem degree_bound_lifted_polynomial_coefficient_bounds_3 {g e : ℕ} (hg : 𝓛.size_bound_class g) (h_surjective_family : e ≤ g) (hξ : ∀ i, bounded_height_number_field_conditions e (ξ i)) :
    (new_structure_instance 𝓛 a ξ).size_bound_class (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [new_structure_instance], by simp [new_structure_instance]⟩,
    fun j => lift_relations_satisfy 𝓛 a ξ hg h_surjective_family hξ (encard_le_fintype_cover 𝓛 a ξ j)⟩

theorem chart_map_represented_by_polynomial {e : ℕ} (he : 0 < e) (hξ : ∀ i, bounded_height_number_field_conditions e (ξ i)) (l : represents 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, bounded_height_number_field_conditions e P ∧ evaluation_2 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [evaluation_2]⟩
    have := (X_s (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [evaluation_2, Sum.elim_inr]
    rcases encard_le_fintype_cover 𝓛 a ξ j with u | _ | z
    · have hs := coeff_bound_var_minus_const u.1 (t := -shift a u.1) (by simpa using shift_natAbs_le_one_lifted_polynomial_coefficient_bounds a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [evaluation_map_lifted_polynomial_coefficient_bounds]
    · exact ⟨1, ⟨by simp, by rw [← mv_polynomial_coefficient_sum_abs, max_coeff_one_polynomial_l1_norm_height]; exact Nat.one_le_two_pow⟩, by simp [evaluation_map_lifted_polynomial_coefficient_bounds]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end bounded_height_framework_2.field_jacobian_criterion_main.lifted_polynomial_coefficient_bounds
