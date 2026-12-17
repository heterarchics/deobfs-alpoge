module
public import Proofs.bounded_height_covering

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_maps_to_ball)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def minimal_lie_subalgebra_condition (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def shift_le_out (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem X_is_monomial_degree_one (x : σ) : minimal_lie_subalgebra_condition (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem one_is_monomial_degree_zero : minimal_lie_subalgebra_condition (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem minimal_lie_subalgebra_condition.mono (hf : minimal_lie_subalgebra_condition f n) (h : n ≤ n') : minimal_lie_subalgebra_condition f n' := ⟨hf.1, hf.2.trans h⟩
theorem minimal_lie_subalgebra_condition.mul (hf : minimal_lie_subalgebra_condition f n) (hg : minimal_lie_subalgebra_condition g n') : minimal_lie_subalgebra_condition (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem minimal_lie_subalgebra_condition.pow (hf : minimal_lie_subalgebra_condition f n) (e : ℕ) : minimal_lie_subalgebra_condition (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact one_is_monomial_degree_zero
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem is_monomial_bounded_degree_finset_prod {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, minimal_lie_subalgebra_condition (F i) n) :
    minimal_lie_subalgebra_condition (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact one_is_monomial_degree_zero
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem minimal_lie_subalgebra_condition.extract_witness_from_existential_bounded_field_degree_framework (hf : minimal_lie_subalgebra_condition f n) (h : n ≤ n') : shift_le_out f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem shift_le_out.sub_2 (hf : shift_le_out f n c) (hg : shift_le_out g n c') : shift_le_out (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem shift_le_out.mono (hf : shift_le_out f n c) (h : c ≤ c') : shift_le_out f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem is_monomial_bounded_degree_height_bound_monomial_system_3 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : minimal_lie_subalgebra_condition (nat_poly_bound_growth_bound_predicates r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := is_monomial_bounded_degree_finset_prod (n := r ^ 2) Finset.univ (F := fun j => (X (lie_algebra_basis_structure.u v j) : MvPolynomial (lie_algebra_basis_structure r) ℤ) ^ ex r j)
    fun j _ => ((X_is_monomial_degree_one _).pow _).mono (by rw [mul_one]; exact (ex_maps_to_ball hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem is_monomial_bounded_degree_height_bound_monomial_system_4 {r : ℕ} (hr : 1 ≤ r) : minimal_lie_subalgebra_condition (power_param r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := is_monomial_bounded_degree_finset_prod (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (lie_algebra_basis_structure.u v j) : MvPolynomial (lie_algebra_basis_structure r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := is_monomial_bounded_degree_finset_prod (n := r ^ 2) Finset.univ
        (F := fun j => (X (lie_algebra_basis_structure.u v j) : MvPolynomial (lie_algebra_basis_structure r) ℤ) ^ (ex r j - 1))
        fun j _ => ((X_is_monomial_degree_one _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (ex_maps_to_ball hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem rel_is_bounded_coeff {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : shift_le_out (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have nat_poly_bound_growth_bound_predicates := fun v => hP ▸ is_monomial_bounded_degree_height_bound_monomial_system_3 hr1 v
  have combined_gauge_map := hP ▸ is_monomial_bounded_degree_height_bound_monomial_system_4 hr1
  have x := fun y : lie_algebra_basis_structure r => X_is_monomial_degree_one y
  have weighted_assignment_eval := fun y : lie_algebra_basis_structure r => (x y).extract_witness_from_existential_bounded_field_degree_framework (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((weighted_assignment_eval lie_algebra_basis_structure.coefficient_zero_on_inr).sub_2 (((nat_poly_bound_growth_bound_predicates 0).mul ((nat_poly_bound_growth_bound_predicates 2).mul (x (lie_algebra_basis_structure.q 1)))).extract_witness_from_existential_bounded_field_degree_framework (by omega))).sub_2
      (((nat_poly_bound_growth_bound_predicates 0).mul ((((x lie_algebra_basis_structure.restrict_last_coords).pow r).mul (nat_poly_bound_growth_bound_predicates 1)).mul (x (lie_algebra_basis_structure.q 2)))).extract_witness_from_existential_bounded_field_degree_framework (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (weighted_assignment_eval lie_algebra_basis_structure.index_three).sub_2 ((((nat_poly_bound_growth_bound_predicates 1).mul ((nat_poly_bound_growth_bound_predicates 2).mul (x (lie_algebra_basis_structure.q 0)))).extract_witness_from_existential_bounded_field_degree_framework (n' := 6 * r ^ 4) (by omega)).sub_2
      (((nat_poly_bound_growth_bound_predicates 1).mul ((((x lie_algebra_basis_structure.property_z_monotone_in_R).pow r).mul (nat_poly_bound_growth_bound_predicates 0)).mul (x (lie_algebra_basis_structure.q 2)))).extract_witness_from_existential_bounded_field_degree_framework (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((weighted_assignment_eval lie_algebra_basis_structure.a).sub_2 ((((x lie_algebra_basis_structure.property_z_monotone_in_R).pow r).mul (x lie_algebra_basis_structure.coefficient_zero_on_inr)).extract_witness_from_existential_bounded_field_degree_framework (by omega))).mono (by norm_num)
  · exact ((weighted_assignment_eval lie_algebra_basis_structure.b).sub_2 ((((x lie_algebra_basis_structure.restrict_last_coords).pow r).mul (x lie_algebra_basis_structure.index_three)).extract_witness_from_existential_bounded_field_degree_framework (by omega))).mono (by norm_num)
  · have := ((weighted_assignment_eval lie_algebra_basis_structure.c).sub_2 (weighted_assignment_eval lie_algebra_basis_structure.a)).sub_2 (weighted_assignment_eval lie_algebra_basis_structure.b)
    rw [sub_sub] at this
    exact this
  · have := ((weighted_assignment_eval lie_algebra_basis_structure.m).sub_2 (((x lie_algebra_basis_structure.s).mul (x lie_algebra_basis_structure.b)).extract_witness_from_existential_bounded_field_degree_framework (by omega))).sub_2 (((x lie_algebra_basis_structure.t).mul (x lie_algebra_basis_structure.a)).extract_witness_from_existential_bounded_field_degree_framework (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((weighted_assignment_eval lie_algebra_basis_structure.min_gap_nnreal).sub_2 (combined_gauge_map.extract_witness_from_existential_bounded_field_degree_framework (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem integral_height_nonneg (x : 𝓞 F) : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ one_le_pow_2 x := Real.log_nonneg (le_max_left _ _)
theorem discriminant_lower_bound_witt_vector_monotonicity (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem p_adic_mul_le_add (x y : ℤ) : one_le_pow_2 (x * y) ≤ one_le_pow_2 x + one_le_pow_2 y := by
  unfold one_le_pow_2
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem norm_bounded_by_house_pow_dim (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom

theorem norm_le_finrank_mul_height (x : 𝓞 F) : one_le_pow_2 (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * log_house x := by
  unfold one_le_pow_2 log_house
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((norm_bounded_by_house_pow_dim x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem logHeight_eq_sum_embeddings {c : ℤ} (hc : |c| ≤ 3) : log_house (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold log_house
  linarith
end Field

end bounded_height_framework.height_bound_monomial_system
