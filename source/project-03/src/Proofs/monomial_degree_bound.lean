module
public import Proofs.bounded_height_covering

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_monomial_system
open MvPolynomial NumberField
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex ex_bounds_prime_factorization_radical_bounds_2)

section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}

def is_monomial_bounded_degree_height_bound_monomial_system_2 (f : MvPolynomial σ ℤ) (n : ℕ) : Prop := (∃ s, f = monomial s 1) ∧ f.totalDegree ≤ n
def bounded_by_m (f : MvPolynomial σ ℤ) (n : ℕ) (c : ℤ) : Prop := f.totalDegree ≤ n ∧ ∀ a, |f.coeff a| ≤ c

theorem X_is_monomial_degree_one (x : σ) : is_monomial_bounded_degree_height_bound_monomial_system_2 (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
theorem one_is_monomial_degree_zero : is_monomial_bounded_degree_height_bound_monomial_system_2 (1 : MvPolynomial σ ℤ) 0 := ⟨⟨0, by simp⟩, by simp⟩
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.mono (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (h : n ≤ n') : is_monomial_bounded_degree_height_bound_monomial_system_2 f n' := ⟨hf.1, hf.2.trans h⟩
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.mul (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (hg : is_monomial_bounded_degree_height_bound_monomial_system_2 g n') : is_monomial_bounded_degree_height_bound_monomial_system_2 (f * g) (n + n') := by
  refine ⟨?_, (totalDegree_mul _ _).trans (add_le_add hf.2 hg.2)⟩
  obtain ⟨s, rfl⟩ := hf.1
  obtain ⟨s', rfl⟩ := hg.1
  exact ⟨s + s', by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.pow (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (e : ℕ) : is_monomial_bounded_degree_height_bound_monomial_system_2 (f ^ e) (e * n) := by
  induction e with
  | zero => rw [pow_zero, zero_mul]; exact one_is_monomial_degree_zero
  | succ e ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hf
theorem is_monomial_bounded_degree_finset_prod {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, is_monomial_bounded_degree_height_bound_monomial_system_2 (F i) n) :
    is_monomial_bounded_degree_height_bound_monomial_system_2 (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact one_is_monomial_degree_zero
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem is_monomial_bounded_degree_height_bound_monomial_system_2.mollified_bound (hf : is_monomial_bounded_degree_height_bound_monomial_system_2 f n) (h : n ≤ n') : bounded_by_m f n' 1 := by
  classical
  refine ⟨hf.2.trans h, fun a => ?_⟩
  obtain ⟨s, rfl⟩ := hf.1
  rw [coeff_monomial]
  split_ifs <;> simp
theorem bounded_by_m.sub_2 (hf : bounded_by_m f n c) (hg : bounded_by_m g n c') : bounded_by_m (f - g) n (c + c') := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hf.1 hg.1), fun a => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (abs_sub _ _).trans (add_le_add (hf.2 a) (hg.2 a))
theorem bounded_by_m.mono (hf : bounded_by_m f n c) (h : c ≤ c') : bounded_by_m f n c' := ⟨hf.1, fun a => (hf.2 a).trans h⟩
end Poly

theorem is_monomial_bounded_degree_height_bound_monomial_system_3 {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : is_monomial_bounded_degree_height_bound_monomial_system_2 (power_2 r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := is_monomial_bounded_degree_finset_prod (n := r ^ 2) Finset.univ (F := fun j => (X (finite_index_full_lattice.u v j) : MvPolynomial (finite_index_full_lattice r) ℤ) ^ ex r j)
    fun j _ => ((X_is_monomial_degree_one _).pow _).mono (by rw [mul_one]; exact (ex_bounds_prime_factorization_radical_bounds_2 hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem is_monomial_bounded_degree_height_bound_monomial_system_4 {r : ℕ} (hr : 1 ≤ r) : is_monomial_bounded_degree_height_bound_monomial_system_2 (power_param r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := is_monomial_bounded_degree_finset_prod (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (finite_index_full_lattice.u v j) : MvPolynomial (finite_index_full_lattice r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := is_monomial_bounded_degree_finset_prod (n := r ^ 2) Finset.univ
        (F := fun j => (X (finite_index_full_lattice.u v j) : MvPolynomial (finite_index_full_lattice r) ℤ) ^ (ex r j - 1))
        fun j _ => ((X_is_monomial_degree_one _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (ex_bounds_prime_factorization_radical_bounds_2 hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem rel_is_bounded_coeff {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : bounded_by_m (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have power_2 := fun v => hP ▸ is_monomial_bounded_degree_height_bound_monomial_system_3 hr1 v
  have value_group_of_poly := hP ▸ is_monomial_bounded_degree_height_bound_monomial_system_4 hr1
  have x := fun y : finite_index_full_lattice r => X_is_monomial_degree_one y
  have weighted_assignment_eval := fun y : finite_index_full_lattice r => (x y).mollified_bound (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((weighted_assignment_eval finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J).sub_2 (((power_2 0).mul ((power_2 2).mul (x (finite_index_full_lattice.q 1)))).mollified_bound (by omega))).sub_2
      (((power_2 0).mul ((((x finite_index_full_lattice.index_one_index_type_convenience).pow r).mul (power_2 1)).mul (x (finite_index_full_lattice.q 2)))).mollified_bound (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (weighted_assignment_eval finite_index_full_lattice.index_three).sub_2 ((((power_2 1).mul ((power_2 2).mul (x (finite_index_full_lattice.q 0)))).mollified_bound (n' := 6 * r ^ 4) (by omega)).sub_2
      (((power_2 1).mul ((((x finite_index_full_lattice.index_zero_index_type_convenience).pow r).mul (power_2 0)).mul (x (finite_index_full_lattice.q 2)))).mollified_bound (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((weighted_assignment_eval finite_index_full_lattice.a).sub_2 ((((x finite_index_full_lattice.index_zero_index_type_convenience).pow r).mul (x finite_index_full_lattice.opaque_zero_le_t_minus_invR_times_J)).mollified_bound (by omega))).mono (by norm_num)
  · exact ((weighted_assignment_eval finite_index_full_lattice.b).sub_2 ((((x finite_index_full_lattice.index_one_index_type_convenience).pow r).mul (x finite_index_full_lattice.index_three)).mollified_bound (by omega))).mono (by norm_num)
  · have := ((weighted_assignment_eval finite_index_full_lattice.c).sub_2 (weighted_assignment_eval finite_index_full_lattice.a)).sub_2 (weighted_assignment_eval finite_index_full_lattice.b)
    rw [sub_sub] at this
    exact this
  · have := ((weighted_assignment_eval finite_index_full_lattice.m).sub_2 (((x finite_index_full_lattice.s).mul (x finite_index_full_lattice.b)).mollified_bound (by omega))).sub_2 (((x finite_index_full_lattice.t).mul (x finite_index_full_lattice.a)).mollified_bound (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((weighted_assignment_eval finite_index_full_lattice.constant_1).sub_2 (value_group_of_poly.mollified_bound (by omega))).mono (by norm_num)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem height_nonneg_height_bounds_and_polynomial_evaluation (x : 𝓞 F) : 0 ≤ log_house x := Real.log_nonneg (le_max_left _ _)
theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)
theorem unit_lower_bound (F : Type) [Field F] [NumberField F] : 1 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem log_height_mul_le_add_gaussian_theta_transformations_3 (x y : ℤ) : negation_vector (x * y) ≤ negation_vector x + negation_vector y := by
  unfold negation_vector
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

theorem norm_bounded_by_height_number_field_approximation_and_witt_vectors (x : 𝓞 F) : negation_vector (Algebra.norm ℤ x) ≤ Module.finrank ℚ F * log_house x := by
  unfold negation_vector log_house
  rw [← Real.log_pow]
  refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ (le_max_left _ _)) ((norm_bounded_by_house_pow_dim x).trans ?_))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _

theorem height_of_small_integer_le_two {c : ℤ} (hc : |c| ≤ 3) : log_house (c : 𝓞 F) ≤ 2 := by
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
