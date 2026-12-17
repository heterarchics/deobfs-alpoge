import Proofs.quadratic_form_vanishing
import Proofs.sym2_bilinear_summability
import Proofs.theta_series_quadratic_forms_2

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K bounded_height_framework.gaussian_theta_transformations MvPolynomial multivariable_power_series_bounds

variable {g M : ℕ}

private theorem has_sum_reindex_by_finite_partition {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D → Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) : HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v boolean_component_weight => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v boolean_component_weight) f]
  refine hasSum_sum_of_ne_finset_zero fun v boolean_component_weight => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem ex_modular_identity (hM : M ≠ 0) (N : ℤ) :
    ex (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = ex (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [ex, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _), ← complex_exp_two_mul_integer (N / (M : ℤ) ^ 2), ex, ex,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem coordinate_degree_bound (v : Fin g → ℤ) (i : Fin g) : |v i| ≤ (sym2_nat_abs_sq v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (sym2_nat_abs_sq v).degree := Finsupp.le_degree s(i, i) (sym2_nat_abs_sq v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem auxiliary_height_bound_matrix_quadratic_forms_2 (hM : M ≠ 0) (b : derivation_rank_kernel_structure g M) : mv_power_series_has_sum_on_set {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
    (multivariate_power_series_matrix_quadratic_forms M (ex (2 / M ^ 2)) b) fun ξ => theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun x => ex (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * prod_units_pow (sym2_nat_abs_sq x) ξ else 0
  have boolean_component_weight : ∀ l i, (M : ℂ) * prepend_relation (scaled_base_point b) l i = v l i := fun l i => by
    simp only [prepend_relation, scaled_base_point, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have log_height_bound_2 : ∀ l, bilinear_form_evaluation_matrix_quadratic_forms b * term (scaled_symmetric_matrix M ξ) (scaled_base_point b) l = F (v l) := fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [ex_modular_identity hM, term, bilinear_form_identity_matrix_quadratic_forms (boolean_component_weight l), complex_exp_add_complex_exponential_fundamentals, mul_left_comm, mul_comm, bilinear_form_evaluation_matrix_quadratic_forms,
      ← complex_exp_add_complex_exponential_fundamentals]
    congr 2
    simp only [dotProduct, embed_real_to_complex_complex_exponential_fundamentals, scaled_base_point, v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ) b) := by
    have h := (summable_linear_times_theta hξ.2 (scaled_base_point b) none).of_norm.hasSum.mul_left (bilinear_form_evaluation_matrix_quadratic_forms b)
    rw [twisted_eval_symmetric_case hξ.1, ← theta_at_none_equals_base hξ.1]
    simpa only [Option.elim_none, one_mul, basis_map_eq_lifted, Function.comp_def, ← log_height_bound_2] using h
  have h2 : HasSum F (theta_series_zero_linear_term M (scaled_symmetric_matrix M ξ) b) := (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have exp_nilpotent_intertiner : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ}, (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      sym2_nat_abs_sq x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := has_sum_reindex_by_finite_partition h2 sym2_nat_abs_sq (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => exp_nilpotent_intertiner (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (coordinate_degree_bound x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, multivariate_power_series_matrix_quadratic_forms, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, exp_nilpotent_intertiner he]

end matrix_quadratic_forms
