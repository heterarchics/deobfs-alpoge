import Mathlib
import Proofs.fin_prefix_degree_bounds
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.E

namespace transcendence_and_valuation_bounds

open MvPolynomial elliptic_torsion_conjecture.G

noncomputable def finsupp_of_fin_function (z N : ℕ) (α : Fin z → Fin (N + 1)) : Fin 10 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0)

theorem to_finsupp_apply (z N : ℕ) (α : Fin z → Fin (N + 1)) (i : Fin 10) :
    finsupp_of_fin_function z N α i = if h : i.val < z then (α ⟨i.val, h⟩ : ℕ) else 0 := by
  simp [finsupp_of_fin_function]

theorem coeff_map_injective (z N : ℕ) (hz : z ≤ 10) : Function.Injective (finsupp_of_fin_function z N) := by
  intro α α' h
  funext i
  have := DFunLike.congr_fun h ⟨i.val, by omega⟩
  rw [to_finsupp_apply, to_finsupp_apply] at this
  simp only [i.2, dite_true] at this
  exact Fin.ext this

theorem finsupp_sum_bounded (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    ((finsupp_of_fin_function z N α).sum fun _ e => e) ≤ 10 * N := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i : Fin 10, finsupp_of_fin_function z N α i ≤ ∑ _i : Fin 10, N := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [to_finsupp_apply]
        split_ifs with h
        · exact Nat.lt_succ_iff.mp (α ⟨i.val, h⟩).2
        · exact Nat.zero_le _
    _ = 10 * N := by simp

theorem finsupp_support_subset (z N : ℕ) (α : Fin z → Fin (N + 1)) :
    (finsupp_of_fin_function z N α).support ⊆ fin_lt_prefix_10 z := by
  intro i hi
  rw [Finsupp.mem_support_iff, to_finsupp_apply] at hi
  simp only [fin_lt_prefix_10, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  exact hi (dif_neg h)

theorem mvpoly_height_power_bound {σ : Type} (f : MvPolynomial σ ℤ) (β n : ℕ) (hf : mv_polynomial_l1_norm_height_bounds_and_derivations f ≤ 2 ^ β) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (f ^ n) ≤ 2 ^ (β * n) :=
  le_trans (elliptic_curve_lattice_period.nat_abs_sum_pow_le_polynomial_coefficient_nat_abs_sum f n)
    (le_trans (Nat.pow_le_pow_left hf n) (by rw [← pow_mul]))

theorem delta_sq_le_height_bound (δ : ℕ) (hδ : 1024 ≤ δ) : δ ^ 2 ≤ height_bound_definition δ := by
  unfold height_bound_definition t_pow_r_eq
  have h1 : δ ^ 2 ≤ δ ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc δ ^ 2 ≤ δ ^ 10 := h1
    _ ≤ 11 ^ 10 * δ ^ 10 := Nat.le_mul_of_pos_left _ (by positivity)

theorem eleven_times_product_bound (δ γ : ℕ) (hδ : 1024 ≤ δ) : 11 * (height_bound_definition δ * γ) ≤ δ ^ 14 * γ := by
  unfold height_bound_definition t_pow_r_eq
  have h4 : 11 ^ 11 ≤ δ ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
  have : 11 * (11 ^ 10 * δ ^ 10 * γ) = 11 ^ 11 * δ ^ 10 * γ := by ring
  rw [this, show δ ^ 14 = δ ^ 4 * δ ^ 10 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)

theorem combined_polynomial_inequality (z δ γ P : ℕ) (hz : z ≤ 10) (hP : P ≤ δ ^ 10) :
    1 * P * (11 * (height_bound_definition δ * γ) + 0 * 1 + 1) ^ z < (height_bound_definition δ * γ + 1) ^ z * (height_bound_definition δ + 1) := by
  have h1 : (11 * (height_bound_definition δ * γ) + 0 * 1 + 1) ^ z ≤ 11 ^ 10 * (height_bound_definition δ * γ + 1) ^ z := by
    calc (11 * (height_bound_definition δ * γ) + 0 * 1 + 1) ^ z ≤ (11 * (height_bound_definition δ * γ + 1)) ^ z :=
          Nat.pow_le_pow_left (by omega) z
      _ = 11 ^ z * (height_bound_definition δ * γ + 1) ^ z := mul_pow _ _ _
      _ ≤ 11 ^ 10 * (height_bound_definition δ * γ + 1) ^ z :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hz)
  have hk : height_bound_definition δ = 11 ^ 10 * δ ^ 10 := by unfold height_bound_definition t_pow_r_eq; rfl
  have hpos : 0 < (height_bound_definition δ * γ + 1) ^ z := by positivity
  calc 1 * P * (11 * (height_bound_definition δ * γ) + 0 * 1 + 1) ^ z
        ≤ δ ^ 10 * (11 ^ 10 * (height_bound_definition δ * γ + 1) ^ z) := by
          rw [one_mul]; exact Nat.mul_le_mul hP h1
    _ = height_bound_definition δ * (height_bound_definition δ * γ + 1) ^ z := by rw [hk]; ring
    _ < (height_bound_definition δ * γ + 1) ^ z * (height_bound_definition δ + 1) := by nlinarith

end transcendence_and_valuation_bounds

open MvPolynomial elliptic_torsion_conjecture.G transcendence_and_valuation_bounds in
theorem integer_linear_dependence_implies_polynomial_decomposition (h4 : integer_linear_dependence) : polynomial_decomposition_existence_field_extension_existence_3 := by
  classical
  intro z δ γ β m u v hz hδ hγ hβ distance_triangle_ineq hdu h_forall_k_j norm_sq_eq_4 norm_sq_le_bound
  set k := height_bound_definition δ with hk
  let I := (Fin z → Fin (k * γ + 1)) × Fin (k + 1)
  let Ψ : I → MvPolynomial (Fin 10) ℤ := fun ι =>
    monomial (finsupp_of_fin_function z (k * γ) ι.1) (1 : ℤ) * u ^ (k - ι.2.val) * v ^ ι.2.val
  have total_coeff_degree : ∀ ι, (Ψ ι).totalDegree ≤ 11 * (k * γ) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc (Ψ ι).totalDegree ≤ (monomial (finsupp_of_fin_function z (k * γ) ι.1) (1 : ℤ)).totalDegree +
          (k - ι.2.val) * u.totalDegree + ι.2.val * v.totalDegree := by
          refine le_trans (totalDegree_mul _ _) (add_le_add (le_trans (totalDegree_mul _ _)
            (add_le_add le_rfl (totalDegree_pow _ _))) (totalDegree_pow _ _))
      _ ≤ 10 * (k * γ) + (k - ι.2.val) * γ + ι.2.val * γ := by
          gcongr
          exact le_trans (totalDegree_monomial_le _ _) (finsupp_sum_bounded _ _ _)
      _ = 10 * (k * γ) + (k - ι.2.val + ι.2.val) * γ := by ring
      _ = 11 * (k * γ) := by rw [Nat.sub_add_cancel hi]; ring
  have hnorm : ∀ ι, mv_polynomial_l1_norm_height_bounds_and_derivations (Ψ ι) ≤ 2 ^ (β * k) := by
    intro ι
    have hi := Nat.lt_succ_iff.mp ι.2.2
    calc mv_polynomial_l1_norm_height_bounds_and_derivations (Ψ ι) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations (monomial (finsupp_of_fin_function z (k * γ) ι.1) (1 : ℤ)) *
          mv_polynomial_l1_norm_height_bounds_and_derivations (u ^ (k - ι.2.val)) * mv_polynomial_l1_norm_height_bounds_and_derivations (v ^ ι.2.val) :=
          le_trans (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _)
            (Nat.mul_le_mul_right _ (elliptic_curve_lattice_period.valuation_mul_le_polynomial_height_bounds_7 _ _))
      _ ≤ 1 * 2 ^ (β * (k - ι.2.val)) * 2 ^ (β * ι.2.val) := by
          gcongr
          · rw [elliptic_curve_lattice_period.nat_abs_sum_monomial_polynomial_coefficient_nat_abs_sum]; rfl
          · exact mvpoly_height_power_bound _ _ _ norm_sq_eq_4
          · exact mvpoly_height_power_bound _ _ _ norm_sq_le_bound
      _ = 2 ^ (β * k) := by
          rw [one_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hi]
  have h_eq_bound : ∀ j : Fin 10, z ≤ j.val → m j ≠ 0 := by
    intro j hj h0
    have := (distance_triangle_ineq j hj).1.1.2
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact this rfl
  have polynomial_evaluation_main_result : ∀ j : Fin 10, z ≤ j.val →
      ∑ i ∈ (Polynomial.C (m j)).support, mv_polynomial_l1_norm_height_bounds_and_derivations ((Polynomial.C (m j)).coeff i) ≤ 2 ^ (β * k) := by
    intro j hj
    rw [Polynomial.support_C (h_eq_bound j hj), Finset.sum_singleton, Polynomial.coeff_C_zero]
    refine le_trans (distance_triangle_ineq j hj).2.2 (Nat.pow_le_pow_right (by norm_num) ?_)
    exact le_trans (delta_sq_le_height_bound δ hδ) (Nat.le_mul_of_pos_left _ hβ)
  have hP : ∏ j ∈ fin_ge_suffix (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree ≤ δ ^ 10 := by
    calc ∏ j ∈ fin_ge_suffix (n := 10) z, ((Polynomial.C (m j)).coeff 0).totalDegree
          ≤ δ ^ (fin_ge_suffix (n := 10) z).card := by
          refine Finset.prod_le_pow_card _ _ _ fun j hj => ?_
          rw [Polynomial.coeff_C_zero]
          exact (distance_triangle_ineq j (Finset.mem_filter.mp hj).2).2.1
      _ ≤ δ ^ 10 := by
          refine Nat.pow_le_pow_right (by omega) ?_
          exact le_trans (Finset.card_filter_le _ _) (by simp)
  have hcard : Fintype.card I = (k * γ + 1) ^ z * (k + 1) := by
    simp [I, Fintype.card_prod]
  obtain ⟨w, hw0, hwb, A, auxiliary_result_2, -, hrel⟩ := h4 10 z 1 0 (11 * (k * γ)) (β * k)
    (fun j => Polynomial.C (m j)) I Ψ
    (fun j hj => by rw [Polynomial.coeff_C_zero]; exact (distance_triangle_ineq j hj).1)
    (fun j _ i hi => by
      rw [Polynomial.coeff_C, if_neg (by omega)]; simp)
    total_coeff_degree hnorm polynomial_evaluation_main_result
    (by rw [hcard]; exact combined_polynomial_inequality z δ γ _ hz hP)
  have h_nu_in_lattice : Fintype.card I + 10 * 1 * (11 * (k * γ) + 0 * 1 + 1) ^ 10 ≤ auxiliary_nat_expression_field_extension_existence_3 z δ γ := by
    unfold auxiliary_nat_expression_field_extension_existence_3
    rw [hcard, ← hk]
    have := eleven_times_product_bound δ γ hδ
    rw [← hk] at this
    gcongr
    omega
  have hB : ∀ ι, |w ι| ≤ (coefficient_bound_power z δ γ β : ℤ) := by
    intro ι
    refine le_trans (hwb ι) ?_
    unfold coefficient_bound_power
    push_cast
    refine pow_le_pow_right₀ (by norm_num) ?_
    rw [← hk]
    gcongr
  let b : Fin (k + 1) → MvPolynomial (Fin 10) ℤ := fun i =>
    ∑ α : Fin z → Fin (k * γ + 1), monomial (finsupp_of_fin_function z (k * γ) α) (w (α, i))
  have hcoeff : ∀ i α, (b i).coeff (finsupp_of_fin_function z (k * γ) α) = w (α, i) := by
    intro i α
    simp only [b, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single α]
    · simp
    · intro α' _ kernel_nonzero
      rw [if_neg]
      exact fun h => kernel_nonzero (coeff_map_injective z (k * γ) hz h)
    · simp
  refine ⟨b, ?_, ?_, ?_⟩
  · obtain ⟨ι, hι⟩ := Function.ne_iff.mp hw0
    refine ⟨ι.2, fun h0 => hι ?_⟩
    have := hcoeff ι.2 ι.1
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    rw [← this]
    rfl
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans (vars_sum_subset _ _) (Finset.biUnion_subset.mpr fun α _ => ?_)
      by_cases hc : w (α, i) = 0
      · rw [hc, monomial_zero]; simp
      · rw [vars_monomial hc]; exact finsupp_support_subset _ _ _
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun α _ => ?_)
      refine le_trans (totalDegree_monomial_le _ _) (le_trans (finsupp_sum_bounded _ _ _) ?_)
      have := eleven_times_product_bound δ γ hδ
      rw [← hk] at this
      omega
    · intro mon
      by_cases hex : ∃ α, finsupp_of_fin_function z (k * γ) α = mon
      · obtain ⟨α, rfl⟩ := hex
        rw [hcoeff]; exact hB _
      · have hex := not_exists.mp hex
        have : (b i).coeff mon = 0 := by
          simp only [b, coeff_sum, coeff_monomial]
          exact Finset.sum_eq_zero fun α _ => if_neg (hex α)
        rw [this, abs_zero]; exact Nat.cast_nonneg _
  · refine ⟨fun j => (A j).coeff 0, fun j => ?_, ?_⟩
    · show ((A j).coeff 0).totalDegree ≤ _
      have := auxiliary_result_2 j 0
      have h2 := eleven_times_product_bound δ γ hδ
      rw [← hk] at h2
      omega
    · have h0 := hrel 0 (by norm_num)
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff] at h0
      simp only [Polynomial.coeff_mul_C] at h0
      rw [← sub_eq_zero, ← h0]
      congr 1
      simp only [b, Ψ, Finset.sum_mul]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_mul_assoc, ← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]

end elliptic_torsion_conjecture.E
