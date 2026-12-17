import Proofs.schwarz_lemma_bounds
import Proofs.height_degree_formula
import Proofs.algebraic_height_bounds_4
import Proofs.height_lattice_inequality_2

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial NumberField

theorem schwarz_lemma_bound_exponential_and_computability_lemmas {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : infinite_place_bound_uniform A) (hC : uniform_discriminant_bound_height_and_lattice_definitions_3 C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t valuation_extension_transfer evaluation_construction_data : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (h_log_le_linear : Module.finrank ℚ K ≤ k.factorial) (hα : multiplicative_independence_height_and_lattice_definitions α)
    (total_coeff_degree : ∀ i, (P i).natDegree ≤ k) (card_le_g_pow : ∀ i, bounded_integral_element_height_and_lattice_definitions ((B : ℝ) + 1) (α i))
    (theta_in_nonunits : ∀ i j, bounded_integral_element_height_and_lattice_definitions ((B : ℝ) + 1) ((P i).coeff j))
    (g_analytic_at : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ valuation_extension_transfer)
    (h_finrank_bound_3 : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ evaluation_construction_data) (m : ℕ)
    (hm : (valuation_extension_transfer : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + evaluation_construction_data * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have h_log_nonneg_20 : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have nonvanishing_log_representation : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have squared_polynomial_bound : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have alpha_in_field : ∀ i, α i ∈ F := fun i => by
    have := squared_polynomial_bound (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := squared_polynomial_bound (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((total_coeff_degree i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, bounded_integral_element_height_and_lattice_definitions ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact card_le_g_pow i
    | right q =>
      simp only [g, Fin.append_right]
      exact theta_in_nonunits _ _
  let alpha_vec : Fin n → F := fun i => ⟨α i, alpha_in_field i⟩
  let core_existence_statement : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have h_map_rational_fn : ∀ i, (core_existence_statement i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (total_coeff_degree i))]
    simp [core_existence_statement, Polynomial.map_sum]
  have nat_degree_bound_6 : ∀ i, (core_existence_statement i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), h_map_rational_fn]
    exact total_coeff_degree i
  have heval : ∀ j, algebraMap F K ((core_existence_statement j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← h_map_rational_fn j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have rational_fn_nonzero : (core_existence_statement i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have mult_indep_height_def : multiplicative_independence_height_and_lattice_definitions alpha_vec := by
    refine ⟨fun j h0 => hα.1 j (by simpa [alpha_vec] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [alpha_vec] using this
  have h_g_bound_2 : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans h_log_le_linear
  have h_preservation_2 : ∀ {N : ℕ} (v : Fin N → F), degree_weight_finsupp (fun j => algebraMap F K (v j)) = degree_weight_finsupp v :=
    fun v => height_preserved_under_embedding_height_and_lattice_definitions_2 F K (algebraMap F K) _ v
  have h_height_preserved : ∀ {N : ℕ} (v : Fin N → F), height_with_unity_prepended (fun j => algebraMap F K (v j)) = height_with_unity_prepended v := by
    intro N v
    unfold height_with_unity_prepended
    rw [← h_preservation_2]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have h_height_le_log : height_with_unity_prepended alpha_vec ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_height_preserved]
    exact log_bound_on_algebraic_elements_main K n _ α hB1 card_le_g_pow
  have height_log_bound : ∀ j, height_with_unity_prepended (fun l : Fin (k + 1) => (core_existence_statement j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← h_height_preserved]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((core_existence_statement j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, h_map_rational_fn]
    rw [hc]
    exact log_bound_on_algebraic_elements_main K (k + 1) _ _ hB1 fun l => theta_in_nonunits j l
  have h_combined_height : combined_height k alpha_vec core_existence_statement ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold combined_height
    have hsum : ∑ j, height_with_unity_prepended (fun l : Fin (k + 1) => (core_existence_statement j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => height_log_bound j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have n_le_h_times_k : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let monomial_basis_function : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, squared_polynomial_bound p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range monomial_basis_function) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have h_zero_locus_prop : (F.val : F → K) '' Set.range monomial_basis_function = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [h_zero_locus_prop]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl monomial_basis_function htop
  have h_height_bound_27 : height_with_unity_prepended monomial_basis_function ≤ Real.log ((B : ℝ) + 1) := by
    rw [← h_height_preserved]
    exact log_bound_on_algebraic_elements_main K _ _ g hB1 hgB
  have h_extend_scalars : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ evaluation_construction_data := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast h_finrank_bound_3 _ this _ h_g_bound_2
  have ball_weighted_finsupp : Real.log |(discr F : ℝ)| ≤ evaluation_construction_data * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + height_with_unity_prepended monomial_basis_function)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ evaluation_construction_data * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right h_extend_scalars (by linarith)
  have h_height_error_eq : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + combined_height k alpha_vec core_existence_statement + Real.log |(discr F : ℝ)|) ≤ m := by
    have h_single_le_sum : (A n k (Module.finrank ℚ F) t : ℝ) ≤ valuation_extension_transfer := by exact_mod_cast g_analytic_at n hnk _ h_g_bound_2
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + evaluation_construction_data * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + combined_height k alpha_vec core_existence_statement + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + evaluation_construction_data * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ valuation_extension_transfer * (1 + (k + 1) * ((B : ℝ) + 1) + evaluation_construction_data * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right h_single_le_sum hY
      _ ≤ m := hm
  have h_extra_49 := hA n k (Module.finrank ℚ F) t h2 F rfl alpha_vec core_existence_statement mult_indep_height_def nat_degree_bound_6 m h_height_error_eq
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i rational_fn_nonzero
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at h_extra_49
  have hsum : ∑ j, algebraMap F K ((core_existence_statement j).eval (m : F) * alpha_vec j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at h_extra_49
  simp only [map_mul, map_pow] at h_extra_49
  have weighted_sum_le_log : degree_weight_finsupp alpha_vec ≤ Real.log ((B : ℝ) + 1) :=
    ((height_sum_inequality_instance_height_and_lattice_definitions F n alpha_vec).2).trans h_height_le_log
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) h_extra_49
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
