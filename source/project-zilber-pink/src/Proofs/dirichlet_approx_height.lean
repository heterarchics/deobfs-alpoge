import Mathlib
import Proofs.normalized_log_height
import Proofs.height_field_extension
import Proofs.j_invariant_hecke_relation
import Proofs.ideal_transcendence_geometry
import Proofs.ideal_zero_locus_geometry
import Proofs.hilbert_irreducibility_height_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_exponent_height_dependence

open ideal_geometry_conjectures ideal_geometry_conjectures.height_diophantine_ideal_bounds

noncomputable section

theorem dirichlet_approximation_theorem : ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_approximation_height_diophantine_ideal_bounds := by
  intro k θ Q hQ
  have q_pos_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
  let f : ℕ → (Fin k → ℤ) := fun u j => ⌊Int.fract ((u : ℝ) * θ j) * (Q : ℝ)⌋
  let s : Finset ℕ := Finset.range (Q ^ k + 1)
  let t : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (Q : ℤ)
  have ht : t.card = Q ^ k := by simp [t, Fintype.card_piFinset, Int.card_Ico]
  have hmaps : ∀ u ∈ s, f u ∈ t := by
    intro u _
    simp only [t, f, Fintype.mem_piFinset, Finset.mem_Ico]
    intro j
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) q_pos_2.le), ?_⟩
    rw [Int.floor_lt]
    push_cast
    calc Int.fract ((u : ℝ) * θ j) * (Q : ℝ) < 1 * (Q : ℝ) :=
          mul_lt_mul_of_pos_right (Int.fract_lt_one _) q_pos_2
      _ = (Q : ℝ) := one_mul _
  have hc : t.card < s.card := by rw [ht, Finset.card_range]; omega
  obtain ⟨u1, hu1, double_submodule_via_product, hu2, kernel_nonzero, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hmaps
  have key : ∀ v w : ℕ, v ∈ s → w ∈ s → v < w → f v = f w →
      ∃ (u : ℕ) (b : Fin k → ℤ), 1 ≤ u ∧ u ≤ Q ^ k ∧
        ∀ j : Fin k, |(u : ℝ) * θ j - (b j : ℝ)| < 1 / (Q : ℝ) := by
    intro v w boolean_component_weight hw hvw hf
    refine ⟨w - v, fun j => ⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋, by omega, ?_, ?_⟩
    · simp only [s, Finset.mem_range] at boolean_component_weight hw; omega
    · intro j
      have h1 : ⌊Int.fract ((v : ℝ) * θ j) * (Q : ℝ)⌋ = ⌊Int.fract ((w : ℝ) * θ j) * (Q : ℝ)⌋ :=
        congrFun hf j
      have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
      have h3 : |Int.fract ((v : ℝ) * θ j) * (Q : ℝ) - Int.fract ((w : ℝ) * θ j) * (Q : ℝ)| =
          |Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j)| * (Q : ℝ) := by
        rw [← sub_mul, abs_mul, abs_of_pos q_pos_2, abs_sub_comm]
      have e : ((w - v : ℕ) : ℝ) * θ j - (((⌊(w : ℝ) * θ j⌋ - ⌊(v : ℝ) * θ j⌋ : ℤ)) : ℝ) =
          Int.fract ((w : ℝ) * θ j) - Int.fract ((v : ℝ) * θ j) := by
        rw [Nat.cast_sub hvw.le]; push_cast; unfold Int.fract; ring
      rw [e, lt_div_iff₀ q_pos_2]
      linarith
  rcases Nat.lt_or_gt_of_ne kernel_nonzero with h | h
  · exact key u1 double_submodule_via_product hu1 hu2 h heq
  · exact key double_submodule_via_product u1 hu2 hu1 h heq.symm

theorem multiset_eval_add_mul_pow {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP : ∀ j, P (Sum.inr j) ≠ 0) (s t : ℤ)
    (a a' : Fin k → ℤ) :
    monomial_product_ideal_geometry_conjectures (fun l => s * a l + t * a' l) P = monomial_product_ideal_geometry_conjectures a P ^ s * monomial_product_ideal_geometry_conjectures a' P ^ t := by
  unfold monomial_product_ideal_geometry_conjectures
  rw [← Finset.prod_zpow, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_add₀ (hP j), mul_comm s, mul_comm t, zpow_mul, zpow_mul]

theorem exists_nonzero_entry_of_independent_pair {k : ℕ} (a a' : Fin k → ℤ) (hind : LinearIndependent ℤ ![a, a']) :
    ∃ i i' : Fin k, cross_product_component a a' i i' ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  have ha0 : a ≠ 0 := by simpa using hind.ne_zero 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
  have hrel : a' i • a + (-(a i)) • a' = 0 := by
    funext l
    have := hcon i l
    unfold cross_product_component at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -this
  have := (LinearIndependent.pair_iff.mp hind) (a' i) (-(a i)) hrel
  exact hi (by simpa using this.2)

theorem linear_dependence_cofactor_decomposition_dirichlet_exponent_height_dependence : ideal_geometry_conjectures.height_diophantine_ideal_bounds.linear_dependence_cofactor_decomposition_height_diophantine_ideal_bounds := by
  intro n k P a a' hP hind ha ha'
  obtain ⟨i0, h_succ_above, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := exists_nonzero_entry_of_independent_pair a a' hind
  obtain ⟨⟨j, j'⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k × Fin k))
    (fun p => |cross_product_component a a' p.1 p.2|) ⟨(i0, h_succ_above), Finset.mem_univ _⟩
  have h_log_product_bound : ∀ l l' : Fin k, |cross_product_component a a' l l'| ≤ |cross_product_component a a' j j'| :=
    fun l l' => hmax (l, l') (Finset.mem_univ _)
  have hM : cross_product_component a a' j j' ≠ 0 := by
    intro h0
    have := h_log_product_bound i0 h_succ_above
    rw [h0, abs_zero] at this
    exact kernel_preservation_bounded_height_polynomials_and_eigenform_existence (abs_nonpos_iff.mp this)
  have j_eq_j_prime : j ≠ j' := by
    rintro rfl
    apply hM
    unfold cross_product_component; ring
  refine ⟨j, j', fun l => a' j' * a l + (-(a j')) * a' l, fun l => a j * a' l + (-(a' j)) * a l,
    j_eq_j_prime, hM, h_log_product_bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cross_product_component; ring
  · ring
  · ring
  · unfold cross_product_component; ring
  · intro l
    have e : a' j' * a l + (-(a j')) * a' l = cross_product_component a a' l j' := by unfold cross_product_component; ring
    show |a' j' * a l + (-(a j')) * a' l| ≤ _
    rw [e]; exact h_log_product_bound l j'
  · intro l
    have e : a j * a' l + (-(a' j)) * a l = cross_product_component a a' j l := by unfold cross_product_component; ring
    show |a j * a' l + (-(a' j)) * a l| ≤ _
    rw [e]; exact h_log_product_bound j l
  · rw [multiset_eval_add_mul_pow P hP, ha, ha', one_zpow, one_zpow, one_mul]
  · rw [multiset_eval_add_mul_pow P hP, ha, ha', one_zpow, one_zpow, one_mul]

theorem height_nonneg_dirichlet_exponent_height_dependence {F : Type*} [Field F] [CharZero F] (t : F) : 0 ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation t := by
  unfold elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation NumberField.absLogHeight₁
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with h
  · have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t}) :=
      IntermediateField.adjoin.finiteDimensional h
    have : NumberField (IntermediateField.adjoin ℚ {t}) := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_refl _

theorem height_power_le_mul_degree {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) (hP0 : ∀ j, P (Sum.inr j) ≠ 0)
    (halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j))) (b e : Fin k → ℤ) (m : ℕ)
    (hm : monomial_product_ideal_geometry_conjectures b P ^ m = monomial_product_ideal_geometry_conjectures e P) :
    (m : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (monomial_product_ideal_geometry_conjectures b P) ≤ ∑ j, |(e j : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range fun j => P (Sum.inr j))
  have hS : ∀ z ∈ Set.range (fun j => P (Sum.inr j)), IsIntegral ℚ z := by
    rintro _ ⟨j, rfl⟩; exact (halg j).isIntegral
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin hS
  haveI : NumberField K := {}
  let x : Fin k → K := fun j => ⟨P (Sum.inr j), IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have hx : ∀ j, algebraMap K ℂ (x j) = P (Sum.inr j) := fun j => rfl
  have h_y_exists_6 : ∀ c : Fin k → ℤ, monomial_product_ideal_geometry_conjectures c P = algebraMap K ℂ (∏ j, x j ^ c j) := by
    intro c; unfold monomial_product_ideal_geometry_conjectures; rw [map_prod]; simp only [map_zpow₀, hx]
  have commutator_in_r : ∀ z : K, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap K ℂ z) = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z :=
    fun z => elliptic_torsion_conjecture.G.invariant_under_embedding_height_bounds_and_derivations K ℂ (algebraMap K ℂ) z
  have hb1 : ∀ z : K, Height.logHeight₁ z = (Module.finrank ℚ K : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z :=
    elliptic_torsion_conjecture.G.log_height_one_eq_degree_times K
  have hD : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    have := Module.finrank_pos (R := ℚ) (M := K); exact_mod_cast this
  have house_pow_le_pow_house : (∏ j, x j ^ b j) ^ m = ∏ j, x j ^ e j := by
    apply (algebraMap K ℂ).injective
    rw [map_pow, ← h_y_exists_6, ← h_y_exists_6, hm]
  have hL : (m : ℝ) * Height.logHeight₁ (∏ j, x j ^ b j) ≤
      ∑ j, |(e j : ℝ)| * Height.logHeight₁ (x j) := by
    rw [← Height.logHeight₁_pow, house_pow_le_pow_house]
    refine le_trans (Height.logHeight₁_prod_le _ _) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Height.logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
  rw [hb1] at hL
  simp only [hb1] at hL
  rw [h_y_exists_6 b, commutator_in_r]
  have hxj : ∀ j, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) = elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x j) := fun j => by rw [← hx j, commutator_in_r]
  simp only [hxj]
  have e1 : (m : ℝ) * ((Module.finrank ℚ K : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∏ j, x j ^ b j)) =
      (Module.finrank ℚ K : ℝ) * ((m : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∏ j, x j ^ b j)) := by ring
  have e2 : ∑ j, |(e j : ℝ)| * ((Module.finrank ℚ K : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x j)) =
      (Module.finrank ℚ K : ℝ) * ∑ j, |(e j : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (x j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1, e2] at hL
  exact le_of_mul_le_mul_left hL hD

theorem dirichlet_implies_small_alternate_exponent : ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_implies_small_exponent_vector := by
  intro h_intro_45 n k P a H Q hP0 h_hypothesis_3 h_height_bound_23 ha0 imaginary_part_inequality hQ
  classical
  have q_pos_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h_q_plus_one_bound : 1 / (Q : ℝ) ≤ 1 := by rw [div_le_one q_pos_2]; exact_mod_cast hQ
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_existence⟩ := Function.ne_iff.mp ha0
  have hA1 : 1 ≤ max_nat_abs_height_diophantine_ideal_bounds a := le_trans (Int.natAbs_pos.mpr kernel_preservation_bounded_height_polynomials_and_eigenform_existence) (natAbs_bounded_by_max a i0)
  have h_num_ne_zero : (0 : ℝ) < (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) := by exact_mod_cast hA1
  have h_coeff_le_max_abs : ∀ j, |(a j : ℝ)| ≤ (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) := by
    intro j
    have h := natAbs_bounded_by_max a j
    have h' : ((a j).natAbs : ℝ) ≤ (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  obtain ⟨ideal_map_preservation, -, hjm⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨i0, Finset.mem_univ _⟩ (fun j => (a j).natAbs)
  obtain ⟨u, b, hu1, u_q_eq_n_plus_one, hb⟩ := h_intro_45 k (fun j => (a j : ℝ) / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ)) Q hQ
  have unit_factorization_cond : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hbz : ∀ j, a j = 0 → b j = 0 := by
    intro j hj
    have h := hb j
    simp only [hj, Int.cast_zero, zero_div, mul_zero, zero_sub, abs_neg] at h
    have h' : |(b j : ℝ)| < 1 := lt_of_lt_of_le h h_q_plus_one_bound
    have h'' : |b j| < 1 := by exact_mod_cast h'
    exact Int.abs_lt_one_iff.mp h''
  have nat_abs_implies_nonzero : ∀ j, (a j).natAbs = max_nat_abs_height_diophantine_ideal_bounds a → b j ≠ 0 := by
    intro j hj corollary_Q
    have h := hb j
    rw [corollary_Q, Int.cast_zero, sub_zero, abs_mul, abs_div, abs_of_pos h_num_ne_zero] at h
    have h2 : |(a j : ℝ)| = (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs, hj]
    rw [h2, div_self h_num_ne_zero.ne', mul_one, abs_of_pos (by linarith)] at h
    linarith
  refine ⟨b, ?_, ?_, hbz, nat_abs_implies_nonzero, ?_⟩
  · intro h0
    have hsup : max_nat_abs_height_diophantine_ideal_bounds a = (a ideal_map_preservation).natAbs := hjm
    exact nat_abs_implies_nonzero ideal_map_preservation hsup.symm (by rw [h0]; rfl)
  · intro j
    have h := hb j
    have hx : |(u : ℝ) * ((a j : ℝ) / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ))| ≤ (u : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ u), abs_div, abs_of_pos h_num_ne_zero]
      calc (u : ℝ) * (|(a j : ℝ)| / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ)) ≤ (u : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one h_num_ne_zero]; exact h_coeff_le_max_abs j
        _ = u := mul_one _
    have hr : |(b j : ℝ)| < ((Q : ℝ) ^ k) + 1 := by
      have u_le_q_pow_k : (u : ℝ) ≤ (Q : ℝ) ^ k := by exact_mod_cast u_q_eq_n_plus_one
      have := abs_sub_abs_le_abs_sub ((u : ℝ) * ((a j : ℝ) / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ))) (b j : ℝ)
      rw [abs_sub_comm] at this
      have h3 := abs_sub_abs_le_abs_sub (b j : ℝ) ((u : ℝ) * ((a j : ℝ) / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ)))
      rw [abs_sub_comm] at h3
      linarith
    have hr' : |b j| < (Q : ℤ) ^ k + 1 := by exact_mod_cast hr
    exact Int.lt_add_one_iff.mp hr'
  · let e : Fin k → ℤ := fun l => (max_nat_abs_height_diophantine_ideal_bounds a : ℤ) * b l + (-(u : ℤ)) * a l
    have hm : monomial_product_ideal_geometry_conjectures b P ^ (max_nat_abs_height_diophantine_ideal_bounds a) = monomial_product_ideal_geometry_conjectures e P := by
      rw [multiset_eval_add_mul_pow P hP0, imaginary_part_inequality, one_zpow, mul_one, zpow_natCast]
    have hle := height_power_le_mul_degree P hP0 h_hypothesis_3 b e (max_nat_abs_height_diophantine_ideal_bounds a) hm
    have he : ∀ j, |(e j : ℝ)| ≤ (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) / (Q : ℝ) := by
      intro j
      have h := hb j
      have e1 : (e j : ℝ) = -((max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * ((u : ℝ) * ((a j : ℝ) / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ)) - (b j : ℝ))) := by
        simp only [e]; push_cast; field_simp; ring
      rw [e1, abs_neg, abs_mul, abs_of_pos h_num_ne_zero]
      have : (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * |(u : ℝ) * ((a j : ℝ) / (max_nat_abs_height_diophantine_ideal_bounds a : ℝ)) - (b j : ℝ)| <
          (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * (1 / (Q : ℝ)) := mul_lt_mul_of_pos_left h h_num_ne_zero
      rw [mul_one_div] at this
      exact this.le
    have hsum : ∑ j, |(e j : ℝ)| * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inr j)) ≤
        ∑ _j : Fin k, (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) / (Q : ℝ) * H := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (he j) (h_height_bound_23 j) (height_nonneg_dirichlet_exponent_height_dependence _) (by positivity)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    rw [le_div_iff₀ q_pos_2]
    have reduction_coordinate_height_dichotomy : (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (monomial_product_ideal_geometry_conjectures b P) * (Q : ℝ)) ≤ (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * ((k : ℝ) * H) := by
      calc (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (monomial_product_ideal_geometry_conjectures b P) * (Q : ℝ))
          = ((max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (monomial_product_ideal_geometry_conjectures b P)) * (Q : ℝ) := by ring
        _ ≤ ((k : ℝ) * ((max_nat_abs_height_diophantine_ideal_bounds a : ℝ) / (Q : ℝ) * H)) * (Q : ℝ) :=
            mul_le_mul_of_nonneg_right (le_trans hle hsum) q_pos_2.le
        _ = (max_nat_abs_height_diophantine_ideal_bounds a : ℝ) * ((k : ℝ) * H) := by field_simp
    exact le_of_mul_le_mul_left reduction_coordinate_height_dichotomy h_num_ne_zero

theorem exists_small_alternate_exponent_vector_dirichlet_exponent_height_dependence : ideal_geometry_conjectures.height_diophantine_ideal_bounds.zero_dimensional_contradiction := dirichlet_implies_small_alternate_exponent dirichlet_approximation_theorem

theorem integral_dependence_implies_bounded_exponent_vector_monic_polynomial_roots_and_decay (h1 : ideal_geometry_conjectures.height_diophantine_ideal_bounds.inverse_sq_list) (h2 : ideal_geometry_conjectures.height_diophantine_ideal_bounds.symplectic_action_axiom) : ideal_geometry_conjectures.height_diophantine_ideal_bounds.exponential_concentration := by
  intro n k P a H Q d F h_exists_f h_extra_hypothesis_5 h_intro_var_61 hP0 h_height_bound_23 ha0 imaginary_part_inequality hQ h_card_bound_7
  classical
  have hint : ∀ z : ℂ, z ∈ F → IsIntegral ℚ z := fun z hz =>
    (IntermediateField.isIntegral_iff (x := (⟨z, hz⟩ : F))).mp (IsIntegral.of_finite ℚ _)
  have halg : ∀ j, IsAlgebraic ℚ (P (Sum.inr j)) := fun j => (hint _ (h_intro_var_61 j)).isAlgebraic
  obtain ⟨b, corollary_Q, h_b_ne_zero_2, hbz, nat_abs_implies_nonzero, b_is_homogeneous⟩ := exists_small_alternate_exponent_vector_dirichlet_exponent_height_dependence n k P a H Q hP0 halg h_height_bound_23 ha0 imaginary_part_inequality hQ
  have q_pos_2 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have alpha_in_field : monomial_product_ideal_geometry_conjectures b P ∈ F := by
    unfold monomial_product_ideal_geometry_conjectures
    exact prod_mem fun j _ => zpow_mem (h_intro_var_61 j) (b j)
  have hα0 : monomial_product_ideal_geometry_conjectures b P ≠ 0 := by
    unfold monomial_product_ideal_geometry_conjectures
    exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hP0 j)
  have total_coeff_degree : (minpoly ℚ (monomial_product_ideal_geometry_conjectures b P)).natDegree ≤ d := by
    have e : minpoly ℚ (monomial_product_ideal_geometry_conjectures b P) = minpoly ℚ (⟨monomial_product_ideal_geometry_conjectures b P, alpha_in_field⟩ : F) :=
      minpoly.algebraMap_eq (algebraMap F ℂ).injective (⟨monomial_product_ideal_geometry_conjectures b P, alpha_in_field⟩ : F)
    rw [e]
    exact le_trans (minpoly.natDegree_le _) h_extra_hypothesis_5
  have h_last_component_30 : 1 ≤ (minpoly ℚ (monomial_product_ideal_geometry_conjectures b P)).natDegree := minpoly.natDegree_pos (hint _ alpha_in_field)
  have moller_column_decomposition : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans h_last_component_30 total_coeff_degree
  have h_reduce_2 : ∃ m : ℕ, 0 < m ∧ monomial_product_ideal_geometry_conjectures b P ^ m = 1 := by
    by_contra hcon
    push_neg at hcon
    have hL := h1 (monomial_product_ideal_geometry_conjectures b P) hα0 (hint _ alpha_in_field).isAlgebraic hcon
    have he1 : (1 : ℝ) ≤ ((minpoly ℚ (monomial_product_ideal_geometry_conjectures b P)).natDegree : ℝ) := by exact_mod_cast h_last_component_30
    have hed : ((minpoly ℚ (monomial_product_ideal_geometry_conjectures b P)).natDegree : ℝ) ≤ (d : ℝ) := by exact_mod_cast total_coeff_degree
    have hlt : (k : ℝ) * H / (Q : ℝ) < 1 / (50 * (d : ℝ) ^ 3) := by
      rw [div_lt_div_iff₀ q_pos_2 (by positivity)]
      have : (k : ℝ) * H * (50 * (d : ℝ) ^ 3) = 50 * (k : ℝ) * H * (d : ℝ) ^ 3 := by ring
      linarith
    have hle : 1 / (50 * (d : ℝ) ^ 3) ≤ 1 / (50 * ((minpoly ℚ (monomial_product_ideal_geometry_conjectures b P)).natDegree : ℝ) ^ 3) := by
      apply one_div_le_one_div_of_le (by positivity)
      gcongr
    linarith
  obtain ⟨m, hm, h_alpha_snd⟩ := h_reduce_2
  have hfin : IsOfFinOrder (monomial_product_ideal_geometry_conjectures b P) := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h_alpha_snd⟩
  have ho : 0 < orderOf (monomial_product_ideal_geometry_conjectures b P) := hfin.orderOf_pos
  have h_degree_bound_36 : orderOf (monomial_product_ideal_geometry_conjectures b P) ≤ 2 * d ^ 2 := h2 (monomial_product_ideal_geometry_conjectures b P) m d hm h_alpha_snd total_coeff_degree
  have h_order_bound : ((orderOf (monomial_product_ideal_geometry_conjectures b P) : ℕ) : ℤ) ≤ 2 * (d : ℤ) ^ 2 := by exact_mod_cast h_degree_bound_36
  refine ⟨fun j => (orderOf (monomial_product_ideal_geometry_conjectures b P) : ℤ) * b j, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply corollary_Q
    funext j
    have hj := congrFun h0 j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at hj
    rcases hj with h' | h'
    · omega
    · exact h'
  · have e : monomial_product_ideal_geometry_conjectures (fun j => (orderOf (monomial_product_ideal_geometry_conjectures b P) : ℤ) * b j) P = monomial_product_ideal_geometry_conjectures b P ^ orderOf (monomial_product_ideal_geometry_conjectures b P) := by
      unfold monomial_product_ideal_geometry_conjectures
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only
      rw [mul_comm, zpow_mul, zpow_natCast]
    rw [e]
    exact pow_orderOf_eq_one _
  · intro j
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul h_order_bound (h_b_ne_zero_2 j) (abs_nonneg _) (by positivity)
  · intro j hj
    simp [hbz j hj]
  · intro j hj
    exact mul_ne_zero (by exact_mod_cast ho.ne') (nat_abs_implies_nonzero j hj)

theorem natAbs_of_max_coeff {k : ℕ} (c : Fin k → ℤ) (j : Fin k) (h : ∀ l, |c l| ≤ |c j|) :
    (c j).natAbs = max_nat_abs_height_diophantine_ideal_bounds c := by
  apply le_antisymm (natAbs_bounded_by_max c j)
  unfold max_nat_abs_height_diophantine_ideal_bounds
  apply Finset.sup_le
  intro l _
  have := h l
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem bounded_coefficient_existence_from_periodic_symplectic (h1 : ideal_geometry_conjectures.height_diophantine_ideal_bounds.inverse_sq_list) (h2 : ideal_geometry_conjectures.height_diophantine_ideal_bounds.symplectic_action_axiom) : ideal_geometry_conjectures.height_diophantine_ideal_bounds.bounded_coefficient_existence_height_diophantine_ideal_bounds := by
  intro n k P a a' H Q d F h_exists_f h_extra_hypothesis_5 h_intro_var_61 hP0 h_height_bound_23 hind ha ha' hQ h_card_bound_7
  obtain ⟨j, j', c, c', j_eq_j_prime, hM, -, hcj, norm_lt_bound, h_conjugation_2, h_valuation_transfer, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, nonvanishing_transfer, hyc, h_dvd_product⟩ :=
    linear_dependence_cofactor_decomposition_dirichlet_exponent_height_dependence n k P a a' hP0 hind ha ha'
  have hc0 : c ≠ 0 := fun h0 => hM (by rw [← hcj, h0]; rfl)
  have h_ratio_bound_10 : c' ≠ 0 := fun h0 => hM (by rw [← h_valuation_transfer, h0]; rfl)
  obtain ⟨e, -, h_y_decomp, h_remainder_18, hz_mem, h_last_4⟩ :=
    integral_dependence_implies_bounded_exponent_vector_monic_polynomial_roots_and_decay h1 h2 n k P c H Q d F h_exists_f h_extra_hypothesis_5 h_intro_var_61 hP0 h_height_bound_23 hc0 hyc hQ h_card_bound_7
  obtain ⟨e', -, h_exists_e_prime, point_smul_eq, h_val_bound_3, h_last_component_42⟩ :=
    integral_dependence_implies_bounded_exponent_vector_monic_polynomial_roots_and_decay h1 h2 n k P c' H Q d F h_exists_f h_extra_hypothesis_5 h_intro_var_61 hP0 h_height_bound_23 h_ratio_bound_10 h_dvd_product hQ h_card_bound_7
  refine ⟨j, j', e, e', j_eq_j_prime, ?_, hz_mem j' norm_lt_bound, h_val_bound_3 j h_conjugation_2, ?_, h_remainder_18, point_smul_eq, h_y_decomp, h_exists_e_prime⟩
  · exact h_last_4 j (natAbs_of_max_coeff c j (by rw [hcj]; exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation))
  · exact h_last_component_42 j' (natAbs_of_max_coeff c' j' (by rw [h_valuation_transfer]; exact nonvanishing_transfer))

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.dirichlet_exponent_height_dependence
