module
public import Proofs.effective_nullstellensatz_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

private theorem valuation_nonneg_witt_vector_weight_filtration (x : ℤ) : 0 ≤ negation_vector x := Real.log_nonneg (le_max_left _ _)

private theorem filtration_monotone_in_bound {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem null_monotone_in_parameters_gaussian_theta_transformations (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hk' : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k' :=
      filtration_monotone_in_bound (by exact_mod_cast hk)
    have h0 : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
      unfold evaluation_submodule_bounded_height_framework
      exact Submodule.map_mono (inf_le_inf_left _ (filtration_monotone_in_bound (by exact_mod_cast hk)))
    have ih := null_monotone_in_parameters_gaussian_theta_transformations p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (filtration_monotone_in_bound (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem variable_in_unit_interval_ball (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (u : ι) :
    map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 1 := by
  have := Fintype.ofFinite ι
  classical
  have h := algebra_map_homogeneous_degree_bound (p := p) (dep := fun _ : ι => 2) (K := probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
    (fun _ => by norm_num) (isHomogeneous_X (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) u)
  exact mem_closed_sublevel_iff.2 fun a ha => by rw [mem_valuation_set_iff_val_eq.1 h a ha]; norm_num

private theorem height_bound_on_generator {ι : Type} (K Q : ℕ) (hK : 1 ≤ K) {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (u : ι) :
    height_bound_algebraic_independence K Q J (X u : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(totalDegree_X u).le.trans hK, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simpa [negation_vector] using left_kernel_of_one_minus_eps

theorem main_implication_chain_gaussian_theta_transformations_9 : main_implication_chain_gaussian_theta_transformations_5 := by
  intro h_tower_var h_tower_param intro_hypothesis_3 ι _ _ V k hk η hη
  obtain ⟨T, k₁, p₀, left_kernel_of_one_minus_eps⟩ := h_tower_param ι V (k + 1)
  obtain ⟨C₀, p₁, hT⟩ := intro_hypothesis_3 ι V (k + 1) T k₁
  set C : ℝ := max C₀ 0 with hC
  set a : ℕ := ⌈(C + 1) / η⌉₊ + 1 with ha
  have ha0 : 0 < a := Nat.succ_pos _
  have h_c_plus_one_le : C + 1 ≤ a * η := by
    have h1 : (C + 1) / η ≤ a := by
      rw [ha]; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    rwa [div_le_iff₀ hη] at h1
  obtain ⟨k', hk'⟩ := hT a ha0
  set D : ℕ := ∑ i, (V.eqn i).totalDegree with hD
  set K : ℕ := k + k' + a + p₀ + p₁ + Fintype.card ι + Fintype.card V.dependent + D + 2 with h_k_def_2
  obtain ⟨J₀', Q, hQ⟩ := h_tower_var ι V.dependent Unit 2 1 K (by omega) (by omega)
    (by simp; omega) (by norm_num) (by omega) (by omega)
  set L : ℝ := ∑ i, ∑ m ∈ (V.eqn i).support, negation_vector ((V.eqn i).coeff m) with hL
  have l_pos : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun m _ => valuation_nonneg_witt_vector_weight_filtration _
  refine ⟨max (max (J₀' : ℝ) (Q * L)) 1, ?_⟩
  intro J z τ u γ M hJ₀ hτ hz hzu hγ hM h_extra_47 h_main_3 hP
  have hJ1 : 1 ≤ J := (le_max_right _ _).trans hJ₀
  have j_squared_eq_neg_one : 0 < J := by linarith
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  by_contra hlt
  push Not at hlt
  have height_and_eval_zero : ∀ i, height_bound_algebraic_independence K Q J (V.eqn i) ∧ eval z (V.eqn i) = 0 := by
    intro i
    refine ⟨⟨?_, fun m => ?_⟩, hz i⟩
    · have : (V.eqn i).totalDegree ≤ D :=
        Finset.single_le_sum (f := fun i => (V.eqn i).totalDegree) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    · have hm : negation_vector ((V.eqn i).coeff m) ≤ L := by
        by_cases hm : m ∈ (V.eqn i).support
        · calc negation_vector ((V.eqn i).coeff m) ≤ ∑ m ∈ (V.eqn i).support, negation_vector ((V.eqn i).coeff m) :=
                Finset.single_le_sum (f := fun m => negation_vector ((V.eqn i).coeff m))
                  (fun _ _ => valuation_nonneg_witt_vector_weight_filtration _) hm
            _ ≤ L := Finset.single_le_sum
                (f := fun i => ∑ m ∈ (V.eqn i).support, negation_vector ((V.eqn i).coeff m))
                (fun _ _ => Finset.sum_nonneg fun _ _ => valuation_nonneg_witt_vector_weight_filtration _) (Finset.mem_univ i)
        · rw [notMem_support_iff.1 hm]; simpa [negation_vector] using l_pos
      calc (Q : ℝ) * negation_vector ((V.eqn i).coeff m) ≤ Q * L :=
            mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ ≤ J := (le_max_right _ _).trans ((le_max_left _ _).trans hJ₀)
  have h_neg_vec_bound_5 : negation_vector (z u) ≤ J / 4 := by
    have := (hτ u).1
    have := (hτ u).2.2
    nlinarith
  have h_ratio_in_oval : a * γ + C + 1 / (K : ℝ) ≤ a * (negation_vector (z u) / J) := by
    have h1 : γ + η < negation_vector (z u) / J := by rw [lt_div_iff₀ j_squared_eq_neg_one]; exact hlt
    have h2 : 1 / (K : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hK1
    have h3 : (a : ℝ) * (γ + η) ≤ a * (negation_vector (z u) / J) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨p, hp, h_mem_filter_snd, h_eta, h_ideal_membership_4⟩ := hQ J z V.eqn (fun _ _ => X u) (fun _ _ => a) τ
    (fun _ => a * γ + C) M ((le_max_left _ _).trans ((le_max_left _ _).trans hJ₀))
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩) height_and_eval_zero
    (fun j _ => ⟨fun _ => ⟨height_bound_on_generator K Q (by omega) j_squared_eq_neg_one.le u, show a ≤ K by omega, by simpa using hzu,
        by simpa using h_neg_vec_bound_5⟩, fun x y h => (h (Subsingleton.elim x y)).elim,
      by positivity, by simpa using h_ratio_in_oval⟩)
    hM (h_main_3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ K by omega)) j_squared_eq_neg_one.le))
  obtain ⟨P, R, h_degree_bound_16, h_intro_var_54, h_prime_bound, hPz, hPR⟩ := hP p (by omega) h_mem_filter_snd
  have hA : P - map_stab p _ _ (X u) * R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + 1 : ℕ) := by
    refine Submodule.sub_mem _ (filtration_monotone_in_bound (by push_cast; linarith) h_degree_bound_16) ?_
    exact filtration_monotone_in_bound (by push_cast; linarith) (norm_set_mul (variable_in_unit_interval_ball p u) h_intro_var_54)
  obtain ⟨B, hB, h_bound_exponent_eq⟩ := left_kernel_of_one_minus_eps p (by omega) _ hA fun S _ _ x hx => by
    rw [map_sub, hPR S x hx, sub_self]
  have hΔ : ¬ (p : ℤ) ∣ eval z V.Δ := fun h => h_mem_filter_snd (h.trans h_extra_47)
  obtain ⟨P', hP', h_partition_4⟩ := hk' p (by omega) τ (fun l => ⟨(hτ l).2.1, by linarith [(hτ l).2.2]⟩)
    u γ P R B (filtration_monotone_in_bound (by push_cast; linarith) h_degree_bound_16)
    (filtration_monotone_in_bound (by push_cast; linarith) h_intro_var_54) h_prime_bound hB h_bound_exponent_eq z hz hΔ hPz
  apply h_partition_4
  apply h_ideal_membership_4
  have hmono := null_monotone_in_parameters_gaussian_theta_transformations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (show k' ≤ K by omega) (V.kernel_eval_hom p) τ
    (γ := fun _ => a * γ + C₀) (γ' := fun _ => a * γ + C)
    (fun _ => by linarith [le_max_left C₀ 0])
    (fun _ (_ : Unit) => map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a) 1 hP'
  simp only [map_X]
  exact hmono

end bounded_height_framework.gaussian_theta_transformations
