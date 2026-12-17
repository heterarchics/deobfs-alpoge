module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

variable {K : Type} [Field K] {r k : ℕ}

private def is_good_partition (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def coset_set (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, minimal_vanishing_subset (fun j => a j * (prod_units_pow (β j) n : K)) I ∧
    ρ = ratio_units_indicator β I (j₀ I) n}

private theorem ratio_of_products (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    prod_units_pow γ n / prod_units_pow δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [prod_units_pow, div_zpow, Finset.prod_div_distrib]

private theorem ratio_equality_iff_componentwise (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    ratio_units_indicator β I j₀ n = ratio_units_indicator β I j₀ n' ↔ ∀ j ∈ I,
      prod_units_pow (β j) n / prod_units_pow (β j₀) n =
        prod_units_pow (β j) n' / prod_units_pow (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [ratio_units_indicator, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [ratio_units_indicator, hj, h j hj, ↓reduceIte]
    · simp only [ratio_units_indicator, hj, ↓reduceIte]

private theorem vanishing_transfer_between_exponents (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : ratio_units_indicator β I j₀ n = ratio_units_indicator β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (prod_units_pow (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (prod_units_pow (β j) n : K) = 0 := by
  rw [ratio_equality_iff_componentwise] at h
  have key : ∀ j ∈ I, prod_units_pow (β j) n =
      prod_units_pow (β j₀) n / prod_units_pow (β j₀) n' * prod_units_pow (β j) n' := by
    intro j hj
    have hq := h j hj
    calc prod_units_pow (β j) n
        = prod_units_pow (β j) n / prod_units_pow (β j₀) n * prod_units_pow (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = prod_units_pow (β j) n' / prod_units_pow (β j₀) n' * prod_units_pow (β j₀) n := by rw [hq]
      _ = prod_units_pow (β j₀) n / prod_units_pow (β j₀) n' * prod_units_pow (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (prod_units_pow (β j) n : K)
      = ∑ j ∈ I, ((prod_units_pow (β j₀) n / prod_units_pow (β j₀) n' : Kˣ) : K) *
          (a j * (prod_units_pow (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem partition_vanishing_implies_global_vanishing (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : is_good_partition a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (prod_units_pow (β j) n : K) = 0) : linear_combination_units a β n = 0 := by
  unfold linear_combination_units
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J left_kernel_of_one_minus_eps kernel_nonzero => hP.1 I hI J left_kernel_of_one_minus_eps kernel_nonzero]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra kernel_nonzero
    have ha : a j ≠ 0 := fun h => kernel_nonzero (by simp [h])
    obtain ⟨I, hIP, radical_mem⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, radical_mem⟩)

private theorem solution_set_finite_height_and_lattice_definitions [NumberField K] (h_b_le_c_n : parametrized_solution_finite)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (sieve_bound : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (coset_set a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact h_b_le_c_n K r k a β I (j₀ I) (sieve_bound I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, alg_hom_result, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := alg_hom_result.1
    simp [hI] at hcard

private theorem measurable_empty_set : coset_union_set (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem constrained_solution_set_well_behaved (h_approx_7 : integer_linear_system_closure_height_and_lattice_definitions_3) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, coset_set a β j₀ I) :
    coset_union_set {n | is_good_partition a P ∧
      ∀ I : P, ratio_units_indicator β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : is_good_partition a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        minimal_vanishing_subset (fun j => a j * (prod_units_pow (β j) n : K)) I ∧
          (ρ I : Fin r → K) = ratio_units_indicator β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have h_set_eq_singleton : {n | is_good_partition a P ∧
        ∀ I : P, ratio_units_indicator β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            prod_units_pow (β j) (n' I) / prod_units_pow (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, ratio_equality_iff_componentwise]
      constructor
      · intro h j _
        rw [← ratio_of_products]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← ratio_of_products] at hj'
    rw [h_set_eq_singleton]
    exact h_approx_7.2.2 k _ _ fun I => h_approx_7.2.2 k _ _ fun j =>
      h_approx_7.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => prod_units_pow (β j) (n' I) / prod_units_pow (β (j₀ I)) (n' I))
  · convert (measurable_empty_set : coset_union_set (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem zero_locus_well_behaved [NumberField K] (v_dvd_p : zero_sum_disjoint_partition)
    (h_b_le_c_n : parametrized_solution_finite) (h_approx_7 : integer_linear_system_closure_height_and_lattice_definitions_3) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (sieve_bound : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    coset_union_set {n | linear_combination_units a β n = 0} := by
  have : ∀ I, Finite (coset_set a β j₀ I) := fun I =>
    (solution_set_finite_height_and_lattice_definitions h_b_le_c_n a β j₀ sieve_bound I).to_subtype
  have h_set_eq_singleton : {n | linear_combination_units a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, coset_set a β j₀ I,
        {n | is_good_partition a x.1 ∧ ∀ I : x.1, ratio_units_indicator β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, exists_orthogonal_nilpotent_element, hdisj, hcov⟩ :=
        v_dvd_p K (Fin r) (fun j => a j * (prod_units_pow (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨ratio_units_indicator β I (j₀ I) n, n, exists_orthogonal_nilpotent_element I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine partition_vanishing_implies_global_vanishing a β P n hP fun I hI => ?_
      obtain ⟨n', alg_hom_result, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact vanishing_transfer_between_exponents a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') alg_hom_result.2.2.1
  rw [h_set_eq_singleton]
  exact h_approx_7.2.1 k _ _ fun x => constrained_solution_set_well_behaved h_approx_7 a β j₀ x.1 x.2

theorem partition_parametrized_closure_implies_bounded_height : partition_parametrized_closure_implication := by
  intro v_dvd_p h_b_le_c_n h_approx_7 K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have h_set_eq_singleton : {n : Fin k → ℤ | linear_combination_units a β n = 0} = Set.univ := by
      ext n
      simp [linear_combination_units]
    rw [h_set_eq_singleton]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact zero_locus_well_behaved v_dvd_p h_b_le_c_n h_approx_7 a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
