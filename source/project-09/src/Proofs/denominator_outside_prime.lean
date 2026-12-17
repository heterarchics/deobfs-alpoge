import Proofs.schanuel_height_framework

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial Module V.extended_scheme_height_properties

namespace prime_condition_prop

variable {K : Type} [Field K] [CharZero K]

def has_denominator_outside_prime (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def has_denominator_outside_prime_submodule (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem one_not_in_prime_ideal_wronskian_denominator_localization (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem prod_not_in_prime_ideal {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem denominator_condition_of_mem_subalgebra {y : K} (h : y ∈ A) : has_denominator_outside_prime A q y :=
  ⟨1, one_not_in_prime_ideal_wronskian_denominator_localization q, by simpa using h⟩

theorem has_denominator_outside_prime.mul {y y' : K} (h : has_denominator_outside_prime A q y) (h' : has_denominator_outside_prime A q y') : has_denominator_outside_prime A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_val_le_one_2⟩ := h'
  refine ⟨s * s', prod_not_in_prime_ideal hs hs', ?_⟩
  have := A.mul_mem hsy h_val_le_one_2
  push_cast
  convert this using 1
  ring

theorem denominator_condition_finset_prod {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, has_denominator_outside_prime A q (y i)) :
    has_denominator_outside_prime A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (denominator_condition_of_mem_subalgebra A.one_mem) h

theorem denominator_submodule_of_mem {L : Submodule A K} {y : K} (h : y ∈ L) : has_denominator_outside_prime_submodule A q L y :=
  ⟨1, one_not_in_prime_ideal_wronskian_denominator_localization q, by simpa using h⟩

theorem has_denominator_outside_prime_submodule.add {L : Submodule A K} {y y' : K} (h : has_denominator_outside_prime_submodule A q L y)
    (h' : has_denominator_outside_prime_submodule A q L y') : has_denominator_outside_prime_submodule A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_val_le_one_2⟩ := h'
  refine ⟨s * s', prod_not_in_prime_ideal hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s h_val_le_one_2)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem has_denominator_outside_prime_submodule.mul {L : Submodule A K} {c y : K} (hc : has_denominator_outside_prime A q c) (h : has_denominator_outside_prime_submodule A q L y) :
    has_denominator_outside_prime_submodule A q L (c * y) := by
  obtain ⟨s, hs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', prod_not_in_prime_ideal hs hs', ?_⟩
  have := L.smul_mem (⟨_, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem denominator_submodule_finset_sum {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, has_denominator_outside_prime_submodule A q L (y i)) : has_denominator_outside_prime_submodule A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (denominator_submodule_of_mem L.zero_mem) h

theorem mem_submodule_of_all_primes (L : Submodule A K) (y : K) (h : ∀ q, has_denominator_outside_prime_submodule A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have left_kernel_of_one_minus_eps : J = ⊤ := by
    by_contra left_kernel_of_one_minus_eps
    obtain ⟨m, hm, h_in_restrict_support⟩ := Ideal.exists_le_maximal J left_kernel_of_one_minus_eps
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (h_in_restrict_support (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := left_kernel_of_one_minus_eps ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem derivation_adjoin_linear_combination {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm integrality_result hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ integrality_result (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem derivation_local_ring_element {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : has_denominator_outside_prime _ q z) :
    ∃ c : ι → K, (∀ j, has_denominator_outside_prime _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, log_height_upper_bound_height_bounds_and_monotonicity⟩ := hz
  obtain ⟨c, hc, hD⟩ := derivation_adjoin_linear_combination u log_height_upper_bound_height_bounds_and_monotonicity
  obtain ⟨c', hc', hD'⟩ := derivation_adjoin_linear_combination u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, prod_not_in_prime_ideal hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ log_height_upper_bound_height_bounds_and_monotonicity (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem wronskian_substitution {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    matrix_determinant_algebraic_height_bounds_5 δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * matrix_determinant_algebraic_height_bounds_5 δ fun a => u (J a) := by
  unfold matrix_determinant_algebraic_height_bounds_5
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem span_membership_local_ring {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, has_denominator_outside_prime _ q (c a))
    (hz : ∀ a e i, has_denominator_outside_prime _ q (z a e i)) :
    has_denominator_outside_prime_submodule _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, matrix_determinant_algebraic_height_bounds_5 δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, matrix_determinant_algebraic_height_bounds_5 δ (z a e)) := by
  refine denominator_submodule_finset_sum _ _ fun a _ => has_denominator_outside_prime_submodule.mul (hc a) ?_
  choose C hC hCD using fun e i => derivation_local_ring_element u (hz a e i)
  have exp_nilpotent_intertiner : ∀ e, matrix_determinant_algebraic_height_bounds_5 δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * matrix_determinant_algebraic_height_bounds_5 δ fun i => u (J i) :=
    fun e => wronskian_substitution δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [exp_nilpotent_intertiner]
  rw [Finset.prod_univ_sum]
  refine denominator_submodule_finset_sum _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact has_denominator_outside_prime_submodule.mul (denominator_condition_finset_prod _ _ fun e _ => denominator_condition_finset_prod _ _ fun i _ => hC e i (I e i))
    (denominator_submodule_of_mem (Submodule.subset_span ⟨I, rfl⟩))

end prime_condition_prop

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
