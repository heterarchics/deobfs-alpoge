module
public import Proofs.specialization_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
open diophantine_approximation_height_bounds MvPolynomial

namespace eval_ratio_polynomial_multiplicative

variable (P : Pair)

theorem eval_mul_is_multiplicative (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    eval_ratio_polynomial P b (p * p') = eval_ratio_polynomial P b p * eval_ratio_polynomial P b p' := map_mul _ _ _

theorem eval_pow_is_multiplicative (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) (e : ℕ) :
    eval_ratio_polynomial P b (p ^ e) = eval_ratio_polynomial P b p ^ e := map_pow _ _ _

theorem eval_add_is_additive (b : Fin (P.M + 1)) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ) :
    eval_ratio_polynomial P b (p + p') = eval_ratio_polynomial P b p + eval_ratio_polynomial P b p' := map_add _ _ _

theorem eval_const_is_identity (b : Fin (P.M + 1)) (z : ℤ) : eval_ratio_polynomial P b (C z) = z := by
  simp [eval_ratio_polynomial]

theorem eval_ratio_polynomial_in_localization (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : eval_ratio_polynomial P b p ∈ P.fin2_decompose b := by
  have h : eval_ratio_polynomial P b p = aeval (fun i => P.x i / P.x b) (map (algebraMap ℤ ℚ) p) :=
    (aeval_map_algebraMap ℚ _ p).symm
  rw [h, Pair.fin2_decompose, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨_, rfl⟩

theorem element_has_common_denominator (b : Fin (P.M + 1)) {y : P.K} (hy : y ∈ P.fin2_decompose b) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, eval_ratio_polynomial P b p = E * y := by
  let A : Subalgebra ℚ P.K :=
    { carrier := {y | ∃ E : ℕ, 0 < E ∧ ∃ p : MvPolynomial (Fin (P.M + 1)) ℤ, eval_ratio_polynomial P b p = E * y}
      mul_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, p * p', ?_⟩
        rw [eval_mul_is_multiplicative, hp, hp']
        push_cast
        ring
      add_mem' := by
        rintro y z ⟨E, hE, p, hp⟩ ⟨F, hF, p', hp'⟩
        refine ⟨E * F, Nat.mul_pos hE hF, C (F : ℤ) * p + C (E : ℤ) * p', ?_⟩
        rw [eval_add_is_additive, eval_mul_is_multiplicative, eval_mul_is_multiplicative, eval_const_is_identity, eval_const_is_identity, hp, hp']
        push_cast
        ring
      algebraMap_mem' := fun r => by
        refine ⟨r.den, r.den_pos, C r.num, ?_⟩
        have hd : (r.den : P.K) ≠ 0 := by exact_mod_cast r.den_nz
        rw [eval_const_is_identity, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ hd] }
  have hle : P.fin2_decompose b ≤ A := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact ⟨1, one_pos, X i, by simp [eval_ratio_polynomial]⟩)
  exact hle hy

theorem finite_family_common_denominator {ι : Type*} [Fintype ι] (β : ι → Fin (P.M + 1)) (y : ι → P.K)
    (hy : ∀ i, y i ∈ P.fin2_decompose (β i)) :
    ∃ E : ℕ, 0 < E ∧ ∃ p : ι → MvPolynomial (Fin (P.M + 1)) ℤ, ∀ i, eval_ratio_polynomial P (β i) (p i) = E * y i := by
  classical
  choose E hE p hp using fun i => element_has_common_denominator P (β i) (hy i)
  refine ⟨∏ i, E i, Finset.prod_pos fun i _ => hE i,
    fun i => C ((∏ j ∈ Finset.univ.erase i, E j : ℕ) : ℤ) * p i, fun i => ?_⟩
  rw [eval_mul_is_multiplicative, eval_const_is_identity, hp i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  push_cast
  ring

theorem prime_spectrum_nonvanishing_condition (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.fin2_decompose b)) : P.not_in_prime_condition b q 0 :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using (P.fin2_decompose b).zero_mem⟩

theorem exists_denominator_clearing_family {ι : Type*} [Fintype ι] (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.fin2_decompose b))
    (y : ι → P.K) (hy : ∀ i, P.not_in_prime_condition b q (y i)) :
    ∃ s : P.fin2_decompose b, s ∉ q.asIdeal ∧ ∀ i, (s : P.K) * y i ∈ P.fin2_decompose b := by
  classical
  choose s hs hsy using hy
  refine ⟨∏ i, s i, ?_, fun i => ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨i, -, hi⟩
    exact hs i hi
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Subalgebra.coe_mul, mul_assoc]
    exact (P.fin2_decompose b).mul_mem (∏ j ∈ Finset.univ.erase i, s j).2 (hsy i)

theorem sum_truncation_beyond_bound {A : Type*} [AddCommMonoid A] {T T' : ℕ} (h : T ≤ T') (F : ℕ → A)
    (hF : ∀ a, T ≤ a → F a = 0) : ∑ a : Fin T', F a = ∑ a : Fin T, F a := by
  rw [Fin.sum_univ_eq_sum_range F T', Fin.sum_univ_eq_sum_range F T]
  exact (Finset.sum_subset (Finset.range_mono h) fun a _ ha => hF a (by simpa using ha)).symm

theorem lipschitz_local_bound {m k N : ℕ} {f : Fin N → P.K} (hf : ∀ i, P.decomposition_property m k (f i)) (b : Fin (P.M + 1))
    (q : PrimeSpectrum (P.fin2_decompose b)) :
    ∃ s : P.fin2_decompose b, s ∉ q.asIdeal ∧ ∃ S : MvPolynomial (Fin (P.M + 1)) ℤ, eval_ratio_polynomial P b S = s ∧
      ∃ (T : ℕ) (C : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ) (U : ℕ → Fin m → Fin P.n → P.K),
        (∀ T', T ≤ T' → ∀ i, eval_ratio_polynomial P b S * (f i / P.x b ^ k) =
          ∑ a : Fin T', eval_ratio_polynomial P b (C i a) * ∏ l, P.determinant_ratio (U a l)) ∧
        ∀ a l i, U a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
          eval_ratio_polynomial P b (S * P.g j ^ n) * U a l i = eval_ratio_polynomial P b p ∧
          eval_ratio_polynomial P b (S * P.g j ^ n) * (U a l i)⁻¹ = eval_ratio_polynomial P b p' := by
  classical
  choose t c u hc hu heq using fun i => hf i b q
  have hu' : ∀ i a e i', u i a e i' ≠ 0 ∧ ∀ j, ∃ n : ℕ,
      P.not_in_prime_condition b q (eval_ratio_polynomial P b (P.g j) ^ n * u i a e i') ∧
      P.not_in_prime_condition b q (eval_ratio_polynomial P b (P.g j) ^ n * (u i a e i')⁻¹) := hu
  choose kernel_nonzero n hn₁ hn₂ using hu'
  let ι := Σ i, Fin (t i)
  let y : (Fin N × ι) ⊕ ((ι × Fin m × Fin P.n × Fin P.r) ⊕ (ι × Fin m × Fin P.n × Fin P.r)) → P.K :=
    Sum.elim (fun z => if z.2.1 = z.1 then c z.2.1 z.2.2 else 0)
      (Sum.elim (fun z => eval_ratio_polynomial P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          u z.1.1 z.1.2 z.2.1 z.2.2.1)
        (fun z => eval_ratio_polynomial P b (P.g z.2.2.2) ^ n z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2 *
          (u z.1.1 z.1.2 z.2.1 z.2.2.1)⁻¹))
  have hy : ∀ z, P.not_in_prime_condition b q (y z) := by
    rintro (⟨i, x⟩ | ⟨x, l, i', j⟩ | ⟨x, l, i', j⟩)
    · show P.not_in_prime_condition b q (if x.1 = i then c x.1 x.2 else 0)
      split_ifs
      exacts [hc x.1 x.2, prime_spectrum_nonvanishing_condition P b q]
    · exact hn₁ x.1 x.2 l i' j
    · exact hn₂ x.1 x.2 l i' j
  obtain ⟨s₀, hs₀, h_denominator_clearing⟩ := exists_denominator_clearing_family P b q y hy
  obtain ⟨E, hE, p, hp⟩ := finite_family_common_denominator P (fun _ => b)
    (fun o => Option.elim o (s₀ : P.K) fun z => (s₀ : P.K) * y z)
    (by rintro (_ | z); exacts [s₀.2, h_denominator_clearing z])
  have hS : eval_ratio_polynomial P b (p none) = (E : P.K) * s₀ := hp none
  have hpz : ∀ z, eval_ratio_polynomial P b (p (some z)) = (E : P.K) * (s₀ * y z) := fun z => hp (some z)
  let e := Fintype.equivFin ι
  let main_construction_polynomial_degree_height_tower : Fin N → ℕ → MvPolynomial (Fin (P.M + 1)) ℤ := fun i a =>
    if h : a < Fintype.card ι then p (some (Sum.inl (i, e.symm ⟨a, h⟩))) else 0
  let psi_alpha : ι → Fin m → Fin P.n → P.K := fun x => u x.1 x.2
  let discrete_valuation_structure_root_group_frobenius : ℕ → Fin m → Fin P.n → P.K := fun a =>
    if h : a < Fintype.card ι then psi_alpha (e.symm ⟨a, h⟩) else fun _ _ => 1
  refine ⟨⟨_, eval_ratio_polynomial_in_localization P b (p none)⟩, ?_, p none, rfl, Fintype.card ι, main_construction_polynomial_degree_height_tower, discrete_valuation_structure_root_group_frobenius, ?_, ?_⟩
  · intro hmem
    have heq' : (⟨_, eval_ratio_polynomial_in_localization P b (p none)⟩ : P.fin2_decompose b) = (E : P.fin2_decompose b) * s₀ :=
      Subtype.ext (by show eval_ratio_polynomial P b (p none) = _; rw [hS]; norm_cast)
    rw [heq'] at hmem
    rcases q.isPrime.mem_or_mem hmem with h | h
    · have trunc_error_bound_2 : IsUnit (E : P.fin2_decompose b) := by
        have h0 : IsUnit (E : ℚ) := (Nat.cast_ne_zero.2 hE.ne').isUnit
        simpa using h0.map (algebraMap ℚ (P.fin2_decompose b))
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h trunc_error_bound_2)
    · exact hs₀ h
  · intro T' hT' i
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ a, Fintype.card ι ≤ a → eval_ratio_polynomial P b (main_construction_polynomial_degree_height_tower i a) * ∏ l, P.determinant_ratio (discrete_valuation_structure_root_group_frobenius a l) = 0 := by
      intro a ha
      simp [main_construction_polynomial_degree_height_tower, not_lt.2 ha, eval_ratio_polynomial]
    rw [sum_truncation_beyond_bound hT' (fun a => eval_ratio_polynomial P b (main_construction_polynomial_degree_height_tower i a) * ∏ l, P.determinant_ratio (discrete_valuation_structure_root_group_frobenius a l)) house_zero_eq_zero_house_function_and_theta_polynomials]
    calc eval_ratio_polynomial P b (p none) * (f i / P.x b ^ k)
        = (E : P.K) * s₀ * ∑ a, c i a * ∏ l, P.determinant_ratio (u i a l) := by rw [hS, ← heq i]
      _ = ∑ x : ι, (E : P.K) * s₀ * ((if x.1 = i then c x.1 x.2 else 0) * ∏ l, P.determinant_ratio (u x.1 x.2 l)) := by
          rw [← Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_eq_single i (fun i' hi' => by simp [hi'])]
          simp
      _ = ∑ a : Fin (Fintype.card ι), eval_ratio_polynomial P b (main_construction_polynomial_degree_height_tower i a) * ∏ l, P.determinant_ratio (discrete_valuation_structure_root_group_frobenius a l) := by
          refine Fintype.sum_equiv e _ _ fun x => ?_
          have hlt : ((e x : Fin (Fintype.card ι)) : ℕ) < Fintype.card ι := (e x).2
          have hx : e.symm ⟨(e x : ℕ), hlt⟩ = x := by simp
          have hC : main_construction_polynomial_degree_height_tower i (e x) = p (some (Sum.inl (i, x))) := by simp only [main_construction_polynomial_degree_height_tower, dif_pos hlt, hx]
          have hU : discrete_valuation_structure_root_group_frobenius (e x) = psi_alpha x := by simp only [discrete_valuation_structure_root_group_frobenius, dif_pos hlt, hx]
          beta_reduce
          rw [hC, hU, hpz]
          simp only [y, psi_alpha, Sum.elim_inl]
          ring
  · intro a l i'
    by_cases h : a < Fintype.card ι
    · have hU : discrete_valuation_structure_root_group_frobenius a = psi_alpha (e.symm ⟨a, h⟩) := by simp only [discrete_valuation_structure_root_group_frobenius, dif_pos h]
      rw [hU]
      refine ⟨kernel_nonzero _ _ l i', fun j => ⟨n (e.symm ⟨a,    h⟩).1 (e.symm ⟨a, h⟩).2 l i' j,
        p (some (Sum.inr (Sum.inl (e.symm ⟨a, h⟩,          l, i', j)))),
        p (some (Sum.inr (Sum.inr (e.symm ⟨a, h⟩,          l, i', j)))), ?_, ?_⟩⟩
      · rw [hpz, eval_mul_is_multiplicative, eval_pow_is_multiplicative, hS]
        simp only [y, psi_alpha, Sum.elim_inr, Sum.elim_inl]
        ring
      · rw [hpz, eval_mul_is_multiplicative, eval_pow_is_multiplicative, hS]
        simp only [y, psi_alpha, Sum.elim_inr]
        ring
    · have hU : discrete_valuation_structure_root_group_frobenius a = fun _ _ => 1 := by simp only [discrete_valuation_structure_root_group_frobenius, dif_neg h]
      rw [hU]
      exact ⟨one_ne_zero, fun j => ⟨0, p none   * P.g j ^ 0, p none * P.g j ^ 0, mul_one _,
        by rw [inv_one, mul_one]⟩⟩

end eval_ratio_polynomial_multiplicative

open eval_ratio_polynomial_multiplicative in
theorem decomposition_exists_under_growth_condition : eval_ratio_polynomial_multiplicative := by
  classical
  intro P m k N f hf
  choose s hs S hS T C U exp_nilpotent_intertiner hunit using fun b q => lipschitz_local_bound P hf b q
  have house_one_le_one_house_function_and_theta_polynomials : ∀ b, ∃ c : PrimeSpectrum (P.fin2_decompose b) →₀ P.fin2_decompose b, (c.sum fun q a => a • s b q) = 1 := by
    intro b
    have htop : Ideal.span (Set.range (s b)) = ⊤ := by
      by_contra kernel_nonzero
      obtain ⟨M', hM, hle⟩ := Ideal.exists_le_maximal _ kernel_nonzero
      exact hs b ⟨M', hM.isPrime⟩ (hle (Ideal.subset_span (Set.mem_range_self _)))
    have h1 : (1 : P.fin2_decompose b) ∈ Ideal.span (Set.range (s b)) := htop ▸ Submodule.mem_top
    exact Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  choose c hc using house_one_le_one_house_function_and_theta_polynomials
  let ι := Σ b, (c b).support
  obtain ⟨E, hE, R, hR⟩ := finite_family_common_denominator P (fun x : ι => x.1)
    (fun x => (c x.1 x.2 : P.K)) (fun x => (c x.1 x.2).2)
  let e := Fintype.equivFin ι
  refine ⟨{ finsupp_from_box := Fintype.card ι
            pseudo_rank_sum := Finset.univ.sup fun x : ι => T x.1 x.2
            fin2_decompose := fun t => (e.symm t).1
            s := fun t => S (e.symm t).1 (e.symm t).2
            r := fun t => R (e.symm t)
            den := E
            den_pos := hE
            partition := ?_
            c := fun t i a => C (e.symm t).1 (e.symm t).2 i a
            u := fun t a => U (e.symm t).1 (e.symm t).2 a
            expand := ?_
            unit := ?_ }⟩
  · intro b
    rw [Finset.sum_filter, Fintype.sum_equiv e.symm _
      (fun x : ι => if x.1 = b then eval_ratio_polynomial P b (R x * S x.1 x.2) else 0) (fun _ => rfl),
      Fintype.sum_sigma, Fintype.sum_eq_single b (fun b' hb' => by simp [hb'])]
    simp only [if_true]
    have h1 : ∑ q ∈ (c b).support, (c b q : P.K) * s b q = 1 := by
      have := congrArg (fun z : P.fin2_decompose b => (z : P.K)) (hc b)
      simpa [Finsupp.sum] using this
    calc ∑ q : (c b).support, eval_ratio_polynomial P b (R ⟨b, q⟩ * S b q)
        = ∑ q : (c b).support, (E : P.K) * ((c b q : P.K) * s b q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have period_pair_lattice_2 : eval_ratio_polynomial P b (R ⟨b, q⟩) = E * (c b q : P.K) := hR ⟨b, q⟩
          rw [eval_mul_is_multiplicative, period_pair_lattice_2, hS]
          ring
      _ = E := by
          rw [← Finset.mul_sum, Finset.sum_coe_sort (c b).support (fun q => (c b q : P.K) * s b q), h1, mul_one]
  · intro t i
    exact exp_nilpotent_intertiner _ _ _ (Finset.le_sup (f := fun x : ι => T x.1 x.2) (Finset.mem_univ (e.symm t))) i
  · intro t a l i
    exact hunit _ _ a l i

end bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms
