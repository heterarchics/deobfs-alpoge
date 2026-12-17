module
public import Proofs.dual_height_implication
public import Proofs.hensel_valuation_divisibility_2
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual Polynomial IntermediateField
open scoped NNReal

namespace discriminant_real_arithmetic

theorem valuation_of_nat_le_one_dual_lift_valuations (s : ultrametric_data) (N : ℕ) : s.v N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_of_prime_power_minus_one (s : ultrametric_data) {n : ℕ} (hn : 0 < n) : s.v ((s.p ^ n - 1 : ℕ) : dual_algebraic_closure_Q) = 1 := by
  refine le_antisymm (valuation_of_nat_le_one_dual_lift_valuations s _) (not_lt.1 fun hlt => ?_)
  have hp1 : 1 ≤ s.p ^ n := Nat.one_le_pow _ _ s.prime.pos
  have hpn : s.v ((s.p ^ n : ℕ) : dual_algebraic_closure_Q) < 1 := by
    push_cast
    rw [map_pow]
    exact pow_lt_one₀ zero_le s.lt hn.ne'
  have h1 : (1 : dual_algebraic_closure_Q) = ((s.p ^ n : ℕ) : dual_algebraic_closure_Q) - ((s.p ^ n - 1 : ℕ) : dual_algebraic_closure_Q) := by
    rw [Nat.cast_sub hp1]
    ring
  have h2 := s.v.map_sub ((s.p ^ n : ℕ) : dual_algebraic_closure_Q) ((s.p ^ n - 1 : ℕ) : dual_algebraic_closure_Q)
  rw [← h1, map_one] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt hpn hlt))

def elements_fixed_by_frobenius_powers (s : ultrametric_data) : Set dual_algebraic_closure_Q := {d | ∃ n : ℕ, 0 < n ∧ d ^ s.p ^ n = d}

theorem subfield_closure_is_finite (hF : dual_structure_bundle) (s : ultrametric_data) : dense_subring s (Subfield.closure (elements_fixed_by_frobenius_powers s)) := by
  intro c hc
  obtain ⟨n, hn, hlt⟩ := (hF.dual_valuation_axioms_dual_height_bound_instances s).2.1 c hc
  have hq : 1 < s.p ^ n := Nat.one_lt_pow hn.ne' s.prime.one_lt
  set P : dual_algebraic_closure_Q[X] := X ^ s.p ^ n - X with hP
  have p_eq_maximal_ideal : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have heval : c ^ s.p ^ n - c = (P.roots.map fun d => c - d).prod := by
    have h := (IsAlgClosed.splits P).eval_eq_prod_roots c
    rw [p_eq_maximal_ideal.leadingCoeff, one_mul] at h
    simpa [hP] using h
  by_contra cubic_diophantine_bound_for_helper_fn
  push_neg at cubic_diophantine_bound_for_helper_fn
  have independent_on_Z : ∀ d ∈ P.roots, 1 ≤ s.v (c - d) := fun d hd => cubic_diophantine_bound_for_helper_fn d (Subfield.subset_closure ⟨n, hn, by
      have h := (mem_roots p_eq_maximal_ideal.ne_zero).1 hd
      simpa [hP, sub_eq_zero] using h⟩)
  have h1 : 1 ≤ s.v (c ^ s.p ^ n - c) := by
    rw [heval, map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hx
    exact independent_on_Z d hd
  exact absurd hlt (not_lt.2 h1)

theorem valuation_of_adjoin_root_of_unity {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data} {v : Valuation F ℝ≥0} {K : Subfield F}
    {π : dual_algebraic_closure_Q} (boolean_component_weight : ∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) (hK : fiber_data_structure s v K π) {N : ℕ} (hN : 0 < N)
    (hN1 : s.v (N : dual_algebraic_closure_Q) = 1) {y : F} (hy : y ^ N = 1) :
    ∀ x ∈ (adjoin K {y}).toSubfield, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n := by
  obtain ⟨h_level, pi_ne_zero_2, h_level_bound_2, hdisc⟩ := hK
  have hvy : v y = 1 := by
    have h : v y ^ N = 1 := by rw [← map_pow, hy, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hN.ne').1 h
  have hr0 : 0 < s.v π := (Valuation.pos_iff _).2 pi_ne_zero_2
  have key : ∀ r : K[X], aeval y r ≠ 0 → ∃ n : ℤ, v (aeval y r) = s.v π ^ n := by
    intro r hr
    have hf : aeval y (X ^ N - 1 : F[X]) = 0 := by simp [hy]
    have hf' : v (aeval y (derivative (X ^ N - 1 : F[X]))) = 1 := by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, aeval_C, map_pow, aeval_X,
        map_mul, map_pow, hvy, one_pow, mul_one]
      rw [show algebraMap F F (N : F) = algebraMap dual_algebraic_closure_Q F (N : dual_algebraic_closure_Q) by simp, boolean_component_weight, hN1]
    have hfc : ∀ i, v (algebraMap F F ((X ^ N - 1 : F[X]).coeff i)) ≤ 1 := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      split_ifs <;> simp
    have hfK : ∀ i, (X ^ N - 1 : F[X]).coeff i ∈ K := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp)
    have h_alg_map_in_e : ∀ i, (r.map (algebraMap K F)).coeff i ∈ K := fun i => by
      rw [coeff_map]
      exact (r.coeff i).2
    have hc : aeval y (r.map (algebraMap K F)) ≠ 0 := by
      rwa [aeval_map_algebraMap]
    obtain ⟨m, n, α, β, -, hα, hβ, e⟩ := hensel_field_version_divisibility v y (E := F) hf hf' hfc hvy.le
      (K₀ := K) hfK (ϖ := algebraMap dual_algebraic_closure_Q F π) h_level (by simpa [boolean_component_weight] using hr0) (by simpa [boolean_component_weight] using h_level_bound_2)
      (fun x hx hx0 => by
        obtain ⟨k, hk⟩ := hdisc x hx hx0
        exact ⟨k, by simpa [boolean_component_weight] using hk⟩) h_alg_map_in_e hc
    rw [aeval_map_algebraMap] at e
    have h := congrArg v e
    simp only [map_mul, map_pow, hα, hβ, mul_one, Algebra.algebraMap_self, RingHom.id_apply, boolean_component_weight] at h
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, ← h, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  intro x hx hx0
  rw [IntermediateField.mem_toSubfield, mem_adjoin_simple_iff] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have ha : aeval y a ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hb : aeval y b ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  obtain ⟨i, hi⟩ := key a ha
  obtain ⟨j, hj⟩ := key b hb
  exact ⟨i - j, by rw [map_div₀, hi, hj, zpow_sub₀ hr0.ne']⟩

def taylor_trailing_degree_at_root (s : ultrametric_data) (n : ℕ) : ℕ := s.p ^ (n + 1).factorial - 1

theorem prime_power_factorial_minus_one_positive (s : ultrametric_data) (n : ℕ) : 0 < taylor_trailing_degree_at_root s n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.factorial_pos _).ne' s.prime.one_lt)

theorem divisibility_of_prime_power_minus_one (p k m : ℕ) : p ^ k - 1 ∣ p ^ (k * m) - 1 := by
  simpa only [one_pow, pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ k) 1 m

end discriminant_real_arithmetic

open discriminant_real_arithmetic in
public theorem main_result_91 : discriminant_prime_bound := by
  intro hF s
  refine ⟨Subfield.closure (elements_fixed_by_frobenius_powers s), subfield_closure_is_finite hF s, fun F _ _ v K π boolean_component_weight hK => ?_⟩
  classical
  have hprim : ∀ n : ℕ, ∃ ξ : dual_algebraic_closure_Q, IsPrimitiveRoot ξ (taylor_trailing_degree_at_root s n) := fun n => by
    haveI : NeZero ((taylor_trailing_degree_at_root s n : ℕ) : dual_algebraic_closure_Q) := ⟨Nat.cast_ne_zero.2 (prime_power_factorial_minus_one_positive s n).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot dual_algebraic_closure_Q (taylor_trailing_degree_at_root s n)
  choose ξ hξ using hprim
  have house_pow_le_pow_house : ∀ n (d : dual_algebraic_closure_Q), d ^ taylor_trailing_degree_at_root s n = 1 → ∃ i, ξ n ^ i = d := fun n d hd => by
    haveI : NeZero (taylor_trailing_degree_at_root s n) := ⟨(prime_power_factorial_minus_one_positive s n).ne'⟩
    obtain ⟨i, -, hi⟩ := (hξ n).eq_pow_of_pow_eq_one hd
    exact ⟨i, hi⟩
  let T : ℕ → Subfield F := fun n => (adjoin K {algebraMap dual_algebraic_closure_Q F (ξ n)}).toSubfield
  have hT : ∀ n (d : dual_algebraic_closure_Q), d ^ taylor_trailing_degree_at_root s n = 1 → algebraMap dual_algebraic_closure_Q F d ∈ T n := fun n d hd => by
    obtain ⟨i, rfl⟩ := house_pow_le_pow_house n d hd
    rw [map_pow]
    exact pow_mem (subset_adjoin K _ (Set.mem_singleton _)) i
  have hmono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hdvd : taylor_trailing_degree_at_root s n ∣ taylor_trailing_degree_at_root s (n + 1) := by
      have h := divisibility_of_prime_power_minus_one s.p (n + 1).factorial (n + 2)
      rwa [mul_comm, ← Nat.factorial_succ] at h
    have hmem : algebraMap dual_algebraic_closure_Q F (ξ n) ∈ adjoin K {algebraMap dual_algebraic_closure_Q F (ξ (n + 1))} := by
      obtain ⟨k, hk⟩ := hdvd
      exact hT (n + 1) (ξ n) (by rw [hk, pow_mul, (hξ n).pow_eq_one, one_pow])
    intro x hx
    exact adjoin_simple_le_iff.2 hmem hx
  have hdir : Directed (· ≤ ·) T := hmono.directed_le
  have hK0 : ∀ x ∈ K, x ∈ T 0 := fun x hx => by
    change x ∈ adjoin K _
    exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
  have hroots : Subfield.closure (elements_fixed_by_frobenius_powers s) ≤ (⨆ n, T n).comap (algebraMap dual_algebraic_closure_Q F) := by
    rw [Subfield.closure_le]
    rintro d ⟨k, hk, hd⟩
    change algebraMap dual_algebraic_closure_Q F d ∈ ⨆ n, T n
    rw [Subfield.mem_iSup_of_directed hdir]
    by_cases moller_character_formula : d = 0
    · exact ⟨0, by rw [moller_character_formula, map_zero]; exact zero_mem _⟩
    refine ⟨k - 1, hT (k - 1) d ?_⟩
    have from_membership : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hdvd : s.p ^ k - 1 ∣ taylor_trailing_degree_at_root s (k - 1) := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hk le_rfl
      unfold taylor_trailing_degree_at_root
      rw [from_membership, hm]
      exact divisibility_of_prime_power_minus_one s.p k m
    have house_one_le_one_house_function_and_theta_polynomials : d ^ (s.p ^ k - 1) = 1 := by
      have hp1 : 1 ≤ s.p ^ k := Nat.one_le_pow _ _ s.prime.pos
      have h : d * d ^ (s.p ^ k - 1) = d * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp1, hd]
      exact mul_left_cancel₀ moller_character_formula h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, house_one_le_one_house_function_and_theta_polynomials, one_pow]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : Subfield.closure ((K : Set F) ∪ algebraMap dual_algebraic_closure_Q F '' Subfield.closure (elements_fixed_by_frobenius_powers s)) ≤
      ⨆ n, T n := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact (le_iSup T 0) (hK0 x hx)
    · exact hroots hd
  refine ⟨Subfield.subset_closure (Or.inl hK.1), hK.2.1, hK.2.2.1, fun x hx hx0 => ?_⟩
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hdir).1 (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat hx)
  exact valuation_of_adjoin_root_of_unity boolean_component_weight hK (prime_power_factorial_minus_one_positive s n) (valuation_of_prime_power_minus_one s (Nat.factorial_pos _))
    (by rw [← map_pow, (hξ n).pow_eq_one, map_one]) x hn hx0

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
