module
public import Proofs.gaussian_theta_index_types

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open MvPolynomial

section section_ctx

variable {σ : Type*}

def sum_abs_coefficients_gaussian_theta_transformations (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

def bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (D B : ℕ) (p : MvPolynomial σ ℤ) : Prop := p.totalDegree ≤ D ∧ sum_abs_coefficients_gaussian_theta_transformations p ≤ B

theorem sum_abs_coefficients_extend_support {p : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : sum_abs_coefficients_gaussian_theta_transformations p = ∑ m ∈ s, (p.coeff m).natAbs := by
  unfold sum_abs_coefficients_gaussian_theta_transformations
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, Int.natAbs_zero]

theorem coeff_abs_le_sum_abs_coefficients (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ sum_abs_coefficients_gaussian_theta_transformations p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

@[simp] theorem sum_abs_coefficients_zero : sum_abs_coefficients_gaussian_theta_transformations (0 : MvPolynomial σ ℤ) = 0 := by
  simp [sum_abs_coefficients_gaussian_theta_transformations]

theorem sum_abs_coefficients_monomial (m : σ →₀ ℕ) (c : ℤ) :
    sum_abs_coefficients_gaussian_theta_transformations (monomial m c : MvPolynomial σ ℤ) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sum_abs_coefficients_gaussian_theta_transformations]
  · simp [sum_abs_coefficients_gaussian_theta_transformations, support_monomial, hc]

theorem sum_abs_coefficients_add_le_gaussian_theta_transformations (p q : MvPolynomial σ ℤ) :
    sum_abs_coefficients_gaussian_theta_transformations (p + q) ≤ sum_abs_coefficients_gaussian_theta_transformations p + sum_abs_coefficients_gaussian_theta_transformations q := by
  classical
  rw [sum_abs_coefficients_extend_support (s := p.support ∪ q.support) support_add,
    sum_abs_coefficients_extend_support (s := p.support ∪ q.support) Finset.subset_union_left,
    sum_abs_coefficients_extend_support (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

@[simp] theorem sum_abs_coefficients_neg (p : MvPolynomial σ ℤ) : sum_abs_coefficients_gaussian_theta_transformations (-p) = sum_abs_coefficients_gaussian_theta_transformations p := by
  simp [sum_abs_coefficients_gaussian_theta_transformations, support_neg]

theorem sum_abs_coefficients_finset_sum_le_gaussian_theta_transformations {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_abs_coefficients_gaussian_theta_transformations (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_abs_coefficients_gaussian_theta_transformations (f i) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (sum_abs_coefficients_add_le_gaussian_theta_transformations _ _).trans (Nat.add_le_add_left ih _)

theorem sum_abs_coefficients_mul_le (p q : MvPolynomial σ ℤ) :
    sum_abs_coefficients_gaussian_theta_transformations (p * q) ≤ sum_abs_coefficients_gaussian_theta_transformations p * sum_abs_coefficients_gaussian_theta_transformations q := by
  classical
  have hp := p.as_sum
  have hq := q.as_sum
  calc sum_abs_coefficients_gaussian_theta_transformations (p * q)
      = sum_abs_coefficients_gaussian_theta_transformations ((∑ i ∈ p.support, monomial i (p.coeff i)) *
          ∑ j ∈ q.support, monomial j (q.coeff j)) := by rw [← hp, ← hq]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support,
          sum_abs_coefficients_gaussian_theta_transformations (monomial i (p.coeff i) * monomial j (q.coeff j)) := by
        rw [Finset.sum_mul_sum]
        exact (sum_abs_coefficients_finset_sum_le_gaussian_theta_transformations _ _).trans (Finset.sum_le_sum fun i _ => sum_abs_coefficients_finset_sum_le_gaussian_theta_transformations _ _)
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        simp [sum_abs_coefficients_monomial, Int.natAbs_mul]
    _ = sum_abs_coefficients_gaussian_theta_transformations p * sum_abs_coefficients_gaussian_theta_transformations q := by rw [sum_abs_coefficients_gaussian_theta_transformations, sum_abs_coefficients_gaussian_theta_transformations, Finset.sum_mul_sum]

theorem multivariate_polynomial_support_card_bound [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  calc p.support.card
      ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => ?_)
          (fun m _ m' _ h => DFunLike.coe_injective h)
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range]
        dsimp only
        have h2 := le_totalDegree (Finset.mem_coe.mp hm)
        have h1 : m i ≤ m.sum fun _ e => e := by
          by_cases hi : i ∈ m.support
          · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]
            exact Nat.zero_le _
        omega
    _ = (p.totalDegree + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

end section_ctx

namespace bounded_degree_and_coeff_sum_gaussian_theta_transformations_3

variable {σ : Type*} {D D' B B' : ℕ} {p q : MvPolynomial σ ℤ}

theorem mono (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (hD : D ≤ D') (hB : B ≤ B') : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D' B' p :=
  ⟨h.1.trans hD, h.2.trans hB⟩

theorem coeff_le_bound (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (m : σ →₀ ℕ) : |p.coeff m| ≤ B := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (coeff_abs_le_sum_abs_coefficients p m).trans h.2

theorem zero_2 (D B : ℕ) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B (0 : MvPolynomial σ ℤ) := by
  exact ⟨by simp, by simp⟩

theorem one_2 (D : ℕ) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [← C_1, C_apply, sum_abs_coefficients_monomial]
  rfl

theorem valuation_int_cast (D : ℕ) (c : ℤ) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D c.natAbs (c : MvPolynomial σ ℤ) := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  refine ⟨by rw [totalDegree_C]; exact Nat.zero_le _, ?_⟩
  rw [C_apply, sum_abs_coefficients_monomial]

theorem X (i : σ) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  have : (MvPolynomial.X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 := rfl
  rw [this, sum_abs_coefficients_monomial]
  rfl

theorem add (hp : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (hq : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D' B' q) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (max D D') (B + B') (p + q) := by
  exact ⟨(totalDegree_add _ _).trans (max_le_max hp.1 hq.1),
    (sum_abs_coefficients_add_le_gaussian_theta_transformations _ _).trans (Nat.add_le_add hp.2 hq.2)⟩

theorem int_neg_primrec (hp : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B (-p) := by
  exact ⟨by rw [totalDegree_neg]; exact hp.1, by rw [sum_abs_coefficients_neg]; exact hp.2⟩

theorem sub_2 (hp : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (hq : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D' B' q) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (max D D') (B + B') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.int_neg_primrec

theorem mul (hp : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (hq : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D' B' q) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (D + D') (B * B') (p * q) := by
  exact ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1),
    (sum_abs_coefficients_mul_le _ _).trans (Nat.mul_le_mul hp.2 hq.2)⟩

theorem pow (hp : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B p) (n : ℕ) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (n * D) (B ^ n) (p ^ n) := by
  induction n with
  | zero => simpa using one_2 (σ := σ) 0
  | succ n ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul]
    exact ih.mul hp

theorem finsum_x {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B (f i)) : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D (s.card * B) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_2 (σ := σ) D 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by simp) (by rw [add_mul, one_mul, add_comm])

theorem finset_prod_x {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B (f i)) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (s.card * D) (B ^ s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_2 (σ := σ) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h' := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact h'.mono (by rw [add_mul, one_mul, add_comm]) (by rw [pow_succ, mul_comm])

theorem det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B (M i j)) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (Fintype.card n * D) ((Fintype.card n).factorial * B ^ Fintype.card n) M.det := by
  rw [Matrix.det_apply']
  have log_height_bound_2 : ∀ s : Equiv.Perm n, bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (Fintype.card n * D) (B ^ Fintype.card n)
      (((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℤ) * ∏ i, M (s i) i) := by
    intro s
    have h1 := (valuation_int_cast (σ := σ) 0 (Equiv.Perm.sign s : ℤ)).mul
      (finset_prod_x Finset.univ (fun i => M (s i) i) fun i _ => h (s i) i)
    simpa [Int.units_natAbs] using h1
  have h2 := finsum_x Finset.univ _ fun s _ => log_height_bound_2 s
  simpa [Fintype.card_perm] using h2

theorem height_of_degree_coeff [Fintype σ] (hD : p.totalDegree ≤ D) (hB : ∀ m, |p.coeff m| ≤ B) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D ((D + 1) ^ Fintype.card σ * B) p := by
  refine ⟨hD, ?_⟩
  calc sum_abs_coefficients_gaussian_theta_transformations p ≤ ∑ _m ∈ p.support, B := Finset.sum_le_sum fun m _ => by
          have := hB m
          rw [Int.abs_eq_natAbs] at this
          exact_mod_cast this
    _ = p.support.card * B := by simp
    _ ≤ (p.totalDegree + 1) ^ Fintype.card σ * B := Nat.mul_le_mul_right _ (multivariate_polynomial_support_card_bound p)
    _ ≤ (D + 1) ^ Fintype.card σ * B :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

end bounded_degree_and_coeff_sum_gaussian_theta_transformations_3

section h_section_3

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem weight_le_sum_exponents (m : ι →₀ ℕ) : weighted_sum_of_finsupp_gaussian_theta_transformations T m ≤ m.sum fun _ e => e := by
  unfold weighted_sum_of_finsupp_gaussian_theta_transformations Finsupp.sum
  exact Finset.sum_le_sum fun i _ => by dsimp only; split_ifs <;> omega

theorem taylor_coeff_le_total_degree (E : MvPolynomial ι ℤ) :
    max_degree_under_predicate T E ≤ E.totalDegree := by
  unfold max_degree_under_predicate
  exact Finset.sup_le fun m hm => (weight_le_sum_exponents T m).trans (le_totalDegree hm)

theorem bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.mv_bounded_trunc {D B : ℕ} {E : MvPolynomial ι ℤ} (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B E) (n : ι) (K : ℕ) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (D + K) B (mv_bounded_trunc T n K E) := by
  refine ⟨?_, ?_⟩
  · unfold bounded_height_framework.gaussian_theta_transformations.mv_bounded_trunc
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl]
    have h1 := le_totalDegree hm
    have h2 := h.1
    have h3 : (m.sum fun _ => id) = m.sum fun _ e => e := rfl
    have h4 : id (K - weighted_sum_of_finsupp_gaussian_theta_transformations T m) = K - weighted_sum_of_finsupp_gaussian_theta_transformations T m := rfl
    omega
  · unfold bounded_height_framework.gaussian_theta_transformations.mv_bounded_trunc
    refine (sum_abs_coefficients_finset_sum_le_gaussian_theta_transformations _ _).trans ?_
    simp only [sum_abs_coefficients_monomial]
    exact h.2

theorem bounded_degree_and_coeff_sum_gaussian_theta_transformations_3.shift_degree_to_sup_n {D B : ℕ} {E : MvPolynomial ι ℤ} (h : bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 D B E) (n : ι) :
    bounded_degree_and_coeff_sum_gaussian_theta_transformations_3 (2 * D) B (shift_degree_to_sup_n T n E) := by
  have h1 := h.mv_bounded_trunc T n (max_degree_under_predicate T E)
  have h2 := taylor_coeff_le_total_degree T E
  have h3 := h.1
  exact h1.mono (by omega) le_rfl

end h_section_3

end bounded_height_framework.gaussian_theta_transformations

