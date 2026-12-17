module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

namespace vanishing_power_sums_2

def x_times_derivative (p : ℝ[X]) : ℝ[X] := Polynomial.X * Polynomial.derivative p

theorem iterated_x_times_derivative_monomial {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → ℝ) (j : ℕ) :
    x_times_derivative^[j] (∑ i ∈ s, Polynomial.monomial (e i) (c i)) =
      ∑ i ∈ s, Polynomial.monomial (e i) ((e i : ℝ) ^ j * c i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [x_times_derivative, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_monomial]
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · simp [h]
    · rw [Polynomial.X_mul_monomial, Nat.sub_add_cancel h]
      congr 1
      ring

theorem rootMultiplicity_iterated_derivative {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    k ≤ p.rootMultiplicity a ↔ ∀ j < k, (x_times_derivative^[j] p).eval a = 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    by_cases hr : p.IsRoot a
    · have hd : Polynomial.derivative p ≠ 0 := by
        intro h0
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (Polynomial.derivative_eq_zero.1 h0)
        apply hp
        rw [hc] at hr ⊢
        simpa using hr
      have hX : x_times_derivative p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hd
      have hm : (x_times_derivative p).rootMultiplicity a = p.rootMultiplicity a - 1 := by
        rw [x_times_derivative, Polynomial.rootMultiplicity_mul hX,
          Polynomial.derivative_rootMultiplicity_of_root hr,
          Polynomial.rootMultiplicity_eq_zero (by simpa using ha), zero_add]
      have hpos : 0 < p.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hp).2 hr
      constructor
      · intro h j hj
        rcases j with _ | j
        · simpa using hr
        · rw [Function.iterate_succ_apply]
          exact (ih hX).1 (by omega) j (by omega)
      · intro h
        have := (ih hX).2 fun j hj => by
          simpa [Function.iterate_succ_apply] using h (j + 1) (by omega)
        omega
    · rw [Polynomial.rootMultiplicity_eq_zero hr]
      constructor
      · intro h
        omega
      · intro h
        exact absurd (by simpa using h 0 (by omega)) hr

def vanishing_power_sums {ι : Type*} (s : Finset ι) (c e x : ι → ℝ) (k : ℕ) : Prop :=
  ∀ j < k, ∑ i ∈ s, c i * e i ^ j * x i = 0

theorem vanishing_power_sums_iff_polynomials {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ} :
    vanishing_power_sums s c e x k ↔
      ∀ P : ℝ[X], P.natDegree < k → ∑ i ∈ s, c i * P.eval (e i) * x i = 0 := by
  constructor
  · intro h P hP
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' := h n (by rw [Finset.mem_range] at hn; omega)
    calc ∑ i ∈ s, c i * (P.coeff n * e i ^ n) * x i
        = P.coeff n * ∑ i ∈ s, c i * e i ^ n * x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hn', mul_zero]
  · intro h j hj
    simpa using h (Polynomial.X ^ j) (by simpa using hj)

theorem vanishing_power_sums_affine_invariance {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ}
    (h : vanishing_power_sums s c e x k) (α β : ℝ) : vanishing_power_sums s c (fun i => α * e i + β) x k := by
  rw [vanishing_power_sums_iff_polynomials] at h ⊢
  intro P hP
  have hq : (P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)).natDegree ≤ P.natDegree := by
    calc _ ≤ P.natDegree * (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
      _ = P.natDegree := mul_one _
  simpa using h _ (lt_of_le_of_lt hq hP)

theorem vanishing_power_sums_congr {ι : Type*} {s : Finset ι} {c e e' x x' : ι → ℝ} {k : ℕ}
    (he : ∀ i ∈ s, e i = e' i) (hx : ∀ i ∈ s, x i = x' i) :
    vanishing_power_sums s c e x k ↔ vanishing_power_sums s c e' x' k := by
  unfold vanishing_power_sums
  have key : ∀ j, ∑ i ∈ s, c i * e i ^ j * x i = ∑ i ∈ s, c i * e' i ^ j * x' i := fun j =>
    Finset.sum_congr rfl fun i hi => by rw [he i hi, hx i hi]
  simp_rw [key]

theorem vanishing_power_sums_scaling {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ} {K : ℝ}
    (hK : K ≠ 0) : vanishing_power_sums s c e (fun i => K * x i) k ↔ vanishing_power_sums s c e x k := by
  unfold vanishing_power_sums
  have key : ∀ j, ∑ i ∈ s, c i * e i ^ j * (K * x i) = K * ∑ i ∈ s, c i * e i ^ j * x i :=
    fun j => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key, mul_eq_zero, hK, false_or]

theorem rootMultiplicity_monomial_sum {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → ℝ) {a : ℝ}
    (ha : a ≠ 0) (h0 : ∑ i ∈ s, Polynomial.monomial (e i) (c i) ≠ 0) (k : ℕ) :
    k ≤ (∑ i ∈ s, Polynomial.monomial (e i) (c i)).rootMultiplicity a ↔
      vanishing_power_sums s c (fun i => (e i : ℝ)) (fun i => a ^ e i) k := by
  rw [rootMultiplicity_iterated_derivative h0 ha, vanishing_power_sums]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [iterated_x_times_derivative_monomial, Polynomial.eval_finsetSum]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.eval_monomial]
  ring

theorem reindexed_monomial_sum_ne_zero {ι : Type*} {s : Finset ι} (e : ι → ℕ) (c : ι → ℝ)
    (he : Set.InjOn e s) {i₀ : ι} (hi₀ : i₀ ∈ s) (hc : c i₀ ≠ 0) :
    ∑ i ∈ s, Polynomial.monomial (e i) (c i) ≠ 0 := by
  intro h
  apply hc
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (e i₀)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀ (fun b hb hb₀ => by
      have kernel_nonzero : e b ≠ e i₀ := fun h' => hb₀ (he hb hi₀ h')
      simp [kernel_nonzero]) (fun h' => absurd hi₀ h')] at hcoeff
  simpa using hcoeff

theorem monomial_sum_map_rat_to_real {ι : Type*} (s : Finset ι) (e : ι → ℕ) (g : ι → ℚ) :
    (∑ i ∈ s, Polynomial.monomial (e i) (g i)).map (algebraMap ℚ ℝ) =
      ∑ i ∈ s, Polynomial.monomial (e i) ((g i : ℝ)) := by
  simp [Polynomial.map_sum]

theorem finsupp_swap_zero (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
  simp

theorem finsupp_swap_one (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
  simp

theorem weight_swap_inverse {lam : ℚ} (is_homogeneous_2 : lam ≠ 0) (m : Fin 2 →₀ ℕ) :
    wt (1 / lam) (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) = wt lam m / lam := by
  simp only [wt, finsupp_swap_zero, finsupp_swap_one]
  field_simp
  ring

theorem weight_determines_finsupp_vanishing_power_sums {lam : ℚ} (is_homogeneous_2 : lam ≠ 0) {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m')
    (height_zero_one_bound : m 0 = m' 0 ∨ m 1 = m' 1) : m = m' := by
  simp only [wt] at h
  have key : m 0 = m' 0 ∧ m 1 = m' 1 := by
    rcases height_zero_one_bound with h0 | h1
    · refine ⟨h0, ?_⟩
      rw [h0] at h
      exact_mod_cast add_left_cancel h
    · refine ⟨?_, h1⟩
      rw [h1] at h
      exact_mod_cast mul_right_cancel₀ is_homogeneous_2 (add_right_cancel h)
  ext i
  fin_cases i
  · exact key.1
  · exact key.2

theorem conjugate_pair_swap {f : lie_adjoint_and_bilinear_forms} {lam μ : ℚ} (h : good_configuration_coupling_entropy_bounds f lam μ) (is_homogeneous_2 : 0 < lam) :
    good_configuration_coupling_entropy_bounds (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) := by
  obtain ⟨hle, m, hm, h_mu_bound_2⟩ := h
  rw [good_configuration_coupling_entropy_bounds, support_rename_of_injective (Equiv.injective _)]
  refine ⟨fun m' hm' => ?_, Finsupp.mapDomain (Equiv.swap 0 1) m, Finset.mem_image_of_mem _ hm,
    by rw [weight_swap_inverse is_homogeneous_2.ne', h_mu_bound_2]⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
  rw [weight_swap_inverse is_homogeneous_2.ne']
  exact div_le_div_of_nonneg_right (hle m hm) is_homogeneous_2.le

theorem conjugate_pair_swap_monomial (f : lie_adjoint_and_bilinear_forms) {lam : ℚ} (is_homogeneous_2 : lam ≠ 0) (μ : ℚ) :
    of_option (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) =
      ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 1) (f.coeff m) := by
  unfold of_option
  rw [support_rename_of_injective (Equiv.injective _), Finset.filter_image,
    Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective (Equiv.injective _) h]
  refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun m _ => ?_
  · rw [weight_swap_inverse is_homogeneous_2, div_left_inj' is_homogeneous_2]
  · rw [coeff_rename_mapDomain _ (Equiv.injective _), finsupp_swap_zero]

end vanishing_power_sums_2

open vanishing_power_sums_2 in
theorem variable_swap_valuation_identity_main : variable_swap_valuation_identity := by
  intro f lam μ a htop is_homogeneous_2 ha
  have h_lam_nonneg : lam ≠ 0 := is_homogeneous_2.ne'
  refine ⟨conjugate_pair_swap htop is_homogeneous_2, ?_⟩
  set S := f.support.filter (fun m => wt lam m = μ)
  have hF : (of_option f lam μ).map (algebraMap ℚ ℝ) =
      ∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ)) := monomial_sum_map_rat_to_real _ _ _
  have hG : (of_option (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam)).map (algebraMap ℚ ℝ) =
      ∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ)) := by
    rw [conjugate_pair_swap_monomial f h_lam_nonneg]
    exact monomial_sum_map_rat_to_real _ _ _
  have hw : ∀ m ∈ S, (m 1 : ℝ) = μ - m 0 * lam := by
    intro m hm
    have h1 : ((wt lam m : ℚ) : ℝ) = (μ : ℝ) := by rw [(Finset.mem_filter.1 hm).2]
    simp only [wt, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at h1
    linarith
  obtain ⟨m₀, hm₀, h_top_component⟩ := htop.2
  have h_max_image_2 : m₀ ∈ S := Finset.mem_filter.2 ⟨hm₀, h_top_component⟩
  have hc₀ : (f.coeff m₀ : ℝ) ≠ 0 := by exact_mod_cast (MvPolynomial.mem_support_iff.1 hm₀)
  have hinj : ∀ i : Fin 2, (i = 0 ∨ i = 1) → Set.InjOn (fun m : Fin 2 →₀ ℕ => m i) S := by
    intro i hi m hm m' hm' hmm
    refine weight_determines_finsupp_vanishing_power_sums h_lam_nonneg
      (((Finset.mem_filter.1 hm).2).trans ((Finset.mem_filter.1 hm').2).symm) ?_
    rcases hi with rfl | rfl
    · exact Or.inl hmm
    · exact Or.inr hmm
  have hF0 := reindexed_monomial_sum_ne_zero (fun m : Fin 2 →₀ ℕ => m 0) (fun m => (f.coeff m : ℝ))
    (hinj 0 (Or.inl rfl)) h_max_image_2 hc₀
  have h_min_spec := reindexed_monomial_sum_ne_zero (fun m : Fin 2 →₀ ℕ => m 1) (fun m => (f.coeff m : ℝ))
    (hinj 1 (Or.inr rfl)) h_max_image_2 hc₀
  have hb : 0 < a ^ (-(1 / lam : ℝ)) := Real.rpow_pos_of_pos ha _
  have h_diophantine_result : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ))).rootMultiplicity a ↔
      vanishing_power_sums S (fun m => (f.coeff m : ℝ)) (fun m => (m 0 : ℝ)) (fun m => a ^ m 0) k :=
    rootMultiplicity_monomial_sum S (fun m => m 0) _ ha.ne' hF0
  have h_g_le_k : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ))).rootMultiplicity
      (a ^ (-(1 / lam : ℝ))) ↔ vanishing_power_sums S (fun m => (f.coeff m : ℝ)) (fun m => (m 1 : ℝ))
        (fun m => (a ^ (-(1 / lam : ℝ))) ^ m 1) k :=
    rootMultiplicity_monomial_sum S (fun m => m 1) _ hb.ne' h_min_spec
  have hx : ∀ m ∈ S, (a ^ (-(1 / lam : ℝ))) ^ m 1 = a ^ (-((μ : ℝ) / lam)) * a ^ m 0 := by
    intro m hm
    rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast a (m 0), ← Real.rpow_add ha, hw m hm]
    congr 1
    field_simp
    ring
  have he : ∀ m ∈ S, (m 1 : ℝ) = -(lam : ℝ) * m 0 + μ := fun m hm => by rw [hw m hm]; ring
  have hK : a ^ (-((μ : ℝ) / lam)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have key : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ))).rootMultiplicity
      (a ^ (-(1 / lam : ℝ))) ↔
      k ≤ (∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ))).rootMultiplicity a := by
    intro k
    rw [h_g_le_k, h_diophantine_result, vanishing_power_sums_congr he hx, vanishing_power_sums_scaling hK]
    constructor
    · intro h
      refine (vanishing_power_sums_congr (fun m _ => ?_) (fun _ _ => rfl)).1
        (vanishing_power_sums_affine_invariance h (-1 / (lam : ℝ)) ((μ : ℝ) / lam))
      field_simp
      ring
    · intro h
      exact vanishing_power_sums_affine_invariance h _ _
  unfold summand_weight
  rw [hF, hG]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
