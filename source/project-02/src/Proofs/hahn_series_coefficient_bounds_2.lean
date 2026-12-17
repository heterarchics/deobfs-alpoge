import Proofs.seminorm_closure_implications

noncomputable section

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

private def finsupp_total_degree_hahn_series_coefficient_bounds {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma weight_add_finsupp {σ : Type} (a b : σ →₀ ℕ) : finsupp_total_degree_hahn_series_coefficient_bounds (a + b) = finsupp_total_degree_hahn_series_coefficient_bounds a + finsupp_total_degree_hahn_series_coefficient_bounds b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma weight_option_split {σ : Type} (m : Option σ →₀ ℕ) : finsupp_total_degree_hahn_series_coefficient_bounds m = m none + finsupp_total_degree_hahn_series_coefficient_bounds m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def masked_perturbed_ratio_flat_main_constructions {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ finsupp_total_degree_hahn_series_coefficient_bounds m

private lemma weighted_sum_extend_finset {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : masked_perturbed_ratio_flat_main_constructions c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ finsupp_total_degree_hahn_series_coefficient_bounds m := by
  unfold masked_perturbed_ratio_flat_main_constructions
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma weighted_sum_add_le {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    masked_perturbed_ratio_flat_main_constructions c (P + Q) ≤ masked_perturbed_ratio_flat_main_constructions c P + masked_perturbed_ratio_flat_main_constructions c Q := by
  classical
  rw [weighted_sum_extend_finset c (P + Q) (support_add (p := P) (q := Q)),
    weighted_sum_extend_finset c P Finset.subset_union_left, weighted_sum_extend_finset c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma weighted_sum_zero_hahn_series_coefficient_bounds {σ : Type} (c : ℕ) : masked_perturbed_ratio_flat_main_constructions c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [masked_perturbed_ratio_flat_main_constructions]

private lemma weighted_sum_finsum_le {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    masked_perturbed_ratio_flat_main_constructions c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, masked_perturbed_ratio_flat_main_constructions c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_sum_zero_hahn_series_coefficient_bounds]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weighted_sum_add_le c _ _).trans (Nat.add_le_add_left ih _)

private lemma weighted_sum_monomial {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    masked_perturbed_ratio_flat_main_constructions c (monomial m a) = a.natAbs * c ^ finsupp_total_degree_hahn_series_coefficient_bounds m := by
  classical
  rw [weighted_sum_extend_finset c _ support_monomial_subset]
  simp

private lemma weighted_sum_neg {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : masked_perturbed_ratio_flat_main_constructions c (-P) = masked_perturbed_ratio_flat_main_constructions c P := by
  simp [masked_perturbed_ratio_flat_main_constructions]

private lemma weighted_sum_mul_le {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    masked_perturbed_ratio_flat_main_constructions c (P * Q) ≤ masked_perturbed_ratio_flat_main_constructions c P * masked_perturbed_ratio_flat_main_constructions c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (weighted_sum_finsum_le c _ _).trans ?_
  rw [masked_perturbed_ratio_flat_main_constructions, masked_perturbed_ratio_flat_main_constructions, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (weighted_sum_finsum_le c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, weighted_sum_monomial, weight_add_finsupp, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def seminorm_ball_set (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ masked_perturbed_ratio_flat_main_constructions 2 P ≤ n}

private lemma seminorm_ball_inf_le_weight {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (seminorm_ball_set γ a) ≤ masked_perturbed_ratio_flat_main_constructions 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma seminorm_ball_inf_attained (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ masked_perturbed_ratio_flat_main_constructions 2 P ≤ sInf (seminorm_ball_set γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := seminorm_ball_set γ a) ⟨_, P, hP, le_rfl⟩

private lemma seminorm_ball_neg_le (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (seminorm_ball_set γ (-a)) ≤ sInf (seminorm_ball_set γ a) := by
  obtain ⟨P, hP, hw⟩ := seminorm_ball_inf_attained γ hγ a
  refine (seminorm_ball_inf_le_weight γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [weighted_sum_neg]

private def ring_seminorm_from_polys (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (seminorm_ball_set γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := seminorm_ball_inf_le_weight γ (P := 0) (map_zero _)
    rw [weighted_sum_zero_hahn_series_coefficient_bounds] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := seminorm_ball_inf_attained γ hγ a
    obtain ⟨Q, hQ, aeval_x_in_q⟩ := seminorm_ball_inf_attained γ hγ b
    have h := seminorm_ball_inf_le_weight γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((weighted_sum_add_le 2 P Q).trans (Nat.add_le_add hwP aeval_x_in_q))
  neg' a := by
    have h := seminorm_ball_neg_le γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (seminorm_ball_neg_le γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := seminorm_ball_inf_attained γ hγ a
    obtain ⟨Q, hQ, aeval_x_in_q⟩ := seminorm_ball_inf_attained γ hγ b
    have h := seminorm_ball_inf_le_weight γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((weighted_sum_mul_le 2 P Q).trans (Nat.mul_le_mul hwP aeval_x_in_q))

private lemma ring_seminorm_apply (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ring_seminorm_from_polys γ hγ a = ((sInf (seminorm_ball_set γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma bound_implies_hahn_series_coefficient_bounds {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : masked_perturbed_ratio_flat_main_constructions 2 P ≤ 2 ^ s) :
    bounded_height_number_field_structure s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ finsupp_total_degree_hahn_series_coefficient_bounds m ≤ 2 ^ s :=
      calc 2 ^ finsupp_total_degree_hahn_series_coefficient_bounds m ≤ (P.coeff m).natAbs * 2 ^ finsupp_total_degree_hahn_series_coefficient_bounds m := Nat.le_mul_of_pos_left _ hc
        _ ≤ masked_perturbed_ratio_flat_main_constructions 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ finsupp_total_degree_hahn_series_coefficient_bounds m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma option_finsupp_prod_split {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma elimination_hahn_series_coefficient_bounds {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : bounded_height_number_field_structure s P) :
    ∃ P₀ : MvPolynomial σ ℤ, bounded_height_number_field_structure (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have total_coeff_degree : ∀ m ∈ P.support, finsupp_total_degree_hahn_series_coefficient_bounds m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := total_coeff_degree m hm
    rw [weight_option_split] at h
    exact (show finsupp_total_degree_hahn_series_coefficient_bounds m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : masked_perturbed_ratio_flat_main_constructions 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (weighted_sum_finsum_le 1 _ _).trans ?_
      calc ∑ m ∈ P.support, masked_perturbed_ratio_flat_main_constructions 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [weighted_sum_monomial, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = masked_perturbed_ratio_flat_main_constructions 1 Q := by
      intro Q; simp [masked_perturbed_ratio_flat_main_constructions]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := total_coeff_degree m hm
      rw [weight_option_split] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [option_finsupp_prod_split]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem main_representation_property_implies_main_theorem : main_representation_property := by
  refine ⟨fun R σ _ γ hγ => ⟨ring_seminorm_from_polys γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => elimination_hahn_series_coefficient_bounds N s P hP⟩
  · rw [ring_seminorm_apply]
    have h := seminorm_ball_inf_le_weight γ (P := 1) (map_one _)
    have h1 : masked_perturbed_ratio_flat_main_constructions 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, weighted_sum_monomial]
      simp [finsupp_total_degree_hahn_series_coefficient_bounds]
    rw [h1] at h
    exact_mod_cast h
  · rw [ring_seminorm_apply]
    have h := seminorm_ball_inf_le_weight γ (P := X i) (aeval_X γ i)
    have h2 : masked_perturbed_ratio_flat_main_constructions 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, weighted_sum_monomial]
      simp [finsupp_total_degree_hahn_series_coefficient_bounds]
    rw [h2] at h
    exact_mod_cast h
  · rw [ring_seminorm_apply] at ha
    obtain ⟨P, hP, hw⟩ := seminorm_ball_inf_attained γ hγ a
    have ha' : sInf (seminorm_ball_set γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := bound_implies_hahn_series_coefficient_bounds (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
