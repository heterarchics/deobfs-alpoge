module
public import Proofs.algebraic_height_bounds_setup
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.dual_extension_main_theorem
open MvPolynomial

def eval_succ_poly {s : ℕ} (e : Fin s → ℕ) (P : mv_poly_over_int (s + 1)) : Polynomial (mv_poly_over_int s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → mv_poly_over_int (s + 1)) P)

def eval_succ_ring_hom {s : ℕ} (e : Fin s → ℕ) : mv_poly_over_int (s + 1) →+* Polynomial (mv_poly_over_int s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 : Fin (s + 1) → mv_poly_over_int (s + 1))).toRingHom

theorem ring_hom_eq_eval {s : ℕ} (e : Fin s → ℕ) (P : mv_poly_over_int (s + 1)) : eval_succ_ring_hom e P = eval_succ_poly e P := rfl

theorem equiv_maps_constant_polynomial_evaluation_and_degree_bounds {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  have h := (finSuccEquiv ℤ s).commutes c
  rw [MvPolynomial.algebraMap_eq] at h
  exact h.trans (congrArg (fun f : ℤ →+* Polynomial (mv_poly_over_int s) => f c)
    (RingHom.ext_int _ (Polynomial.C.comp (C : ℤ →+* mv_poly_over_int s))))

theorem eval_maps_constant {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : eval_succ_poly e (C c) = Polynomial.C (C c) := by
  rw [eval_succ_poly, aeval_C, MvPolynomial.algebraMap_eq, equiv_maps_constant_polynomial_evaluation_and_degree_bounds]

theorem eval_maps_X_zero {s : ℕ} (e : Fin s → ℕ) : eval_succ_poly e (X 0) = Polynomial.X := by
  rw [eval_succ_poly, aeval_X]
  simp only [Fin.cases_zero, finSuccEquiv_X_zero]

theorem eval_maps_X_succ {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    eval_succ_poly e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [eval_succ_poly, aeval_X]
  simp only [Fin.cases_succ]
  rw [map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero, equiv_maps_constant_polynomial_evaluation_and_degree_bounds]

theorem eval_X_natDegree_le_one {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) : (eval_succ_poly e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [eval_maps_X_zero]
    exact Polynomial.natDegree_X_le
  · rw [eval_maps_X_succ, add_comm]
    exact Polynomial.natDegree_linear_le

theorem eval_X_zero_coeff_one {s : ℕ} (e : Fin s → ℕ) : (eval_succ_poly e (X 0)).coeff 1 = 1 := by
  rw [eval_maps_X_zero, Polynomial.coeff_X_one]

theorem eval_X_succ_coeff_one {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (eval_succ_poly e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  rw [eval_maps_X_succ, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
  simp

theorem eval_expand_sum {s : ℕ} (e : Fin s → ℕ) (H : mv_poly_over_int (s + 1)) :
    eval_succ_poly e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, eval_succ_poly e (X j) ^ a j := by
  rw [← ring_hom_eq_eval]
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod]
  simp only [map_pow, ring_hom_eq_eval, eval_maps_constant]

theorem prod_degree_le_one_bound {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp
  · intro j S hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j)

theorem prod_coeff_one_equals_C_prod {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (eval_succ_poly e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  rw [Fin.prod_univ_succ, eval_X_zero_coeff_one, one_pow, one_mul, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [eval_X_succ_coeff_one, map_pow]

theorem finsupp_sum_split_zero {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ]
  simp only [Finsupp.tail_apply]

def leading_part_hom {s : ℕ} (H : mv_poly_over_int (s + 1)) : mv_poly_over_int s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree), monomial (Finsupp.tail a) (H.coeff a)

theorem eval_monomial_tail_polynomial_evaluation_and_degree_bounds {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  simp only [Finsupp.tail_apply]

theorem transformed_poly_degree_and_leading_coeff {s : ℕ} (e : Fin s → ℕ) (H : mv_poly_over_int (s + 1)) :
    (eval_succ_poly e H).natDegree ≤ H.totalDegree ∧
      (eval_succ_poly e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (leading_part_hom H)) := by
  classical
  have key : ∀ a : Fin (s + 1) →₀ ℕ, (∏ j, eval_succ_poly e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, eval_succ_poly e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := fun a => by
    obtain ⟨h1, h2⟩ := prod_degree_le_one_bound Finset.univ (fun j => eval_succ_poly e (X j)) a
      (eval_X_natDegree_le_one e)
    exact ⟨h1, h2.trans (prod_coeff_one_equals_C_prod e a)⟩
  have hsum : ∀ a : Fin (s + 1) →₀ ℕ, (a.sum fun _ k => k) = ∑ j, a j := fun a =>
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle : ∀ a ∈ H.support, ∑ j, a j ≤ H.totalDegree := fun a ha => (hsum a).symm.le.trans (le_totalDegree ha)
  rw [eval_expand_sum]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finset_sum_coeff, leading_part_hom]
  simp only [map_sum]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, eval_monomial_tail_polynomial_evaluation_and_degree_bounds, map_mul]
  · have hlt : (∏ j, eval_succ_poly e (X j) ^ a j).natDegree < H.totalDegree :=
      (key a).1.trans_lt (lt_of_le_of_ne (hle a ha) (by rwa [hsum a] at h))
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

theorem derived_poly_total_degree_bound {s : ℕ} (H : mv_poly_over_int (s + 1)) :
    (leading_part_hom H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (monomial_totalDegree_le_sum _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := finsupp_sum_split_zero a
  omega

theorem derived_poly_nonzero {s : ℕ} (H : mv_poly_over_int (s + 1)) (hH : H ≠ 0) : leading_part_hom H ≠ 0 := by
  classical
  have kernel_nonzero : H.support.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => hH (support_eq_empty.1 h)
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support kernel_nonzero fun a => a.sum fun _ k => k
  have hD : (a₀.sum fun _ k => k) = H.totalDegree := hsup.symm
  have hcoeff : (leading_part_hom H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [leading_part_hom, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [if_neg]
      intro ht
      apply hba
      have hb' := (Finset.mem_filter.1 hb).2
      have h1 := finsupp_sum_split_zero b
      have h2 := finsupp_sum_split_zero a₀
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by omega
      rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨ha₀, hD⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem exists_nonzero_leading_coeff_polynomial_evaluation_and_degree_bounds {s : ℕ} (H : mv_poly_over_int (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧ (eval_succ_poly e H).leadingCoeff = C h₀ := by
  classical
  have hE := derived_poly_nonzero H hH
  have total_coeff_degree : ∀ i, (leading_part_hom H).degreeOf i ≤ H.totalDegree := fun i =>
    (degreeOf_le_totalDegree _ i).trans (derived_poly_total_degree_bound H)
  have hx : ∃ x : Fin s → ℤ, (∀ i, x i ∈ (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ)) ∧
      eval x (leading_part_hom H) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hE (eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (H.totalDegree + 1)).image fun k : ℕ => (k : ℤ))
      (fun i => by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        exact Nat.lt_succ_of_le (total_coeff_degree i)) hcon)
  obtain ⟨x, hxS, kernel_nonzero⟩ := hx
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  have hxk : x = fun i => ((k i : ℕ) : ℤ) := funext fun i => (hkx i).symm
  rw [hxk] at kernel_nonzero
  refine ⟨k, eval (fun i => (k i : ℤ)) (leading_part_hom H),
    fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), kernel_nonzero, ?_⟩
  obtain ⟨h1, h2⟩ := transformed_poly_degree_and_leading_coeff k H
  have hc : (eval_succ_poly k H).coeff H.totalDegree ≠ 0 := by
    rw [h2]
    intro h
    exact kernel_nonzero (MvPolynomial.C_injective (Fin s) ℤ (by rw [h, map_zero]))
  have hnd : (eval_succ_poly k H).natDegree = H.totalDegree := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc)
  rw [Polynomial.leadingCoeff, hnd, h2]

theorem eval_transformed_equals_aeval {s : ℕ} (e : Fin s → ℕ) (P : mv_poly_over_int (s + 1)) (t : Fin (s + 1) → ℚ) :
    (eval_succ_poly e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0)).comp (eval_succ_ring_hom e) =
      (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
    · simp [ring_hom_eq_eval, eval_maps_constant]
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [ring_hom_eq_eval, eval_maps_X_zero]
      · simp [ring_hom_eq_eval, eval_maps_X_succ]
  exact RingHom.congr_fun h P

theorem aeval_total_degree_bound_polynomial_evaluation_and_degree_bounds {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem coeff_preserves_bounded_degree_polynomial_evaluation_and_degree_bounds {X b s : ℕ} {f : mv_poly_over_int (s + 1)} (hf : choice_admissibility X b f) (k : ℕ) :
    choice_admissibility X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · rw [h, totalDegree_zero]
      exact Nat.zero_le _
    · exact (Nat.le_add_right _ _).trans ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) := fun m m' h => by
      simpa using congrArg Finsupp.tail h
    unfold mv_polynomial_coefficient_sum_abs
    calc ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support, (((finSuccEquiv ℤ s f).coeff k).coeff m).natAbs
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩, (f.coeff m).natAbs := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun m _ => by rw [finSuccEquiv_coeff_coeff]; rfl
      _ ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rw [mem_support_iff] at hm' ⊢
          rwa [finSuccEquiv_coeff_coeff] at hm'

theorem eval_x_j_eq_one {σ : Type} (i : σ) : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, nat_abs_sum_monomial_algebraic_height_bounds_5]
  rfl

theorem linear_form_total_degree_bound {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j : mv_poly_over_int (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    exact (totalDegree_X _).le
  · simp only [Fin.cases_succ]
    refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (monomial_totalDegree_le_sum _ _).trans (by simp)

theorem linear_form_bounded_degree {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (j : Fin (s + 1)) :
    choice_admissibility X (b + 1) (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j :
      mv_poly_over_int (s + 1)) := by
  refine ⟨(linear_form_total_degree_bound e j).trans (by omega), ?_⟩
  have house_pow_le_pow_house := nat_le_pow_self_algebraic_height_bounds_5 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cases_zero]
    rw [eval_x_j_eq_one]
    omega
  · simp only [Fin.cases_succ]
    refine (nat_abs_sum_add_le_algebraic_height_bounds_5 _ _).trans ?_
    rw [eval_x_j_eq_one, C_mul_X_eq_monomial, nat_abs_sum_monomial_algebraic_height_bounds_5, Int.natAbs_natCast]
    have := he i
    omega

theorem transformed_poly_bounded_degree (hSC : mv_polynomial_height_axioms) {X b s : ℕ} (e : Fin s → ℕ) (P : mv_poly_over_int (s + 1)) (hX : 2 ≤ X)
    (he : ∀ i, e i ≤ b) (hP : choice_admissibility X b P) :
    poly_of_mv_poly_bounded_algebraic_height_bounds_5 X (b + b * (b + 1)) (eval_succ_poly e P) ∧ (eval_succ_poly e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP (linear_form_bounded_degree e hX he)
  have total_coeff_degree : (eval_succ_poly e P).natDegree ≤ b := by
    rw [eval_succ_poly, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((aeval_total_degree_bound_polynomial_evaluation_and_degree_bounds _ (linear_form_total_degree_bound e) P).trans hP.1)
  exact ⟨⟨total_coeff_degree.trans (Nat.le_add_right _ _), fun k => coeff_preserves_bounded_degree_polynomial_evaluation_and_degree_bounds hsub k⟩, total_coeff_degree⟩

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.dual_extension_main_theorem
