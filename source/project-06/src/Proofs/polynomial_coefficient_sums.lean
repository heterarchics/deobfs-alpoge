module
public import Proofs.height_bound_conjecture_2

public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding

namespace auxiliary_singularity_bound

def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem sum_nat_abs_coeffs_extend_finset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  rw [sum_nat_abs_coeffs_extend_finset (P + Q) _ support_add, sum_nat_abs_coeffs_extend_finset P (P.support ∪ Q.support)
    Finset.subset_union_left, sum_nat_abs_coeffs_extend_finset Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem l1_norm_sum_triangle_inequality {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_height_bounds_transfer]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mvpoly_coeff_sum_triangle _ _).trans (Nat.add_le_add_left ih _)

theorem height_monomial_eq_nat_abs {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sum_nat_abs_coeffs_height_bounds_transfer]
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, hc]

theorem sum_nat_abs_coeffs_neg {σ : Type} (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_neg]

theorem coeff_natAbs_le_pow_height {σ : Type} (P : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : (P.coeff a).natAbs ≤ sum_nat_abs_coeffs_height_bounds_transfer P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha
  · simp [notMem_support_iff.mp ha]

theorem maxCoeffNatAbs_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (rename e P) ≤ sum_nat_abs_coeffs_height_bounds_transfer P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (l1_norm_sum_triangle_inequality _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, height_monomial_eq_nat_abs]

theorem pderiv_total_degree_le_polynomial_l1_norm_height {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

theorem maxCoeffNatAbs_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    sum_nat_abs_coeffs_height_bounds_transfer (pderiv i P) ≤ P.totalDegree * sum_nat_abs_coeffs_height_bounds_transfer P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (l1_norm_sum_triangle_inequality _ _).trans ?_
  rw [sum_nat_abs_coeffs_height_bounds_transfer, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, height_monomial_eq_nat_abs, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))


theorem degree_bound_rename_injective {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) :
    main_estimates_and_descent g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (maxCoeffNatAbs_rename_le e P).trans h.2⟩

theorem degree_pderiv {σ : Type} {g : ℕ} (i : σ) {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) :
    main_estimates_and_descent (3 * g) (pderiv i P) := by
  refine ⟨(pderiv_total_degree_le_polynomial_l1_norm_height P i).trans (h.1.trans (by omega)), (maxCoeffNatAbs_pderiv_le P i).trans ?_⟩
  calc P.totalDegree * sum_nat_abs_coeffs_height_bounds_transfer P ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul (h.1.trans Nat.lt_two_pow_self.le) h.2
    _ ≤ 2 ^ (3 * g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem degree_neg_height_degree_bounds_2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (sum_nat_abs_coeffs_neg P).le.trans h.2⟩


theorem gheight_support_bound {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (hD : H.totalDegree ≤ D) :
    H.support.card ≤ (D + 1) ^ n := by
  classical
  let f : (Fin n →₀ ℕ) → Fin n → Fin (D + 1) := fun a i => ⟨min (a i) D, by omega⟩
  have hf : Set.InjOn f H.support := by
    intro a ha b hb hab
    have ha' i : a i ≤ D := ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree H i)).trans hD
    have hb' i : b i ≤ D := ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree H i)).trans hD
    ext i
    have := congrArg (fun u => (u i : ℕ)) hab
    simp only [f, min_eq_left (ha' i), min_eq_left (hb' i)] at this
    exact this
  calc H.support.card ≤ (Finset.univ : Finset (Fin n → Fin (D + 1))).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hf
    _ = (D + 1) ^ n := by simp

theorem implies_germ_weight_and_complexity_bounds_2 {n D : ℕ} (H : MvPolynomial (Fin n) ℤ) (total_coeff_degree : H.totalDegree ≤ D)
    (hcoeff : ∀ a, (H.coeff a).natAbs ≤ D) : sum_nat_abs_coeffs_height_bounds_transfer H ≤ (D + 1) ^ (n + 1) := by
  calc sum_nat_abs_coeffs_height_bounds_transfer H ≤ H.support.card • D := Finset.sum_le_card_nsmul _ _ _ fun a _ => hcoeff a
    _ ≤ (D + 1) ^ n * (D + 1) := by rw [smul_eq_mul]; exact Nat.mul_le_mul (gheight_support_bound H total_coeff_degree) (by omega)
    _ = (D + 1) ^ (n + 1) := (pow_succ _ _).symm

theorem finsupp_weight_unit_eq {ι : Type} (β : ι → Unit) (m : ι →₀ ℕ) :
    Finsupp.weight (fun l => (Pi.single (β l) 1 : Unit → ℕ)) m = fun _ => Finsupp.weight 1 m := by
  funext u
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [Subsingleton.elim (β l) u]

theorem weighted_homogeneous_iff_homogeneous_single {ι : Type} (β : ι → Unit) (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : Unit → ℕ)) k ↔ P.IsHomogeneous (k ()) := by
  constructor
  · intro h m hm
    have := congrFun ((finsupp_weight_unit_eq β m).symm.trans (h hm)) ()
    simpa using this
  · intro h m hm
    rw [finsupp_weight_unit_eq]
    funext u
    exact (h hm).trans (by rw [Subsingleton.elim u ()])

theorem growth_function_lower_bound_quadratic_parametrized_height_bounds_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : (x + 2) ^ 2 ≤ G x :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x)

theorem growing_fn_id_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : x ≤ G x :=
  le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG x)

theorem growing_fn_exp_lower_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 2 ^ x ≤ G x :=
  (Nat.pow_le_pow_left (by omega) x).trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 x))

theorem growing_fn_iterate_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {k m : ℕ} (h : k ≤ m) (b : ℕ) : G^[k] b ≤ G^[m] b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => growing_fn_id_lower_bound hG x) j _

theorem growing_fn_iterate_99_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g d : ℕ) :
    2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ G^[99] (g + d) := by
  set b := g + d with hb
  set y := G (G b) with hy
  have h1 : 2 ^ g + d ≤ G b := by
    have h2g : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    calc 2 ^ g + d ≤ 2 ^ g * (d + 1) := by nlinarith
      _ ≤ 2 ^ g * 2 ^ d := Nat.mul_le_mul_left _ hd
      _ = 2 ^ b := by rw [hb, pow_add]
      _ ≤ G b := growing_fn_exp_lower_bound hG b
  have h2 : 3 * g ≤ G b := le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG b)
  have hy1 : G (2 ^ g + d) ≤ y := hG.1 h1
  have hy2 : G (3 * g) ≤ y := hG.1 h2
  have hyb : 2 * b + 2 ≤ y :=
    (le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG b)).trans (growing_fn_id_lower_bound hG (G b))
  have hdb : d ≤ b := by omega
  calc 2 * G (2 ^ g + d) + 2 * G (3 * g) * d ≤ 2 * y + 2 * y * b := by gcongr
    _ = y * (2 * b + 2) := by ring
    _ ≤ y * y := Nat.mul_le_mul_left _ hyb
    _ ≤ G y := le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG y)
    _ = G^[3] b := rfl
    _ ≤ G^[99] b := growing_fn_iterate_monotone hG (by norm_num) b

theorem comm_ring_property_monotone_degree {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g n : ℕ} (hn : n + 1 ≤ g) :
    G (2 ^ g) ≤ G^[99] g ∧ (G (2 ^ g) + 1) ^ (n + 1) ≤ 2 ^ G^[99] g := by
  set z := G (G g) with hz
  have hD : G (2 ^ g) ≤ z := hG.1 (growing_fn_exp_lower_bound hG g)
  have h_cond : g ≤ z := (growing_fn_id_lower_bound hG g).trans (growing_fn_id_lower_bound hG (G g))
  have hz3 : z * z ≤ G^[99] g :=
    calc z * z ≤ G z := le_trans (by nlinarith) (growth_function_lower_bound_quadratic_parametrized_height_bounds_3 hG z)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := growing_fn_iterate_monotone hG (by norm_num) g
  refine ⟨hD.trans (le_trans (by nlinarith) hz3), ?_⟩
  calc (G (2 ^ g) + 1) ^ (n + 1) ≤ (2 ^ G (2 ^ g)) ^ g :=
        (Nat.pow_le_pow_left Nat.lt_two_pow_self _).trans
          (Nat.pow_le_pow_right (Nat.one_le_two_pow) hn)
    _ = 2 ^ (G (2 ^ g) * g) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ G^[99] g := Nat.pow_le_pow_right (by norm_num) ((Nat.mul_le_mul hD h_cond).trans hz3)

def param_matrix {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (s : Fin n) : Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

def std_index_map {n : ℕ} (j : Fin n) (t : Fin n) : Fin n ⊕ Unit := if t = j then .inr () else .inl t

theorem det_std_basis_eq_coord {F : Type} [Field F] {n : ℕ} (w : Fin n → F) (j : Fin n) :
    (Matrix.of fun s t => param_matrix w s (std_index_map j t)).det = w j := by
  have : (Matrix.of fun s t => param_matrix w s (std_index_map j t)) = (1 : Matrix (Fin n) (Fin n) F).updateCol j w := by
    ext s t
    by_cases ht : t = j
    · subst ht; simp [param_matrix, std_index_map]
    · simp [param_matrix, std_index_map, ht, Matrix.one_apply]
  rw [this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl

theorem det_std_basis_identity {F : Type} [Field F] {n : ℕ} (w : Fin n → F) :
    (Matrix.of fun s t => param_matrix w s (.inl t)).det = 1 := by
  have : (Matrix.of fun s t => param_matrix w s (.inl t)) = 1 := by
    ext s t; simp [param_matrix, Matrix.one_apply]
  rw [this, Matrix.det_one]

end auxiliary_singularity_bound

open auxiliary_singularity_bound in
theorem implication_chain_step_11_holds : lift_valuation_inequality := by
  intro G G' hL h_intro_3 h_intro_16 g n N Φ hN hhom homogeneous_poly_eval_bound_galois_valuation_analytic_structure h_extra_15 F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (h_extra_15 (fun _ => 1) (by simp)) none)
  have h_param_bound_4 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have homogeneous_poly_deriv_at_zero : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have h_j_bound_2 : elimination_height_bounds.choice_admissibility β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (weighted_homogeneous_iff_homogeneous_single β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (homogeneous_poly_eval_bound_galois_valuation_analytic_structure.1.trans hg2.le),
      fun α => (coeff_natAbs_le_pow_height _ α).trans ((maxCoeffNatAbs_rename_le e Φ).trans homogeneous_poly_eval_bound_galois_valuation_analytic_structure.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have det_bound_divisibility : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (homogeneous_poly_deriv_at_zero none).trans_ne hx0
  have hv1 : ∀ s t, param_matrix w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have global_presentation_existence_conjecture_trivial : ∀ s (i : Unit), ∑ l, param_matrix w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [param_matrix, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [homogeneous_poly_deriv_at_zero, homogeneous_poly_deriv_at_zero, ← hc]
    simp only [w]
    field_simp
    ring
  rcases h_intro_16 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => h_j_bound_2) F x' (param_matrix w)
    house_zero_eq_zero_house_function_and_theta_polynomials det_bound_divisibility hv1 global_presentation_existence_conjecture_trivial with ⟨H, h_alg_indep_apply, ⟨⟨k, hk⟩, total_coeff_degree, hcoeff⟩, h_remaining_11⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := comm_ring_property_monotone_degree hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), h_alg_indep_apply, (weighted_homogeneous_iff_homogeneous_single _ H k).1 hk,
      ⟨total_coeff_degree.trans (h1.trans (hL.2 g)), ?_⟩, h_remaining_11⟩
    calc sum_nat_abs_coeffs_height_bounds_transfer H ≤ (G (2 ^ g) + 1) ^ (n + 1) := implies_germ_weight_and_complexity_bounds_2 H total_coeff_degree hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    have complexification_tensor_lift : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨std_index_map j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => param_matrix w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => param_matrix w s (std_index_map j t)).det
        rw [homogeneous_poly_deriv_at_zero, det_std_basis_eq_coord]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => param_matrix w s (.inl t)).det
        rw [map_neg, homogeneous_poly_deriv_at_zero, det_std_basis_identity, ← hc, mul_one]
    have card_frame_bound : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ main_estimates_and_descent (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, degree_pderiv _ (degree_bound_rename_injective e homogeneous_poly_eval_bound_galois_valuation_analytic_structure)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, degree_neg_height_degree_bounds_2 (degree_pderiv _ (degree_bound_rename_injective e homogeneous_poly_eval_bound_galois_valuation_analytic_structure))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := h_extra_15 _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have h_bound_57 := h_intro_3 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f card_frame_bound hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at h_bound_57
    have log_height_comp := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => param_matrix w s (I.1 t)).det
    have h_claim : ∀ b, elimination_height_bounds.log_height_by_label β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have h_sum_bound_15 : ∑ s : Fin n, elimination_height_bounds.log_height_by_label β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => h_claim _
        _ = n * logHeight x' := by simp
    have h_sum_eq : ∑ b : Unit, elimination_height_bounds.log_height_by_label β x' b ≤ logHeight x' := by simpa using h_claim ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h_height_sum_bound : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, elimination_height_bounds.log_height_by_label β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left h_sum_eq hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have h_n_inl : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have logHeight_nat_bound := (growing_fn_iterate_99_bound hG g (finrank ℚ F)).trans (hL.2 (g + finrank ℚ F))
    have finrank_eq_2 : 2 * (G (2 ^ g + finrank ℚ F) : ℝ) + 2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) ≤
        (G' (g + finrank ℚ F) : ℝ) := by exact_mod_cast logHeight_nat_bound
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    simp only [shifted_bound_function_algebraic_independence_bounding] at hP ⊢
    have log_bound : logHeight x' ≤ 2 * (G (2 ^ g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) +
        2 * (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by
      linarith
    have hB : 0 ≤ (G (3 * g) : ℝ) * (finrank ℚ F : ℝ) := by positivity
    nlinarith

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
