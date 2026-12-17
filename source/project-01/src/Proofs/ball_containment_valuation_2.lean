module
public import Proofs.bounded_integral_presentation
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype
open scoped Nat Matrix

section approximation_condition_weighted_triple_approximation
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem poly_degree_monotone_algebraic_independence_bounding (h : g ≤ g') (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 h hP

private theorem coeff_bound_zero_coefficient_bound_shift : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact h

private theorem coeff_bound_variable_coefficient_bound_shift (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ 0 0 0 0
  exact h i

private theorem height_C_polynomial_l1_norm_height (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (C m : MvPolynomial σ ℤ) := by
  obtain ⟨-, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact h m hm

private theorem degree_neg_height_degree_bounds_2 (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (-P) := by
  obtain ⟨-, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g P P
  exact h hP

private theorem coeff_bound_mul_coefficient_bound_shift (hP : bounded_height_number_field_conditions g P) (hQ : bounded_height_number_field_conditions g' Q) : bounded_height_number_field_conditions (g + g') (P * Q) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g' P Q
  exact h hP hQ

private theorem pow_ball_containment_algebraic_dependence (hP : bounded_height_number_field_conditions g P) (k : ℕ) : bounded_height_number_field_conditions (k * g) (P ^ k) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g P P
  exact h hP k

private theorem height_aeval {τ : Type} (hP : bounded_height_number_field_conditions g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, bounded_height_number_field_conditions g' (f i)) : bounded_height_number_field_conditions (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g g' P 0
  exact h hP f hf

private theorem order_bound_sum {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) : bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g g 0 0
  exact (h s f hf).1

private theorem gheight_finset_prod {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) : bounded_height_number_field_conditions (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ τ g g 0 0
  exact (h s f hf).2

private theorem option_equiv_left_valuation_fwd (R : MvPolynomial (Option σ) ℤ) (hR : bounded_height_number_field_conditions g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact h R hR

private theorem gheight_option_bound (R : MvPolynomial (Option σ) ℤ)
    (hR : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : bounded_height_number_field_conditions (2 * g + 1) R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := bounded_poly_closure_properties_holds σ σ g g 0 0
  exact h R hR

private theorem height_bound_constant_mv_poly (hP : bounded_height_number_field_conditions g P) : bounded_univariate_poly_of_mv g (Polynomial.C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [hP, coeff_bound_zero_coefficient_bound_shift]

private theorem polynomial_option_equiv_valuation {p : Polynomial (MvPolynomial σ ℤ)} (hp : bounded_univariate_poly_of_mv g p) :
    bounded_height_number_field_conditions (2 * g + 1) ((optionEquivLeft ℤ σ).symm p) :=
  gheight_option_bound _ (by rwa [AlgEquiv.apply_symm_apply])

private theorem polynomial_option_equiv_valuation_rev {p : Polynomial (MvPolynomial σ ℤ)}
    (hp : bounded_height_number_field_conditions g ((optionEquivLeft ℤ σ).symm p)) : bounded_univariate_poly_of_mv g p := by
  simpa using option_equiv_left_valuation_fwd _ hp

private theorem valuation_scalar_var {n : ℕ} (hn : n ≤ g) (i : σ) :
    bounded_height_number_field_conditions (g + 1) (n • (X i : MvPolynomial σ ℤ)) := by
  rw [nsmul_eq_mul, ← map_natCast (C : ℤ →+* MvPolynomial σ ℤ)]
  refine coeff_bound_mul_coefficient_bound_shift (height_C_polynomial_l1_norm_height _ ?_) (coeff_bound_variable_coefficient_bound_shift i)
  simpa using hn.trans Nat.lt_two_pow_self.le

end approximation_condition_weighted_triple_approximation

namespace cone_data_transcendence_cone_existence
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : cone_data_transcendence_cone_existence g w)

def eqn_eval_lead_var (l : ι) : MvPolynomial ι ℤ :=
  (M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ))

theorem eqn_eval_lead_var_mem (l : ι) : M.eqn_eval_lead_var l ∈ kernel_eval_hom w := M.eval_in_ideal_2 l

theorem eqn_mod_degree_bound (l : ι) (p : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    (p %ₘ M.eqn l).natDegree < g + 1 :=
  Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le p (M.h_eqn_monic l)).trans (M.size.2.2.2.2.1 l).1.1)

theorem lead_var_pow_minus_mod_in_span (l : ι) (j : ℕ) :
    (M.lead • (X l : MvPolynomial ι ℤ)) ^ j - ((Polynomial.X ^ j) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) ∈ Ideal.span (Set.range M.eqn_eval_lead_var) := by
  have h := congrArg (Polynomial.eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)))
    (Polynomial.modByMonic_add_div (Polynomial.X ^ j) (M.eqn l))
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
  rw [← h, add_sub_cancel_left]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨l, rfl⟩)

variable [Fintype ι] [DecidableEq ι]

def dehomogenization (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : MvPolynomial ι ℤ :=
  ∑ β, aeval M.base (a β) * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ (β l : ℕ)

theorem lift_eval_add_mul (r r' : MvPolynomial (Fin M.dim) ℤ) (a a' : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.dehomogenization (fun β => r * a β + r' * a' β) = aeval M.base r * M.dehomogenization a + aeval M.base r' * M.dehomogenization a' := by
  simp only [dehomogenization, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem lift_eval_sum_mul {m : ℕ} (c : (ι → Fin (g + 1)) → Fin m → MvPolynomial (Fin M.dim) ℤ)
    (z : Fin m → MvPolynomial (Fin M.dim) ℤ) :
    M.dehomogenization (fun β => ∑ j, c β j * z j) = ∑ j, aeval M.base (z j) * M.dehomogenization (fun β => c β j) := by
  simp only [dehomogenization, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  ring

def mod_coeff_product (u : ι →₀ ℕ) (β : ι → Fin (g + 1)) : MvPolynomial (Fin M.dim) ℤ :=
  ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).coeff (β l)

theorem mod_coeff_eval_eq_lift (u : ι →₀ ℕ) :
    ∏ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom (M.lead • (X l : MvPolynomial ι ℤ)) =
      M.dehomogenization (M.mod_coeff_product u) := by
  have h : ∀ l, ((Polynomial.X ^ u l) %ₘ M.eqn l).eval₂ (aeval M.base).toRingHom
      (M.lead • (X l : MvPolynomial ι ℤ)) = ∑ i : Fin (g + 1), aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
        (M.lead • (X l : MvPolynomial ι ℤ)) ^ (i : ℕ) := fun l => by
    rw [Polynomial.eval₂_eq_sum_range' _ (M.eqn_mod_degree_bound l _)]
    exact (Fin.sum_univ_eq_sum_range (fun i => aeval M.base (((Polynomial.X ^ u l) %ₘ M.eqn l).coeff i) *
      (M.lead • (X l : MvPolynomial ι ℤ)) ^ i) (g + 1)).symm
  simp_rw [h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, mod_coeff_product, map_prod]

theorem monomial_lead_diff_in_ideal (u : ι →₀ ℕ) (c : ℤ) :
    (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c - M.dehomogenization (fun β => C c * M.mod_coeff_product u β) ∈
      Ideal.span (Set.range M.eqn_eval_lead_var) := by
  have h1 : (M.lead : MvPolynomial ι ℤ) ^ (∑ l, u l) * monomial u c =
      C c * ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [nsmul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have h2 : M.dehomogenization (fun β => C c * M.mod_coeff_product u β) = C c * M.dehomogenization (M.mod_coeff_product u) := by
    simp only [dehomogenization, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum, mul_assoc]
  have h3 : ∏ l, (M.lead • (X l : MvPolynomial ι ℤ)) ^ u l - M.dehomogenization (M.mod_coeff_product u) ∈
      Ideal.span (Set.range M.eqn_eval_lead_var) := by
    rw [← M.mod_coeff_eval_eq_lift, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun l _ => Ideal.Quotient.eq.mpr (M.lead_var_pow_minus_mod_in_span l (u l))
  rw [h1, h2, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h3

theorem exists_lead_mul_f_mod_ideal (F : MvPolynomial ι ℤ) : ∃ (k : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ),
    (M.lead : MvPolynomial ι ℤ) ^ k * F - M.dehomogenization a ∈ Ideal.span (Set.range M.eqn_eval_lead_var) := by
  induction F using MvPolynomial.induction_on' with
  | monomial u c => exact ⟨_, _, M.monomial_lead_diff_in_ideal u c⟩
  | add p q hp hq =>
    obtain ⟨k, a, ha⟩ := hp
    obtain ⟨k', a', ha'⟩ := hq
    refine ⟨k + k', fun β => ((M.lead ^ k' : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a β +
      ((M.lead ^ k : ℕ) : MvPolynomial (Fin M.dim) ℤ) * a' β, ?_⟩
    rw [M.lift_eval_add_mul, map_natCast, map_natCast]
    have : (M.lead : MvPolynomial ι ℤ) ^ (k + k') * (p + q) - (((M.lead ^ k' : ℕ) : MvPolynomial ι ℤ) * M.dehomogenization a +
        ((M.lead ^ k : ℕ) : MvPolynomial ι ℤ) * M.dehomogenization a') =
        (M.lead : MvPolynomial ι ℤ) ^ k' * ((M.lead : MvPolynomial ι ℤ) ^ k * p - M.dehomogenization a) +
          (M.lead : MvPolynomial ι ℤ) ^ k * ((M.lead : MvPolynomial ι ℤ) ^ k' * q - M.dehomogenization a') := by
      push_cast
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ ha')

end cone_data_transcendence_cone_existence

private theorem sum_fin_le_card_mul {ι : Type} [Fintype ι] {g : ℕ} (β : ι → Fin (g + 1)) : ∑ l, (β l : ℕ) ≤ card ι * g := by
  have := Finset.sum_le_card_nsmul Finset.univ (fun l => (β l : ℕ)) g fun l _ => Nat.lt_succ_iff.mp (β l).2
  simpa using this

namespace cone_data_transcendence_cone_existence
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : cone_data_transcendence_cone_existence g w)

abbrev base_eval_map : Fin M.dim → K := fun k => aeval w (M.base k)

theorem aeval_aeval_base_commute (p : MvPolynomial (Fin M.dim) ℤ) : aeval w (aeval M.base p) = aeval M.base_eval_map p := by
  rw [← AlgHom.comp_apply, comp_aeval]

def poly_ring_hom : Polynomial (MvPolynomial (Fin M.dim) ℤ) →+* K :=
  (aeval w).toRingHom.comp (Polynomial.eval₂RingHom (aeval M.base).toRingHom M.prim)

theorem poly_ring_hom_apply (q : Polynomial (MvPolynomial (Fin M.dim) ℤ)) :
    M.poly_ring_hom q = aeval w (q.eval₂ (aeval M.base).toRingHom M.prim) := rfl

theorem poly_ring_hom_C (p : MvPolynomial (Fin M.dim) ℤ) : M.poly_ring_hom (Polynomial.C p) = aeval M.base_eval_map p := by
  rw [poly_ring_hom_apply, Polynomial.eval₂_C]
  exact M.aeval_aeval_base_commute p

theorem poly_ring_hom_num (l : ι) : M.poly_ring_hom (M.num l) = aeval M.base_eval_map M.den * w l := by
  have h := M.den_mul l
  rw [RingHom.mem_ker, map_sub, map_mul, aeval_X, sub_eq_zero] at h
  rw [poly_ring_hom_apply, ← h]
  exact congrArg (· * w l) (M.aeval_aeval_base_commute M.den)

theorem den_eval_nonzero : aeval M.base_eval_map M.den ≠ 0 := by
  intro h
  apply M.den_ne_zero
  have h0 : map (algebraMap ℤ ℚ) M.den = map (algebraMap ℤ ℚ) 0 :=
    M.indep (by rw [aeval_map_algebraMap, map_zero, map_zero]; exact h)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int h0

variable [Fintype ι] [DecidableEq ι]

def polynomial_of_mvar_eval (β : ι → Fin (g + 1)) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  Polynomial.C M.den ^ (card ι * g - ∑ l, (β l : ℕ)) *
    ∏ l, (Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)

def linear_combination_of_basis_resultant_integral_basis (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) : Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (a β) * M.polynomial_of_mvar_eval β

theorem evaluation_identity_resultant_integral_basis (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.poly_ring_hom (M.linear_combination_of_basis_resultant_integral_basis a) = aeval M.base_eval_map M.den ^ (card ι * g) * aeval w (M.dehomogenization a) := by
  simp only [linear_combination_of_basis_resultant_integral_basis, dehomogenization, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [polynomial_of_mvar_eval, map_mul, map_pow, map_prod, poly_ring_hom_C, poly_ring_hom_num, nsmul_eq_mul, map_natCast,
    aeval_X, M.aeval_aeval_base_commute]
  have hs := sum_fin_le_card_mul β
  set δ := aeval M.base_eval_map M.den
  have h1 : ∏ l, ((M.lead : K) * (δ * w l)) ^ (β l : ℕ) =
      δ ^ (∑ l, (β l : ℕ)) * ∏ l, ((M.lead : K) * w l) ^ (β l : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← mul_pow]
    ring
  rw [h1, ← pow_sub_mul_pow δ hs]
  ring

theorem membership_divisibility_equiv (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.dehomogenization a ∈ kernel_eval_hom w ↔ M.minimal ∣ M.linear_combination_of_basis_resultant_integral_basis a := by
  rw [← M.poly_height_bound, RingHom.mem_ker, RingHom.mem_ker]
  change _ ↔ M.poly_ring_hom (M.linear_combination_of_basis_resultant_integral_basis a) = 0
  rw [evaluation_identity_resultant_integral_basis, mul_eq_zero, or_iff_right (pow_ne_zero _ M.den_eval_nonzero)]

end cone_data_transcendence_cone_existence

def auxiliary_count_c_g_sq_plus_one (g c : ℕ) : ℕ := c * g * g + 1

def auxiliary_count_c_g_sq_plus_g_plus_one (g c : ℕ) : ℕ := c * g * g + g + 1

namespace cone_data_transcendence_cone_existence
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : cone_data_transcendence_cone_existence g w) [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem basis_polynomial_degree_bound (β : ι → Fin (g + 1)) : (M.polynomial_of_mvar_eval β).natDegree ≤ card ι * g * g := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [← Polynomial.C_pow, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ l, ((Polynomial.C (C (M.lead : ℤ)) * M.num l) ^ (β l : ℕ)).natDegree ≤ (β l : ℕ) * g := by
    intro l
    have h2 := Polynomial.natDegree_C_mul_le (C (M.lead : ℤ)) (M.num l)
    have h3 := (M.size.2.2.2.2.1 l).2.1
    have h4 := Polynomial.natDegree_pow_le (p := Polynomial.C (C (M.lead : ℤ)) * M.num l) (n := (β l : ℕ))
    exact h4.trans (Nat.mul_le_mul_left _ (h2.trans h3))
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
  rw [← Finset.sum_mul] at h5
  exact h5.trans (Nat.mul_le_mul_right _ (sum_fin_le_card_mul β))

def combined_polynomial_resultant_integral_basis (x : (ι → Fin (g + 1)) ⊕ Fin (auxiliary_count_c_g_sq_plus_one g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    Polynomial (MvPolynomial (Fin M.dim) ℤ) :=
  ∑ β, Polynomial.C (x (.inl β)) * M.polynomial_of_mvar_eval β -
    ∑ j, Polynomial.C (x (.inr j)) * (M.minimal * Polynomial.X ^ (j : ℕ))

theorem combined_polynomial_degree_bound_resultant_integral_basis (x : (ι → Fin (g + 1)) ⊕ Fin (auxiliary_count_c_g_sq_plus_one g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    (M.combined_polynomial_resultant_integral_basis x).natDegree < auxiliary_count_c_g_sq_plus_g_plus_one g (card ι) := by
  have exists_orthogonal_nilpotent_element := (M.size.2.2.2.2.2.1).1
  refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (M.basis_polynomial_degree_bound β)) ?_
    unfold auxiliary_count_c_g_sq_plus_g_plus_one
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := card ι * g * g + g) fun j _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
      have hj := j.2
      unfold auxiliary_count_c_g_sq_plus_one at hj
      have := Polynomial.natDegree_X_pow_le (R := MvPolynomial (Fin M.dim) ℤ) (j : ℕ)
      omega
    · unfold auxiliary_count_c_g_sq_plus_g_plus_one
      omega

def rho_def : Matrix (Fin (auxiliary_count_c_g_sq_plus_g_plus_one g (card ι))) ((ι → Fin (g + 1)) ⊕ Fin (auxiliary_count_c_g_sq_plus_one g (card ι)))
    (MvPolynomial (Fin M.dim) ℤ) :=
  Matrix.of fun i => Sum.elim (fun β => (M.polynomial_of_mvar_eval β).coeff i) (fun j => -(M.minimal * Polynomial.X ^ (j : ℕ)).coeff i)

theorem matrix_vector_product_equals_coefficient (x : (ι → Fin (g + 1)) ⊕ Fin (auxiliary_count_c_g_sq_plus_one g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (i : Fin (auxiliary_count_c_g_sq_plus_g_plus_one g (card ι))) : (M.rho_def *ᵥ x) i = (M.combined_polynomial_resultant_integral_basis x).coeff i := by
  rw [combined_polynomial_resultant_integral_basis, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rho_def, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp_rw [mul_comm (x _)]

theorem matrix_nullspace_iff_polynomial_zero (x : (ι → Fin (g + 1)) ⊕ Fin (auxiliary_count_c_g_sq_plus_one g (card ι)) → MvPolynomial (Fin M.dim) ℤ) :
    M.rho_def *ᵥ x = 0 ↔ M.combined_polynomial_resultant_integral_basis x = 0 := by
  constructor
  · intro h
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_zero]
    by_cases hn : n < auxiliary_count_c_g_sq_plus_g_plus_one g (card ι)
    · rw [← M.matrix_vector_product_equals_coefficient x ⟨n, hn⟩, h, Pi.zero_apply]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((M.combined_polynomial_degree_bound_resultant_integral_basis x).trans_le (not_lt.mp hn))
  · intro h
    funext i
    rw [M.matrix_vector_product_equals_coefficient, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem nullspace_implies_variety_membership (x : (ι → Fin (g + 1)) ⊕ Fin (auxiliary_count_c_g_sq_plus_one g (card ι)) → MvPolynomial (Fin M.dim) ℤ)
    (h : M.rho_def *ᵥ x = 0) : M.dehomogenization (fun β => x (.inl β)) ∈ kernel_eval_hom w := by
  rw [M.membership_divisibility_equiv]
  have h' := sub_eq_zero.mp ((M.matrix_nullspace_iff_polynomial_zero x).mp h)
  refine ⟨∑ j, Polynomial.C (x (.inr j)) * Polynomial.X ^ (j : ℕ), ?_⟩
  rw [linear_combination_of_basis_resultant_integral_basis, h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem variety_membership_implies_nullspace_existence (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (h : M.dehomogenization a ∈ kernel_eval_hom w) :
    ∃ s : Fin (auxiliary_count_c_g_sq_plus_one g (card ι)) → MvPolynomial (Fin M.dim) ℤ, M.rho_def *ᵥ Sum.elim a s = 0 := by
  obtain ⟨r, hr⟩ := (M.membership_divisibility_equiv a).mp h
  have total_coeff_degree : r.natDegree < auxiliary_count_c_g_sq_plus_one g (card ι) := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [auxiliary_count_c_g_sq_plus_one]
    · have h1 := Polynomial.Monic.natDegree_mul' M.minimal_monic hr0
      have h2 : (M.linear_combination_of_basis_resultant_integral_basis a).natDegree ≤ card ι * g * g :=
        Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ =>
          (Polynomial.natDegree_C_mul_le _ _).trans (M.basis_polynomial_degree_bound β)
      rw [hr, h1] at h2
      unfold auxiliary_count_c_g_sq_plus_one
      omega
  refine ⟨fun j => r.coeff j, (M.matrix_nullspace_iff_polynomial_zero _).mpr ?_⟩
  have hsum : ∑ j : Fin (auxiliary_count_c_g_sq_plus_one g (card ι)), Polynomial.C (r.coeff j) * (M.minimal * Polynomial.X ^ (j : ℕ)) =
      M.minimal * r := by
    conv_rhs => rw [Polynomial.as_sum_range' r _ total_coeff_degree]
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    ring
  simp only [combined_polynomial_resultant_integral_basis, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, ← hr, linear_combination_of_basis_resultant_integral_basis, sub_self]

end cone_data_transcendence_cone_existence

def auxiliary_count_g (g : ℕ) : ℕ := g + g * g + g * (g + 1) + (g + 1)

def auxiliary_count_c_g_linear (g c : ℕ) : ℕ := c * g * (2 * g + 1) + c * (g * (2 * g + 1 + (2 * g + 1)))

def auxiliary_total_count (g c : ℕ) : ℕ := g + auxiliary_count_c_g_sq_plus_g_plus_one g c + ((g + 1) ^ c + auxiliary_count_c_g_sq_plus_one g c) + (g + auxiliary_count_c_g_linear g c)

def genus_card_bound_formula (g c b : ℕ) : ℕ := b + b * g + c * (g * (g + 1)) + (g + 1) ^ c

namespace cone_data_transcendence_cone_existence
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : cone_data_transcendence_cone_existence g w)

theorem indexed_element_ball_containment (l : ι) : bounded_height_number_field_conditions (auxiliary_count_g g) (M.eqn_eval_lead_var l) := by
  obtain ⟨-, hlead, hbase, -, h_separation_6, -⟩ := M.size
  rw [eqn_eval_lead_var, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (h_separation_6 l).1.1)]
  have h := order_bound_sum (Finset.range (g + 1)) _ fun i hi => coeff_bound_mul_coefficient_bound_shift
    (height_aeval ((h_separation_6 l).1.2 i) M.base hbase)
    (poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (pow_ball_containment_algebraic_dependence (valuation_scalar_var hlead l) i))
  rw [Finset.card_range] at h
  exact h

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem fin_function_polynomial_bounded (β : ι → Fin (g + 1)) : bounded_univariate_poly_of_mv (auxiliary_count_c_g_linear g (card ι)) (M.polynomial_of_mvar_eval β) := by
  obtain ⟨-, hlead, -, -, h_separation_6, -, hden⟩ := M.size
  refine polynomial_option_equiv_valuation_rev ?_
  simp only [polynomial_of_mvar_eval, map_mul, map_pow, map_prod]
  have hC : bounded_height_number_field_conditions g (C (M.lead : ℤ) : MvPolynomial (Fin M.dim) ℤ) :=
    height_C_polynomial_l1_norm_height _ (by simpa using hlead.trans Nat.lt_two_pow_self.le)
  have house_pow_le_pow_house : ∀ l, bounded_height_number_field_conditions (g * (2 * g + 1 + (2 * g + 1)))
      (((optionEquivLeft ℤ (Fin M.dim)).symm (Polynomial.C (C (M.lead : ℤ))) *
        (optionEquivLeft ℤ (Fin M.dim)).symm (M.num l)) ^ (β l : ℕ)) := fun l =>
    poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
      (pow_ball_containment_algebraic_dependence (coeff_bound_mul_coefficient_bound_shift (polynomial_option_equiv_valuation (height_bound_constant_mv_poly hC)) (polynomial_option_equiv_valuation (h_separation_6 l).2)) _)
  have H_product_rule := gheight_finset_prod Finset.univ _ fun l _ => house_pow_le_pow_house l
  rw [Finset.card_univ] at H_product_rule
  have h_degree_mono := poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.sub_le (card ι * g) (∑ l, (β l : ℕ))))
    (pow_ball_containment_algebraic_dependence (polynomial_option_equiv_valuation (height_bound_constant_mv_poly hden)) (card ι * g - ∑ l, (β l : ℕ)))
  exact coeff_bound_mul_coefficient_bound_shift h_degree_mono H_product_rule

theorem combined_map_bounded_by : choice_admissibility (auxiliary_total_count g (card ι)) M.rho_def := by
  obtain ⟨hdim, -, -, -, -, exists_orthogonal_nilpotent_element, -⟩ := M.size
  refine ⟨?_, fun i j => ?_⟩
  · simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_fun]
    unfold auxiliary_total_count
    omega
  · rcases j with β | j
    · exact poly_degree_monotone_algebraic_independence_bounding (by unfold auxiliary_total_count; omega) ((M.fin_function_polynomial_bounded β).2 i)
    · refine poly_degree_monotone_algebraic_independence_bounding (show g ≤ auxiliary_total_count g (card ι) by unfold auxiliary_total_count; omega) ?_
      simp only [rho_def, Matrix.of_apply, Sum.elim_inr, Polynomial.coeff_mul_X_pow']
      split_ifs
      exacts [degree_neg_height_degree_bounds_2 (exists_orthogonal_nilpotent_element.2 _), degree_neg_height_degree_bounds_2 coeff_bound_zero_coefficient_bound_shift]

theorem predicate_preserved_under_multivariable_map {b : ℕ} (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) (ha : ∀ β, bounded_height_number_field_conditions b (a β)) :
    bounded_height_number_field_conditions (genus_card_bound_formula g (card ι) b) (M.dehomogenization a) := by
  obtain ⟨-, hlead, hbase, -⟩ := M.size
  have h := order_bound_sum Finset.univ _ fun β (_ : β ∈ Finset.univ) => coeff_bound_mul_coefficient_bound_shift
    (height_aeval (ha β) M.base hbase)
    (by
      have := gheight_finset_prod Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        poly_degree_monotone_algebraic_independence_bounding (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (β l).2))
          (pow_ball_containment_algebraic_dependence (valuation_scalar_var (σ := ι) hlead l) (β l : ℕ))
      rwa [Finset.card_univ] at this)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  exact h

end cone_data_transcendence_cone_existence

end bounded_height_framework_2.bounded_integral_presentation
