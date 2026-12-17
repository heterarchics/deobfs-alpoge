import Mathlib
import Proofs.frobenius_valuation_index

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius
open MvPolynomial almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

theorem valuation_of_prime_not_dividing_n (p N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (N : ℂ) = 1 := by
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : ℂ) * p + b * N = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V N)) (not_lt.1 fun hlt => ?_)
  have h1 : V.valuation ((a : ℂ) * p) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hV
  have h2 : V.valuation ((b : ℂ) * N) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hlt
  have h3 := Valuation.map_add_lt _ h1 h2
  rw [hab', map_one] at h3
  exact lt_irrefl _ h3

theorem algebraic_element_in_valuation_subring_derivations_valuations_frobenius (β : ℂ) (hβ : β ∈ algebraicClosure ℚ ℂ) : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → β ∈ V := by
  have h1 : IsAlgebraic ℚ β := mem_algebraicClosure_iff.1 hβ
  have h2 : IsAlgebraic ℤ β := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1
  obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp h_prime_contains V hV => ?_⟩
  have hy' : IsIntegral ℤ ((y : ℂ) * β) := by rwa [Algebra.smul_def, eq_intCast] at hy
  have hyV : (y : ℂ) * β ∈ V := by
    have hi : IsIntegral V ((y : ℂ) * β) := hy'.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hb]; exact b.2
  have complex_sign_to_zmod2 : V.valuation (y : ℂ) = 1 := by
    have h := valuation_of_prime_not_dividing_n p y.natAbs hp h_prime_contains V hV
    rcases Int.natAbs_eq y with e | e
    · rw [e, Int.cast_natCast]; exact h
    · rw [e, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  rw [← V.valuation_le_one_iff]
  have h3 : V.valuation ((y : ℂ) * β) ≤ 1 := (V.valuation_le_one_iff _).2 hyV
  rwa [map_mul, complex_sign_to_zmod2, one_mul] at h3

theorem finite_algebraic_elements_in_valuation_subring {ι : Type} [Fintype ι] (β : ι → ℂ) (hβ : ∀ i, β i ∈ algebraicClosure ℚ ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 →
      ∀ i, β i ∈ V := by
  choose N hN h using fun i => algebraic_element_in_valuation_subring_derivations_valuations_frobenius (β i) (hβ i)
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp h_prime_contains V hV i =>
    h i p hp (fun hd => h_prime_contains (dvd_trans hd (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem unit_element_has_trivial_valuation (V : ValuationSubring ℂ) (β : ℂ) (h0 : β ≠ 0) (h1 : β ∈ V) (h2 : β⁻¹ ∈ V) :
    V.valuation β = 1 := by
  have hle : V.valuation β ≤ 1 := (V.valuation_le_one_iff β).2 h1
  have hle' : V.valuation β⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h2
  have hm : V.valuation β * V.valuation β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h3 : V.valuation β * V.valuation β⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hle') hlt
  exact absurd hm (ne_of_lt h3)

variable {T : structure_equiv_lift}

theorem valuation_mul_additivity_derivations_valuations_frobenius {a b : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral a f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral b g) : T.cyclic_vector_property_cartan_subalgebra_spectral (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem valuation_sum_bound_derivations_valuations_frobenius {a : ℕ} {f g : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral a f) (hg : T.cyclic_vector_property_cartan_subalgebra_spectral a g) : T.cyclic_vector_property_cartan_subalgebra_spectral a (f + g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ a * T.ev x g := hg s x
  show T.ev (s • x) (f + g) = s.1 ^ a * T.ev x (f + g)
  rw [map_add, map_add, h1, h2]; ring

theorem valuation_of_zero_derivations_valuations_frobenius (a : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral a (0 : T.R) := by
  intro s x
  show T.ev (s • x) 0 = s.1 ^ a * T.ev x 0
  simp

theorem valuation_of_algebra_map_zero (c : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R c) := by
  intro s x
  show T.ev (s • x) (algebraMap algebraic_closure_Q_in_C T.R c) = s.1 ^ 0 * T.ev x (algebraMap algebraic_closure_Q_in_C T.R c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem valuation_of_one_derivations_valuations_frobenius : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (1 : T.R) := by
  intro s x
  show T.ev (s • x) 1 = s.1 ^ 0 * T.ev x 1
  simp

theorem valuation_of_power_derivations_valuations_frobenius {a : ℕ} {f : T.R} (hf : T.cyclic_vector_property_cartan_subalgebra_spectral a f) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (a * n) (f ^ n) := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero]; exact valuation_of_one_derivations_valuations_frobenius
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact valuation_mul_additivity_derivations_valuations_frobenius ih hf

theorem valuation_of_finset_sum_derivations_valuations_frobenius {ι : Type} (s : Finset ι) (F : ι → T.R) (a : ℕ) (h : ∀ i ∈ s, T.cyclic_vector_property_cartan_subalgebra_spectral a (F i)) :
    T.cyclic_vector_property_cartan_subalgebra_spectral a (∑ i ∈ s, F i) :=
  Finset.sum_induction F (T.cyclic_vector_property_cartan_subalgebra_spectral a) (fun _ _ => valuation_sum_bound_derivations_valuations_frobenius) (valuation_of_zero_derivations_valuations_frobenius a) h

theorem valuation_of_monomial_product_derivations_valuations_frobenius (m : T.main_structure_graded_algebra_evaluation_complex) (s : Finset m.κ) (e : m.κ → ℕ) :
    T.cyclic_vector_property_cartan_subalgebra_spectral (∑ i ∈ s, e i) (∏ i ∈ s, m.z i ^ e i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty]; exact valuation_of_one_derivations_valuations_frobenius
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := valuation_of_power_derivations_valuations_frobenius (m.integer_matrix_one i) (e i)
    rw [one_mul] at h
    exact valuation_mul_additivity_derivations_valuations_frobenius h ih

theorem valuation_of_finsupp_monomial (m : T.main_structure_graded_algebra_evaluation_complex) (μ : m.κ →₀ ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral μ.degree (μ.prod fun i k => m.z i ^ k) := by
  rw [Finsupp.degree_apply]
  exact valuation_of_monomial_product_derivations_valuations_frobenius m μ.support μ

theorem valuation_of_homogeneous_component_eval (m : T.main_structure_graded_algebra_evaluation_complex) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) (n : ℕ) :
    T.cyclic_vector_property_cartan_subalgebra_spectral n (aeval m.z (homogeneousComponent n P)) := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine valuation_of_finset_sum_derivations_valuations_frobenius _ _ n fun μ hμ => ?_
  rw [aeval_monomial]
  have hd : μ.degree = n := (Finset.mem_filter.1 hμ).2
  have h := valuation_mul_additivity_derivations_valuations_frobenius (valuation_of_algebra_map_zero (T := T) (P.coeff μ)) (valuation_of_finsupp_monomial m μ)
  rwa [zero_add, hd] at h

theorem evaluation_faithfulness (T : structure_equiv_lift) (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn algebraic_closure_Q_in_C id ({f} : Set T.R) := (linearIndepOn_singleton_iff algebraic_closure_Q_in_C).2 hf
  have h2 := (T.ind _ h1).ne_zero (Set.mem_singleton f)
  exact h2 (funext h)

theorem aeval_eq_homogeneous_component_aeval (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) (h : T.cyclic_vector_property_cartan_subalgebra_spectral d (aeval m.z P)) :
    aeval m.z P = aeval m.z (homogeneousComponent d P) := by
  rw [← sub_eq_zero]
  apply evaluation_faithfulness T
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ j, c j = T.ev x (aeval m.z (homogeneousComponent j P)) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ y, T.ev y (aeval m.z P) = ∑ j ∈ Finset.range (P.totalDegree + 1),
      T.ev y (aeval m.z (homogeneousComponent j P)) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum]
  have coefficients_realizable_as_mvpolynomials : (∑ j ∈ Finset.range (P.totalDegree + 1), Polynomial.C (c j) * Polynomial.X ^ j) =
      Polynomial.C (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * Polynomial.X ^ d := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs0 : s ≠ 0 := hs
    have e1 : T.ev (Units.mk0 s hs0 • x) (aeval m.z P) = s ^ d * T.ev x (aeval m.z P) :=
      h (Units.mk0 s hs0) x
    have e2 : ∀ j, T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) = s ^ j * c j := by
      intro j; rw [hc j]; exact valuation_of_homogeneous_component_eval m P j (Units.mk0 s hs0) x
    have key : ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j =
        (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
      calc ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j
          = ∑ j ∈ Finset.range (P.totalDegree + 1),
              T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [e2 j]; ring
        _ = T.ev (Units.mk0 s hs0 • x) (aeval m.z P) := (hsum _).symm
        _ = s ^ d * T.ev x (aeval m.z P) := e1
        _ = (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
            rw [hsum x, mul_comm]
            exact congrArg (· * s ^ d) (Finset.sum_congr rfl fun j _ => (hc j).symm)
    show Polynomial.eval s _ = Polynomial.eval s _
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using key
  have h_deg : ∀ j ∈ Finset.range (P.totalDegree + 1), j ≠ d → c j = 0 := by
    intro j hj h_j_def
    have h2 := congrArg (fun p => Polynomial.coeff p j) coefficients_realizable_as_mvpolynomials
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h2
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd hj h'), if_pos rfl,
      if_neg h_j_def] at h2
    exact h2
  rw [map_sub, hsum x, Finset.sum_eq_single d, sub_self]
  · intro b hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure; rw [← hc b]; exact h_deg b hb homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  · intro hd'
    rw [homogeneousComponent_eq_zero, map_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at hd'
    omega

def monomials_of_degree_derivations_valuations_frobenius (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) : Finset T.R := by
  classical exact (Finset.finsuppAntidiag Finset.univ d).image fun μ => μ.prod fun i k => m.z i ^ k

def degree_d_span (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) : Submodule algebraic_closure_Q_in_C T.R := Submodule.span algebraic_closure_Q_in_C (monomials_of_degree_derivations_valuations_frobenius m d : Set T.R)

instance degree_d_span_finite_dimensional (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) : FiniteDimensional algebraic_closure_Q_in_C (degree_d_span m d) := by
  unfold degree_d_span; infer_instance

theorem homogeneous_component_eval_in_span (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (P : MvPolynomial m.κ algebraic_closure_Q_in_C) :
    aeval m.z (homogeneousComponent d P) ∈ degree_d_span m d := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hd : μ.degree = d := (Finset.mem_filter.1 hμ).2
  unfold monomials_of_degree_derivations_valuations_frobenius
  rw [Finset.coe_image]
  exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2
    ⟨(Finsupp.degree_eq_sum μ).symm.trans hd, Finset.subset_univ _⟩))

theorem degree_d_span_in_adjoin_and_degree (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (f : T.R) (hf : f ∈ degree_d_span m d) :
    f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) ∧ T.cyclic_vector_property_cartan_subalgebra_spectral d f := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    simp only [monomials_of_degree_derivations_valuations_frobenius, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_finsuppAntidiag] at hx
    obtain ⟨μ, ⟨hμ, -⟩, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ _
      exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
    · have total_coeff_degree : μ.degree = d := (Finsupp.degree_eq_sum μ).trans hμ
      rw [← total_coeff_degree]; exact valuation_of_finsupp_monomial m μ
  | zero => exact ⟨Subalgebra.zero_mem _, valuation_of_zero_derivations_valuations_frobenius d⟩
  | add x y _ _ hx hy => exact ⟨Subalgebra.add_mem _ hx.1 hy.1, valuation_sum_bound_derivations_valuations_frobenius hx.2 hy.2⟩
  | smul c x _ hx =>
    refine ⟨Subalgebra.smul_mem _ hx.1 c, ?_⟩
    rw [Algebra.smul_def]
    have h := valuation_mul_additivity_derivations_valuations_frobenius (valuation_of_algebra_map_zero (T := T) c) hx.2
    rwa [zero_add] at h

theorem valuation_subring_in_adjoin (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (f : T.R)
    (hf : f ∈ m.A V K) : f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := by
  have hle : m.A V K ≤ (Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨i, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hy
      exact Subalgebra.algebraMap_mem _ b
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact hle hf

theorem ev_adjoin_element_is_scalar (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (hx : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R)
    (hf : f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)) : ∃ c : algebraic_closure_Q_in_C, (c : ℂ) = T.ev x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨⟨_, hx i⟩, rfl⟩
  | algebraMap r => exact ⟨r, by rw [AlgHom.commutes]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 + c2, by rw [map_add, ← h1, ← h2]; rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 * c2, by rw [map_mul, ← h1, ← h2]; rfl⟩

theorem ev_adjoin_element_in_base_ring (m : T.main_structure_graded_algebra_evaluation_complex) (x : T.X) (hx : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R)
    (hf : f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)) : T.ev x f ∈ algebraic_closure_Q_in_C := by
  obtain ⟨c, hc⟩ := ev_adjoin_element_is_scalar m x hx f hf
  rw [← hc]; exact c.2

theorem adjoin_degree_d_in_span (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (f : T.R) (hf : f ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z))
    (hd : T.cyclic_vector_property_cartan_subalgebra_spectral d f) : f ∈ degree_d_span m d := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hf
  rw [aeval_eq_homogeneous_component_aeval m d P hd]
  exact homogeneous_component_eval_in_span m d P

theorem monomials_in_valuation_subring (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (V : ValuationSubring ℂ) (g : T.R) (hg : g ∈ monomials_of_degree_derivations_valuations_frobenius m d) :
    g ∈ m.A V ⊤ := by
  classical
  unfold monomials_of_degree_derivations_valuations_frobenius at hg
  obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hg
  show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ m.A V ⊤
  exact prod_mem fun i _ => pow_mem (show m.z i ∈ m.A V ⊤ from
    Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))) _

theorem small_coefficient_combination_in_module (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) (G : Finset T.R) (hG : ∀ g ∈ G, g ∈ m.A V ⊤)
    (c : T.R → algebraic_closure_Q_in_C) (hc : ∀ g ∈ G, V.valuation (c g : ℂ) < 1) (a : m.A V ⊤)
    (ha : a.1 = ∑ g ∈ G, c g • g) : a ∈ m.closure_transfer_across_spans V ⊤ := by
  have hk : ∀ g ∈ G, algebraMap algebraic_closure_Q_in_C T.R (c g) ∈ m.A V ⊤ := fun g hg =>
    Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨c g, Subring.mem_comap.2 (Subring.mem_inf.2
      ⟨(V.valuation_le_one_iff _).1 (le_of_lt (hc g hg)), by simp⟩), rfl⟩))
  have e : a = ∑ g ∈ G.attach, (⟨algebraMap algebraic_closure_Q_in_C T.R (c g), hk g.1 g.2⟩ : m.A V ⊤) * ⟨g.1, hG g.1 g.2⟩ := by
    apply Subtype.ext
    rw [ha, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach G (fun g => c g • g)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e]
  exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c g.1, hc g.1 g.2, rfl⟩)

def eval_on_degree_d_span (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (y : T.X) : degree_d_span m d →ₗ[algebraic_closure_Q_in_C] ℂ :=
  (T.ev y).toLinearMap ∘ₗ (degree_d_span m d).subtype

def joint_kernel_on_degree_d_span (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (F : Finset T.X) : Submodule algebraic_closure_Q_in_C (degree_d_span m d) :=
  ⨅ y : F, LinearMap.ker (eval_on_degree_d_span m d y.1)

theorem finite_separating_set_exists (m : T.main_structure_graded_algebra_evaluation_complex) (d : ℕ) (S : Set T.X)
    (hinj : ∀ f ∈ T.span_implies m.Γ, T.cyclic_vector_property_cartan_subalgebra_spectral d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) :
    ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ joint_kernel_on_degree_d_span m d F = ⊥ := by
  classical
  obtain ⟨K0, ⟨F, formally_smooth_2, rfl⟩, exists_orthogonal_nilpotent_element⟩ := IsArtinian.set_has_minimal
    {K | ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ joint_kernel_on_degree_d_span m d F = K} ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, formally_smooth_2, (Submodule.eq_bot_iff _).2 fun u hu => ?_⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ x ∈ S, T.ev x u.1 = 0 := by
    intro x hx
    have hle : joint_kernel_on_degree_d_span m d (insert x F) ≤ joint_kernel_on_degree_d_span m d F :=
      le_iInf fun y => iInf_le_of_le ⟨y.1, Finset.mem_insert_of_mem y.2⟩ le_rfl
    have heq : joint_kernel_on_degree_d_span m d (insert x F) = joint_kernel_on_degree_d_span m d F := by
      by_contra kernel_nonzero
      exact exists_orthogonal_nilpotent_element _ ⟨insert x F, by rw [Finset.coe_insert]; exact Set.insert_subset hx formally_smooth_2, rfl⟩
        (lt_of_le_of_ne hle kernel_nonzero)
    have hu' : u ∈ joint_kernel_on_degree_d_span m d (insert x F) := heq ▸ hu
    have h2 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu' ⟨x, Finset.mem_insert_self x F⟩)
    exact h2
  have h_mem_set_2 := degree_d_span_in_adjoin_and_degree m d u.1 u.2
  exact (Submodule.coe_eq_zero).1 (hinj u.1 ((m.full u.1).2 h_mem_set_2.1) h_mem_set_2.2 cubic_diophantine_bound_for_helper_fn)

theorem monomial_in_adjoin (m : T.main_structure_graded_algebra_evaluation_complex) (c : m.κ →₀ ℕ) : m.monomial_two_var c ∈ Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z) := by
  show (∏ i ∈ c.support, m.z i ^ c i) ∈ _
  exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem galois_equiv_polynomial_interpolation_derivations_valuations_frobenius : finite_witness_existence_derivations_valuations_frobenius := by
  classical
  intro T m d S hS hinj
  obtain ⟨F, formally_smooth_2, hK⟩ := finite_separating_set_exists m d S hinj
  set E : degree_d_span m d →ₗ[algebraic_closure_Q_in_C] (F → ℂ) := LinearMap.pi fun y : F => eval_on_degree_d_span m d y.1 with hE
  have existence_of_differentiable_determinant_function : LinearMap.ker E = ⊥ := by rw [hE, LinearMap.ker_pi]; exact hK
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective E existence_of_differentiable_determinant_function
  have h_deformation : ∀ j : F, ∃ c : T.R → algebraic_closure_Q_in_C, ∑ g ∈ monomials_of_degree_derivations_valuations_frobenius m d, c g • g = ((L (Pi.single j 1) : degree_d_span m d) : T.R) := by
    intro j
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (L (Pi.single j 1)).2
    exact ⟨c, hc⟩
  choose cf hcf using h_deformation
  have existence_special_eigenvector : ∀ x : F, ∃ c ∈ m.χ, ∀ i ∈ c.support, T.ev x.1 (m.z i) ≠ 0 := fun x =>
    ((m.special_mu_set fun i => T.ev x.1 (m.z i)).1 ⟨x.1, rfl⟩).1
  choose cast_to_complex symplectic_prop single_gen_result using existence_special_eigenvector
  have kernel_nonzero : ∀ x : F, T.ev x.1 (m.monomial_two_var (cast_to_complex x)) ≠ 0 := by
    intro x
    show T.ev x.1 (∏ i ∈ (cast_to_complex x).support, m.z i ^ (cast_to_complex x) i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (single_gen_result x i hi)
  have hQ : ∀ x : F, T.ev x.1 (m.monomial_two_var (cast_to_complex x)) ∈ algebraic_closure_Q_in_C := fun x =>
    ev_adjoin_element_in_base_ring m x.1 (hS x.1 (formally_smooth_2 x.2)) _ (monomial_in_adjoin m (cast_to_complex x))
  obtain ⟨height_bound_implications, hN1, h1⟩ := finite_algebraic_elements_in_valuation_subring (fun q : F × m.κ => T.ev q.1.1 (m.z q.2)) (fun q => hS q.1.1 (formally_smooth_2 q.1.2) q.2)
  obtain ⟨N2, hN2, h2⟩ := finite_algebraic_elements_in_valuation_subring (fun x : F => T.ev x.1 (m.monomial_two_var (cast_to_complex x))) hQ
  obtain ⟨projective_three_points, h_scaled_bound_9, h3⟩ := finite_algebraic_elements_in_valuation_subring (fun x : F => (T.ev x.1 (m.monomial_two_var (cast_to_complex x)))⁻¹) (fun x => inv_mem (hQ x))
  obtain ⟨bilinear_trace_bound, ideal_power_membership, h4⟩ := finite_algebraic_elements_in_valuation_subring (fun q : F × monomials_of_degree_derivations_valuations_frobenius m d => ((cf q.1 q.2.1 : algebraic_closure_Q_in_C) : ℂ)) (fun q => (cf q.1 q.2.1).2)
  refine ⟨↑F, formally_smooth_2, F.finite_toSet, height_bound_implications * N2 * projective_three_points * bilinear_trace_bound, by positivity, fun p hp h_prime_contains V hV => ?_⟩
  have d1 : ¬ p ∣ height_bound_implications := fun h => h_prime_contains (((h.mul_right N2).mul_right projective_three_points).mul_right bilinear_trace_bound)
  have d2 : ¬ p ∣ N2 := fun h => h_prime_contains (((h.mul_left height_bound_implications).mul_right projective_three_points).mul_right bilinear_trace_bound)
  have d3 : ¬ p ∣ projective_three_points := fun h => h_prime_contains ((h.mul_left (height_bound_implications * N2)).mul_right bilinear_trace_bound)
  have D4_vec_mul_injective : ¬ p ∣ bilinear_trace_bound := fun h => h_prime_contains (h.mul_left (height_bound_implications * N2 * projective_three_points))
  have g1 := h1 p hp d1 V hV
  have g2 := h2 p hp d2 V hV
  have eta2_over_eta3_cubed := h3 p hp d3 V hV
  have analytic_zeta_polynomial_dependence_result := h4 p hp D4_vec_mul_injective V hV
  refine ⟨?_, ?_⟩
  · intro a ha h_j_bound_2
    have hadj := valuation_subring_in_adjoin m V ⊤ a.1 a.2
    have haU : a.1 ∈ degree_d_span m d := adjoin_degree_d_in_span m d a.1 hadj ha
    have hq : ∀ y : F, ∃ q : algebraic_closure_Q_in_C, (q : ℂ) = T.ev y.1 a.1 := fun y => ev_adjoin_element_is_scalar m y.1 (hS y.1 (formally_smooth_2 y.2)) a.1 hadj
    choose q hq using hq
    have trunc_error_bound_2 : E ⟨a.1, haU⟩ = ∑ j : F, q j • Pi.single j (1 : ℂ) := by
      funext k
      have hk : E ⟨a.1, haU⟩ k = T.ev k.1 a.1 := rfl
      rw [hk, ← hq k, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one]; rfl
      · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hu : (⟨a.1, haU⟩ : degree_d_span m d) = ∑ j : F, q j • L (Pi.single j 1) := by
      have h := LinearMap.congr_fun hL ⟨a.1, haU⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, trunc_error_bound_2, map_sum]
      simp only [map_smul]
    have ha' : a.1 = ∑ g ∈ monomials_of_degree_derivations_valuations_frobenius m d, (∑ j : F, q j * cf j g) • g := by
      calc a.1 = ((⟨a.1, haU⟩ : degree_d_span m d) : T.R) := rfl
        _ = ∑ j : F, q j • ((L (Pi.single j 1) : degree_d_span m d) : T.R) := by
          rw [hu, Submodule.coe_sum]; simp only [Submodule.coe_smul]
        _ = ∑ j : F, q j • ∑ g ∈ monomials_of_degree_derivations_valuations_frobenius m d, cf j g • g := by simp only [← hcf]
        _ = ∑ g ∈ monomials_of_degree_derivations_valuations_frobenius m d, (∑ j : F, q j * cf j g) • g := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    refine small_coefficient_combination_in_module m V (monomials_of_degree_derivations_valuations_frobenius m d) (monomials_in_valuation_subring m d V) (fun g => ∑ j : F, q j * cf j g) ?_ a ha'
    intro g hg
    push_cast
    refine (V.valuation).map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    have q_pow_ne_zero : V.valuation (q j : ℂ) < 1 := by rw [hq j]; exact h_j_bound_2 j.1 j.2
    have hcj : V.valuation (cf j g : ℂ) ≤ 1 := (V.valuation_le_one_iff _).2 (analytic_zeta_polynomial_dependence_result (j, ⟨g, hg⟩))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hcj) q_pow_ne_zero
  · intro x hx
    exact ⟨fun i => g1 (⟨x, hx⟩, i), cast_to_complex ⟨x, hx⟩, symplectic_prop ⟨x, hx⟩,
      unit_element_has_trivial_valuation V _ (kernel_nonzero ⟨x, hx⟩) (g2 ⟨x, hx⟩) (eta2_over_eta3_cubed ⟨x, hx⟩)⟩

end almost_complex_lattice_automorphic.derivations_valuations_frobenius
