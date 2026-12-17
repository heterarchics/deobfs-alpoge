import Proofs.valuation_trace_bounds
import Proofs.valuation_algebraic_independence
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section
namespace derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
open MvPolynomial Set IntermediateField transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J reduction_valuation_roth derivation_approximation_framework.valuation_approximation_main
open Submodule (span subset_span mul_mem_mul pow_mem_pow)
variable {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] {y : κ → R} {O : ValuationSubring R}

theorem valuation_span_power_bound_valuation_bound_transcendence_basis_replacement (o : Over Ω O) {S : Set R} {γ : O.ValueGroup} (h : ∀ a ∈ S, O.valuation a ≤ γ) (n : ℕ) :
    ∀ x ∈ span Ω S ^ n, O.valuation x ≤ γ ^ n := by
  have h1 : ∀ x ∈ span Ω S, O.valuation x ≤ γ := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m => exact h x m
    | zero => rw [map_zero]; exact zero_le
    | add a b _ _ p q => exact O.valuation.map_add_le p q
    | smul c a _ p =>
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
  induction n with
  | zero =>
    intro x m
    rw [pow_zero] at m ⊢
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 m
    exact (O.valuation_le_one_iff _).2 (o c)
  | succ n ih =>
    intro x m
    rw [pow_succ] at m ⊢
    exact Submodule.mul_induction_on m (fun a p b q => (map_mul _ _ _).trans_le (mul_le_mul' (ih a p) (h1 b q)))
      fun a b p q => O.valuation.map_add_le p q

theorem cardinality_rank_sum_bound {θ : R} {M : O.ValueGroup} (a : ℕ → R) (n : ℕ) (h : ∀ i, O.valuation (a i) ≤ M)
    (e : ∑ i ∈ Finset.range (n + 1), a i * θ ^ i = 0) : O.valuation (a n * θ) ≤ M := by
  rcases le_or_gt (O.valuation θ) 1 with l | l
  · exact (map_mul _ _ _).trans_le ((mul_le_of_le_one_right' l).trans (h n))
  rw [Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  rcases n with _ | n
  · rw [Finset.sum_range_zero, neg_zero, pow_zero, mul_one] at e
    rw [← e, zero_mul, map_zero]
    exact zero_le
  refine le_of_mul_le_mul_right (a := O.valuation θ ^ n) ?_ (pow_pos (zero_lt_one.trans l) n)
  rw [← map_pow, ← map_mul, mul_assoc, ← pow_succ', ← e, Valuation.map_neg]
  refine O.valuation.map_sum_le fun i m => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right₀ l.le (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))

theorem det_of_subfield_matrix {r : ℕ} (U : Submodule Ω R) (M : Matrix (Fin r) (Fin r) R) (h : ∀ i j, M i j ∈ U) : M.det ∈ U ^ r := by
  have p : ∀ (f : Fin r → R) (s : Finset (Fin r)), (∀ i, f i ∈ U) → ∏ i ∈ s, f i ∈ U ^ s.card := fun f s m => by
    induction s using Finset.cons_induction with
    | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact Submodule.one_le.1 le_rfl
    | cons a s n ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact mul_mem_mul (m a) ih
  rw [Matrix.det_apply]
  refine sum_mem fun s _ => zsmul_mem (x := ∏ i, M (s i) i) ?_ (Equiv.Perm.sign s : ℤ)
  simpa using p (fun i => M (s i) i) Finset.univ fun i => h _ _

theorem dehomogenization (E : IntermediateField Ω R) {r : ℕ} (b : Module.Basis (Fin r) E R) (U : Submodule Ω R)
    (m : ∀ i j, (Algebra.trace E R (b i * b j) : R) ∈ U) (h : R) (t : ∀ i, (Algebra.trace E R (h * b i) : R) ∈ U) :
    ∃ c : Fin r → R, (∀ j, c j ∈ U ^ r) ∧ (Algebra.discr E b : R) * h = ∑ j, c j * b j := by
  refine ⟨fun j => algebraMap E R ((Algebra.traceMatrix E b).cramer (fun i => Algebra.trace E R (h * b i)) j), fun j => ?_, ?_⟩
  · beta_reduce
    rw [Matrix.cramer_apply, RingHom.map_det]
    refine det_of_subfield_matrix U _ fun i l => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply]
    split_ifs
    · exact t i
    · exact m i l
  · beta_reduce
    rw [← Algebra.traceMatrix_of_basis_mulVec, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    conv_lhs => rw [← b.sum_equivFun h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def]
    rfl

theorem exists_factor_nonzero_map [CharZero Ω] (E : IntermediateField Ω R) [FiniteDimensional E R] {N : ℕ} {ξ : Fin N → R} (prod_type_decidable : adjoin Ω (range ξ) = ⊤) :
    ∃ θ ∈ span Ω (range ξ), adjoin E {θ} = ⊤ := by
  have := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨θ, h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun s : {s : (R →ₐ[E] AlgebraicClosure R) × (R →ₐ[E] AlgebraicClosure R) // s.1 ≠ s.2} =>
      (LinearMap.eqLocus (s.1.1.restrictScalars Ω).toLinearMap (s.1.2.restrictScalars Ω).toLinearMap).comap (span Ω (range ξ)).subtype)
    fun s e => s.2 (AlgHom.ext fun a => by
      have m : a ∈ adjoin Ω (range ξ) := prod_type_decidable ▸ mem_top
      induction m using adjoin_induction with
      | mem x m => exact (e.ge (Submodule.mem_top (x := ⟨x, subset_span m⟩)) :)
      | algebraMap c => rw [IsScalarTower.algebraMap_apply Ω E R, AlgHom.commutes, AlgHom.commutes]
      | add a b _ _ p q => rw [map_add, map_add, p, q]
      | inv a _ p => rw [map_inv₀, map_inv₀, p]
      | mul a b _ _ p q => rw [map_mul, map_mul, p, q])
  exact ⟨θ, θ.2, (Field.primitive_element_iff_algHom_eq_of_eval' E (AlgebraicClosure R) (fun _ => IsAlgClosed.splits _) _).2
    fun s t e => by_contra fun n => h ⟨(s, t), n⟩ e⟩

variable [Fintype κ]

theorem valuation_span_power_height_bound (o : Over Ω O) {n : ℕ} {x : R} (m : x ∈ span Ω (insert 1 (range y)) ^ n) : O.valuation x ≤ ht y O ^ n := by
  refine valuation_span_power_bound_valuation_bound_transcendence_basis_replacement o ?_ n x m
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact (map_one _).trans_le (le_max_left _ _)
  · exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i))

theorem lead (forall_measurable : AlgebraicIndependent Ω y) {B : ℕ} {θ : R} (h : ∃ P ≠ (0 : MvPolynomial (Option κ) Ω), P.totalDegree ≤ B ∧
    aeval (Option.elim · θ y) P = 0) : ∃ a : adjoin Ω (range y), a ≠ 0 ∧ (a : R) ∈ span Ω (insert 1 (range y)) ^ B ∧
      (∀ O : ValuationSubring R, Over Ω O → O.valuation (a * θ) ≤ ht y O ^ B) ∧ (minpoly (adjoin Ω (range y)) θ).natDegree ≤ B ∧
      ∀ O : ValuationSubring R, (∀ Q : MvPolynomial κ Ω, O.valuation (aeval y Q) ≤ 1) →
        ∀ n, algebraMap _ R ((minpoly (adjoin Ω (range y)) (a * θ)).coeff n) ∈ O := by
  obtain ⟨P, P0, dg, e⟩ := h
  let f : MvPolynomial κ Ω →+* adjoin Ω (range y) := (aeval y : MvPolynomial κ Ω →ₐ[Ω] R).toRingHom.codRestrict _ fun P =>
    algebra_adjoin_le_adjoin Ω _ ((Algebra.adjoin_range_eq_range_aeval Ω y).ge ⟨P, rfl⟩)
  have proper_subgroup_existence : Function.Injective f := fun _ _ e => forall_measurable (congrArg Subtype.val e)
  have p0 : optionEquivLeft Ω κ P ≠ 0 := (map_ne_zero_iff _ (optionEquivLeft Ω κ).injective).2 P0
  have ev : (optionEquivLeft Ω κ P).eval₂ (aeval y : MvPolynomial κ Ω →ₐ[Ω] R).toRingHom θ = 0 := by
    rw [← e]
    exact DFunLike.congr_fun (ringHom_ext (fun c => by simp [optionEquivLeft_C]) fun o => by
      rcases o with _ | i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some] :
      (Polynomial.eval₂RingHom (aeval y : MvPolynomial κ Ω →ₐ[Ω] R).toRingHom θ).comp (optionEquivLeft Ω κ).toRingEquiv.toRingHom =
        (aeval (Option.elim · θ y) : MvPolynomial (Option κ) Ω →ₐ[Ω] R).toRingHom) P
  have cm : ∀ i, aeval y ((optionEquivLeft Ω κ P).coeff i) ∈ span Ω (insert 1 (range y)) ^ B := fun i =>
    pp.2 ⟨_, (totalDegree_coeff_optionEquivLeft_le _ _ P i).trans dg, rfl⟩
  have nd : (optionEquivLeft Ω κ P).natDegree ≤ B :=
    (natDegree_optionEquivLeft _ P).trans_le ((degreeOf_le_totalDegree _ _).trans dg)
  generalize optionEquivLeft Ω κ P = p at p0 ev cm nd
  refine ⟨f p.leadingCoeff, (map_ne_zero_iff f proper_subgroup_existence).2 (Polynomial.leadingCoeff_ne_zero.2 p0), cm _, fun O o =>
    cardinality_rank_sum_bound (fun i => aeval y (p.coeff i)) _ (fun i => valuation_span_power_height_bound o (cm i)) ((Polynomial.eval₂_eq_sum_range _ _).symm.trans ev),
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ (p := p.map f) ?_) ((Polynomial.map_ne_zero_iff proper_subgroup_existence).2 p0)).trans
      Polynomial.natDegree_map_le).trans nd, fun O o n => ?_⟩
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact ev
  · obtain ⟨q, m, z⟩ := RingHom.isIntegralElem_leadingCoeff_mul _ p θ ev
    have i : IsIntegral (O.comap (algebraMap (adjoin Ω (range y)) R)) ((f p.leadingCoeff : R) * θ) :=
      ⟨q.map (f.codRestrict _ fun Q => (O.valuation_le_one_iff _).1 (o Q)), m.map _, by
        rw [Polynomial.eval₂_map]
        exact z⟩
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (adjoin Ω (range y)) i, Polynomial.coeff_map]
    exact ((minpoly (O.comap (algebraMap (adjoin Ω (range y)) R)) ((f p.leadingCoeff : R) * θ)).coeff n).2

variable [DecidableEq κ] {D : κ → Derivation Ω R R}

theorem injective_update {i : κ} {t : R} (tb : IsTranscendenceBasis Ω y)
    (q : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval y P) = 1) (z : t ≠ 0) (p : O.valuation t < 1) :
    transcendence_basis_special_element Ω O (Function.update y i t) i := by
  have p' : O.valuation (Function.update y i t i) < 1 := by rwa [Function.update_self]
  have q' : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i t) P) = 1 := fun P n v => by
    refine Eq.trans (congrArg _ ?_) (q P n v)
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _) rfl
  exact ⟨(is_unit_of_is_unit_submodule p' q' (by rwa [Function.update_self])).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge, p', q'⟩

variable [CharZero Ω] (main_result_6_2 : dense_implies_nonempty_extension) (adjugate_times_eval : valuation_extension_property_derivation_approximation_framework) (f : tangent_space_structure y D)
include main_result_6_2 adjugate_times_eval f

theorem valuation_bound_for_adjoin_extension (eta : valuation_ring_derivation_extension_derivation_approximation_framework) {θ : R} (top : adjoin (adjoin Ω (range y)) {θ} = ⊤) (d π : MvPolynomial κ Ω) (p : Prime π) (q : homogeneous_prime_annihilator y π O)
    (cylinder_indicator : ¬π ∣ d → standard_etale_chart_data O θ (minpoly (adjoin Ω (range y)) θ)) :
    derivation_on_ideal_derivation_extension_algebraic Ω O ∧ ∀ z : κ → R, (∀ j, z j ∈ O) → O.valuation (aeval y d) * O.valuation (wronskian_2x2 D z) ≤ 1 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap Ω (adjoin Ω (range y))).injective
  obtain ⟨i, v⟩ : π.vars.Nonempty := Finset.nonempty_iff_ne_empty.2 fun e => by
    have c := vars_eq_empty_iff_eq_C.1 e
    refine p.not_isUnit (c ▸ (Ne.isUnit fun z => p.ne_zero ?_).map C)
    rw [c, z, map_zero]
  have dp : ∀ a (P : MvPolynomial κ Ω), O.valuation (D a (aeval y P)) ≤ 1 := fun a P => by
    obtain ⟨P', e⟩ := derivative_of_evaluation_is_evaluation f.dual a P
    exact e ▸ q.1 P'
  have k := to_matrix main_result_6_2 adjugate_times_eval f (injective_update f.tb (q.image_of_e_as_finset v) (fun e => p.ne_zero (algebraicIndependent_iff.1 f.tb.1 π e)) q.2.1) fun a b => by
    by_cases e : b = i
    · rw [e, Function.update_self]
      exact dp a π
    · rw [Function.update_of_ne e]
      simpa using dp a (X b)
  refine ⟨k.1, fun z m => ?_⟩
  by_cases n : π ∣ d
  · obtain ⟨t, rfl⟩ := n
    have := k.2 z m
    rw [Function.update_self] at this
    rw [map_mul, map_mul, mul_right_comm]
    exact mul_le_one' this (q.1 t)
  refine mul_le_one' (q.1 d) (bilinear_form_measurable fun a b => (O.valuation_le_one_iff _).2 ?_)
  refine eta _ R O θ (minpoly (adjoin Ω (range y)) θ) ((D a).restrictScalars ℤ) (cylinder_indicator n) ?_ (z b) (top.ge trivial) (m b)
  · rintro _ ⟨⟨c, hc⟩, rfl⟩ (co : c ∈ O)
    obtain ⟨P, Q, -, e, r⟩ := rational_representation_with_coprime_denominator f.tb.1 hc
    have e' : aeval y Q * D a c = D a (aeval y P) - c * D a (aeval y Q) := by
      rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left]
    have l : O.valuation (aeval y Q * D a c) ≤ 1 := e' ▸ O.valuation.map_sub_le (dp a P)
      ((map_mul _ _ _).trans_le (mul_le_one' ((O.valuation_le_one_iff _).2 co) (dp a Q)))
    rw [map_mul, q.2.2 Q (r π O p q co), one_mul, O.valuation_le_one_iff] at l
    exact l

theorem trace_power_nonvanishing [FiniteDimensional (adjoin Ω (range y)) R] {h : R} {N : ℕ}
    (nat_index_eq : ∀ (π : MvPolynomial κ Ω) O, Prime π → homogeneous_prime_annihilator y π O → O.valuation h ≤ ht y O ^ N)
    (pair_two_eq_add : ∀ O, derivation_on_ideal_derivation_extension_algebraic Ω O → (∀ z : κ → R, (∀ j, z j ∈ O) → O.valuation (wronskian_2x2 D z) ≤ ht y O) → O.valuation h ≤ ht y O ^ N) :
    (Algebra.trace (adjoin Ω (range y)) R h : R) ∈ span Ω (insert 1 (range y)) ^ (Fintype.card κ * N) := by
  have := charZero_of_injective_algebraMap (algebraMap Ω (adjoin Ω (range y))).injective
  have monomial_product_foundations : ∀ j, y j ∈ adjoin Ω (range y) := fun j => subset_adjoin _ _ ⟨j, rfl⟩
  obtain ⟨Q, hQ⟩ := height_aeval_T f.tb.1 (Algebra.trace (adjoin Ω (range y)) R h).2 fun π p => trace_galois_sum_identity _ monomial_product_foundations f.tb.1 p _ fun O q => by
    refine (O.valuation_le_one_iff _).1 ((nat_index_eq π O p q).trans (pow_le_one' ?_ _))
    exact max_le le_rfl (Finset.sup_le fun i _ => by simpa using q.1 (X i))
  refine pp.2 ⟨Q, adelic_polynomial_height fun i => ?_, hQ⟩
  have p : ∀ O : ValuationSubring R, 0 < O.valuation (y i) ^ N := fun O =>
    pow_pos (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (f.tb.1.ne_zero i))) _
  have w : ∀ (O : ValuationSubring R) s, (y i ^ N)⁻¹ * s ∈ O ↔ O.valuation s ≤ O.valuation (y i) ^ N := fun O s => by
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, map_pow, inv_mul_le_iff₀ (p O), mul_one]
  obtain ⟨O, q, o⟩ := trace_galois_sum_identity _ (inverse_of_transcendence_basis_element f.tb i).2 (inverse_of_transcendence_basis_element f.tb i).1.1 (X_prime (i := i))
    ((⟨(y i ^ N)⁻¹, inv_mem (pow_mem (monomial_product_foundations i) N)⟩ : adjoin Ω (range y)) • h) fun O q => by
      have k := combine_x main_result_6_2 adjugate_times_eval f q
      exact (w O _).2 (k.2.2.1 ▸ pair_two_eq_add O k.1 k.2.1)
  rw [map_smul] at o
  exact (combine_x main_result_6_2 adjugate_times_eval f q).2.2.2 Q N (hQ ▸ (w O _).1 o)

theorem auxiliary_denominator_existence (eta : valuation_ring_derivation_extension_derivation_approximation_framework) {N B m a t L : ℕ} (height_of_finite_family_nonneg : t = N * (B * (B + B))) (hL : L = B * N * a + (t * B + 1) * m + B * B) (ξ : Fin N → R)
    (sub : range y ⊆ range ξ) (prod_type_decidable : adjoin Ω (range ξ) = ⊤) (H : ∀ θ ∈ card_product_bound_T Ω ξ, ∃ P ≠ (0 : MvPolynomial (Option κ) Ω),
      P.totalDegree ≤ B ∧ aeval (Option.elim · θ y) P = 0) : ∃ d ≠ 0, ∀ g, full_data_transcendence_bounded_freeness D m (fun O => ht ξ O ^ a) g →
        d * g ∈ span Ω (insert 1 (range ξ)) ^ ((N * L + t) * B + (B + 1) * B) := by
  have := fg_top_iff.1 f.fg
  have al := f.tb.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) R
  have : FiniteDimensional (adjoin Ω (range y)) R := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := charZero_of_injective_algebraMap (algebraMap Ω (adjoin Ω (range y))).injective
  have cN : Fintype.card κ ≤ N := by
    choose s hs using fun i => sub (mem_range_self i)
    simpa using Fintype.card_le_of_injective s fun i j e => f.tb.1.injective (by rw [← hs, ← hs, e])
  have mono : ∀ (S : Set R) {n n' : ℕ}, n ≤ n' → span Ω (insert 1 S) ^ n ≤ span Ω (insert 1 S) ^ n' := fun S _ _ l =>
    pow_le_pow_right' (Submodule.one_le.2 (subset_span (mem_insert _ _))) l
  have yx : ∀ n : ℕ, span Ω (insert 1 (range y)) ^ n ≤ span Ω (insert 1 (range ξ)) ^ n :=
    pow_le_pow_left' (Submodule.span_mono (insert_subset_insert sub))
  have h1 : ∀ O, 1 ≤ ht y O := fun O => le_max_left _ _
  have fiber_over_set : ∀ {π : MvPolynomial κ Ω} {O}, homogeneous_prime_annihilator y π O → Over Ω O := fun {π O} q c =>
    (O.valuation_le_one_iff _).1 (by simpa using q.1 (C c))
  obtain ⟨lattice_height_bound, tm, factor_map_x⟩ := exists_factor_nonzero_map (adjoin Ω (range y)) prod_type_decidable
  obtain ⟨s, s0, sum_is_type_fn, transition_matrix_entry, sd, sc⟩ := lead f.tb.1 (H lattice_height_bound tm)
  have top : adjoin (adjoin Ω (range y)) {(s : R) * lattice_height_bound} = ⊤ := eq_top_iff.2 (factor_map_x.ge.trans (adjoin_simple_le_iff.2 (by
    have := (adjoin (adjoin Ω (range y)) {(s : R) * lattice_height_bound}).smul_mem (x := s⁻¹) (mem_adjoin_simple_self _ _)
    rwa [show (s : R) * lattice_height_bound = s • lattice_height_bound from rfl, inv_smul_smul₀ s0] at this)))
  have witt_index_inl : (s : R) * lattice_height_bound ∈ span Ω (insert 1 (range ξ)) ^ (B + 1) := by
    rw [pow_succ]
    exact mul_mem_mul (yx B sum_is_type_fn) (Submodule.span_mono (subset_insert _ _) tm)
  generalize (s : R) * lattice_height_bound = θ at transition_matrix_entry sc top witt_index_inl
  obtain ⟨pb, rfl⟩ : ∃ pb : PowerBasis (adjoin Ω (range y)) R, pb.gen = θ :=
    ⟨(adjoin.powerBasis (Algebra.IsIntegral.isIntegral θ)).map ((equivOfEq top).trans topEquiv), rfl⟩
  have growth_factor_expr : pb.dim ≤ B := by
    rwa [← pb.finrank, ← (Field.primitive_element_iff_minpoly_natDegree_eq _ lattice_height_bound).1 factor_map_x]
  have bv : ∀ O : ValuationSubring R, Over Ω O → ∀ j, O.valuation (pb.basis j) ≤ ht y O ^ (B * B) := fun O o j => by
    rw [pb.basis_eq_pow, map_pow]
    refine (pow_le_pow_left' (transition_matrix_entry O o) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right' (h1 O) (Nat.mul_le_mul_left _ (j.2.le.trans growth_factor_expr))
  have tm : ∀ i j, (Algebra.trace (adjoin Ω (range y)) R (pb.basis i * pb.basis j) : R) ∈ span Ω (insert 1 (range y)) ^ t := fun i j => by
    have e : ∀ O : ValuationSubring R, Over Ω O → O.valuation (pb.basis i * pb.basis j) ≤ ht y O ^ (B * (B + B)) := fun O o => by
      rw [map_mul, mul_add, pow_add]
      exact mul_le_mul' (bv O o i) (bv O o j)
    exact mono _ (height_of_finite_family_nonneg ▸ Nat.mul_le_mul_right _ cN) (trace_power_nonvanishing main_result_6_2 adjugate_times_eval f (fun π O _ q => e O (fiber_over_set q)) fun O r _ => e O r.2)
  have half_rank : (Algebra.discr (adjoin Ω (range y)) pb.basis : R) ∈ span Ω (insert 1 (range y)) ^ (t * B) := by
    refine mono _ (Nat.mul_le_mul_left t growth_factor_expr) ?_
    rw [pow_mul]
    exact mem_of_eq_of_mem ((algebraMap (adjoin Ω (range y)) R).map_det (Algebra.traceMatrix _ pb.basis)) (det_of_subfield_matrix _ _ tm)
  have d0 : (Algebra.discr (adjoin Ω (range y)) pb.basis : R) ≠ 0 := fun e => Algebra.discr_not_zero_of_basis _ pb.basis (Subtype.ext e)
  obtain ⟨d, -, hd⟩ := pp.1 half_rank
  have cylinder_indicator : ∀ (π : MvPolynomial κ Ω) O, homogeneous_prime_annihilator y π O → ¬π ∣ d → standard_etale_chart_data O pb.gen (minpoly (adjoin Ω (range y)) pb.gen) := fun π O q n => by
    have parameter_y_at_least_one : ht y O ≤ 1 := max_le le_rfl (Finset.sup_le fun i _ => by simpa using q.1 (X i))
    refine ⟨minpoly.monic pb.isIntegral_gen, minpoly.aeval _ _, sc O q.1, le_antisymm ?_ ?_⟩
    · rw [Polynomial.aeval_eq_sum_range, O.valuation_le_one_iff]
      refine sum_mem fun i _ => ?_
      rw [Polynomial.coeff_derivative, Algebra.smul_def, map_mul, map_add (algebraMap (adjoin Ω (range y)) R), map_natCast, map_one]
      exact mul_mem (mul_mem (sc O q.1 _) (add_mem (natCast_mem O _) (one_mem O)))
        (pow_mem ((O.valuation_le_one_iff _).1 ((transition_matrix_entry O (fiber_over_set q)).trans (pow_le_one' parameter_y_at_least_one _))) _)
    · have l : (minpolyDiv (adjoin Ω (range y)) pb.gen).natDegree < pb.dim := by
        rw [← pb.natDegree_minpoly]
        exact natDegree_minpolyDiv_lt pb.isIntegral_gen
      obtain ⟨c, hc, e⟩ := dehomogenization _ pb.basis _ tm (pb.basis.traceDual ⟨_, l⟩) fun i => by
        rw [Module.Basis.trace_traceDual_mul]
        split_ifs
        · exact mono _ (Nat.zero_le t) (by rw [pow_zero]; exact Submodule.one_le.1 le_rfl)
        · exact zero_mem _
      have v : O.valuation (∑ j, c j * pb.basis j) ≤ 1 := O.valuation.map_sum_le fun j _ => (map_mul _ _ _).trans_le (mul_le_one'
        ((valuation_span_power_height_bound (fiber_over_set q) (by rw [pow_mul]; exact hc j)).trans (pow_le_one' parameter_y_at_least_one (t * pb.dim))) ((bv O (fiber_over_set q) j).trans (pow_le_one' parameter_y_at_least_one _)))
      rw [← e, ← hd, map_mul, q.2.2 d n, one_mul, Module.Basis.traceDual_powerBasis_eq,
        (minpolyDiv_monic pb.isIntegral_gen).coeff_natDegree, one_div, map_inv₀] at v
      exact (inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 ((Algebra.IsSeparable.isSeparable (adjoin Ω (range y))
        pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _))))).1 v
  choose e e0 em ev _ using fun i => lead f.tb.1 (H (ξ i) (subset_span ⟨i, rfl⟩))
  have e1 : ∀ O : ValuationSubring R, Over Ω O → O.valuation (∏ i, (e i : R)) * ht ξ O ≤ ht y O ^ (B * N) := fun O o => by
    have l : ht ξ O ≤ ∏ i, max 1 (O.valuation (ξ i)) :=
      max_le (Finset.one_le_prod' fun _ _ => le_max_left _ _) (Finset.sup_le fun i m => (le_max_right 1 _).trans
        (Finset.single_le_prod' (f := fun i => max 1 (O.valuation (ξ i))) (fun _ _ => le_max_left _ _) m))
    refine (mul_le_mul_right l _).trans ?_
    rw [map_prod, ← Finset.prod_mul_distrib, pow_mul, ← Fin.prod_const]
    refine Finset.prod_le_prod' fun i _ => ?_
    rcases max_choice 1 (O.valuation (ξ i)) with q | q <;> rw [q]
    · exact (mul_one _).trans_le (valuation_span_power_height_bound o (em i))
    · exact (map_mul _ _ _).symm.trans_le (ev i O o)
  refine ⟨aeval y d * ((∏ i, (e i : R)) ^ a * aeval y d ^ m), mul_ne_zero (hd ▸ d0) (mul_ne_zero (pow_ne_zero _
    (Finset.prod_ne_zero_iff.2 fun i _ z => e0 i (Subtype.ext z))) (pow_ne_zero _ (hd ▸ d0))), fun g hg => ?_⟩
  have key : ∀ j (O : ValuationSubring R), derivation_on_ideal_derivation_extension_algebraic Ω O → (∀ z : κ → R, (∀ j, z j ∈ O) →
      O.valuation (aeval y d) * O.valuation (wronskian_2x2 D z) ≤ ht y O ^ (t * B + 1)) →
        O.valuation ((∏ i, (e i : R)) ^ a * aeval y d ^ m * g * pb.basis j) ≤ ht y O ^ L := fun j O r h => by
    obtain ⟨u, uo, l⟩ := hg O r
    rw [hL, pow_add, pow_add, pow_mul _ (B * N), pow_mul _ (t * B + 1), map_mul, map_mul, map_mul, map_pow, map_pow]
    refine mul_le_mul' ((mul_le_mul_right l _).trans ?_) (bv O r.2 j)
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' (e1 O r.2) a) (pow_le_pow_left' (h u uo) m)
  obtain ⟨c, hc, ex⟩ := dehomogenization _ pb.basis (span Ω (insert 1 (range y)) ^ (N * L + t)) (fun i j => mono _ (Nat.le_add_left _ _) (tm i j))
    ((∏ i, (e i : R)) ^ a * aeval y d ^ m * g) fun j => mono _ ((Nat.mul_le_mul_right L cN).trans (Nat.le_add_right _ _))
      (trace_power_nonvanishing main_result_6_2 adjugate_times_eval f (fun π O p q => by
        have k := valuation_bound_for_adjoin_extension main_result_6_2 adjugate_times_eval f eta top d π p q (cylinder_indicator π O q)
        exact key j O k.1 fun z o => (k.2 z o).trans (one_le_pow_of_one_le' (h1 O) _)) fun O r h => key j O r fun z o => by
          rw [pow_succ, hd]
          exact mul_le_mul' (valuation_span_power_height_bound r.2 half_rank) (h z o))
  rw [← hd] at ex
  rw [mul_assoc, ex, pow_add]
  refine sum_mem fun j _ => mul_mem_mul (yx _ (mono _ (Nat.mul_le_mul_left _ growth_factor_expr) (by rw [pow_mul]; exact hc j)))
    (mono _ (Nat.mul_le_mul_left _ (j.2.le.trans growth_factor_expr)) ?_)
  rw [pb.basis_eq_pow, pow_mul]
  exact pow_mem_pow _ witt_index_inl _

end derivation_approximation_framework.valuation_bound_transcendence_basis_replacement
