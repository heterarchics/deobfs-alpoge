import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Proofs.ring_aut_extension

open multivariate_polynomial_homogeneous.galois_scheme_definitions
namespace matrix_quadratic_forms.solution_search_encoding

open Module Polynomial

variable {A : ℕ} {z : algebraic_closure_Q_galois_scheme_definitions}

theorem bounded_height_solution_search_encoding.weight_dominate {B : ℕ} (h : bounded_height_solution_search_encoding A z) (hB : A ≤ B) : bounded_height_solution_search_encoding B z := by
  obtain ⟨P, P₀, d, c, e⟩ := h
  exact ⟨P, P₀, d.trans hB, fun i => (c i).trans hB, e⟩

theorem bounded_height_solution_search_encoding.approximation_implies_integral_solution_search_encoding (h : bounded_height_solution_search_encoding A z) : IsIntegral ℤ (A.factorial * z) := by
  obtain ⟨P, P₀, -, c, e⟩ := h
  obtain ⟨m, hm⟩ : P.leadingCoeff ∣ A.factorial := Int.natAbs_dvd_natAbs.1
    (Nat.dvd_factorial (Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 P₀)) (c _))
  rw [← Int.cast_natCast, ← zsmul_eq_mul, hm, mul_comm, mul_smul]
  exact (isIntegral_leadingCoeff_smul P z e).zsmul m

theorem bounded_height_solution_search_encoding.cone_norm_exponential_decay {L : intermediate_field_Q_galois_scheme_definitions} {x : L} (h : bounded_height_solution_search_encoding A x) (σ : L →+* ℂ) :
    ‖σ x‖ ≤ A + 1 := by
  obtain ⟨P, P₀, -, c, e⟩ := h
  have root : (P.map (Int.castRingHom ℂ)).IsRoot (σ x) := by
    have k : aeval x P = 0 :=
      L.val.injective ((aeval_algHom_apply L.val.toRingHom.toIntAlgHom x P).symm.trans e)
    rw [IsRoot.def, eval_map]
    exact (aeval_algHom_apply σ.toIntAlgHom x P).trans ((congrArg σ k).trans σ.map_zero)
  have inj := (Int.castRingHom ℂ).injective_int
  have k := (root.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff inj).2 P₀)).le.trans
    (b := cauchyBound _)
    (c := A + 1) (add_le_add_left ((div_le_self zero_le ?_).trans (Finset.sup_le fun i _ => ?_)) _)
  · exact_mod_cast k
  · rw [leadingCoeff_map_of_injective inj, eq_intCast, Complex.nnnorm_intCast,
      ← NNReal.natCast_natAbs]
    exact Nat.one_le_cast.2 (Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 P₀))
  · rw [coeff_map, eq_intCast, Complex.nnnorm_intCast, ← NNReal.natCast_natAbs]
    exact Nat.cast_le.2 (c i)

private theorem finite_set_cardinality_bound_solution_search_encoding (A : ℕ) :
    ∃ S : Finset algebraic_closure_Q_galois_scheme_definitions, (∀ x, x ∈ S ↔ bounded_height_solution_search_encoding A x) ∧ S.card ≤ (2 * A + 1) ^ (A + 1) * A := by
  classical
  let T := (Fintype.piFinset fun _ : Fin (A + 1) => Finset.Icc (-A : ℤ) A).biUnion fun v =>
    ((ofFn (A + 1) v).aroots algebraic_closure_Q_galois_scheme_definitions).toFinset
  refine ⟨T.filter (bounded_height_solution_search_encoding A), fun x => ⟨fun k => (Finset.mem_filter.1 k).2, fun k =>
    Finset.mem_filter.2 ⟨?_, k⟩⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ A fun v _ =>
      ?_).trans_eq ?_)⟩
  · obtain ⟨P, P₀, d, c, e⟩ := k
    refine Finset.mem_biUnion.2 ⟨toFn (A + 1) P, Fintype.mem_piFinset.2 fun i =>
      Finset.mem_Icc.2 ?_, ?_⟩
    · have := c i
      change _ ≤ P.coeff i ∧ P.coeff i ≤ _
      omega
    · rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le d), Multiset.mem_toFinset,
        mem_aroots]
      exact ⟨P₀, e⟩
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans
      (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) v))))
  · rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
    congr 2
    omega

open IntermediateField in
private theorem adjoin_finite_dimensional_bound_solution_search_encoding {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype ι]
    {D : ℕ} {x : ι → Ω}
    (h : ∀ i, ∃ P : Polynomial E, P ≠ 0 ∧ P.natDegree ≤ D ∧ Polynomial.aeval (x i) P = 0) :
    FiniteDimensional E (adjoin E (Set.range x)) ∧
      finrank E (adjoin E (Set.range x)) ≤ D ^ Fintype.card ι := by
  classical
  have hint : ∀ i, IsIntegral E (x i) := fun i => by
    obtain ⟨P, hP, -, hx⟩ := h i
    exact (isAlgebraic_iff_isIntegral.mp ⟨P, hP, hx⟩)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, finrank E E⟮x i⟯ ≤ D := fun i => by
    obtain ⟨P, hP, hD, hx⟩ := h i
    rw [adjoin.finrank (hint i)]
    exact (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (x i) hP hx)).trans hD
  refine ⟨finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i), ?_⟩
  have key : ∀ s : Finset ι, finrank E (adjoin E (x '' (s : Set ι))) ≤ D ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot,
        Finset.card_empty, pow_zero]
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, adjoin_union,
        Finset.card_insert_of_notMem ha, pow_succ']
      exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (house_one_le_one_house_function_and_theta_polynomials a) ih)
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at this

theorem galois_field_construction (A : ℕ) :
    ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L) (_ : IsGalois ℚ L) (N : ℕ) (z : Fin N → L),
    N ≤ (2 * A + 1) ^ (A + 1) * A ∧ finrank ℚ L ≤ A ^ N ∧ (∀ i, bounded_height_solution_search_encoding A (z i)) ∧
      (∀ x, bounded_height_solution_search_encoding A x → x ∈ L) ∧
      IntermediateField.adjoin ℚ (Set.range z) = ⊤ := by
  classical
  obtain ⟨S, hS, card⟩ := finite_set_cardinality_bound_solution_search_encoding A
  let y (i : Fin S.card) : algebraic_closure_Q_galois_scheme_definitions := S.equivFin.symm i
  have hy (x) : x ∈ Set.range y ↔ bounded_height_solution_search_encoding A x := by
    rw [← hS]
    exact ⟨fun ⟨i, e⟩ => e ▸ (S.equivFin.symm i).2, fun k => ⟨S.equivFin ⟨x, k⟩, by simp [y]⟩⟩
  obtain ⟨fin, deg⟩ := adjoin_finite_dimensional_bound_solution_search_encoding (E := ℚ) (D := A) (x := y) fun i => by
    obtain ⟨P, P₀, d, -, e⟩ := (hy _).1 ⟨i, rfl⟩
    exact ⟨P.map (algebraMap ℤ ℚ), (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 P₀,
      natDegree_map_le.trans d, (aeval_map_algebraMap ℚ _ P).trans e⟩
  have mem (x) (k : bounded_height_solution_search_encoding A x) := IntermediateField.subset_adjoin ℚ _ ((hy x).2 k)
  have : Normal ℚ (IntermediateField.adjoin ℚ (Set.range y)) :=
    IntermediateField.normal_iff_forall_map_le.2 fun σ => by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, k, rfl⟩
    obtain ⟨P, P₀, d, c, e⟩ := (hy x).1 k
    exact mem _ ⟨P, P₀, d, c, (aeval_algHom_apply σ.toRingHom.toIntAlgHom x P).trans
      ((congrArg σ e).trans (map_zero σ))⟩
  refine ⟨_, {}, {}, _, fun i => ⟨y i, mem _ ((hy _).1 ⟨i, rfl⟩)⟩, card, by simpa using deg,
    fun i => (hy _).1 ⟨i, rfl⟩, mem, IntermediateField.lift_injective _ ?_⟩
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private theorem eigenvalue_norm_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {μ : ℂ}
    (h : (M.charpoly.map (Int.castRingHom ℂ)).IsRoot μ) : ‖μ‖ ≤ (∑ j, ∑ k, (M j k).natAbs : ℕ) := by
  rw [← Matrix.charpoly_map, IsRoot.def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨v, v₀, e⟩ := h
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec,
    Matrix.one_mulVec] at e
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v₀)
  rw [← norm_smul, e, pi_norm_le_iff_of_nonneg (by positivity)]
  refine fun j => (norm_sum_le Finset.univ fun k => M.map (Int.castRingHom ℂ) j k * v k).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.single_le_sum
    (f := fun j => ∑ k, (M j k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
      (norm_nonneg v)))
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Matrix.map_apply, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)

theorem basis_element_predicate_bound {n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {β : Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) (i : Fin n) :
    bounded_height_solution_search_encoding (n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n) (β i) := by
  have m : Algebra.leftMulMatrix β (β i) = (T i).map (algebraMap ℤ ℚ) := by
    ext k j
    simp [Algebra.leftMulMatrix_eq_repr_mul, table, Finsupp.single_apply, -zsmul_eq_mul,
      ← Int.cast_smul_eq_zsmul ℚ]
  refine ⟨(T i).charpoly, (T i).charpoly_monic.ne_zero, by simp, fun l => le_add_left ?_, ?_⟩
  · generalize hB : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = B
    have le : ∑ j, ∑ k, (T i j k).natAbs ≤ B := hB ▸ Finset.single_le_sum
      (f := fun i => ∑ j, ∑ k, (T i j k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have k := coeff_bdd_of_roots_le (B := B) (Int.castRingHom ℂ) (T i).charpoly_monic
      (IsAlgClosed.splits _)
      (d := n) (by simp) (fun μ hμ => (eigenvalue_norm_bound (isRoot_of_mem_roots hμ)).trans
        (Nat.cast_le.2 le)) l
    rw [coeff_map, eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at k
    rw [← Nat.cast_le (α := ℝ)]
    refine k.trans ?_
    push_cast
    rw [mul_pow, mul_comm]
    gcongr
    · exact_mod_cast Nat.choose_le_two_pow n _
    · exact max_le (by linarith) (le_add_of_nonneg_left B.cast_nonneg)
  · have e : aeval (β i) (T i).charpoly = 0 := by
      rw [← aeval_map_algebraMap ℚ, ← Matrix.charpoly_map, ← m]
      exact Algebra.leftMulMatrix_injective β
        ((aeval_algHom_apply (Algebra.leftMulMatrix β) _ _).symm.trans
        ((Matrix.aeval_self_charpoly _).trans (map_zero _).symm))
    exact (aeval_algHom_apply K.val.toRingHom.toIntAlgHom _ _).trans ((congrArg K.val e).trans
      (map_zero _))

end matrix_quadratic_forms.solution_search_encoding
