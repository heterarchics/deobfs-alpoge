import Proofs.derivations_tau_algebraicity
import Proofs.graph_ring_hom_valuation
import Proofs.transcendence_basis_transfer_5

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.filtered_submodule_leading_term_transcendence
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J Submodule Set Module derivation_approximation_framework.graph_ring_hom_valuation

theorem scalar_mul_span_in_submodule {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (c : L) {A : Set L} {B : Submodule Ω L} (h : ∀ g ∈ A, c * g ∈ B) {g : L} (m : g ∈ span Ω A) : c * g ∈ B :=
  (span_le.2 h : span Ω A ≤ B.comap (LinearMap.mulLeft Ω c)) m

section desc
open MvPolynomial
variable {F K S σ : Type} [Field F] [Field K] [Field S] [Algebra F K] [Algebra K S] [Algebra F S] [IsScalarTower F K S]
theorem coeff_map_mul_in_submodule {V : Submodule F K} (A : MvPolynomial σ F) {P : MvPolynomial σ K} (h : ∀ α, P.coeff α ∈ V) (α : σ →₀ ℕ) : (MvPolynomial.map (algebraMap F K) A * P).coeff α ∈ V := by
  classical
  rw [coeff_mul]
  refine sum_mem fun p _ => ?_
  rw [coeff_map, ← Algebra.smul_def]
  exact V.smul_mem _ (h _)
theorem reduction_map_lift_addMonoidHom {ξ : σ → S} (forall_measurable : AlgebraicIndependent K ξ) {V : Set K} {f : K} (h : algebraMap K S f ∈ span (adjoin F (range ξ)) (algebraMap K S '' V)) : f ∈ span F V := by
  classical
  have key : ∀ b ∈ span (adjoin F (range ξ)) (algebraMap K S '' V), ∃ Q : MvPolynomial σ F, Q ≠ 0 ∧ ∃ P : MvPolynomial σ K, (∀ α, P.coeff α ∈ span F V) ∧ aeval ξ Q * b = aeval ξ P := by
    intro b m
    induction m using span_induction with
    | mem b m =>
      obtain ⟨v, m, rfl⟩ := m
      refine ⟨1, one_ne_zero, C v, fun α => ?_, by simp⟩
      rw [coeff_C]
      split_ifs
      exacts [subset_span m, zero_mem _]
    | zero => exact ⟨1, one_ne_zero, 0, fun _ => zero_mem _, by simp⟩
    | add b b' _ _ p q =>
      obtain ⟨Q, elliptic_curve_axioms, P, m, e⟩ := p
      obtain ⟨Q', h_q_prime_3, P', m', e'⟩ := q
      refine ⟨Q * Q', mul_ne_zero elliptic_curve_axioms h_q_prime_3, MvPolynomial.map (algebraMap F K) Q' * P + MvPolynomial.map (algebraMap F K) Q * P', fun α => ?_, ?_⟩
      · exact add_mem (coeff_map_mul_in_submodule Q' m α) (coeff_map_mul_in_submodule Q m' α)
      · simp only [map_add, map_mul, aeval_map_algebraMap, ← e, ← e']
        ring
    | smul r b _ p =>
      obtain ⟨Q, elliptic_curve_axioms, P, m, e⟩ := p
      obtain ⟨A, B, scaled_lambda⟩ := (mem_adjoin_range_iff F ξ r.1).1 r.2
      have e_operator_linear_combination : r • b = aeval ξ A / aeval ξ B * b := by rw [← scaled_lambda]; rfl
      obtain z | z := eq_or_ne (aeval ξ B) 0
      · exact ⟨1, one_ne_zero, 0, fun _ => zero_mem _, by simp [e_operator_linear_combination, z]⟩
      refine ⟨Q * B, mul_ne_zero elliptic_curve_axioms fun e => z (by simp [e]), MvPolynomial.map (algebraMap F K) A * P, coeff_map_mul_in_submodule _ m, ?_⟩
      simp only [map_mul, aeval_map_algebraMap, ← e, e_operator_linear_combination]
      field_simp
  obtain ⟨Q, elliptic_curve_axioms, P, m, e⟩ := key _ h
  have e' : C f * MvPolynomial.map (algebraMap F K) Q = P := forall_measurable (by rw [map_mul, aeval_map_algebraMap, aeval_C, mul_comm, e])
  obtain ⟨α, a0⟩ := ne_zero_iff.1 elliptic_curve_axioms
  have := m α
  rw [← e', coeff_C_mul, coeff_map, mul_comm, ← Algebra.smul_def] at this
  exact (smul_mem_iff _ a0).1 this
end desc

theorem monomials_linear_independent_filtered_submodule_leading_term_transcendence {E S κ : Type} [Field E] [Field S] [Algebra E S] [Fintype κ] {y : κ → S} (a : AlgebraicIndependent E y) : LinearIndependent E fun α : κ →₀ ℕ => ∏ i, y i ^ α i := by
  have := (MvPolynomial.basisMonomials κ E).linearIndependent.map' (MvPolynomial.aeval y).toLinearMap (LinearMap.ker_eq_bot.2 a)
  convert this using 2 with α
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]

theorem fiber_card {F K κ : Type} [Field F] [Field K] [Algebra F K] [Fintype κ] {y : κ → K} (a : AlgebraicIndependent F y) {g θ : K} (g_at_base : g ≠ 0) (t0 : θ ≠ 0) {U V : Submodule F K}
    (fg : V.FG) (m : ∀ o : Option κ, g * o.elim 1 y ∈ U) {n : ℕ} (h : ∀ f ∈ U ^ n, θ * f ∈ V) : (n + Fintype.card κ).choose (Fintype.card κ) ≤ finrank F V := by
  classical
  have : Module.Finite F V := Module.Finite.iff_fg.2 fg
  let T := (Finset.univ : Finset (Option κ)).finsuppAntidiag n
  have sum_is_type_fn : ∀ α : T, α.1 none + ∑ i, α.1 (some i) = n := fun α => by
    have := (Finset.mem_finsuppAntidiag.1 α.2).1
    rwa [Fintype.sum_option] at this
  have pm : ∀ (α : Option κ →₀ ℕ) (s : Finset (Option κ)), ∏ o ∈ s, (g * o.elim 1 y) ^ α o ∈ U ^ ∑ o ∈ s, α o := fun α s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ p =>
      rw [Finset.prod_cons, Finset.sum_cons, pow_add]
      exact Submodule.mul_mem_mul (pow_mem_pow _ (m i) _) p
  have mem : ∀ α : T, θ * g ^ n * ∏ i, y i ^ α.1.some i ∈ V := fun α => by
    have := pm α.1 Finset.univ
    rw [Fintype.sum_option, sum_is_type_fn] at this
    convert h _ this using 1
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.sum_option, sum_is_type_fn, Fintype.prod_option, Option.elim, one_pow, one_mul, mul_assoc,
      Finsupp.some_apply]
  have li := ((monomials_linear_independent_filtered_submodule_leading_term_transcendence a).comp (fun α : T => α.1.some) fun α β e => Subtype.ext (Finsupp.ext fun o => by
    have e' : ∀ i, α.1 (some i) = β.1 (some i) := fun i => DFunLike.congr_fun e i
    cases o with
    | some i => exact e' i
    | none =>
      have p := sum_is_type_fn α
      have q := sum_is_type_fn β
      simp only [e'] at p
      omega)).map' (LinearMap.mulLeft F (θ * g ^ n)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero t0 (pow_ne_zero _ g_at_base))))
  have h_independence : LinearIndependent F fun α : T => (⟨_, mem α⟩ : V) := .of_comp V.subtype li
  have c := h_independence.fintype_card_le_finrank
  rw [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_option] at c
  rwa [← Nat.choose_symm_add, show n + Fintype.card κ = Fintype.card κ + 1 + n - 1 by omega]

theorem up {L S Ω E ι : Type} [Field L] [Field S] [Field Ω] [Field E] {O : ValuationSubring L} {φ : O →+* S} [Algebra Ω L] [Algebra E S] [Fintype ι]
    (hK : ∀ c b, (algebraMap Ω L c, b) ∈ subring_of_pairs φ → b ∈ range (algebraMap E S)) {r : ι → L} {r' : ι → S} (h : ∀ i, (r i, r' i) ∈ subring_of_pairs φ) (a : AlgebraicIndependent E r') :
    AlgebraicIndependent Ω r := by
  refine algebraicIndependent_iff.2 fun P e => ?_
  have li := linear_map_preserves_reduction hK (g := fun α : P.support => ∏ i, r i ^ α.1 i) (fun α => by
    have := prod_mem fun i (_ : i ∈ Finset.univ) => pow_mem (h i) (α.1 i)
    convert this using 1
    ext
    · simp [Prod.fst_prod]
    · simp [Prod.snd_prod]) ((monomials_linear_independent_filtered_submodule_leading_term_transcendence a).comp (fun α : P.support => α.1) Subtype.val_injective)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← Finset.sum_coe_sort] at e
  have z := Fintype.linearIndependent_iff.1 li (fun α => P.coeff α.1) (by simpa only [Algebra.smul_def] using e)
  ext α
  by_contra n
  exact n (z ⟨α, MvPolynomial.mem_support_iff.2 n⟩)

theorem algebraic_extension_from_transcendence {k K Ω L σ τ : Type} [Field k] [Field K] [Field Ω] [Field L] [Algebra k K] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] [Fintype σ] [Fintype τ]
    (j : K →ₐ[k] L) (A : Set K) {z : σ → K} (tb : IsTranscendenceBasis k z) {r : τ → L} (a : AlgebraicIndependent Ω r) (m : ∀ i, r i ∈ adjoin Ω (j '' A))
    (c : Fintype.card σ ≤ Fintype.card τ) : Algebra.IsAlgebraic (adjoin k A) K := by
  set E := adjoin k A
  set M := adjoin Ω (j '' A)
  have h : ∀ e : E, j e ∈ M := fun e => (adjoin_le_iff.2 fun x p => subset_adjoin Ω _ ⟨x, p, rfl⟩ : E ≤ (M.restrictScalars k).comap j) e.2
  let j' : E →ₐ[k] M :=
    { toFun := fun e => ⟨j e, h e⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp)
      commutes' := fun c => Subtype.ext (j.commutes c) }
  have top : adjoin Ω (range j') = ⊤ := lift_injective _ (by
    rw [lift_adjoin, lift_top]
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · rintro _ ⟨x, p, rfl⟩
      exact ⟨_, ⟨⟨x, subset_adjoin k _ p⟩, rfl⟩, rfl⟩)
  obtain ⟨ι, b, hb⟩ := exists_isTranscendenceBasis' k E
  have := nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent j' hb top
  have l1 : Algebra.trdeg Ω M ≤ Algebra.trdeg k E :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk Ω (range (j' ∘ b))).trans (Cardinal.mk_range_le.trans hb.cardinalMk_eq_trdeg.le)
  have a' : AlgebraicIndependent Ω fun i => (⟨r i, m i⟩ : M) := .of_comp M.val a
  have sum_type_cardinality_bound : (Fintype.card σ : Cardinal) ≤ Algebra.trdeg k E := ((Nat.cast_le.2 c).trans (Cardinal.mk_fintype τ).ge).trans (a'.cardinalMk_le_trdeg.trans l1)
  have e := trdeg_add_eq k E (A := K)
  rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at e
  refine trdeg_eq_zero_iff.1 (le_zero_iff.1 ((Cardinal.add_nat_le_add_nat_iff (Fintype.card σ)).1 ?_))
  rw [zero_add, add_comm]
  exact (add_le_add sum_type_cardinality_bound le_rfl).trans e.le

theorem boltzmann_factor {k K Ω L : Type} [Field k] [Field K] [Field Ω] [Field L] [Algebra k K] [Algebra Ω L] [Algebra k L] (j : K →ₐ[k] L) {U : Submodule k K} (n : U ≠ ⊥) {G G' : L}
    (h : G ∈ span Ω (j '' U)) (h' : G' ∈ span Ω (j '' U)) : G * G'⁻¹ ∈ adjoin Ω (j '' {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) := by
  obtain ⟨g, m, g_at_base⟩ := U.exists_mem_ne_zero_of_ne_bot n
  have q : ∀ G ∈ span Ω (j '' U), (j g)⁻¹ * G ∈ adjoin Ω (j '' {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) := fun G p =>
    scalar_mul_span_in_submodule (B := (adjoin Ω (j '' {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'})).toSubalgebra.toSubmodule) _ (by
      rintro _ ⟨u, mu, rfl⟩
      exact subset_adjoin Ω _ ⟨_, ⟨u, mu, g, m, rfl⟩, by rw [map_div₀, div_eq_inv_mul]⟩) p
  have := div_mem (q _ h) (q _ h')
  rwa [mul_div_mul_left _ _ (inv_ne_zero ((map_ne_zero j).2 g_at_base)), div_eq_mul_inv] at this

section frames
variable {k K Ω L σ ι : Type} [Field k] [Field K] [Field Ω] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]
theorem eq_unit {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ quadratic_fourier_condition D m ↔ full_data_transcendence_bounded_freeness D m (fun _ => 1) g := pred_intersection_iff
theorem valuation_log_sup [Fintype ι] {D : σ → Derivation k K K} {m : ℕ} {g : K} {x : ι → K} : full_data_transcendence_bounded_freeness D m (fun O => (ht x O)⁻¹) g ↔ ∀ o : Option ι, g * o.elim 1 x ∈ quadratic_fourier_condition D m := by
  refine ⟨fun h o => eq_unit.2 fun O d => ?_, fun h O d => ?_⟩
  · rw [mul_comm]
    refine (h O d).smul (mul_inv_le_one_of_le₀ ?_ zero_le)
    cases o with
    | none => simpa using height_one_le_derivation_approximation_framework x O
    | some i => exact valuation_le_height x O i
  · obtain ⟨β, atom_beta_pair, h_beta_4, v⟩ := height_attained x O
    obtain ⟨o, rfl⟩ : ∃ o : Option ι, o.elim 1 x = β := by
      rcases atom_beta_pair with rfl | ⟨i, rfl⟩
      exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    have := (eq_unit.1 (h o) O d).smul (g' := (o.elim 1 x)⁻¹) (γ' := (ht x O)⁻¹) (by rw [map_inv₀, v, mul_one])
    rwa [mul_comm, mul_inv_cancel_right₀ h_beta_4] at this
theorem power_product_in [Fintype ι] {D : σ → Derivation k K K} {m w c : ℕ} {g G : K} {x : ι → K} (h : full_data_transcendence_bounded_freeness D m (fun O => (ht x O)⁻¹) g) (h' : full_data_transcendence_bounded_freeness D w (fun O => ht x O ^ c) G) :
    g ^ c * G ∈ quadratic_fourier_condition D (w + c * m) := eq_unit.2 fun O d => by
  have := (h' O d).mul ((h O d).pow c)
  rwa [← mul_pow, mul_inv_cancel₀ (height_pos_derivation_approximation_framework x O).ne', one_pow, mul_comm G] at this
theorem loc_scale (D : σ → Derivation k K K) {c : σ → k} (c0 : ∀ i, c i ≠ 0) (m : ℕ) : quadratic_fourier_condition (fun a => algebraMap k K (c a) • D a) m = quadratic_fourier_condition D m := by
  have e : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ u, O.valuation (wronskian_2x2 (fun a => algebraMap k K (c a) • D a) u) = O.valuation (wronskian_2x2 D u) := fun O d u => by
    have : wronskian_2x2 (fun a => algebraMap k K (c a) • D a) u = (∏ a, algebraMap k K (c a)) * wronskian_2x2 D u := Matrix.det_mul_column _ _
    have v : ∀ a, O.valuation (algebraMap k K (c a)) = 1 := fun a => (O.valuation_eq_one_iff ⟨_, d.2 _⟩).1
      (IsUnit.of_mul_eq_one ⟨_, d.2 (c a)⁻¹⟩ (Subtype.ext (by simp [c0 a])))
    rw [this, map_mul, map_prod, Finset.prod_eq_one fun a _ => v a, one_mul]
  ext g
  simp only [eq_unit, full_data_transcendence_bounded_freeness, tale_point_data]
  exact forall₂_congr fun O d => by simp only [e O d]
theorem rel (valuation_ring_derivation_main_theorem : span_commutes_with_embedding) [CharZero k] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] {j : K →ₐ[k] L} (ge : algebraic_elements_in_bottom k K) (fr : independent_pair_structure Ω j) {z : σ → K}
    {D : σ → Derivation k K K} (f : tangent_space_structure z D) {Y : σ → L} {D' : σ → Derivation Ω L L} (f' : tangent_space_structure Y D') (h : ∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, Y i = c • j (z i) + algebraMap Ω L c') (m : ℕ) :
    quadratic_fourier_condition D' m = span Ω (j '' quadratic_fourier_condition D m) := by
  choose c c0 c' e using h
  rw [← loc_scale D' c0]
  refine valuation_ring_derivation_main_theorem k Ω L K j ge fr σ z D _ m f ⟨f'.fg, (nonvanishing_rank_stop.approximation_implies_relation j f.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (nonvanishing_rank_stop.adjoin_algebraic_of_algebraically_independent j f.tb fr.1), fun a b => ?_⟩
  have := f'.dual a b
  rw [e, map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, Algebra.smul_def] at this
  rw [Derivation.smul_apply, smul_eq_mul, Function.comp_apply]
  split_ifs at this ⊢ with q
  · rwa [q] at this ⊢
  · rw [(mul_eq_zero.1 this).resolve_left ((map_ne_zero _).2 (c0 b)), mul_zero]
theorem transcendence_basis_preservation (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) [CharZero k] (fg : field_extension_finitely_generated k K) [Fintype ι] [DecidableEq ι] {O : ValuationSubring K} {u : Option ι → K} {Y : σ → K} (transcendence_basis_index_has_ordering : transcendence_basis_special_element k O (Sum.elim u Y) (.inl none))
    [Algebra k L] {φ : O →+* L} (coeff_map_sum : Function.Surjective φ) (lo : IsLocalHom φ) (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k L c) {s : ι → L} {Y' : σ → L}
    (hs : ∀ i, ∃ h, φ ⟨u (some i), h⟩ = s i) (hY : ∀ i, ∃ h, φ ⟨Y i, h⟩ = Y' i) : field_extension_finitely_generated k L ∧ IsTranscendenceBasis k (Sum.elim s Y') := by
  obtain ⟨a, b⟩ := (valuation_extension_property_instance k K fg _ O _ _ transcendence_basis_index_has_ordering).2.2.2.2.2 L φ (fun i => Sum.elim (fun o : Option ι => o.elim 0 s) Y' i.1) coeff_map_sum lo hc (by
    rintro ⟨(_ | i) | i, n⟩
    exacts [absurd rfl n, hs i, hY i])
  let e : ι ⊕ σ ≃ {i : Option ι ⊕ σ // i ≠ .inl none} := .ofBijective (fun b => ⟨b.map some id, by cases b <;> simp⟩) ⟨fun a b e => by
    have := congrArg Subtype.val e
    cases a <;> cases b <;> simp_all, by
    rintro ⟨(_ | i) | i, n⟩
    exacts [absurd rfl n, ⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]⟩
  refine ⟨a, ?_⟩
  convert (isTranscendenceBasis_equiv e).2 b using 1
  ext i
  cases i <;> rfl
end frames

end derivation_approximation_framework.filtered_submodule_leading_term_transcendence
