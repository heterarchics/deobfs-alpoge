import Proofs.valuation_abs_value
import Proofs.mv_poly_coeff_linear_map
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_bounded_freeness.matrix_bound_from_data
open MvPolynomial IntermediateField Filter reduction_valuation_roth E291425 ENNReal ultrafilter_limit_structure_reduction_valuation_roth
noncomputable section

section
variable {Ω L Q ι : Type} [Field Ω] [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] {M : ℕ}
theorem finsupp_degree_eq_sum_monomial_lemmas {P : tangent_space_structure M Ω} {m : ℕ} (hP : P.IsHomogeneous m) {u} (hu : u ∈ P.support) : ∑ i ∈ u.support, u i = m := by
  simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hu)
theorem valuation_span_power_bound_generic_point_valuation (O : ValuationSubring L) (x : Fin (M + 1) → L) {m : ℕ} {P : tangent_space_structure M Ω} (hP : P.IsHomogeneous m)
    (hO : ∀ α, algebraMap Ω L (P.coeff α) ∈ O) : O.valuation (aeval x P) ≤ value_group_of_family O x ^ m := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  rw [map_mul, map_prod, ← finsupp_degree_eq_sum_monomial_lemmas hP hu, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)).trans_eq (one_mul _)
  rw [map_pow]
  exact pow_le_pow_left' (valuation_le_sup_valuation O x i) _
theorem lin_map_smul {F : Fin (M + 1) → tangent_space_structure M Ω} {m : ℕ} (h : ∀ j, (F j).IsHomogeneous m) (c : L) (x : Fin (M + 1) → L) :
    primrec_fst_of_tuple F (c • x) = c ^ m • primrec_fst_of_tuple F x := _root_.funext fun j => by
  simp only [primrec_fst_of_tuple, Pi.smul_apply, smul_eq_mul, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, finsupp_degree_eq_sum_monomial_lemmas (h j) hu]
  ring
theorem aeval_hom_factorization (e : L →ₐ[Ω] Q) (z : ι → L) (P : MvPolynomial ι Ω) : e (aeval z P) = aeval (e ∘ z) P :=
  AlgHom.congr_fun (comp_aeval z e) P
theorem iterate_commutes_with_alg_hom_homogeneous_iteration_valuation (e : L →ₐ[Ω] Q) (F : Fin (M + 1) → tangent_space_structure M Ω) (n : ℕ) (z : Fin (M + 1) → L) :
    e ∘ (primrec_fst_of_tuple F)^[n] z = (primrec_fst_of_tuple F)^[n] (e ∘ z) :=
  Function.Semiconj.iterate_right (f := fun z : Fin (M + 1) → L => e ∘ z) (ga := primrec_fst_of_tuple F) (gb := primrec_fst_of_tuple F)
    (fun z => _root_.funext fun j => aeval_hom_factorization e z (F j)) n z
theorem aeval_in_over_ring (E : IntermediateField Ω L) {z : ι → L} (h : ∀ j, z j ∈ E) (P : MvPolynomial ι Ω) : aeval z P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add P Q h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul_X P i h1 => rw [map_mul, aeval_X]; exact mul_mem h1 (h i)
theorem iterated_transform_in_adjoin (E : IntermediateField Ω L) (F : Fin (M + 1) → tangent_space_structure M Ω) (n : ℕ) {z : Fin (M + 1) → L} (h : ∀ j, z j ∈ E) (j) :
    (primrec_fst_of_tuple F)^[n] z j ∈ E := by
  cases n with
  | zero => exact h j
  | succ n =>
    induction n generalizing j with
    | zero => exact aeval_in_over_ring E h _
    | succ n ih => rw [Function.iterate_succ_apply']; exact aeval_in_over_ring E ih _
theorem adjoin_valuation_bound {s : Set L} (S : Subfield L) (h1 : ∀ c, algebraMap Ω L c ∈ S) (h2 : ∀ a ∈ s, a ∈ S) {a : L}
    (ha : a ∈ adjoin Ω s) : a ∈ S := (adjoin_le_iff (T := S.toIntermediateField h1)).2 h2 ha
theorem theta_transform_phase_under_lattice_shift (j : L →ₐ[Ω] Q) (s : Set L) : sqrt_eight_lambda_eta Ω (j '' s) = sqrt_eight_lambda_eta Ω s := by
  rw [sqrt_eight_lambda_eta, sqrt_eight_lambda_eta, ← adjoin_map]
  exact ((adjoin Ω s).equivMap j).trdeg_eq.symm
theorem alg_indep_from_vanishing (e : L →ₐ[Ω] Q) {I : Ideal (tangent_space_structure M Ω)} {κ : ℕ} {z : ι → Fin (M + 1) → L} (h : period_lift_condition I κ fun i => e ∘ z i) :
    period_lift_condition I κ z := by
  refine ⟨fun i => ⟨fun P hP => e.injective ((aeval_hom_factorization e _ P).trans (((h.1 i).1 hP).trans (map_zero e).symm)),
    (h.1 i).2.imp fun j hj => e.injective (hj.trans (map_one e).symm)⟩, fun s => ?_⟩
  rw [← h.2 s, ← theta_transform_phase_under_lattice_shift e]
  refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩; exact ⟨i, hi, j, rfl⟩
  · rintro ⟨i, hi, j, rfl⟩; exact ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩
theorem iterate_valuation_power {k : Type} [Field k] [Algebra k Ω] (Φ : smooth_nonvanishing_theta_structure k Ω) (O : ValuationSubring L)
    (h1 : ∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) (h2 : ∀ i, algebraMap Ω L (Φ.b i) ∈ O) (n : ℕ)
    (x : Fin (Φ.M + 1) → L) (hx : Φ.I ≤ witt_ideal Ω x) : value_group_of_family O ((primrec_fst_of_tuple Φ.F)^[n] x) = value_group_of_family O x ^ Φ.δ ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (primrec_fst_of_tuple Φ.F x) fun P hP => (aeval_bind₁ x Φ.F P).symm.trans (hx (Φ.maps P hP)),
      Φ.map_aeval_2 L O x h1 h2 hx, ← pow_mul, pow_succ']
theorem existence_good_basis_for_valuation [CharZero Ω] [Finite ι] {δ t : ℕ} (δ0 : δ ≠ 0) (J : Ideal (tangent_space_structure M Ω)) (F : Fin (M + 1) → tangent_space_structure M Ω)
    (G : Fin (M + 1) → Fin (M + 1) → tangent_space_structure M Ω) (hF : ∀ j, (F j).IsHomogeneous δ) (hG : ∀ i j, (G i j).IsHomogeneous t)
    (hc : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ J) (y : ι → Ω) (hy : ∀ a, a ∈ Subfield.closure (Set.range y)) :
    ∃ (s : ℕ) (b : Fin s → Ω), adjoin ℚ (Set.range b) = ⊤ ∧ ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L)
      (x : Fin (M + 1) → L), (∀ i, algebraMap Ω L (b i) ∈ O) → J ≤ witt_ideal Ω x → value_group_of_family O (primrec_fst_of_tuple F x) = value_group_of_family O x ^ δ := by
  have fin : ∀ P : tangent_space_structure M Ω, (Set.range fun α => P.coeff α).Finite := fun P =>
    ((P.support.finite_toSet.image fun α => P.coeff α).insert 0).subset (by
      rintro _ ⟨α, rfl⟩
      by_cases h : P.coeff α = 0
      exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩])
  obtain ⟨s, b, hb⟩ := ((Set.finite_range y).union ((Set.finite_iUnion fun j => fin (F j)).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fin (G i j)))).fin_embedding
  refine ⟨s, b, eq_top_iff.2 fun a _ => (Subfield.closure_le (t := (adjoin ℚ (Set.range b)).toSubfield)).2
    (fun c h => subset_adjoin _ _ (hb.ge (.inl h))) (hy a), fun L _ _ O x hO hx => ?_⟩
  have k : ∀ a ∈ Set.range b, algebraMap Ω L a ∈ O := Set.forall_mem_range.2 hO
  refine le_antisymm (Finset.sup_le fun j _ => valuation_span_power_bound_generic_point_valuation O x (hF j) fun α =>
    k _ (hb.ge (.inr (.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩))))) ?_
  rcases eq_or_ne (value_group_of_family O x) 0 with h0 | h0
  · rw [h0, zero_pow δ0]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) t)
  rw [← pow_add]
  refine valuation_monotone_bound O x (· ^ (t + δ)) (zero_pow (by omega)) fun i => ?_
  have e : aeval x (X i ^ (t + δ) - ∑ j, G i j * F j) = 0 := hx (hc i)
  rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
  rw [← map_pow, e]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' (valuation_span_power_bound_generic_point_valuation O x (hG i j) fun α =>
    k _ (hb.ge (.inr (.inr (Set.mem_iUnion₂.2 ⟨i, j, α, rfl⟩))))) (valuation_le_sup_valuation O (primrec_fst_of_tuple F x) j)

variable [Fintype ι]
theorem valuation_invariant_under_equiv {κ : Type} [Fintype κ] (O : ValuationSubring L) (a : ι → L) (e : κ ≃ ι) : value_group_of_family O (a ∘ e) = value_group_of_family O a :=
  le_antisymm (Finset.sup_le fun i _ => valuation_le_sup_valuation O a (e i)) (Finset.sup_le fun i _ => by
    simpa using valuation_le_sup_valuation O (a ∘ e) (e.symm i))
theorem valuation_option_elim (O : ValuationSubring L) (a : ι → L) : value_group_of_family O (fun o : Option ι => o.elim 1 a) = max 1 (value_group_of_family O a) := by
  refine le_antisymm (Finset.sup_le ?_) (max_le ((map_one O.valuation).ge.trans (valuation_le_sup_valuation O (fun o : Option ι => o.elim 1 a) none))
    (Finset.sup_le fun i _ => valuation_le_sup_valuation O (fun o : Option ι => o.elim 1 a) (some i)))
  rintro (_ | i) -
  exacts [(map_one O.valuation).trans_le (le_max_left _ _), (valuation_le_sup_valuation O a i).trans (le_max_right _ _)]
theorem valuation_compatible_with_ring_hom {e : L →+* Q} {O : ValuationSubring Q} {O' : ValuationSubring L} {φ : O'.ValueGroup →*₀ O.ValueGroup}
    (h1 : Monotone φ) (h2 : ∀ a, φ (O'.valuation a) = O.valuation (e a)) (a : ι → L) : φ (value_group_of_family O' a) = value_group_of_family O (e ∘ a) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ => (h2 _).ge.trans (h1 (valuation_le_sup_valuation O' a i)))
  obtain ⟨_ | i, h⟩ := sup_valuation_attained_ultraproduct_valuation_measure O' a
  · simp [h]
  · exact (congrArg φ h).trans_le ((h2 _).trans_le (valuation_le_sup_valuation O (e ∘ a) i))
def uniform_valuation_realizable (E : IntermediateField Ω L) (f : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∃ (l : ℕ) (s : Fin l → L), s ≠ 0 ∧ (∀ i, s i ∈ E) ∧ ∀ O, value_group_of_family O s = f O
variable {E : IntermediateField Ω L}
theorem uniform_valuation_realizable.of_le_pow_two {a : ι → L} (h0 : a ≠ 0) (h : ∀ i, a i ∈ E) : uniform_valuation_realizable E (value_group_of_family · a) :=
  ⟨_, a ∘ (Fintype.equivFin ι).symm, fun e => h0 (_root_.funext fun i => by simpa using congrFun e (Fintype.equivFin ι i)),
    fun _ => h _, fun O => valuation_invariant_under_equiv O a _⟩
theorem uniform_valuation_realizable.mul {f f'} (h : uniform_valuation_realizable E f) (h' : uniform_valuation_realizable E f') : uniform_valuation_realizable E fun O => f O * f' O := by
  obtain ⟨_, a, a1, a2, a3⟩ := h
  obtain ⟨_, b, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := h'
  simpa only [canonical_height_and_annihilator_conjectures.growth_param_conditions.value_group_mul_product, a3, card_le_two_pow_threshold] using uniform_valuation_realizable.of_le_pow_two (canonical_height_and_annihilator_conjectures.growth_param_conditions.product_family_nonzero a1 box_power) fun p => mul_mem (a2 p.1) (box_scalar_multiple p.2)
theorem uniform_valuation_realizable.one_2 : uniform_valuation_realizable E fun _ => 1 := ⟨1, 1, one_ne_zero, fun _ => one_mem _, fun O => by simp [value_group_of_family]⟩
theorem uniform_valuation_realizable.pow {f} (h : uniform_valuation_realizable E f) (n : ℕ) : uniform_valuation_realizable E fun O => f O ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using uniform_valuation_realizable.one_2
  | succ n ih => simpa only [pow_succ] using ih.mul h
omit [Fintype ι] in
theorem uniform_valuation_realizable.prod_2 {f : ι → ∀ O : ValuationSubring L, O.ValueGroup} (h : ∀ i, uniform_valuation_realizable E (f i)) (s : Finset ι) :
    uniform_valuation_realizable E fun O => ∏ i ∈ s, f i O := by
  induction s using Finset.cons_induction with
  | empty => exact uniform_valuation_realizable.one_2
  | cons i s hi ih => simpa only [Finset.prod_cons] using (h i).mul ih
theorem uniform_valuation_realizable.opt {a : ι → L} (h : ∀ i, a i ∈ E) : uniform_valuation_realizable E fun O => max 1 (value_group_of_family O a) := by
  simpa only [valuation_option_elim] using uniform_valuation_realizable.of_le_pow_two (E := E) (a := fun o : Option ι => o.elim 1 a) (fun e => one_ne_zero (congrFun e none))
    (by rintro (_ | i); exacts [one_mem _, h i])
end

variable {σ : ultrafilter_limit_structure_reduction_valuation_roth} {ι : Type} [Fintype ι]
theorem max_one_valuation_realizable (a : ι → σ.Q) : canonical_height_and_annihilator_conjectures.growth_param_conditions.bounded_value_group_property σ (fun O => max 1 (value_group_of_family O a)) (σ.norm_tuple fun o : Option ι => o.elim 1 a) :=
  ⟨_, inferInstance, _, fun e => one_ne_zero (congrFun e none), fun O => valuation_option_elim O a, le_rfl⟩
theorem s_ratio_in_E {O : ValuationSubring σ.Q} (h : Over dual_algebraic_closure_Q O) (q : ℚ) : (q : σ.Q) ∈ O := by simpa using h q
theorem valuation_le_extended_tuple {x : ι → σ.Q} {i} (h : x i = 1) (j) : σ.norm_tuple ![1, x j] ≤ σ.norm_tuple x := by
  simpa using σ.valuation_bound_by_minpoly_degree ![1, x j] x (fun e => one_ne_zero (congrFun e 0)) 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact Finset.sup_le (Fin.forall_fin_two.2 ⟨fun _ => (congrArg O.valuation h).ge.trans (valuation_le_sup_valuation O x i),
      fun _ => valuation_le_sup_valuation O x j⟩)
theorem rational_valued_seq_has_zero_limit {x : ι → σ.Q} (h : ∀ i, ∃ q : ℚ, x i = q) : σ.norm_tuple x = 0 := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact σ.constant_zero_ultraproduct_valuation_measure 0
  simpa using σ.valuation_bound_by_minpoly_degree x x x0 1 0 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, pow_zero]
    exact Finset.sup_le fun i _ => (h i).elim fun q e => (O.valuation_le_one_iff _).2 (e ▸ s_ratio_in_E hO q)
theorem algebraic_elements_are_base {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q] (a : Ω) (hr : poly_roots_set (algebraMap Ω σ.Q a)) (h : IsAlgebraic ℚ a) :
    a ∈ (⊥ : IntermediateField ℚ Ω) := by
  have h1 : IsAlgebraic dual_algebraic_closure_Q (algebraMap Ω σ.Q a) :=
    h.ringHom_of_comp_eq (Rat.castHom dual_algebraic_closure_Q) (algebraMap Ω σ.Q) (RingHom.injective _) (RingHom.ext_rat _ _)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1.isIntegral))
  obtain ⟨i, h2, q, h3⟩ := ((σ.pred_comp_constant c).and hr).exists
  refine IntermediateField.mem_bot.2 ⟨q, (algebraMap Ω σ.Q).injective ?_⟩
  rw [← hc, h2] at h3
  rw [← hc, h3]
  simp

end
end transcendence_bounded_freeness.matrix_bound_from_data
